import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s31753 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 91264834273318) (lf 57349)) (node (lf 88859811120682653817520134) (lf 9371864802941729341456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126458200129670) (lf 9371900848231422787630) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792478797) (lf 1071986464089030764) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 40134926016521) (lf 3211631) (lf 9003056050843736145988) (lf 40134926016521)) (node (lf 11142112669538808283150) (lf 116560312827956) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134419) (lf 1135043458961997896) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 140746615816200) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 14362001475) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508519) (lf 9371729702649489375262) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510321749) (lf 140754333827084) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 7231862345302922264590) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026205551422750854) (lf 123154966773776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362592311) (lf 1117002670025539624) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1130534359494672422) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 738672807629848598) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335429) (lf 3506497) (lf 1098969576328790054) (lf 1335429)) (node (lf 57727112241161) (lf 109961766567966) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839309448) (lf 9371864822732938641460) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906676909) (lf 630578719991365640) (lf 15906676909) (lf 15906676909))) (node (node (lf 13490069641) (lf 3187075) (lf 140753863868496) (lf 13490069641)) (node (lf 1433773) (lf 112163071557696) (lf 1433773) (lf 1433773)) (node (lf 134704470204565) (lf 1144050659156279382) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956873) (lf 783718705078321192) (lf 9731956873) (lf 9731956873)) (node (lf 1107989974220161190) (lf 1117004868377739294) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338079) (lf 137998641856532) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 1044913185855307790) (lf 2072701) (lf 2072701))) (node (node (lf 12819095703) (lf 7527028265980833103888) (lf 12819095703) (lf 12819095703)) (node (lf 17114325175) (lf 9372080988917983051816) (lf 17114325175) (lf 17114325175)) (node (lf 16443547845) (lf 138004547862584) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1071939182068891670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 1098986069003108408) (lf 2483200005)) (node (lf 3154485291) (lf 117659019165736) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 9298059833138968330294) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648386740300070958) (lf 1153003977105915912) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 81000834017446539126980612) (lf 10939924496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7717953587) (lf 123158993305676) (lf 7717953587) (lf 7717953587)) (node (lf 14967038103) (lf 137997836550152) (lf 14967038103) (lf 14967038103)) (node (lf 2023543) (lf 76971183112204) (lf 2023543) (lf 2023543))) (node (node (lf 1243022085866012676) (lf 918829992434565166) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 516139) (lf 8264916056523206393896) (lf 516139) (lf 516139)) (node (lf 1585320401457348696) (lf 1130534358420930582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902398014) (lf 7231799298206673846292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1351843) (lf 7379481334988652527632) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 9371810775139363586092) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 140750642249755) (lf 16040911015) (lf 16040911015)) (node (lf 3211543) (lf 90165859516452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1099008059235991608) (lf 1543577607)) (node (lf 11068532865973856059404) (lf 139649520484396) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130856783528078) (lf 1117004870659440704) (lf 130856783528078) (lf 130856783528078)) (node (lf 17248936173) (lf 1153012773199069192) (lf 17248936173) (lf 17248936173))) (node (node (lf 25840603766799) (lf 12215148598) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337380) (lf 16913465468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827037) (lf 698136016963354636) (lf 1827037) (lf 1827037)) (node (lf 136905775440055) (lf 1098955282677694476) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10256777044239291965458) (lf 1008916278633300040) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056347) (lf 7527091329569755938856) (lf 2056347) (lf 2056347)) (node (lf 876579) (lf 1062939682415673380) (lf 876579) (lf 876579)) (node (lf 141304358969569) (lf 882786895388934164) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517413499013) (lf 9371765723749927010320) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289221) (lf 7896026214343152943150) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016101) (lf 138004279394392) (lf 16712016101) (lf 16712016101)) (node (lf 3326245) (lf 140748494864420) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548869) (lf 3277113) (lf 1071947978161717286) (lf 548869)) (node (lf 127005875364007) (lf 9371900831738748370960) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 9371954891426951331886) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792233005) (lf 1108015261108060268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9740205152082650513412) (lf 3342703) (lf 127550328864848) (lf 9740205152082650513412)) (node (lf 11142328850567594819598) (lf 138550545711156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 9371900864724097204300) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329415253) (lf 140746615881736) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9346855575561) (lf 2031651) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 8264952079822667284510) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369941) (lf 85221681266702) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315284712) (lf 9076536752677232869390) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1220745) (lf 6198817656675055681552) (lf 1220745) (lf 1220745)) (node (lf 4228309039) (lf 8265060171711282511912) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 140754334040102) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 3195205) (lf 140748629147686) (lf 1204363)) (node (lf 57728185999369) (lf 123155906297886) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 1117015864970575924) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1152998479547695112) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739467) (lf 3416479) (lf 1099005860212703320) (lf 1006739467)) (node (lf 1433745) (lf 16644571200) (lf 1433745) (lf 1433745)) (node (lf 1098995421161226388) (lf 16845045787) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205941) (lf 7231862344203410636812) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187981) (lf 918826688060915747) (lf 1187981) (lf 1187981)) (node (lf 35737953558581) (lf 9371900839435329765406) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321431) (lf 1062934734143586324) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050138345532) (lf 882783598196326414) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8191210140077751713934) (lf 9371702673355143708688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 7379508371979579588652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 17181139000) (lf 1892455) (lf 1892455)) (node (lf 3260687) (lf 9076861016248450646038) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3293529) (lf 127550328799288) (lf 10000343173)) (node (lf 11611234443) (lf 139649252048936) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9298113876334496874550) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 738665111048454152) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552868493) (lf 136350381768720) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 117661971955796) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 85221278679048) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826975162423) (lf 140746884055052) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14295408787) (lf 864790095440904244) (lf 14295408787) (lf 14295408787)) (node (lf 1564861) (lf 7379481348182792060968) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 140754333909014) (lf 17248821471) (lf 17248821471)) (node (lf 141304358953151) (lf 7231862348601457147924) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1351717) (lf 6715425569931664982032) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 8265060173910305767468) (lf 42336097181701) (lf 42336097181701)) (node (lf 1908841) (lf 16845045840) (lf 1908841) (lf 1908841)) (node (lf 3326231) (lf 140748494667812) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 140753863868472) (lf 2617434119)) (node (lf 12684992677) (lf 109962840309806) (lf 12684992677) (lf 12684992677)) (node (lf 53331750363153) (lf 1117010368217661504) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105583) (lf 1044909887320424456) (lf 2105583) (lf 2105583))) (node (node (lf 9961448981879765196810) (lf 12885450816) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702859460773) (lf 6420223629252828135454) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 76969572261900) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 9076861010750892507148) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159251) (lf 136353670258772) (lf 12282159251) (lf 12282159251)) (node (lf 4362575917) (lf 1116992774420742184) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 140754334023716) (lf 1925349) (lf 1925349)) (node (lf 17249050873) (lf 1153029266679037972) (lf 17249050873) (lf 17249050873))) (node (node (lf 6641602578041397330052) (lf 7896071233846752313360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284611965060) (lf 7379562416274619760686) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16712016041) (lf 138005084799064) (lf 16712016041) (lf 16712016041)) (node (lf 3260711) (lf 1107975676206186532) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 882796792335859750) (lf 548871)) (node (lf 8486322021408760414342) (lf 1144050654458658832) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 8265006135112823734324) (lf 57730333810761) (lf 57730333810761)) (node (lf 16980484331) (lf 1130538762373087342) (lf 16980484331) (lf 16980484331))) (node (node (lf 11342520455) (lf 3277173) (lf 135247849783376) (lf 11342520455)) (node (lf 11745419407) (lf 112162400469046) (lf 11745419407) (lf 11745419407)) (node (lf 64327403610133) (lf 1144050658485190732) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936101522781798452) (lf 1153049057083326472) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1224988445433233416) (lf 16912449603) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 7822284265248361283614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980386013) (lf 1130533258372415502) (lf 16980386013) (lf 16980386013)) (node (lf 140754200461544) (lf 747675608838094862) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1302683) (lf 7526983229984559317008) (lf 1302683) (lf 1302683)) (node (lf 8523341871) (lf 1117009267095404584) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 5369167899) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 82468741251094) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3342661) (lf 9076861025044543668262) (lf 1089541)) (node (lf 11342766217) (lf 94569274638376) (lf 11342766217) (lf 11342766217)) (node (lf 15772246155) (lf 7822284278442500816950) (lf 15772246155) (lf 15772246155)) (node (lf 9298226494919463764140) (lf 639585919246123016) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476770955) (lf 3539325) (lf 9076861061328427384936) (lf 11476770955)) (node (lf 1417361) (lf 116561655005256) (lf 1417361) (lf 1417361)) (node (lf 65426915254295) (lf 698136016694919176) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664330421) (lf 9076536751577721241612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3422740499) (lf 136350717468712) (lf 3422740499) (lf 3422740499)) (node (lf 1405158271937331252) (lf 9371954882630858309662) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 17114587351) (lf 140754333892628) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527037) (lf 1071934784022380558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1581201) (lf 7379472327789397770256) (lf 1581201) (lf 1581201)) (node (lf 1441187619047702584) (lf 7822239236948668891180) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986864231) (lf 107762542116932) (lf 7986864231) (lf 7986864231)) (node (lf 3457297) (lf 747687704002871332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 17180524600) (lf 11074117765)) (node (lf 15771984011) (lf 105564659515436) (lf 15771984011) (lf 15771984011)) (node (lf 1062970472097464460) (lf 1135043457754038326) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2089199) (lf 1153011673687425032) (lf 2089199) (lf 2089199))) (node (node (lf 7527046280383705464964) (lf 11274838056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 139652204838996) (lf 1482805) (lf 1482805)) (node (lf 1549291054346977352) (lf 1062934733338279944) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13798732086115580952630) (lf 1153029266142167052) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14295670933) (lf 864791194952532022) (lf 14295670933) (lf 14295670933)) (node (lf 1564851) (lf 9371729708147047514152) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 137999715598372) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 8707601874500905631764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1116991673298485264) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 9371909854331165917228) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1621353597059760168) (lf 138004547862608) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3473695) (lf 8781532974780047196196) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 1098986069003206724) (lf 11208351879)) (node (lf 15906218125) (lf 123156980039726) (lf 15906218125) (lf 15906218125)) (node (lf 1513262256791027728) (lf 1135043458425126976) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2105577) (lf 882780299661443080) (lf 2105577) (lf 2105577))) (node (node (lf 9731956871) (lf 13690830883) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319574676) (lf 6420241643651337650206) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 137998105182220) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 666610813934665742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429708439) (lf 95667175669776) (lf 14429708439) (lf 14429708439)) (node (lf 8389107757) (lf 7527136365566029725736) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 91264834125851) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1071938082557263892) (lf 17249050817) (lf 17249050817))) (node (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761481) (lf 8265006131814288850990) (lf 1761481) (lf 1761481)) (node (lf 7449976939) (lf 17180876888) (lf 7449976939) (lf 7449976939)) (node (lf 3375405) (lf 9076843009546522525732) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 91265371340838) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 95668115193886) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 1117002670830846004) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 140754334679156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 3277175) (lf 1099005860212703312) (lf 11342520453)) (node (lf 131403384938639) (lf 16644489270) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319253) (lf 1117015867118059604) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641320629) (lf 1153055654153191432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79724190736521) (lf 900809546275553310) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 9371810767442782191646) (lf 105015642742935) (lf 105015642742935)) (node (lf 1135030266232471756) (lf 1130485979774369812) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2072827) (lf 9076545759876487626766) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 6641584550441164013584) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 1117015864165269544) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 127550328602651) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 1153029266813255702) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 107758045659192) (lf 4630585349)) (node (lf 15637749925) (lf 105564391079976) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162629) (lf 9371810780636921724982) (lf 59928820162629) (lf 59928820162629)) (node (lf 1648386740300103782) (lf 6124985639985762959368) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1155085) (lf 3441023) (lf 1153056760375722092) (lf 1155085)) (node (lf 864786797510852752) (lf 138551887888456) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 12618104422856248672278) (lf 1130493675550572552) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618382004) (lf 747674509326467084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12013723795) (lf 1135001675037114412) (lf 12013723795) (lf 12013723795)) (node (lf 499755) (lf 7084324435803647606824) (lf 499755) (lf 499755)) (node (lf 17114587295) (lf 137998776270870) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513899808129212) (lf 1098956382189322254) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 9371720687753653223440) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 7379562415175108132908) (lf 1581247) (lf 1581247)) (node (lf 1908967) (lf 1130533261996294212) (lf 1908967) (lf 1908967)) (node (lf 3195157) (lf 9076545771971115532324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 1062977062656868408) (lf 13221798021)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 9371846814931498893376) (lf 1663119) (lf 1663119)) (node (lf 16040943791) (lf 747672310840082440) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 11677491246) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 139652339056726) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 140204444672231) (lf 1098955282677628940) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 47830836371463) (lf 1135007169977540662) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466539) (lf 8264952085320225423400) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 137999715794980) (lf 876647) (lf 876647)) (node (lf 17249067261) (lf 747678905762365460) (lf 17249067261) (lf 17249067261))) (node (node (lf 99517413531813) (lf 7379517363785671557136) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 7084360467899201519662) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353596925313064) (lf 17180524571) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3195173) (lf 1062939679261327396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3178861) (lf 1098986069003272260) (lf 1368199)) (node (lf 25841409253391) (lf 100067638165556) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430150867) (lf 9371864833728054919240) (lf 14430150867) (lf 14430150867)) (node (lf 7986896947) (lf 74772696924168) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671480971) (lf 14228414548) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 6715398556030482104350) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 9150697582724241866934) (lf 6124994650483552600078) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100615985488019) (lf 109960827043856) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1044926383417786406) (lf 1990819) (lf 1990819)) (node (lf 9482770506747171569856) (lf 9076861015148939018260) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 56628003282983) (lf 9371846788543219826704) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430052487) (lf 7822320302841473335342) (lf 14430052487) (lf 14430052487)) (node (lf 16040943819) (lf 1130534363923857512) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 9076870031144286797860) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 91265371144230) (lf 90117)) (node (lf 88859811120685952352403462) (lf 7896161305839299887120) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8265105211006091182126) (lf 1646665) (lf 1646665)) (node (lf 68726792478765) (lf 1130534364192292972) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740061023700435124228) (lf 3244399) (lf 1153049061109858372) (lf 9740061023700435124228)) (node (lf 11142328850567594852390) (lf 117659824472116) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 1144050658216755272) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 1044909887320686600) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745353871) (lf 15033172003) (lf 11745353871) (lf 11745353871)) (node (lf 65424767508503) (lf 7084360459103108497438) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 141303956300009) (lf 738668409583337486) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1237141) (lf 16644177936) (lf 1237141) (lf 1237141)) (node (lf 4362592303) (lf 9298059825442386935848) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1130537658029604902) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 738672808166719510) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3522881) (lf 1107976775717748774) (lf 1138823)) (node (lf 31338833158153) (lf 112160789856286) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 1117009267900710964) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 630578720528236552) (lf 16980484301) (lf 16980484301))) (node (node (lf 13490266249) (lf 3219847) (lf 140753998102608) (lf 13490266249)) (node (lf 12953444521) (lf 116561118134336) (lf 12953444521) (lf 12953444521)) (node (lf 1098999269653364932) (lf 1135043460572610656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 666609716033650700) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187983) (lf 819747502097350696) (lf 1187983) (lf 1187983)) (node (lf 1107989974220161174) (lf 8265096195010743402526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8523604055) (lf 1130511268542185492) (lf 8523604055) (lf 8523604055)) (node (lf 68727329366077) (lf 1062927584633225230) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14966579351) (lf 7822176171160722800656) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 16443547813) (lf 138004682096696) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 1098960780235767830) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 1107993268392067128) (lf 4630683653)) (node (lf 3020251147) (lf 123156577386536) (lf 3020251147) (lf 3020251147)) (node (lf 112713566560397) (lf 8265060179407863906358) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538450182190) (lf 6125057697579801018376) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112709673787531) (lf 9664225296) (lf 112709673787531) (lf 112709673787531)) (node (lf 12282405043) (lf 16644669516) (lf 12282405043) (lf 12282405043)) (node (lf 16577650839) (lf 1130511267736879112) (lf 16577650839) (lf 16577650839)) (node (lf 69826975260759) (lf 76971719983116) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1243039678052057092) (lf 1135002774548742190) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 516123) (lf 9371720700947792756776) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 1130537656955863062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544365527102) (lf 675621313334919188) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368227) (lf 7527055287578597376016) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7527172396562072010796) (lf 680003) (lf 680003)) (node (lf 2023655) (lf 140754334285892) (lf 2023655) (lf 2023655)) (node (lf 3227927) (lf 1044925280483213348) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 1108015258624950328) (lf 2617319431)) (node (lf 11068532865973856010252) (lf 98967723868206) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 53331750395977) (lf 9371864829330008408128) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 882780298319167496) (lf 1958125) (lf 1958125))) (node (node (lf 25840603750411) (lf 12214362166) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 17047683198) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 136905775308983) (lf 140746884317196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777044238822162438) (lf 136352864952392) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 7822239234749645635624) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942147) (lf 1130533259848810532) (lf 942147) (lf 942147)) (node (lf 141304358969537) (lf 81369229623316) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 125906229502117) (lf 7379562399781945344016) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 8264961095818015064110) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241449) (lf 129752774836312) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 1044925280483475492) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 90119) (lf 3309881) (lf 1098969576328593446) (lf 90119)) (node (lf 6715398561535624495238) (lf 1117010364996435984) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 7379517383576880857140) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788191944845590604) (lf 1130538762238869612) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9740205152083120300038) (lf 3482023) (lf 129749620555856) (lf 9740205152083120300038)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076821) (lf 1117015866581188684) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415221) (lf 8707908112678497615880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44531361898509) (lf 2031779) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633159703) (lf 7084369466302363254814) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 137998239399950) (lf 8389369933) (lf 8389369933)) (node (lf 140754200477940) (lf 1153011674090078222) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10067542152) (lf 6420178585559972954128) (lf 10067542152) (lf 10067542152)) (node (lf 4228309023) (lf 1117004869048827944) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 107756703383579) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 747680006884605974) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8707908129171172032550) (lf 1335435)) (node (lf 10920724715757726105608) (lf 16644292638) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 6051171642093026263048) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2885804043) (lf 3441021) (lf 140753058463832) (lf 2885804043)) (node (lf 12953428137) (lf 138551351017536) (lf 12953428137) (lf 12953428137)) (node (lf 9003002017000365523092) (lf 129752774959212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 738667310071709708) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1187977) (lf 918826693899681832) (lf 1187977) (lf 1187977)) (node (lf 31339772813353) (lf 1117010365935960094) (lf 31339772813353) (lf 31339772813353)) (node (lf 1843423) (lf 1130533258775068692) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 8560172033800502018062) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302673) (lf 6641602564839673528336) (lf 1302673) (lf 1302673)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 17180876856) (lf 7449944167) (lf 7449944167)) (node (lf 3326223) (lf 747687701855387684) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3342681) (lf 129749620490296) (lf 11074084997)) (node (lf 15772000427) (lf 95669054717996) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 9371909859828724056118) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17114718439) (lf 738665111585325064) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 10940039198) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308953267) (lf 123159530176596) (lf 16308953267) (lf 16308953267)) (node (lf 53332287348809) (lf 137997836812296) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 882782498147827724) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117110136283283) (lf 900818892459933748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548467) (lf 7822203205952626606120) (lf 1548467) (lf 1548467)) (node (lf 17248821469) (lf 747687708499165220) (lf 17248821469) (lf 17248821469)) (node (lf 140204310257855) (lf 738671708118220820) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 29140078370853) (lf 7084360451406527102992) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 9371864818334892130348) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273269289) (lf 127553751547984) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359007) (lf 882795692287361060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 107758045757508) (lf 9597689991)) (node (lf 11611185293) (lf 112161863598126) (lf 11611185293) (lf 11611185293)) (node (lf 12396644407632368042000) (lf 9298122889031309770816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17248919785) (lf 1062924286098341896) (lf 17248919785) (lf 17248919785))) (node (node (lf 9961448981879765196806) (lf 13422362659) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322458773) (lf 7084306415907579953182) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 137998104985612) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 1153055654421626892) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642899) (lf 86871082516496) (lf 14429642899) (lf 14429642899)) (node (lf 8389140541) (lf 9297978760649094119464) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 91269867438118) (lf 1990885) (lf 1990885)) (node (lf 141304224751841) (lf 81369766690836) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855906) (lf 1116998270368350224) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878649892996) (lf 7527136368864564609070) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638012073) (lf 138005219033176) (lf 15638012073) (lf 15638012073)) (node (lf 3309863) (lf 140748494929956) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 8560172046994641551398) (lf 155659)) (node (lf 8486322024707295297670) (lf 9372080975723843518480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 1116998272784269364) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726093) (lf 140754334629998) (lf 15906726093) (lf 15906726093))) (node (node (lf 13490004103) (lf 3162487) (lf 17180590160) (lf 13490004103)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 64327135043605) (lf 9372081008709192351820) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 9076861008551869251592) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1225023080250851340) (lf 17046986878) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 100617327796375) (lf 7896071241543333707806) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1130538755930636302) (lf 14832804045) (lf 14832804045)) (node (lf 2056315) (lf 747675609374965774) (lf 2056315) (lf 2056315))) (node (node (lf 1269907) (lf 7895918111459421437968) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 9298113868637915480104) (lf 8523341855) (lf 8523341855)) (node (lf 15906709733) (lf 16844980280) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 140747555143702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3244363) (lf 1153051258119880742) (lf 872488965)) (node (lf 15637749927) (lf 95668786282536) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 8265006136212335362102) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8559928836122088685576) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3359103) (lf 1153055660595642472) (lf 13624254603)) (node (lf 1581225) (lf 117661166649416) (lf 1581225) (lf 1581225)) (node (lf 65426781003799) (lf 1130481580922486792) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 1153011673955860492) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291048) (lf 1135043456143425566) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131228) (lf 1107963581578215438) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1843345) (lf 7527046280379342618640) (lf 1843345) (lf 1843345)) (node (lf 175926223028284) (lf 8264961094718503436332) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449927719) (lf 138001863344196) (lf 7449927719) (lf 7449927719)) (node (lf 3490065) (lf 8560036937906308562980) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 127550328864824) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 109962706092076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 7527172407557188288576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 747672308692598792) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401546) (lf 11544059948) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346960968) (lf 1130533257969762312) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204444672243) (lf 76971720179724) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117110136283269) (lf 864791188510081078) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 6715425583125804515368) (lf 1564843) (lf 1564843)) (node (lf 942181) (lf 882795697320525860) (lf 942181) (lf 942181)) (node (lf 9445881521099197104318) (lf 8781388850795878055956) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 9297969740255699828752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 1117015864433705004) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 138004682096720) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490079) (lf 9076680879959936892964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1171591) (lf 3260777) (lf 140750642348100) (lf 1171591)) (node (lf 130303739076749) (lf 16644423726) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632368042000) (lf 7822338331533634011208) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140753462198504) (lf 8560172030501967134728) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671497359) (lf 13691543628) (lf 10671497359) (lf 10671497359)) (node (lf 1098977826827436180) (lf 8264916051025648255006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 85221547114508) (lf 1728715) (lf 1728715)) (node (lf 9372063017957968363734) (lf 666610815545278478) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159239) (lf 98965710602256) (lf 12282159239) (lf 12282159239)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 91269867634726) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 140747421122580) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 7896107262643771342864) (lf 1368103) (lf 1368103)) (node (lf 1892553) (lf 9298023799943902789678) (lf 1892553) (lf 1892553)) (node (lf 7449960523) (lf 17181925464) (lf 7449960523) (lf 7449960523)) (node (lf 3391789) (lf 1153049058962374692) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1044926379995037734) (lf 1106053)) (node (lf 57727112241189) (lf 98966650126366) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 9298059832039456702516) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 140754334695542) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13490004101) (lf 3309943) (lf 1108015258624950352) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 138550679928886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 1135043459767304276) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 6124958620587021942796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956877) (lf 918823944785068062) (lf 9731956877) (lf 9731956877)) (node (lf 135802505322663) (lf 7822320294045380313118) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 738675560972320788) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 882783596854050830) (lf 2089211) (lf 2089211))) (node (node (lf 10551960982613777399830) (lf 6715371526736136437776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 16443613413) (lf 127553751547960) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 82469278318614) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1044942872669356088) (lf 1409392645)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7822320307239519846454) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538450182190) (lf 666607515399782408) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 24740152582155) (lf 3473791) (lf 24740152582155) (lf 24740152582155)) (node (lf 1466419) (lf 139651399532616) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 747682759421771784) (lf 16577650899) (lf 16577650899)) (node (lf 9150688575524852891828) (lf 8560036924712169029644) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14161207443) (lf 819750794189783086) (lf 14161207443) (lf 14161207443)) (node (lf 499739) (lf 7527046293573482151976) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 137998776336406) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 1153049057485979662) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 6641611572038928285712) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 7822284272944942678060) (lf 1581245) (lf 1581245)) (node (lf 15638257831) (lf 1130534361507938372) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 1153012775078117412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 1071984262045827128) (lf 7231862348606289805445)) (node (lf 11068316684945203691532) (lf 123156845821996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1958111) (lf 7822338327135587500096) (lf 1958111) (lf 1958111)) (node (lf 17114718439) (lf 8560036922513145774088) (lf 17114718439) (lf 17114718439))) (node (node (lf 17043571204107) (lf 12080021539) (lf 17043571204107) (lf 17043571204107)) (node (lf 64325255864341) (lf 16644833376) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007711) (lf 140747891343368) (lf 1007711) (lf 1007711)) (node (lf 140204444672215) (lf 140746884251660) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832447049751) (lf 1144014369366499382) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 1116991674909098024) (lf 2056371) (lf 2056371)) (node (lf 942183) (lf 137999715860516) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 7231871355800711905300) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125905692598437) (lf 7527091316375616405520) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 16712016103) (lf 17181139024) (lf 16712016103) (lf 16712016103)) (node (lf 3227941) (lf 1071946878650286116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3195245) (lf 1107993268392230980) (lf 1122313)) (node (lf 61026049810471) (lf 105565196386356) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309199059) (lf 9298113886230101524552) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1044909887320621064) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 14227767363) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 7084333437505344225310) (lf 31339772796967) (lf 31339772796967)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 9372063017957162926262) (lf 675618014800035854) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 118209782145171) (lf 112159850332176) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091053) (lf 7822320299542938452008) (lf 16980091053) (lf 16980091053)) (node (lf 1089999768121016482) (lf 1130531060959739942) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162371) (lf 6125057705276382412822) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 7822338300747308433424) (lf 56628540203047) (lf 56628540203047)) (node (lf 1892567) (lf 9371846805035894243374) (lf 1892567) (lf 1892567)) (node (lf 15772246187) (lf 1130537662458789992) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 1153052357497307172) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 1044926379994841126) (lf 155653)) (node (lf 100617059377319) (lf 1117009265484791824) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852101) (lf 1117015864567922734) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792429645) (lf 1099008061853302892) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 9076861041537218084932) (lf 9740205138888510980100)) (node (lf 11142328842320922066958) (lf 123157382692916) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1089988771796639890) (lf 1117009269511323724) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9224480056519836713138) (lf 1062924286098604040) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6420178585566483398790) (lf 15033720928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 7379508364282998194206) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389402717) (lf 137998239203342) (lf 8389402717) (lf 8389402717)) (node (lf 141303956283625) (lf 738668410120208398) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10134659209) (lf 138548129792016) (lf 10134659209) (lf 10134659209)) (node (lf 4362592287) (lf 9371846801737359360040) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1130538757541249062) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 8560027923010472411158) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3547567) (lf 140748629082150) (lf 1204359)) (node (lf 57728185999397) (lf 116558836432926) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 9298113875234985246772) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980484269) (lf 8559919828922833928200) (lf 16980484269) (lf 16980484269))) (node (node (lf 7379454313395251101828) (lf 3375485) (lf 1062977062656868440) (lf 7379454313395251101828)) (node (lf 1433769) (lf 117660629778496) (lf 1433769) (lf 1433769)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028021) (lf 6125057699778824273932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731940489) (lf 864783498371137576) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 1117009266424315934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376054815) (lf 137998642053140) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347516) (lf 140747018272782) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12819095695) (lf 7895963147455695224848) (lf 12819095695) (lf 12819095695)) (node (lf 17114325167) (lf 9371729710346070769708) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 138005084799032) (lf 15369543845) (lf 15369543845)) (node (lf 3162383) (lf 140747555340310) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 140750642249784) (lf 4630814725)) (node (lf 7181017131) (lf 16644374568) (lf 7181017131) (lf 7181017131)) (node (lf 130306960629957) (lf 1117004869988352054) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718443) (lf 738665109437841416) (lf 17114718443) (lf 17114718443))) (node (node (lf 112711552835723) (lf 819734301515366416) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951382) (lf 85221278613512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975260727) (lf 1044912086343680012) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10182981059645083369476) (lf 1144009973803499566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417835) (lf 6715398561528040243240) (lf 417835) (lf 417835)) (node (lf 1585320401457315920) (lf 1130538756467507222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 115457101795695841518534718) (lf 6125057704176870785044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1400995) (lf 7822203192758487072784) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 9298059827641410191404) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 5906235419) (lf 16577781927) (lf 16577781927)) (node (lf 3277079) (lf 1062939679261130788) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1543626759) (lf 3195235) (lf 140753326932024) (lf 1543626759)) (node (lf 11611234469) (lf 100067235512366) (lf 11611234469) (lf 11611234469)) (node (lf 44535388905489) (lf 1117009268706017344) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936169) (lf 74772159856648) (lf 17248936169) (lf 17248936169))) (node (node (lf 9961376916589078724614) (lf 12885426211) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322573477) (lf 139654889193596) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810635) (lf 1130493675819008012) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 9003056020057410568204) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044239291965446) (lf 136352864206915) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548349) (lf 7896026211044618059816) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1130537657895387172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249067233) (lf 882786896194338836) (lf 17249067233) (lf 17249067233))) (node (node (lf 125905692565637) (lf 7527136352371890192400) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1116992774823395374) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899561) (lf 138004547862616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 1062939679261392932) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155655) (lf 3359035) (lf 140748628885542) (lf 155655)) (node (lf 8486322024707362447522) (lf 1117015862554656784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 7822239241346715402292) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788191944845590572) (lf 140753327317100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9740205152083120300036) (lf 3195253) (lf 130849266401360) (lf 9740205152083120300036)) (node (lf 11745452175) (lf 105565330604086) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610181) (lf 9298167931624653324364) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329300533) (lf 8781695088973470040072) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361898505) (lf 2031683) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 1116992773749653534) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305045) (lf 1130531059349127182) (lf 15101305045) (lf 15101305045)) (node (lf 136905708437736) (lf 747675607227482126) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 7896161319033439420456) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 107762541953080) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 8560036930209727168534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3260741) (lf 9003056034351061729318) (lf 1335443)) (node (lf 10920940896786378440740) (lf 138549069316126) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925323) (lf 7379562420672666271798) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 6124958618387998687240) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5033287691) (lf 3473789) (lf 1108015258624950360) (lf 5033287691)) (node (lf 1417385) (lf 139650862661696) (lf 1417385) (lf 1417385)) (node (lf 1098999269653250196) (lf 698134917183275016) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 738667310608580620) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1204243) (lf 954855490918711336) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 9371909846634584522782) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114603743) (lf 1130537656821645332) (lf 17114603743) (lf 17114603743)) (node (lf 141304224719085) (lf 78071231807502) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1581215) (lf 6715389541134645952528) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 17181925432) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 7231871364596804927524) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 130849266335800) (lf 13221568645)) (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 1117015865104793654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1958119) (lf 8560027915313891016712) (lf 1958119) (lf 1958119))) (node (node (lf 774698310208405636) (lf 10603749406) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 16644735060) (lf 16308920467) (lf 16308920467)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086116386258998) (lf 882782498684698636) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12147925125) (lf 954862087988478004) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 7895990182247599030312) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 1130494776941264932) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106334) (lf 738671708655091732) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528357437477) (lf 7379508356586416799760) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681079912863791333380) (lf 8265096202707324796972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139051561) (lf 138004279394384) (lf 57731139051561) (lf 57731139051561)) (node (lf 3408159) (lf 882795692824231972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 1044942872669454404) (lf 11208302727)) (node (lf 15906218149) (lf 116559910174766) (lf 15906218149) (lf 15906218149)) (node (lf 1513254010118275088) (lf 1117015865775882304) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1941737) (lf 140746615619592) (lf 1941737) (lf 1941737))) (node (node (lf 9961448981879698046982) (lf 13423108168) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846776247694688404) (lf 8264898036627138740254) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 1130511268005314572) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 6051198666989325418510) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671546503) (lf 92368640737296) (lf 10671546503) (lf 10671546503)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 137999849816102) (lf 1876131) (lf 1876131)) (node (lf 141304224751809) (lf 1044916484390387732) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412490009117514285188) (lf 9298023783451228373008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276696404100) (lf 7822284274044454305838) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835670185) (lf 17180590107) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286739) (lf 3522875) (lf 9002893904764476096550) (lf 286739)) (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726061) (lf 1130538762775740532) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731907717) (lf 3211639) (lf 1062977062656868432) (lf 9731907717)) (node (lf 12819226767) (lf 117659958689846) (lf 12819226767) (lf 12819226767)) (node (lf 134704470319301) (lf 9298122900026426048596) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 1153051256106614792) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1225023080250851336) (lf 17046683715) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135801968418983) (lf 8265006123018195828766) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353237) (lf 140747891392526) (lf 16980353237) (lf 16980353237)) (node (lf 1024123) (lf 8560036925811680657422) (lf 1024123) (lf 1024123))) (node (node (lf 1269899) (lf 1116979578670399504) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 8265105207707556298792) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 5906038811) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 882787995705966614) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 1153052357631524902) (lf 1409359877)) (node (lf 128104447402121) (lf 98967321215016) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162635) (lf 1116998272918487094) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324271) (lf 1152999579059339272) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11476787339) (lf 3383707) (lf 9076870070726705397868) (lf 11476787339)) (node (lf 1384593) (lf 123158724870216) (lf 1384593) (lf 1384593)) (node (lf 12618104422856315822162) (lf 1130485978969063432) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9298276040563618513108) (lf 747674507715854348) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013707411) (lf 1144006675268616232) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937331240) (lf 1144050655398182942) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 2089183) (lf 137998776074262) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131196) (lf 1044913185855569934) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1843393) (lf 1116987275251908624) (lf 1843393) (lf 1843393)) (node (lf 175926223028280) (lf 1116992774689177644) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986798631) (lf 1130531062973005892) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 8707610890496253411364) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 130849266401336) (lf 11074183301)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 1117002671636152384) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958063) (lf 7231871349203642138632) (lf 1958063) (lf 1958063))) (node (node (lf 918828891447050372) (lf 11677319203) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 16644751446) (lf 64324987412517) (lf 64324987412517)) (node (lf 778333) (lf 1130534357481406472) (lf 778333) (lf 778333)) (node (lf 136905775538391) (lf 1044912086343876620) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 954862087049461892) (lf 900819991971561526) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 7379508369780556333096) (lf 1564827) (lf 1564827)) (node (lf 827459) (lf 1130511269615927332) (lf 827459) (lf 827459)) (node (lf 9408965512754617893054) (lf 9076536755975767752724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 9371756716550672252944) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 9298167914032467279916) (lf 125907840344261) (lf 125907840344261)) (node (lf 13282128667113555558440) (lf 138005084799056) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3522847) (lf 90165859713060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 1044942872669519940) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 138550143057966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1117004871196311624) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 8707745983091911983112) (lf 1990771) (lf 1990771))) (node (node (lf 11745239183) (lf 13690830915) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 1116987276191432734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 137998105247756) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363702) (lf 666610816082149390) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642887) (lf 100065222246416) (lf 14429642887) (lf 14429642887)) (node (lf 16980123837) (lf 1116998271978962984) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 137999850012710) (lf 1990891) (lf 1990891)) (node (lf 17249018049) (lf 140747421188116) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239724216359) (lf 1117002668414926864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646727) (lf 9371810776238875213870) (lf 1646727) (lf 1646727)) (node (lf 15906726091) (lf 1062977065811017832) (lf 15906726091) (lf 15906726091)) (node (lf 3440941) (lf 9076861023945032040484) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1062940778772955174) (lf 1138821)) (node (lf 31338833174537) (lf 100066161770526) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 9371846808334429126708) (lf 15638012041) (lf 15638012041)) (node (lf 16980484325) (lf 6124949611188743929864) (lf 16980484325) (lf 16980484325))) (node (node (lf 110512261111941) (lf 3342711) (lf 140753326932048) (lf 110512261111941)) (node (lf 11745468585) (lf 139650191573046) (lf 11745468585) (lf 11745468585)) (node (lf 121510330671253) (lf 1144050659022061652) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 639588116658765836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956877) (lf 774711497837576227) (lf 9731956877) (lf 9731956877)) (node (lf 135801968320663) (lf 1117002669354450974) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338135) (lf 1130493676355878932) (lf 6510338135) (lf 6510338135)) (node (lf 2056435) (lf 78070694739982) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399822) (lf 7084306408210998558736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 1135043456814514216) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 138004279394360) (lf 15906676933) (lf 15906676933)) (node (lf 3260681) (lf 1044917583902015510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 1062957271447273528) (lf 2483134469)) (node (lf 15637749897) (lf 112161460944936) (lf 15637749897) (lf 15637749897)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 1648378493627318318) (lf 666607517010395144) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 24740152582149) (lf 3506559) (lf 24740152582149) (lf 24740152582149)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 14430134423) (lf 1130494775062216712) (lf 14430134423) (lf 14430134423)) (node (lf 9298262528114529304756) (lf 1153012773467504652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161436819) (lf 900815587817930787) (lf 14161436819) (lf 14161436819)) (node (lf 1007677) (lf 7822194198753371848744) (lf 1007677) (lf 1007677)) (node (lf 12986944728738600517712) (lf 1130531059885998102) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 352291) (lf 6715398548333900709904) (lf 352291) (lf 352291)) (node (lf 2105537) (lf 7896071249239915102252) (lf 2105537) (lf 2105537)) (node (lf 16577847527) (lf 1130537660042870852) (lf 16577847527) (lf 16577847527)) (node (lf 3293461) (lf 882795691481956388) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1099005860212703288) (lf 1105927)) (node (lf 11068532865973856059428) (lf 16644407340) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1826959) (lf 7896125303430559924288) (lf 1826959) (lf 1826959)) (node (lf 17114718383) (lf 8707610875103090622472) (lf 17114718383) (lf 17114718383))) (node (node (lf 25839664226315) (lf 12080930868) (lf 25839664226315) (lf 25839664226315)) (node (lf 64324987297813) (lf 138553498501216) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 140746616168456) (lf 778267) (lf 778267)) (node (lf 140204444672183) (lf 1044912086343942156) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10256632915856606773254) (lf 1135012670153392192) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1400987) (lf 7084369471799921393704) (lf 1400987) (lf 1400987)) (node (lf 843843) (lf 1044925283906158628) (lf 843843) (lf 843843)) (node (lf 141304359002305) (lf 747678907372978196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 99517145063557) (lf 7822239221555506102288) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907571875973) (lf 7084369475098456277038) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257833) (lf 17181925456) (lf 15638257833) (lf 15638257833)) (node (lf 3260709) (lf 1098968476817162276) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293831) (lf 3244397) (lf 140750642413636) (lf 22541129293831)) (node (lf 34637770711055) (lf 109963242962996) (lf 34637770711055) (lf 34637770711055)) (node (lf 14295916691) (lf 1117010368754532424) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1062924286098538504) (lf 16443662547) (lf 16443662547))) (node (node (lf 96217938911367) (lf 14362001443) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772796951) (lf 7895990176750040891422) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 6125057700878335901710) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 116557896908816) (lf 100615985488007) (lf 100615985488007)) (node (lf 1135012671898681516) (lf 7896107275837910876200) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1876069) (lf 1062940781927301158) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 738672806019235862) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 1117004867438215184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1761415) (lf 8265060175009817395246) (lf 1761415) (lf 1761415)) (node (lf 9224444023324234301610) (lf 1130538761970434152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391797) (lf 1153055656032239652) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 286725) (lf 3211577) (lf 1062940778772758566) (lf 286725)) (node (lf 100617059360903) (lf 9298113855443775946768) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 9298167915131978907694) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792429613) (lf 1130537662727225452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79791760605864921497911300) (lf 3309935) (lf 1153051260133146692) (lf 79791760605864921497911300)) (node (lf 11142328850567594852366) (lf 16644472884) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 9298113888429124780108) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 1098953083654438920) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 7527082316872943042590) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820749) (lf 1130511268139532302) (lf 6241820749) (lf 6241820749)) (node (lf 1153058410315284712) (lf 8560027918612425900046) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237129) (lf 139647641436176) (lf 1237129) (lf 1237129)) (node (lf 8523358271) (lf 7822338313941447966760) (lf 8523358271) (lf 8523358271)) (node (lf 7852630117) (lf 140748629696550) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 8781388851895389683734) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3178821) (lf 1044926379995103270) (lf 1335431)) (node (lf 57727112224777) (lf 117658348077086) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679563) (lf 9371900851529957670964) (lf 1679563) (lf 1679563)) (node (lf 15906480301) (lf 9002641686692668473352) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 3391869) (lf 1071984262045827160) (lf 1138699)) (node (lf 1581231) (lf 123158187999296) (lf 1581231) (lf 1581231)) (node (lf 1098999269653364884) (lf 1144052860461236348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 738667308461096972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940489) (lf 900812295390167080) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220062870) (lf 9298113863140357341214) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523603999) (lf 1130531059751780372) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675216444) (lf 882783597659455502) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14966841503) (lf 1116985076228620304) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041038983332) (lf 138005219033144) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244303) (lf 140747555405846) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 5906235448) (lf 9463472261)) (node (lf 11745468587) (lf 138549740404776) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1117009268034928694) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958123) (lf 7231862342004387381256) (lf 1958123) (lf 1958123))) (node (node (lf 112709673787525) (lf 900809545336029200) (lf 112709673787525) (lf 112709673787525)) (node (lf 16308936883) (lf 139651667968076) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 137997836746760) (lf 53332287348821) (lf 53332287348821)) (node (lf 69826975162455) (lf 1062926485121597452) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12147925139) (lf 819754099167117364) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558540946620442) (lf 7084333443002902364200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401323098192) (lf 140747891458070) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358953199) (lf 738671706507608084) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1466531) (lf 9371729694952907980816) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 9371846803936382615596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892519) (lf 10402594896) (lf 1892519) (lf 1892519)) (node (lf 3293463) (lf 1107975676205924388) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 140753461166136) (lf 2617368583)) (node (lf 11611234445) (lf 105564793733166) (lf 11611234445) (lf 11611234445)) (node (lf 53331750395921) (lf 9298113881832055013440) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958121) (lf 74772696727560) (lf 1958121) (lf 1958121))) (node (node (lf 9961448974183116652550) (lf 12886237248) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 6346436652957855711262) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1130494775330652172) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 1153049057351761932) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10671546515) (lf 1008918477656555596) (lf 10671546515) (lf 10671546515)) (node (lf 4362575925) (lf 8264961092519480180776) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 140748495478820) (lf 1892581) (lf 1892581)) (node (lf 17249067201) (lf 882786896731209748) (lf 17249067201) (lf 17249067201))) (node (node (lf 125906229436549) (lf 7822284257551779889168) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964864197) (lf 9371765740242601426990) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16712016073) (lf 138004682096728) (lf 16712016073) (lf 16712016073)) (node (lf 3227943) (lf 1071946878650351652) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3391803) (lf 882796791798988838) (lf 286727)) (node (lf 8486285992611741450374) (lf 1135043455203901456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 8264961099116549947444) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429720636300764741676) (lf 140754334613612) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731907719) (lf 3228021) (lf 134148203937872) (lf 9731907719)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 9371954907919625748556) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 9003056017858387312648) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361882121) (lf 16912769148) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 9371765731446508404766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305037) (lf 1062934733740933134) (lf 15101305037) (lf 15101305037)) (node (lf 140754200477928) (lf 7231871352502177021966) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 253979) (lf 6715326490739862650896) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 138001863180344) (lf 7852564517) (lf 7852564517)) (node (lf 3416479) (lf 882787994900561942) (lf 3416479) (lf 3416479)))) (node (node (node (lf 729663413244969092) (lf 3293509) (lf 1153049059096592422) (lf 729663413244969092)) (node (lf 11342766245) (lf 139648580960286) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 7527136373262611120182) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 639585917635510280) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9597722763) (lf 3506557) (lf 140753863868504) (lf 9597722763)) (node (lf 1581229) (lf 112163608428616) (lf 1581229) (lf 1581229)) (node (lf 1761367) (lf 1130480481410842632) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8560027917512914272268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 1008898686447255592) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 9298167906335885885470) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 1130538756333289492) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 1044913185855504398) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1843359) (lf 7084324422609508073488) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 7084369473998944649260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274535) (lf 138001863278660) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 747687703466000420) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 134148203872312) (lf 10000375941)) (node (lf 15772016811) (lf 100067101294636) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 9298167919530025418806) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 9002749773083725561864) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 11275624488) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929043885775664726162) (lf 138552693194836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549287205854937160) (lf 1130531058946473992) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13798700558169410289718) (lf 8560172032700990390284) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14295408773) (lf 136351522775092) (lf 14295408773) (lf 14295408773)) (node (lf 2056381) (lf 8264925063722461151272) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 90170355810340) (lf 843877) (lf 843877)) (node (lf 9445881521099734106302) (lf 8560027921910960783380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29140078338053) (lf 7896017190651223769104) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 9371900847131911159852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1621353597059760200) (lf 129752774836304) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3440927) (lf 8560172045895129923620) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122439) (lf 3211625) (lf 1062957271447371844) (lf 1122439)) (node (lf 12684992653) (lf 117659421818926) (lf 12684992653) (lf 12684992653)) (node (lf 1513262256791060496) (lf 9298167925027583557696) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2105581) (lf 882780299124572168) (lf 2105581) (lf 2105581))) (node (node (lf 9731956875) (lf 13422362691) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574692) (lf 1116985077168144414) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 85221547048972) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 6124985643284297842702) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282224791) (lf 94567664025616) (lf 12282224791) (lf 12282224791)) (node (lf 8389107765) (lf 7379562412976084877352) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1130511269750145062) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1062930883168305172) (lf 17249050849) (lf 17249050849))) (node (node (lf 8412526037914533249156) (lf 9371810759746200797200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839556) (lf 7896071250339426730030) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9150634525732254580904) (lf 17181139032) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457321) (lf 9003056033251550101540) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 1153029267886997542) (lf 548883)) (node (lf 31338833174565) (lf 94568603549726) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745161) (lf 7527172400960118521908) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127639757) (lf 140753864188020) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 92918464454789) (lf 3252619) (lf 1071984262045827152) (lf 92918464454789)) (node (lf 16040452239) (lf 123157516910646) (lf 16040452239) (lf 16040452239)) (node (lf 117112149942421) (lf 9371909876321398472788) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 1153052355618258952) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1225023080250834952) (lf 756694358199435294) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135801968418967) (lf 1116998271307874334) (lf 135801968418967) (lf 135801968418967)) (node (lf 16980353229) (lf 140754333843470) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 8707610878401625505806) (lf 1040507) (lf 1040507))) (node (node (lf 1302559) (lf 9371657637358869921808) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1117010366607048744) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 16845045816) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 882787996242837526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 107757508788280) (lf 2483101701)) (node (lf 11342749833) (lf 100066832859176) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710733) (lf 9298023804341949300790) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438291503) (lf 6051198663690790535176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 9076897092324469669996) (lf 7453250302387237781643)) (node (lf 1581201) (lf 16644636744) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 738675560167014408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 7231871351402665394188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161191059) (lf 783720904101576748) (lf 14161191059) (lf 14161191059)) (node (lf 516157) (lf 6715389554328785485864) (lf 516157) (lf 516157)) (node (lf 1826975) (lf 1130511268676403222) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345000124) (lf 1062927584633487374) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188507280) (lf 9297933711458680799248) (lf 123158188507280) (lf 123158188507280)) (node (lf 175926223011896) (lf 9297978762848117375020) (lf 175926223011896) (lf 175926223011896)) (node (lf 16577798375) (lf 1062957274601717828) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 9002758795676143108132) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3375457) (lf 17180590136) (lf 13221666949)) (node (lf 59926403964965) (lf 116559775957036) (lf 59926403964965) (lf 59926403964965)) (node (lf 1958091) (lf 9298059838636526469184) (lf 1958091) (lf 1958091)) (node (lf 17114718443) (lf 747672310303211528) (lf 17114718443) (lf 17114718443))) (node (node (lf 918828891648401540) (lf 11678277678) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638464533) (lf 138552827412566) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 1130537656016338952) (lf 1007709) (lf 1007709)) (node (lf 136905775538359) (lf 1071933684510752780) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 7822230227550390878248) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 90170356006948) (lf 827427) (lf 827427)) (node (lf 141304359002361) (lf 1153011674492731412) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044026257412) (lf 7084369458605781860368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 9371954890327439704108) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059530792) (lf 138005219033168) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3178789) (lf 1044925280483409956) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1237127) (lf 3342697) (lf 1062957271447437380) (lf 1237127)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 9298077857433082495048) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1153029265873731592) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 14227767331) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319459988) (lf 9297933719155262193694) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 1130531059214909452) (lf 1728667) (lf 1728667)) (node (lf 9372063017957968232630) (lf 6051207674188580175886) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 14429905047) (lf 105562780467216) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 9298023796645367906344) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 137999850078246) (lf 1925283) (lf 1925283)) (node (lf 17248821441) (lf 1153049057888632852) (lf 17248821441) (lf 17248821441))) (node (node (lf 25841275035655) (lf 9298059812248247402512) (lf 25841275035655) (lf 25841275035655)) (node (lf 15503909065) (lf 7527172397661583638574) (lf 15503909065) (lf 15503909065)) (node (lf 15906726059) (lf 1130533264412213352) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 1153051257985663012) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1071947978161913894) (lf 1204357)) (node (lf 57728185999399) (lf 105563719991326) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 8265060178308352278580) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676941) (lf 630578718380752904) (lf 15906676941) (lf 15906676941))) (node (node (lf 11342585993) (lf 3449251) (lf 1108016358136594512) (lf 11342585993)) (node (lf 12953444525) (lf 109964048269376) (lf 12953444525) (lf 12953444525)) (node (lf 134705007206549) (lf 1135043459901522006) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706483601589) (lf 6051198665889813790732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9731956873) (lf 774711505823563816) (lf 9731956873) (lf 9731956873)) (node (lf 855784546461073558) (lf 8265060166213724373022) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8523620447) (lf 1130494775867523092) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 78071231610894) (lf 2056427) (lf 2056427))) (node (node (lf 10671546511) (lf 7379454313390888255504) (lf 10671546511) (lf 10671546511)) (node (lf 12819292319) (lf 1144050656069271592) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 129752774836280) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 1062931982679932950) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3408215) (lf 1071964470836232248) (lf 4630618117)) (node (lf 1044928033423917192) (lf 116559507521576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928551661581) (lf 1117002670965063734) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740300103726) (lf 675614716265152520) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 42334217707533) (lf 3539327) (lf 42334217707533) (lf 42334217707533)) (node (lf 3557187603) (lf 117661435084876) (lf 3557187603) (lf 3557187603)) (node (lf 16577716439) (lf 85221278416904) (lf 16577716439) (lf 16577716439)) (node (lf 9298276040562678857908) (lf 882782497342423052) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7748434236364146507923) (lf 900815593925050414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 7895981175048344272936) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1062934734277804054) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529086) (lf 6051207677487115059220) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 417827) (lf 7084333429808762830864) (lf 417827) (lf 417827)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 1958119) (lf 1130538759554515012) (lf 1958119) (lf 1958119)) (node (lf 3162391) (lf 90165322645540) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 140753058463800) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 138550008840236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1958031) (lf 8265060184905422045248) (lf 1958031) (lf 1958031)) (node (lf 16040960233) (lf 9002758780282980319240) (lf 16040960233) (lf 16040960233))) (node (node (lf 17043571204103) (lf 12080144436) (lf 17043571204103) (lf 17043571204103)) (node (lf 93089501971846011145191444) (lf 139653010145376) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608356753915930) (lf 140754333794312) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775440087) (lf 1062926485121859596) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10256777031044682629126) (lf 918844286085726280) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056363) (lf 7379517376979811090472) (lf 2056363) (lf 2056363)) (node (lf 942187) (lf 1130531060825522212) (lf 942187) (lf 942187)) (node (lf 17249067257) (lf 8560036929110215540756) (lf 17249067257) (lf 17249067257))) (node (node (lf 125906229469349) (lf 1116992772810129424) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377247941) (lf 7822239238048180518958) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 127553751547992) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 1107975676206120996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40133315338247) (lf 3162479) (lf 8707908145663846449220) (lf 40133315338247)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 9298122893429356281928) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 1098953083654373384) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 14362632278) (lf 10671480967) (lf 10671480967)) (node (lf 31339772698647) (lf 8264925058224903012382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810525) (lf 1130538755796418572) (lf 1810525) (lf 1810525)) (node (lf 141303956300021) (lf 738668407972724750) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118209782210711) (lf 117657408552976) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 8265042157312772997160) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1130533259983028262) (lf 7315726437) (lf 7315726437)) (node (lf 3195139) (lf 7231862349700968775702) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 9298077826646756917264) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1892487) (lf 7896161322331974303790) (lf 1892487) (lf 1892487)) (node (lf 1941613) (lf 140754334580840) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 882796790993584166) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p31753 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e4168836320460c6424890209877067c80c900103063d746ba8d73020e017425784c1097a05dc88b900f07e211645af84fd21e630ec24890210b420fb41f3801d0a1e041415181b68f731aac386477d85860c82398c36b07650c662d0805904d20ba40f84313a2660c4c18c831d0b8e070c14f810f00fa01fc02f807b00ba003c000818302ee05bc20087311e3a3ccc77987b9041e08cc1178f2f0efa3c0a3dcc05f1e3a3cb40c18ef31a1634242e3805d02ee100418981c3052608148938f310f7210647939109091e3c0c811859904d20b440f547b980be01ec797842122863c0c2d280590f0b09a40f647318b8e070c083805d001e0004148845908be083c0828233045e065405a84210e62427c7ed8f71209a425c3bec5ad225d1cc6007800d00021df47b18fbf1b2641242c283630b56175c43787810f721f640ea81d305a20b7412c904f0286412c2d084870cde1cc489a477d801a00043c28f6d1fae0b5c19988070f021df23c2c5ab0bae21cc3c28809066616ac2eb886f0f021f6400780012176161431d81d304b23dbc3378f72a1773d2c6ac82db1fba16847f0866f0bfa3f6433ac57b0cea42ea8a2d0f1100d42ee2d58011001e17c42bf85652176175a899c5c70386043c03e807f00be017488591330421450e0c1863b1de5408e006800120460cca8a0c3bb036d44262c880110002123c16b83cf22120cca89fcac3017e29723aac71b0ea944f64428808a26b1c3c35f429f821e0a7c17c806100c6017c02e8f8b223e442a896c1c100b200ba892c47909f9447617282e906c518ee16b863aa047051489888068c77003c00085ab0b0a449214fc29f05f2043c03e807f020e018c02f807b00ba18ec885900f1ae63c446ba819f020a116422e8183003a00a47ae90012032060425784c3097a0fc427e90f307da16842cb85a50e1a08fc5c0463ba26a0be4087810700c6017c02e8d731e2235d40cf8295051a116422e863b030204e409d836309fa0eec896463b80c6043c02f9135053e3c4403f807d04ee403c0c18f5d2002406414b901f08ba11646ba8d73095e130c25e83f1204613f4879913b203a18ec80d859707da01647d78259223944ee2ce844507cd44e62ce844507dd43ce243849b21e60b6c81051378a2613f289ac2f900ba070c2e38211021e01f403f805f2267003c000818305223bcc78e8293046608bc7988f2f1e0616ac89750f3801a0004879513191461ee243fc8a110fd44be2c282d7224b17540ea9123a1e221ba431c5a500b20faa3bec7b9028118ee2d88011001e15fc2f885d510da1df4431887f0aca1b1431d482f90aa20ba14fc29f05f2043c030806300ba448c8858f8aa247060c087807f020e018c02f805d22163c4480c8f5d033e04140148181095e445e247800d0002448a879c14521e6133a878c8a30fb10a7e14f82f9021e0184031805f222e447a3f0c5ab0b06003c00090f10baa02fc43b81d30f1b1e343f051178306445c087807d00fe018c02f805d001a00048978f111eba406414b848f203e449480d85b9080212bc891512f80ba070c14982910b8e3cc47798f2d0422123c11991251e5d445e1e2810f020e018c02f807b00ba10841f891171ae63c446ba819f08ba11640c0813b09fa44b60db854b204902de0ca80b6a257041c0db5129891e4492893c28f05160d8a892c0110002160c2d585d521da0f3a891c4cf108a448645187b90285210e44288468f97210c3e5511f9df60a447c551178466445a88eca3b053a294a88bc1c32201443e287842708990e5e88b87ca853f0e5c03e829f054628c23cbc7cb0f2e215c2a14397835a443c087807d017202fc030805f078a0e5a88dc50515710e5e1518397036a28545218a3d031e149c0cc87cb0f2e215c213854309fe11321cbc2a3077a0e5c8868a48a2331c6c10985c10b8a1d52888c1c30425443e1c083892222299c1c6838107120e2c888910f00fa294414e8a38a21f02fc88784271541445e45a8856a22b05240a7802ea22301f488851138a261292888c38b071206b450a82a31431443e5568a1f14ce14d432e810308c1443638d85350cba1d4a885c1c30b8e084a884c8291146201a878c5ab21e11eee44287ba90fb225c43e51078cf61ad2879d0f30f71441638c8738a207228c41451018b8e084287fc87d112e20aa41ec8b510791fce45487f2a1fb431442c4843916a2292420c85f10851e463c88840a1f728bc87cc1ad155943de41788550fbd114e28b8452a1eb20a4879c8a310891d3e38d874ea1e300440008583079a43be2ea90ed9052228c4374be9870e0e445f450eb8cfa1212455c7ff113e22aa874c5670de9439e0a983e10959439645988a4a1c707140e38362a1c31c641bd862f0e7543561c090d48f67435c1d747938f261eca5e2c36b06d22f123fec8a90ff9437e463802ea1bb11dc25b50db86d62ae286cc24706ee0d8a86bd0c51035435615e830ea1a716841f650d18fae433e45087e2a19b22fc411c3af0f2b1e5441150cb8efa218c2b248bb91761fee44587fa8ff322d43fc50c988f2129a863c1dd047d431645488a6a187063c1c283b3033a430640c90bf916a1f2a85ec8bd0fa7217c3e948b3916a22ca85dc86d1142218a1dbc3b3076b22cc45a8818866f0edc19b83b48a8f063c2908385033515162a384d50a89) (ReplayFast.packedGroup 6 0xc0c900829f8b5a0a7a1e7c3bf079d48260dd8200a39b06ec2d791cca40f0a4c90152058212021a901c07503860c748a851a985f246a244ec5af037608043f68817053f21dc44e829ea403205c3d087c9231d47fe01a8088a3fb03ec017519fa33e02228fdc1c3063a44028acc7a122b2174a8fcc65d0f0946fe25f91bea3ef117427e51f580ee130c20048658c7a159444088a310c945d60349174a3e7144c25340138026039a44ac63d0abe1b3a321c1bb0b6609fc2f88201112a190a3dec51f0f7900562d88014a3e30b6c810487b914621ea8f7c04d047a47b609580a4a3d7109c27e5021843a0c04810808ca3d3039c8f3c8a10f49220e44b8882a3cb45d48c948958fda205c444480d916a20341a340158be21b3c44a889d1146205c43287c90aca00540b14145825e123c0218144a3c714ac2a651e18cf61bca8efc37905d9475e7a58fbf1fba0bcc8eb51dd838644028edc09f13b112b63718324895312a427184aca3b304bc2478163099e1f2440b884aa3af0b6c60c51d58b2a17ba8e9c043091e04bc1e78163104e474645087bea39f0c0c36745578aae153c8e6c2ff0401472e13b863ca393109c230408d837602328d7c30105fe46bc7ef48459052123c451884509a5471e2f8860ea38b04bc0b151c385220c4a8e0c061011146fe25d84fca37b14bc27e51b58da615ea8d9c31506360d8a31cc79f236a18e27ebd1b31fad46ee40b889ca373228c43285648423070c10848939142224a8dbc5b90832165c2f751b590aa221a8d9c6711fc1099e02781290162099c06651358376018c046c5b52269022e0458001011946c61df8039079d46be2618f808da3093c1b146cd8da2156c36651ad8072466a897c1bb05fe44bc04551ab80ae062a8d4c2d10665469e1148fbea34b105c7ea5189a3121fb28d1c5af05fe45f489391a084df09bc1338362a34315fc2ea519f806a060c7a5519d8aea1ad28cdc3bf0b1a12341e751998a5606da88fc41b223d465e23c84c4a32b19ec2d0857aa32706247a55191891e0f3a8c7c06102c60014044518d807202228c5c30b22f9462640b88770ba1461e01b80331d55461643a8089230721543cf51818b860c9e0378400864b0c941a88326a2ff011c08c9154a12f06e484b517d837645da8bdc1bb0602087c10087e7a24e175a3d3c7e7112e1e9a8bcd129011145de2d78069040145d60dd812f05fe08040b187e905ef22143e242f385ee0d2c179510180f244028b9c1710a661312886c5350ca21d3260ac3a522192e9e5d68c1506e22e9a5d6c36b06ce0da45d651718dba01f28b7c1c100a207a235fc3850a423c9a35cc6bf0ad61ae28b6c7150a1602fc7b6860904c245ae45687f791161fda8b4c6ff1fc1459e1208286a2cb16940f85163892e13f28b0c0af0199457e33d86b6a2bb19ec2d086b6a2b70e7418f5159902e21da0e9c1b9007a09640e95157815e04128aac0af01a11bee38d87190ef11bde37b85710df5454e0e191518b8a084a8a7c50d0a1e0fba40ac8bf068e209440a514d9172200e44f8802a29702bc0675149832a033a8a3c47b0d092236451888ca2870714124802ea26b0c0410051338fba22464428890a25f0804894d0cf0f311f6604387d911461e6a893d0cf10d920ee42a883a9a5b369416b8d2ca23f01341f651178af61c7433f84fca1ef0d1c40c88b51019075e0dc90f703ad229e1c183ae8f1f229c3c788590a811c961b58724879b0efc1e64ea1807a0114750510989d213ec22650f386022d7a875c1b903a51c9638a8724a13f1c7484f50bb877e160c20383cca13f19f427e509785ae161402081d4a09b160c20585d4a0430ccc80fc7e3114220127d1c6b10e6d3e860b885330351035e29c83a70ea5034e069801d01ad3e7e23381129e4f3c9c2a04f918a260f4c2264f7387361c6c36987630ea11cc61c187309ee31ab434d857a9edb0dc430487289e670dac282851d1e63150c793c3b31df7217442f88209de71404266853c9ae70e6c3a944b7896e1e443e747398a2e1ce2685c42d0e3e14d432b875306a617f261dc7190e6e1ce433d859b0af51e0602b83e88eff00643c0877e8fc31c6c369875109d61a123dec5430e861e2645988568f0b0e943aa42698b2e0f9a03fc58503a501f61d0874e801f09a4087807d00fe0184031805f00ba3bec7c5911f0386171c8858313041e08bc7c0800f08be3e8233ac7890f79003e7ce85ab0b0a3e4400780010fc217547ca886f0f021f640ea81d305a20b5c16c82591e863e8c7cf80570942168433783ef0c461afc35e86d70e1d18ee24a849b09f90c6629d81b68627070c2dd8233041d0a7e36785530ba909a6189829f021e01f403f806300be3c440cf90192002060c7ae8d751ae6041c05c805d1876116422f8319203616e42008419201e44242478faf2046070411c859905a207bc0f5801d003e0994134826d020a06042fe82950af60b2c1b1431988be407c6ba8d7300ba18ec8948faf201e070402c85a50cea04148968295051a0c6409c878506c519d622f901f2252403c31d8faf0b4a01640e0845d08b200a405a8d0b0cea0fcc43183ed0a261142685c5a500b207046ba8d7304da07c41689023090e124489c902121d613f233ad01f1aea40742fe86748633169402c81c11aea35cc02e8295051a03ec14e912d03e2)) (q (ReplayFast.packedGroup 6 0xf2e1df83ca87a30efc1e84825865243520cdc18f0335080e0dd820283fb06ec0fe41ff837607fa39fc7170e7d1d1638b87448e831c5c3a047278e2a1c9a394c7150e511d0e38b87428427102c10947d5904a1f523dac8250f6920ce42f8832902f217c42e478b902e1e2a3d5c8170f551e8640b87a090232154408478790aa1e1a424c85510911f1e42a87c68fdf222c3f747b191161ec23ffc89f0ffd204e45488128f0722a43c14835916a20d2400c8b5100121464428898884b225c2124839912e20e23d1c8a30f451dee450877a8acb21ac2b2484f90d21592426c8670ac9137e42984de906b213426f483390a2137a409c84f09bd10964198424902320d4212434790260d1a407c811068d1e0e407834680331e0c00c477b8ef600623c3c78700311e2e3c580189f9707048b24fbf8e3a451a0e9c58b03a53ebe38d910c9d4301047504fa183223e8239cc7190e713e0611290969ae71c6c6b9413f832604fa342c71d0d09094e0e282528e9b1c6c3a647518e361d423a9c71b0ea5083e0e1820e841b070c10641f1838207c20f7c1c103dd07ae0e081ea83db07040f6420b8386082a2fec71f0bf91cde38c87368e6b1c6439a47338e321cca167c1c7059d07a60e081e8835306440d4473b8e321cea7a5c53523f13c0e2e191f49ab301c48e140d78e36035a6abc079221521de28b90e09053059c01747e3a3ce209a18dc40b0fc503b607681870635202e33d86fc840316bc0dd84d304010c6e07688291f020c6c0328f030fdb171c3e2c06d038608c4148820e89371394230431b9faa03b48c98d5901da355c3f684031052171c03684010a5e3f5c2058fcb092a3f747a58f0310ee01347df84af1f02471416d87c50f8e221442a87a910160c6c10a8332892b01342d0911f07d6126c24a91ea8637171c076806d0386083c0528277020e049418d4f4b9fae20a4076806d0fda100c2058fcb009a047c4b2c231014921de41480ed05f208c48ee484b82420412414c0ed1f023ebc0348fd70b5e3efc3f6821f08063f548f2896501d91fb67ea8f8101da3f5c7df88291f5e06ec2d7821f05fe45dc3f68817109621dc82685d51f9615f420d911f090e133c4b2c4af096246047ef48299faa3e04076806f0386171c1189101041e0be4149829110521004257852f08c213cc21684c50dc61ba44b2857b0afa06247a591d723a616847e5482981da106c7e58fd70b06070c2e380ed00de08c410782931fb616ac7ea85cf10de228c41491930427010c1094fd98b5a134c8c54eab902e1fb2724c21f239924c608282b922ae02d4423c66f04e91f9e21384508fc7010c82690ed04251f2636787bfa3761f223cfc21f011a134e89385d481db3f5c72491a701d90fe629784c48637039c0548eaa853f09dc07340ed9c923f5c8d280ec84cf048c0824213877e160c8c840ed81da12bc7248fd704ce0174031806100be3ebc7c08f030386171c26182911fbe084c17c817f053e205c3d0808b020e003c8ab8eaa84cf0c6c0c18fbf1fae3f540768e490b923e041338fdf09a60fe403c8faf047e46bc5c086e316bd134e0768fd71faa3efc7248f8104ce3f7c3f385c306361e7c8b18fd709a645a47e5479f9fae39247ea8f8104ce3f7c2e180ed095e21b443988751142221442a87bf0fc6211c3cf91cd09a20224045918f1f5e14ec002810705f24774109815f054620260cb81b68fcf3efc7eb85c903863ebc11f91af12621b8c491431b9c923f5c0768f4b23fe1e8440b88770316130c7ef85ad0bad03b607681830635134e01c918520990c6e724831b1f5e018c7eb85af1f7e3d2c8ff879f10aa1fac0468fdf0b863f6218dc0ed00ee39247eb85c90386171c200842109a63f7c2d6831b00be3c0c3f38f4b0266015c0179023015e21d47558855001e1e7c04547e781da171c03b81c31c920c6c02f8f030522084c17c845908ba3f5c2698fdf0b5a172420084211f7e35646ab87e7204621cc43a888510aa20243cf833301160b6c0078fdd1d5616843d28053088f111c1f750238bae3f5a3f3cd591aae121c81182db0c763f7218dc0ed1c92467c7eb84d31fbe16b418d87a08f4b427c27e813b0909134e7eb80ed0b8e39247df9203240e0a447ed8f030b56017c7ec919e81db3f547248fbf1fae3e0403082671fbe03b47d785af0fce473218dc81710ee175a133c4b1240103b67eb85c900f2171c2008421038639247c08061241a47fc7a5920b10e62214423880910da22843d28e491faa3efc906808b020e3e040308089230e000c01891ff1e963f5c2e480790b8e100421081c31ab2355c8a5826709a60c6c8ee915104ee0a4414e82a31e06033407680b3032e466423044d38942134c1de8710a29701e40e1829308b6115c8a8849d0635099e1338847101201e42e384010386452c8d9831b0776134a8a5c079038647748a886f705220a7429a80cd0166118218dc2f906360c54199826f05a20334014815489a7121c0a483d309a600bc8a5853b0166118429b81b69fc304dc27e4fd98f3e215440587a1102e21dc7eb85d5234215f42c08fd91fba19ec7f086ff0e5a1be48d486b6a41b1e8440b88771fae172403c85c7080210840e1818b241745a48b1c54f0bb1127624e9162a2d3015c7eb85d5234215f42c08fd91fba19ec250919507de185c8b486b4a403) (ReplayFast.packedGroup 6 0x44bc7a942f78b5a160c2e7886f10da440c43f8893042618f479f855f09621b3a138c0dd04620bdc13880650aa23fa2138c12b01ba08c403688a1080603b42a88fc7230e1f0c2c185c70b56173c04d8189041e21bc4368f4d04ee440c8f3804321763f6c0738ead014e09c22a8c187114215447c2841b1f9e100c0c48b648aa3061c06e806d0b8e08c4107828f114222a420180ed03121ea42d585508f533e1c74f8f528aa309dc2c185510b9e11b443784392206084c7a8866f1ead0bde06e88a108061ea417b8065030e3e142d6828f0b06173c43791030426062479f47a9846201b42018fc7230e1f0c2e3820f04ee3f947f542f7830e037411891dd0d8201b42e3820f073a0c8c164827705f2070c450809b031200bc05380e70f520bdc4f48f851e9e458c8e249e98d8216b4450809b01ba01b411881c30806171c8ee828f041e160c13b839d06460b2401780a701ce479c63e47c391523f9a238c4a107dd0a3e06e806d0b8e228420d840301da35546a98231115204ac8ee820f1fa20be413b828f051616ac238810b1d52011c0c38189228e3dfc4e78f4900ca1f0c7e989a5a28246ca3e1c4b1238a1f0c3e3888311362252238c06d046222a47e882770aa20a2c147812b1aa635540c389a523660eec238853b036e273e29b81a88aa316ac41b883910fe21c431e85510b9d26967bf8fbd1fa60c8c25882c3134a273c153832f13d1461e20e8fe29fd33fa48fd8f829fcb16ac2c185cf10da21fc31e85f10cde3f92002c4670b0621bc436910323a242ec1e58005098e058a8bdc213223343b42e7510d887242ea7f8cfb908d93f1e20d8fcc81bb228420e80dc9e8b123c7a24f7d884e112a072c0a901ca3f6a7bdc5110e6530fe2bf85ce81bb03747d988a108363eb47d88c3f03123d1261fc0430426123c41687bb030e3dec097814281bb228420d80dd1e0e3c147808eff0b5e087c826831b10da3bb486781851dee1f8e0348e488f3f084c3cf40dd9142106c06e87e3187e100c0c38f7d03123e145b2cf4f091e010c0978b651fe60f3c2c4866f1fd93df645080dd083630fc3f18187043e06247be8f471d3f04bc0218213091e2d9641687bb0285211642282128fc73f3c10f8fbc81bb019c450841b080603747f18fc122f60bfc0c38f828f3f3f6c74f40dd9142028403381bb0836461c201879f030e3f1c5b28fc31f9e3e141df82ff03123d3c0978043091e3fc40fe855701ba1f8c1e74ff18fca1fa43bf82f701b605727e3c067134e2d940c48fcf1e9e123c4d184a90dfe3fca5b2c5d710da433c0c485af223239247bf831b1e7d1e7e033841b08061e7c7e38ff11fa616bc8bb831b221a06147aa479f8836100c0c3879f064a0c2c2588b64a30f028c45051858a1a12928bdd1771f9944667e185af223143d687a83ca84e310cc21c80d104e23f928bbc583040145b60a5813ea2d316042ea4fdb807e3f6a8b2c58d079d458e7f184b11fe1454629b839f0351452e02691278b2e0faa450c06f204222840238125014a451c89385370165451e29580b388c2109c05980cea24f0acc0db51199f7a3d1c7e1831b1f813f762db870123c13ac62bf85d0987b0b2409f48a19142061c0768fdd187a442c7584c73891e31ca870c23100da22a27dcc83910553ac607688a11fba061c0379181113e0624192879f00ca3ac47e68fe31fd23ec48708fc09d63019488c8fb902163aa47538eb121c23a9288ccff11f660c2c88c4fb99f723ef47a38fc71f560efc2c1830b225d3ee68938fad1e8a3ee41df8583060644be25891d2a24f0bfc10f91db16bd1e7e7c28f7d1efe3e247bd858300ce1e7a870c5830f3d3f76037889921c23f342038fe29143061c4508fdd187b3c1477b806f2302227c7848efd061612c41928c3c9143442c4505119896230f22ecc3eb07d2168425345d78bb2153c2eb496580da2592880c1bb05fe392410f82010fca15543bf4c7d90da173a61fcfc11fc6087c7d849f38942434a450c06f20420134200856707d6109c23085370a6a227c8c08fdd030e2284076499398fa056c61f48a1809a04ac0528993021644047578eb111423a9a4c9c325132627cc4ec89f902b61b2c7c4510b80de22627eec06f1fb9425e29c81a89fbb47bc037804d1fba47b27efc42b016d3f760768fdf01da425c0c38401230216a47ee50978216425a7eec231013e08540c491191fba04bc7c184111f09264e1928993131e265c3658fc7221a3ee27eec3251fba446484b80a90076442a88ccf4f08223d32885c0672232442c7be830b1f8d4466033910b221b0bfc1808f88a21706ec46292090f0e1faa413c43b07991f8e3bd882681cb1f8c0725101821608c475250e7a1da408a870c411080a3f3a86ad0bf0335425e75784111d59408e2c185d2a04316fc2004fdf9e0a10447834fdd9f6210447d94fdb887642ea7ebc7110cf61c3a7eac59d07d53e8e217802e9edb0d2419048b581ce1e9c0ff48a98526228e2e0820e80331eec00c48a180ce225a44fc5c7080122662dc8400892b106c24a464380ce190a44bc5af22f5222e10e912e8f3f16bc3cf488580c64082435c21f234521a61b8916c90cf070c88c485f80c647c22abc0690aad01fe0dc807e90bb1c547b648558e323e8a429c51321cd06660c78198833b063c0ce472b8e2a1caa0eac1b903a9))) (q (q (ReplayFast.packedGroup 6 0xc01b8039006a3fd48428f790b4a426c06490b7088e3cf41358fcf045e40c413f80e70f4e2692223c5a5015e01cc896813708b21174320849d088d42de01e8e93021a451c79e40c99f8e42c4018803d1d2600dc7fa8039210a00d47bc80c9216e160408390b50b5603042e988752306022a064c5a509420bac1f780c903e1458e85a8fc7216216ac060826b045e07b42be85d4a28f09ac8b049f380ae27ca8a0c5972171190622c91f68c7f0b648a045598c7e156432051458b220f323d1c5b3006604243d151418b1e0752897c591104d44060a882f0a1df10a42fe50e785860c8a7f4c43b024626827f3d14506653f4e17f8b5e9f9f00f47498031006e07b47fa4f898b66018c08687a384fe021c89481fe818300f474980c1053e1e8c77480511f9d1e8e3d190b10062006c7c49031007a3f4c7494fe5815209fc0734f89807a3a4c6ac83131e7a09dc02f80a9021202148f487988f4700f47f38e9281833e2477480c1053f42b401e8e930826426a060c03d1d2600cc7f28f3d00be0424042879b0f321e8c8f38fe9007a3a4c08480a900be03047fa8219206201e414f8312818300f47498033042a16640f68255018210cc85c90850876426a85cc41907d53f9601e8e9321723f9485850b980e6085401e8e93044240c41488ff98b8e083a7f4d0b11fcf08a48314fe59ab240c47e9c21d20c53e2601e8e931f123f3e7fa822320c53f1e33890b89f13418c10a803d1d2608a4858826b1e993e1e87783cc9f0b010c16b81d49f0701a417f9208941b28344374f5785860e741914f5589c213127a9c56703d93d460a890c89e9f05ac09f4f4d8b3207b277bc47923793a7e28987e68f1b01142c88d5305ae20c43c681d49aa7123c1e749e98b4a07ba00cc06505ae006201ed09b215a00f44f49031046201b420884052162421418982a91e9d03762d281ec807b27a481890e1216a08c403681891ef200f47748047024e029420d841d210a42b485885ab0b0645ea01ec9e9206243840c48f79007a3cf484d810b01ba106c20e9085215a42c4109843b1fe10376036889f0a5e061c06e84c493d304ac4f44d1b84d607b24f4c18713d242c468d90ad1d3e06247bc806f0b7210747a78401014a4214297804b091e13147fa847916f6085c83149e99aa616bc68d90ad1d3e00f479e806703123de44f48ff50096418c18d90850b4a07b41358ee9015200ec0c38fa9025e44024f4c58513d216bc878886f0ba9346e74f81891ef2085411e82372162418c7fa85af1f02448c68d4eaf809607a274fce9f2135006602183bf025e00640a24e9f880600f48568411080a42c4842806f1132452c3338e498a5e4722506d0f103a9282e33490b88fbb01bc776403da0c600f43ee90b1043e1fb481847dd883a00f410a812100d602940258ff520c6089410b90b11ab240c201ec7dd047a42c401e90851416101c84d4a0b807a42143ee823d141642c201ec41b009a1f7411b8ff5047a42c45068ee9007a1614831823120623a7c7bc89f3030a42dc7d482d900d207548688e489d3f1f74831823d216242b411b8ff51d5e3e04878886f1a36104484d47dd824201ac85681891ef23d348588f4f210a010c77b804b1fea164483182d703aa1f743dd81451d3d3bde090806b014a100c77b4f4f809a107c0524f4d9d5e42b40c48f79063642140358121009a3cfe20d80a49def04840358a0b216208f4776c41d0149282e5058eaf8b5216bc3e2903094172834505909a941b011c84d8eed141a08c411b90311fea16bc77b9085080e3aba77bcef7082242b277bc5850b5e418c2e9886f10e643c489e8f811ef2106c4f990b7030a0b6419982ff1f512836023812100d60294506841b2109283677b8ff500d6011c09080a508063bb45068eaf206216a43e24ef780d6011c09080a508063bb4057826b01a207b42b383d50f8a421450690309ddb02bc02381211dda3fd413580cc9ddb08948314eaf808a16142e9886f220643c41e690eb086609548bf4e9f830e3ea26a9c21f20c5346e11b8ff516cb16142ea4a0d8b5e408c437886d2206433c85682131ef2061483187e31f51282e3cf8ee893d33e0483149a58b5e08840ff445580c608848ff444f889e139422a48a1941628342638a0485330a642e091108f870a6445147a9805e05e4082479fa1ce3f6a2b0c39f0645120e2418681027d15461de81b685ef1a542bd428f90ae1502002c0051142106c780841d1e0e3c140c481871dda3a7c77b400591421074002428b8a82204c42c427185860bb20aec5c5041d03ae127857a81d313ac06ec4f308c1002e075800b01d1001606e806d04620624450840304e200147e391870f863d341df85830b8e47742d58043030e173c10782f91f0621b413b8065025e474443f815d0c7a036c2b0877a800b09c40c380ed0216037403682310256062445488a10806106c2e391dd041e0be41ce828b139e00146af8d5d1f0a3d3c7578fcf00ca47640239147134a458a002c0dd00da171c11891dd041e0e744e7828b04ee062445488a108060a3c2c1800500ca3e1c79f85ab22f5001617c806d04620624454840305ee160c17c806d046204ac0c488a9080603b404d80050f5216ac2e7886f2206084c3cf8d1b1a3a451c4d240058b063fe47c48f550b56211400285ce85ef160c1df82f71f0e) (ReplayFast.packedGroup 6 0x6541338df500e644b411c8fe91b6d099e04b8cd1021e00cc03180870f36440c03f803d1a1e064c0ca8fdb1b6e01cc896407f812e3344019810f007a32ac0c68d61052e37d420a82270b0a099c6be8063088e01fc0434267807a343c0ca819100e20a44133446b8522338214bcd61052e36dc23588b5812e153e9328cd088d7025c668810f007a343c20c812312f10a5e04b8cd10066043c01e8d0f081244bc4188d590f4235f40318219010d025e01e8d0f09f613a405c845100d6212c14b8291024238046be88b51b6e10ec04b8d610a9e37d411e8de3080a3bb46f188b51b6e13a427b80491a5211ac2528c728a9f16cc203821b0f3d11ae0248d29116a36dc27484f7083a02746fa8de3094a086c920409783260654928403d812e13ec27480b908a200f466888b51b6e10ec0858191080610746fa8fdb105620e4235853b1c1a0ef4677409789f613a405c8451007a334427880d9116a36dc21d806f08c2153c6be810b03260654702802f00963584704843b0436101c5bc809712f138164af8667080e37d245ac06f009a495420d856d07d5153e01e8cd101b213ec27890e108c100f606c84fb09e211846cf854f0066064c9328827042a08bc119803d1ac237d43cd8585220643c40ea912f0c7e3e041688db71c0a34a402b84a102a9209e1498ce08a9f35f492f9265007a44a4054810b00be35f445a8e010a9e34fc413917d1c13199c6fa482785fe367a2a7cd7d0066017c9309265007a1e6c3cc91030a9e433c90482f924c5153e2a785af0b6a37d47048f030832209c6db52658826378a931c05f0326064403b81810986000c0468d9e916b09fc2d988b4a4c335f492fc21d1b3d4976293819c909706540c8806b10953ee67dc83cc8ba715fc11085d29a1343041d84cef825606da670c0791ff132c63fb881e995b32c4656810902163312656ccad021a33ba658ccb119c2043c684525b832206da92cc56d005d495e0bb86e3064549560c98195009a00ba929c7570e6d49460e0804b005d493e34a8684a163149c858524d9e06062a925c1770315489e02a92269e7b00cc79e52498b5a1752923c2230111491610e8088a48715bc3185241891e2e1a91fc48f157948f621f840f079948ee290921aa47316ec1075237870a0ec242ac51506f2215291ac151031548ce26689f4a463184c30f857a9383271426689c0a45f16742cd84a2a45b14cc371817f09892076401881c8bf31c7c2fc84fca4570f5c210522988f21292913c2eb2429489630e86110af5488e34e86af0af51aee2b885670d7548862a281130f6b1ed4430521f8102045a90ec4f309da131290dc19d04c70e5c2a0425f84c60ce412f52198a3e148458c51c386d2470a90bc5750d7948562d181f0a4271b6c2988750a42314bc0b584c4a41f1d7c36d8faea41b01cc200485d8a0642dc42e4205840a0c92905c765240f194c90351e58dde4792903c3a50ea522e645c8740a40b0ed43a052018ff20a028fbc5c5041947d61208868a3e3120409f51ef86ea44128f6c071041547a6781889f064147960bb8322a3c30e4c293874285a70b4c40651db885e02da8ecc59f03d904d63408134a3af20343f8825c9ae714d46b951d38b3e07aa455c8ab05c147361a282e0a387090413051bb8c12142c39551b38a1621728d7c75f2353194c8b851a78ed646963528736840f081c8ad46158c4218542bd51a3870e1d028cfc32f114d46661b7868f0e4d1f0e3e18324a3270b0c17851918b3a0fb28c7c7b30e4d461e3608157064945fe0a884a6a2f7200c3e751658b420faa8b1c5c1041945664598742a29b11f409f514783b20bba891c1f50e824534186511d87f615ea885c1f5061943b63129104a16f22bc40b853ca16b45ac12e50b187261d0485e819ca15b11e42514833906622f283dc3c7099241ea84dc6cb0e81210642088bca10b168c0f5506380aa07a2818c1570d820c8a7fac59903d53f9e0f581e90ace006c1074f9f817e03840ce8f9f1f9f1ec43e84fc78b32012c0f649a5883a442a407c63f05b23f9a09ac135059d0a66038829880ff161401b879b0f3243c4867807f03aa26941b68241101d3cf679e8088901f16bc03189a524120af41c482870ff6203a7d4c49322c93e1600e80b5223a07ba3e1c0710f8509f62d7904c84f3161401b85af00be1e6c3cc90f1219e01fc0ea89a524120af41b6827904fa20343f882609aa700d42068d529ef320641d947a78b4a1e9a774d13d06653a4e00d81ec9c1701542d182eb03dd282e41f84b4853f014c1f440c18b4a01641f740039416000a01ec03300be4812001c003230621d414f8fc7216203042eb4003853e000c77480c1007a3a4c7058f3d801e022a705c29f007a3a4c0018ee90066030404447a780b20fb2223c0330b56043c8ac8086823743b41e640039f8e42c401e8e930006105c8564003a0c600f4749800300be3cf405780632062070c0308fa900ba3f1c858811b1fea161485a85ab018204741488d570f52014c02790851ef2408c8918f8480073f1c858811b1fea161400190b50b56030401e8e9322b2022208dc003018200f4749811b1e7a017c044811b088e3cf208dc11b00a2451a223c03d1d26017c0288fc7216242d43cc9183219e21d48b19031019309fc4d240039f8e42c485a803d1d26382c70480010062)) (q (ReplayFast.packedGroup 6 0xeca95cc3d3089d4ade17992b581ba12a2959c383070a2bfa958c0f9005d219e901886700e2111214cc29910ce01d40d452af8a6a1d42956c1c30af50d761ac834d06ba03aa955c359069a0bba954c0f7005d4a9e1638684a54b0bbc178805503d94a8e34386ab0e4e142456552a18e524a7e93788b0848f0e9493d824702063bb414e91fb05354a7621685fca5370b1401752998a72060c0d452658a260f4c93284a2860b194494c419985020c140cc529981ae06da93cc6ed24f14a5e08181b6a52b170c37c409789d213ec04b845081d7438c07583629e9b01447a6528d87064a32949c33710362b04948d0c52366296a947c50b15814a361c08be2910f0b1c1b1483b9076221a945c0e103394a261ec86b30b4d4a1e2b585670df14a1692282f48fb721f43ed52838cfe15ea940c0d902ae273a93fc06d041549f61e9844a816b02d4129527b8a720e9c3aa52798dce15ea934c51324d1479630491e4a4ef092c877527587021eca939c525033949c61c2819c90d30dac8d9886911620d04937c795076549b61cf8362a4d7092c2fe4d1b80a2346a934c3d31ef9499e0ad852503354996279844aa4c705442545261858605bc191525f81ba07b40258420a4a30f4c254524586b209d2920c6892371484636b86e10af5479605f8260a3b31fe440c51cd8c8e46ee326857a8ac30b0c2b0464f8a5e1182324c6490c9e15ea7c2c1951f093e7e1c78f9ea36b016406640e5821603923dec7170f7946b62958dce9977105c65d45d38b5e174a8ccc06324891e7e203879e8f47019c3d148458816211249fc40b127d366e28e8d9a995716ac61f47d98fb232aa8bec581249145de1d091e4a2a31204908427d843e09f28a3c377228d115620b84548193018c064442587821092408c3c1102142e629390b8a12f0e3484b514b8a5647228a4c52b1c0135761bc8d5c9a9f14d46a751458a1e1f9a897c045228944a62849198a1d710348d64fa980863ea286fc37123753bb629b8eec88e3168423840dd80b203727e3c23b1f8d107e20f914a913f01e444f4fcb80b23f2a86ec393217e22cc29390b903361b040ab84c4a1ab473412d50d191621e5439850b987261d0284dc15721a9425e291909a9ff314b41d087509fd30da41d64fcf8a4e42fc459819b06061d02776c3a3020606a2706c51f0a81382635584a681e714d41d380f30eaa3c0c2224cf58ca61d7c06b4cf399ea33cc27e4e0582fe4542700c50f0a9912de25b819a860f22cc3a1873f09ba0c1c4064df5865a0cda3e1c539074e1d540b787c30889378e0ce8fcf0229373e23084e50a9936de2a08d9f8f121d026cdc4c721b935f629c83a70ea135e627084eb1ad71aac8bf4d6182de0e7c18f4d5d8d4a1cd26a9c65101ad353e32d86d90e99352e36d870a99f333e42304d3f8c5e1ce2694c6570af5343e3cb819c99f301cc8ab4cef874a194c3a74cd18db246d265fc3a70a72035c3a8864b236911161d3909685f70e0412083ad068e0bec1404125809608dc09244418882111427e4cbb8b0644648d6447180ae11c265bc9a50a5e10742cb911f2296144c23c91ea9957165c20c90b900f20fb444c8c738a26109c77b493f843e45da269c4d303fd22d617f820091171a8c39b454f830e131214bc0450b2243aa139c05104e5099e01e866d04cd09e602c812484cf099c01e40138026058a133c2670a9e0a5c13c888a852f32fc14b8ccc8a9f099c10a8125088e085400d88a90a9d111e2238ccd1976087c65f454f89e213ec2358460888f111c2a7488b9b36089c6a74279845209e22a7cd9b044235aa223c229043a35e214bc225045232da13ccccd04463572139c59f04e607b2133c66d04ce012c13c82971b36357410b8d78852f0a5c112821f1a950a5e6a7821b1ad509e600d821504f1099e10a8193032a111c6cd82671aba085c14b8d78888f08540c9819504ce111c112821b052e35aa223c193032a353c10f8d4b052f070c036802e84f3438427d84f11ff20a442304267809604920c6c193032a4962092c26d23b100f601e8dce80ff4344875403d807a099c27884fb08c2199c6fa84111bc500f60ca8193007a33e414b805300fe01bc017841b04ce343c0c88919024a025c86f80a501c20a7449f407f807a33e414b805304ce343c03f8d61195606346688037021a017c22387d91afa153c0438f8904f2382470047d9832606540e18079005d0a5e03f8d611b6e164402284e909f6112c1338d0f007a33e40ca87d9020e049c668840900be111c04382970f36095488180d5009e34a46a98de2888f0854133807f1ac213ec27882191afa01e422347d989d213ec2258db704ce343c03f8d61007a33e427880972292095400d804719a20434204805f052e085410c8d7d088f22a423042978b2201143ec90ea84cf00f467c811d012e06540c880730542041204bc4fb09d2065406980cd00a6112a03fc03d19f213ec0c984e9032a014403f912d089609ac06a407f80ee01cc0378cd100ba00f467c807f04d6025a03fcd0f021a34fc03f82671afa08e46fa85af1116367a03fc54f00de01fa133c07900fd025e02884fb09d2065406a80dd089501fe01e8cf900a207040c98195005d00f601e8d0f00fe22d404b8d7d045e11aa04bc09719a2497c03f809719a2043c01e8d0f09f613a405c84510326) (q (ReplayFast.packedGroup 6 0x4d3c19081770cf61bcc7ee856f04a6290c22383311a0a0d8a198c4471dde340c1b141fb87561dd40fd820f06261b8438741fb85f20b44190870103f63c847788f1b108a3c7a0fdc331100e440c0fd8a431ddf087c10e8e3283f73bbc7878f1504263c4a08dc1070b464d2c0f6801d0036041402580510416046c0fd45fb8ece4b820fdcb9914e24b5454b81f51e21046e083934b0b4607b40258051003a006c08282eb003e0ee401882e501ba07041b986990416046c3368a7125aa2a5c788935903f607d47908e9d1e361e7c78e411b841629c496a8a970bf64d647918f211d3a38bc78d8f0d0afe16bc20785cf087e046a9adc10f1c5d4d6652181f51e2a08a471645fb8bb6199c656857b03161c7c0c083630bf6193a788ce9b1e22043c71644b788ee149425b53578cae4d5a103c87d10e105ce0b98206a6af196c911535588fe1b5434c92a6a6a718549a8d29d0af542f61c98527217a47829a7c2c3063d4d3695889ce9f0b3e140825327a64e39829a5c2af04554d266d68dff044a35a279dce351e7608a479253478b6e1bd29a2c06b014a00740825343890a13f29a0c5351a9e34a43a9533f8a4a0e4c84b815b21794cf61718362a6774ac41628362a673092c94e53378d0e1c3299ac537256206a4230816d1f454cce8068e6104463eea998c2c30dba0c82115c22b154d458e8b191f70e9d4cbe036821084570eac115532d8dba35f2995c48d208943661d190d8a6531b8c0bf832298fb14bc1d086ef262d1b261d092e08d8b1b1436490cb18f94c9e728821b1d214c961d393238ebe4b8298ec63323914c6e1b58726a62f19443aa52938fee1f428e1c4dd0e810c160f983248457041c11592bf060a4c6c115931d252508ae98d931d04560c141c383b310361fcc9918a711582296c05f91c30bfe4c5c56d532384564c861bc92fd263f1da456d531d86d2296a949c387020e4a4a98dc22b15b64c6631293178ed2357297cc63325f14c560c18eec84f709ec39f433986720eb2989c61321dd4c46355815105e549161bb924505d94c3e3ab8c14a61b0c8c0b781b6860b2b7c083822b15b61d5c1824cbf81ae191465f530b8bee094a984c24f2539487e232921ea60f01ec0c553058332136c0ce48678a4a430a115c22b15b90a66433829924f54c0e1a98274a5c3194497053018eb2305297fc53523914bf63118738a5f718cc360927aa5f303648e452f785ea218c25452c98302062a949c3b3103222cc54b909715a645de97881b689ab17b4388422b84560dac26a838722ee0b0c94983b2a17b42f40cd5293873a206485f88b3257a28a42939031a17240c40cd52918a6e195497b517789aa08ac08381b7070e0dac1d9881911662a5c84b92f115a5322e0a882c502cd135611582a509aa08ac94982c315be194c8bb92dd257a0dac51483850766206440d90bf252214d45698525033a03648e48c8aa5272b7c08381b70ca614e467a92c925264bde08191c8a597061c22281b6a547071c94d451b8ca6035a26ac10704564afc965822b020e06dc1b583870766206c86284d525a60ddc1d192a305e2051c482851aa5470dac1d183870766206c86284d525a6071c9514fcf870e3f3a978c1711dd94b2e9658adea5bf10fc81b52cb820e06dc11582478cba091a951c2c50a370e1c1d9881911662a5c84b8ad325623e8226ad2a315b508ae965822b09aa2b7c538838706d60ecc40c90bf060e28a41b583870766206445982c3073e35840b781f306461b043a0851b0352036496f44d594e208ac96584d4a58b1c7c1258362a5170ddc0f186a905dd13561c1836b0766206440d90bf1166431456f84d525aa4bc226ac2c3073e35840b783230d8217143a0851b09aa06a439380ff0d0e451c1074199831e42fc3fc8199101908ae538928d06d60ecc40c90bf25962b7c1158a29060f149c945422b84564a341b583b310362a5c40c92cb15be4a4438a92c501b214dc3fc8a5b158209048e48633060e0a0a962d2f704564a341b583b310362a5c40c88b325962b7c84b92910e2a2b6c97c8147029a296c4828ac115a609049628533060e18cc95891c8a5f30dac1d9881b218a4a8c40c88b3212e0bcc5698171046e062a97bc22b25eb041c15c4fcf914a22c4411cfcf10454bce2f3870c845708ac89552f1a4ba28a2115c22b14e120a60b6882884571cc440f87ef1036431440c88b325e203641bb92cb06d62b7c54b8adb212e4a8c5698fa1055a0d4452182ef065a07d40e4822b01020fc455a52f194e24a341b587311032206c8628a9715b64a8c1568a43258e1b04977c70b25db19c438652eb80d60292974c24104b94b9e0c482f2a597194496551d987060a248ec8730a5cb1aa42f08710a5c7078c35482f2a5c314d43a952dfa58a296a96ec75f22e14b6e2f482b8a597041c0db92cb01ad059e0b3914ca56303fc95852d9875a4b5e860819aa58f20043fc81f5065a4b1a96aca7101c228a213dc34504f60c328fec38f0339040608091fca55303f495452d383c24b460a682f2a59f40947d282ff20a14b36070838f24e54b2e3af8adaa5932e641968c4ca58f442c1a28280a4530f4c914462186ee18840f1827480eb01d410752c587061cc41209201a4022062961c6b505e143fe87f860ea5831b7438752bf836e4af60b78eeca4fb144c93e52bba182) (ReplayFast.packedGroup 6 0x44147b883490cb61d4a9cac51527290bde6a7853505ee185c6854b31870e0e1459842f785ee4e8c1a48750a73b45bc227426789d24e7413353e7857a4ef2861c36b21854abe1cd92aea7cb0fac2545373a76615ea627d37316ce2d641948b72862f313c6154139862e04e2941d28309f94f8e213844b089e13a41374c6d865e31b29f0c5a10d794f7e1678362a7bb18ac9edc6a10e6904e609c86818d020b3a8bdc38b22f54f660c78a28a7af166c35e50cda19a425a9ead0d7114d4f4e3559100a7a3086c73d4de381c2378a183c391060d4f3e84291d30e694f361ba888aa79720648b553c98962066a8e1cbdb06522f8a13dc8b30e2e470c13d53c786ce0eca9e2c36b0e514f0636a93c0a7871b5436f8614a7831b7c91851178b86445a9dfc4f5027d4ef6120836d0f054eee1b7872aa7731fcc3c182d504b93c663e687d10f061fec15d8f1905014ede84f86bc9a7f0dec69f430d857a0e049ab881d06194ed68609356a76700ac01381048e8f1d1c93b9278a7631b743aa51d983e6476283dc6ef232d32ee3418481059d126e270849a90171c3c405871082cb16ac65d41618d9641ea014c029003e033a006c165001a0582627c329189d4ebe0b789cea75b1a2c8dc53ab8dc61c3a445c51511154ea602380cea74f0b2419153a58c461cca9c6c32927194e8e66887398a2e1ce2027d161033e013c9d0c047031520560b7844484af095c40a539f8cf61bd29cec5ff23dd1ce631486a10e650bde28b87390e6e185c31482f6a73716e42bd53998a2e188c3f34f098a2e188c2138f08a72f1a8c38853958d461cca9c9c7591aa54cb63ab932ca72309041c182810f0607cc15d8d60a71f1d7c9964c33857a30ca9c6c3811fd11f0e36e87c2851316640f7428585120d04142538b82ee338425653898396296a9c3c66d0e1d4e160bb93838a5e465a9c0c59709514dfe29b9196a6fb1a9c388537b8cce035a933c38b24cd4de62db86fca6ef089c82f49e980b227a28bdc15b0a4a0c3c8bd819aa6eb165435b5373a6e6303c1978c32a6e70cac1968c10a6e31a9c2bd536f80560084067451b8eb2146a78ecec11cca042478e536d86d20972130c36904c14dae7968ed3021239e29b4c2f100aa0bba9b3c5270726066a9b2c3790d62145439d5363808e259292ec39324b94d86989804b05d94d7e32a91c8a6bb087c73053598a72040c213865d08c14d5e1c083ac84571b04979411b84560a9c08d45758aea15bc37c534b87a6444a994c1e705e5476e12691daa6270bb43d281ec8da31c7c36852db88f2144c1e984a282fb05f40bc802e86130e3429390b90612066a443c71d110d4b56027805105e5494e1bc86a524a544962899124a54b19442304841908212d293fc48109f949b61da916b86d20eca897c1c1038e0bba88ec461085a4472877c39f265140c62938393217e22cc81850df8cd233e23d2c2ed0b460bc20d1c1a30f493f76161839f0641211621384610c8e21127c2c2c324d90d1e18387d3068d3cee177859f25493c5e05f860904bd046e1158f170ee23c5c08d83790e6a18749a58905056619b495282c7244a170c3848ada9e47145c311873a9e2f3c5c1154f1983e60c8278bcf1706222b7a78bca7107220dcc56e87152696296c1b88241023606b4514818f060e1f343f9878323ca0aec56082ef0392096c12e80b90bfe113c788c2b301b93c3e1c383b284f70e24459880104f62032786c24104b53c263f3844b1dff014c8b04ef98dba0c8a778c5e70e21046e08d822a9ddf455c00d91609d274b6c3394e53887244ba721c513089535ce1b890df22d647922fdc537239107ee2e186f4823706b408d81fb120a35ca0fdc1fb14e21abc1b9934b0bf6090438c81070ee24bf406983b905662b7c51492d51582290c18380bf0fa21ec43fd81110502087410c8e9d1d4e3a4c7c24d738eba4d5c6b9411b8566046a0fdd34b14b5046e0d681fb072a046c1b982c305da060c670934e8bf70e3c1c88b3083f707ec188c39b0bf507ee08d81fb23da29c454b8a4303ea0c440c483bd2665283605a83628623046c1b982ed057607ec53891ed077a0c4454b8a4303ea4cca401c59b0b2a19ca188ca71152e290c0fa810700d6041400e80a515be28a41f883110d962b4a370ce531c86089472d431187120c1c3e7880315a6056c18841fb83f6046c9a592d514e22a5c52186e1041a16ec93f83bd1e751b860fa86e11e1a3bf474d8e2d044a061c78a8ef90cda0c0c78b8f1904b21c045e941fb835a041c9a5811b06e60ee40fd82c305da0534066802303064d3c0ae8322908b1184326857b2462168422541fb877217ec0fd43318c8a4c4a0fdc37302364b54083934b01a602e45388a97071207ec0898111108a007400d8021029a041410582ed0dc20d6416383311731211605c934b14e22a5c1c481fb0222044c08380d322c20334011802b0162082c3708b990d320cc2370c1f51e1a088c77e433180f60b443548331006e1b849ac8f211e1a089c2d78585082a28342ea46e18cda176c33390ef0af50cc603d82d11dfe3bf49ac88850e023c220fdc7ad217e28a41838ade823706b41dc85fb0236041c2d1934b03da007400d810505d6012c1dc82e501ba0dcc96a81fb0662083c2b8856f0d6a094c370836309ee13a425246e189ea139c2524331a696))))) (q (q (q (ReplayFast.packedGroup 6 0x246c25284a70d0e1acc34f83eb004244742bd85c30eaa0dfc1ea8b330a422ddc0cd8639193e4ffc63446398996264a1eacb6f04ca0cf41ea8638805b14d423084e509e610b467083f307ea0fc40d58b3925122dbc09581510842129c34f857b038e062c19882ed005a3db4343919512432484499941912493eae4308795066e287a7a7c0c7005d393616183a1063d0b16162916c9c8b14145234b47871e2d1a63bc123092931ae1628f4e986b159c9214b33962e4ffc599483b907611b2016c5350df206043aa802d06a64d425bbd0bf10322aa43a48b71870a0eca24ac7670a7612540db4b6f8a0a140c5624b3981ba129417584a2965748bc3184b0d803a006c08244958ca249ec1d3804f0ebe14d424a84612532111427984e510bb170c261816f094e1a7c37c4495809e2174586849525d6054c023876702062cac1bb82b896571d9c1768359108e0ae24e1c46308d2270a586c2e3009d278e4f18aef88ce314a575c9f708ce31da42ec04f0ca203fc0818e4524f60e9c3af819f02a20b8c04d93eb269e15e49fc42e382a20a62027c651009e14d4171812323911b862828501159d0b8e02782b5009e04ac17143dda5be412a171c6510a6a013c5868461085a10bc15482b104a619c41ee86e109f6108c3ac87670ebe246c079812905c650049fd86e727ea0ecc86b88210a42205c3c2854285c703cc9fa82e306622bbc5b78b7115d62ce45bb846310b92bbe37386bf14290cf637393ff0d7e28b2171c0c101e64fd429a871b12d22684171818b02ae3c0c131837f0ea90b8e0e0814d028e0b9c171802f06c60ff41bf833c92d3414c7339003044241524b1c963099a25a21eacb6f08c62dc219ed3f5067a0f5450f85210a82215c85f8aee92370e84a0b8077269d1e1655b846315850f7602782b50ca2013c1f883f50a6a1d643b3875f01420f743c2875524f639141a8834906fe19c4158891a867b0cf419d86e7143e1484131854110ae42fc41e883516562ef41b88c6a965712cc61a491b8842030448d93f10e920ecc40c90bf164a151c0ab8b2b0315246e132891b0dce4fa248dd3f512351d261b58ae087bb013c3288b0d07e614d4230842f085a1d7c3a4867105520f7261ac4b524ce11dc6184aef986a499c63443d58d7e26841ea43dd87ea391405083f1084203041ee86f9250e19ec96883ee87ab1afc1ea491b95de1afc5ba43dda69e0f740b4925907dd0f7601083dd24f118e6769908b211a40648448e790be216cc1108063006618e404149199232118c48d4e458a6a355c0ae83a10ea92cae23882ee961b048c02749ff8b3a0f9a4f2c35106920bd24d0cb17161a2bba443c14d00b51b8637091dc8dcf0da41b58a5e809f1d9c3af86510a6a14ec02791c90ce21b9a3e2c15b04c51ea6037804b01491d1e1cb819a8dcf06dc1d3927b253211147d085c3030e05bc78186f9084219ec06082f28dc331f444f42638a42098c0cd404f8ece14ec02781b68cff02fc511449580964baa241d287220d0f5619b8821102e2cac28e854086630cc41eb83d50436089c37043d7866208a410f86e087ab39141108faa86630cc41ea821704461b821ead005043239a2198cfc31f6608747264299833e062a09bc14d026d09be234846313410996132826f0436089c72c426f9c9608847d842659fc63a0c10c902682f306441bb90e304ca078499d4137828e4ac204ec37700a6015c942404f81fe040c328927b074e0644338866f0eb21d7c29a871b026e05e4156809d282e0a64027844f0f4e08fc24a92e6813b0ab438d8651074e49ec09b85c3013a106c1ea83d7220e0ab432883f124f603fc07c8103074e064429a826f27f20a642ba8579016a4ac4443823f05ce067c241426f874e1b9c13792ab047e0cc4956426f838208bc3d4934e813b113c8b0809d245505e6328927b0b86040c1d381910cde1d9c38d82b906ee438c0bc826f089e1e9c13a835904964654177426f83220ddc87180cb27de09ba0bcc1910e360e9c1bb90e30ca249ec33785350ebe0fc40bc83d507ae1d1c95893f9252a0b1433d8265282905e60c8837721c6113c9f180cb27dd04de2e180ff032214ec28c8641281e19fc20093f9090a04dc0bc934f0f8a062a4e1c9e513fe270ca0cc38327fd505e328853518fa0e8420086ed0ea950560a382f4a82716cc18d53f1a7e231a2a08c147029a0402a07c4bb0c8150361b4836b1271502e282931aa52b1d544439294a81311a463b529ba1c64a6c1b15407902e150a450c8a1280b0fc4919d2331409228629d88a0a7ff0dac94f931a964b2cac2638b24a7f70e141c193faa1af2bd49ff90d722d5500e29083851a1d500663284cd18a94ffe5908af523662cca586c32d16192176290885ca0ab400c82a8ec3208e414c81c85b30f3d2ba6574832d15f14ff61c7923aa7f70e0457c4af787061cc48b58af697ef11a42338bf6a7f30fc494a53f788ce2de2885c38922154fd628285030a02321a9f9c5210a3a2caa9f8c4c718c9486e290838524354b0e178867b25854fae0cf92b1058a4532961c7a52585002e9f590551e3e156400587ab11114fbe16292b0936f0da41b589b698eb11a42338c7498bb31ac5de91b318b94fb628e84b4a7d73c7c73381091d854fa65bb837116714dc6012801b02a91a5e34b9370a747145429a8d0b0e66) (ReplayFast.packedGroup 6 0x87478a902b2036404c0868a0082cb25a41109009201605947ff4969a00a4124790905b04fe04344e048a191420cc4135896913c63a0c10f8e5893c708a410e9026914309bc45049cf939e2dec2638b7c939f13342658b8c8f474d541fd824a8def1aa437b409d813a0fa237bc1e30b4d092e2bd824b26a5034629b91c907e6179c2308421085a3f0c35580d082c3002c016853b18d606b4027853723921e8c005853b005a1de43128671055a0a842308f8509ca48ac279899320aa273c198816107f64e7c8b941618dee2e5c5c88b81173e2da40b08b8a939f07040f08f6c914342348448f2d1cf24064835827f081e2d22423c51f1e611e8e02785372392002c016853b07e61184272842d085e06b41bb87790c4a0bd43aa80cf108d19862b3840083bf14dc355846101a305440d0400b801614dc027802d0a7603443558151034219a423041a189e6139425340d1835a14dc3bc93650d621454330846109e645fa005c66f009e14dc33491c90ce2002c8f689930ed24fd41de846109e600b406886870d321aa437f81a1054a4af48ee917303be325c3d18ca1099a132c56447a3a7ea1e8c26684cb08d2280a3d1caeb118e278a0efc0d312d21e8c0ef851f0a82216486288a108d22cda450caeb26362a7a0efc1df15751e8e8448e7904521e8a0efc46913f1068629b8461085e10b427c84f303220ae47c282530c7208fc863857b05d60b9417483ff03420d8a068c99327ea14dc230842f085a13e438686c11e06170c4e78eed06a20d241bf8fb305723e149b488a1042a077c068857b26aa2f1464b851f0e8222f445f88170f2a150c4cf8b3e992f2aec26684cb192d2f163d18bc5092a27e23d1d08d211241ac7698f2d1cf2406420787a2a3db14dc230842d07e610847e1c0c11f861a64354857b00420fba450c1910c72438c1d182b88017013c29b8669239219c423084e5085a14ec01683bd0ef248ac35791ed032e490c13b82a525e2002c554851f0f5e0e1c92c88a118ea232479852598f5e2324793400b81a61e4c55d800b24b2422473c8229173d496623483d4a4870ae47c28639047e431c7b6522b86f21cea8f6c42107e61d541f741a1805e068409f519da80e22f28b6cd9f0a8545668ac8856a1af147c8d14ca19576147c54f86e7194141561cf93ae96d7231c5b54fc385e63ecc0c189ce9f670d441a482ee9f0b355c702889e9edb0de4272842f0e7620a4175818a9e1f147c1c383691e61393628f8ca1870e3cc2027c669009d2b9e1c387bc93eb01c4573404f93ea1dd40278318993f14144c242e388d22aba027c2e3009d211e0e081c5108d31ae13281ad0ef10b1623e82c49237140c4bd4767881e41aa17dc1911f090996312936482f339e4844906b04ca327a027c9f50eea14ec0db89f50ed21dd463583770a76064408180ff009e109c31386e10ce20ab4670891b05f6008427387670895013e0cf81a501fe040c0c889f50eea31ac1bb804f0a7619c4156899315ce05e4198826f12360bec6d78cc71b9a327e207892682f303fc07c81c103c205e409b933525464efa63bc51f0a8531ae4fa87750ce20c6408182b90c72246a634c3b307060e1c5d24c6786d63c3a5f4c59f0c61280621c89f093f3280423189f8978b11a42338c5318f22fa45e2851f1e4d2dde2408c6a96870e0c8b54b3f92ee25bc4c38b3986d23c3a59bc97b08c625e2599c5c724612b9e8f6815d21cd27d64fa877106f21c6429d81b703220bea4fac02d0a760ef43bc49c382ee4d3a4cfc46908ce2aba137c26f27ee267a4c9c86307ce1e042d082f292bb166c8ce863092af16542cc82ee87ab0f544fa49438b2e0fb249cc5050a02319a490d0c122d523261b48a5c809f013c15282b30bd614ec4648d57047e07040db891b826e0a62464c1b705860a646b081c3026d231e1c393fe90bb0e049ff484ba1fa1c9a3d7c5030a022af204ec05901391e4e65084c719391d5601082f586f2488c39d404f8eaa0a846708377009e0bd43b486e10eea19c4039853b08421d9e0db80f905324a8c0a38137225a0bbc19886871241117659b8b43167e4cfc573404f85ea19c41f8845d08b214ec3aa837705422c340c8804f08411d5617a87750a764a5c15c42f58ce219bc1f98073005a14ec17a44958a3e36da17ac3bd036e1de437d8191034a040c07c837921c60ae409b8179092a4a6c951824b24460bd224ac37921c610841bc8053013a09d4125922285f706dc0d2829921c604da079c5170895013e3b485e7003e48ac02b80590a320bb41ad82c7268500b601682b50a6a1944079804f0ece1d7c29d846109e613940db83a724f64a6442e844481e700b4027866f056a0ab407984270a26390c22883e122c103ce01682a5055a0ad402787590ece1d7c0798755109608dc118807b16de036438d853b036e067c0c483a71916026472682f325621a1c8718365092a0bec08a88c885f71eb43d787b10f261fe4862881f10b61c9c2a1894312ba24e44ab84db09ba0bea24acb6f138612544634755805a0ad402787670a760b8c0db46398382070c11f40f3805a0ad4079449588ce23ca1eac46313f903ce02787670a7606dc0cf80a3246900b602787590ece1d7c24a8c770cde19c4328853523920aa4158802d01e6118427284f3167233842168b6f020e1cf4094812b02a2)) (q (ReplayFast.packedGroup 6 0xfb41f58513134a0624864445b8e06415c6d68da918d2116c3cc841320a1116e3818dad18d236a422d8799996e39b222dc703194201ec6348da91b5a17842db841923560fb48a0845b20a20434792807318e6100222dc7031b5a31a403d8ca123561f6480690510e0616dc2f08c691942106403d91ab22824c1c21983ed1b5236b43cc84490886419424e84bf080201cc22d8f2520ce16cc2f8827f107618f23cccc690bc21064381807b19423e4c8d583ed0b6e450498384970a2601846d48dad1d921f9c0198441010a12fc3cc840123ce01cc22d8f251fca419a650cc6908323c0a63dc26b01b931a6381904520ae1c048348c7b1cda43ac41887a1007231a48288ca11f2601840448085042a04340878f251d92356480682191f9209ac7a64ca18bce3c0a63dcc690e061c0482b8c7b208a41a48288ca1095e2692650c58d0cda419421c8c5898d31c0c634455b8d26156c7c14c9fa266075264bc3870a4648146334c959f320bfc80b4c7f9e0647747d382ff205131ee995906898d3415c634904498d7147c8ce91a298d310148284c63842e395a3c4c5210a861e2485c4c5d89d6153262cd0f5099d2fbe1c68be78a3e45b21e8c5130945075e0eb83d097bb01b41074bc5a0ca3fdc10b9032973f227c37191dc972f415c7f582231d112e36266909296eb0dd439a4b458a1a4322599c7751de12c9628f836b0a86215c42c88b3218a468c3938b198d824cda589c2c322012c2e3b691ee95eb188c4b44617884e14e40c887192746035c6be86290c2e196c94142f78eae0bda574c3750ee24bf24e7c76d279926861b38972923714044be8c9f1236188c4c189698ed24e52038c0712471258e1c8849492670dec9ee4919824e4d8a0b3c14902cd245e282928e914303ec8ed46598cb24c22443c03701d91e161b690d48efb2afc2638abc89f70e345ee445d8a3e45642a04365870e0e0c1c08be6867b070c59942eb9ce2101c741425185de27cc17641e786e21c9a005c669001505e60a886ab256a4c42072c3490645002e005812300160ac415482b50ce219bc0bc87690eea00b424d845d093603a46b58ce101ca0ff49c58b770c9e0fc4216842f1326094c0f381ab075209420f3d35500421e140f342518c9e10bc27d8aeb15ea4a6c0e08365066224ac491891f1266249449a89171f9e46ca0f3c52f0042221c0f3911c81cb126c0748d6b05d606ac5a886e119c203940c18251064a4d3c1fa86c106fe0cf448c877d0dce0ecc40c881b116643143a08729158e1824530477d8efa22dc42c87410a86318c2318c588efb43145508755a366294219ec5411b6e21843ca8aad0dce45ac63440e58dc2062c19e81570eaa1b84386877d0d0e1aa41a4837f01ca24649ff88a103361f34862872706e22942128c14d03060c949a785c3069210041288420867b062c0ab833d0eab1bfc78182f301ba108219ec70d0efa1a1c1bf833d04c6287a175c49b01d235ac3708ce10356258c3aa801b07fe0fd403b89cf03160cc417581ed0e1a15ac37e4755893603a46b5875512d210841f983ef0ad61aa437e870c92d3273c2008f530661258e5a8854110ae216443090bf116643143ca89691f56258c57486e7168631a24b4c9690dce1afa4b4ca8d24ce31724b1cb131616425c58c4919923231fc2638c7a9233132c2668c948f27078417647858a5e4d545bb911d15ea1aa496a4755803e05349644179801600b429d8b8d0ef219bc33882b505520ac40bc851708bb04a43f341798a761de437d845d0f0a05dc0d593650246126c32789a10f5e33841fd83f1245610b41bf832513261abc91187550d8207b44b1817912320cc42908db712691e1622e853b0ef206ac161936506f2048c24d8ce124561abc34e80e50f0a0bb40c183250b861bca3c2c7af16a20b0c17581ed0316006c0ab91e906fe25a43c2879288bb14ec3bc86fb08b926861bc849b0c9e0fec27d842d21c60bd222ed36506f2048c0d5849b075248ac357869d08ba14bc327911d09f6438a22ecd570f5e117407289cf066207b4175801f00364b22072c3f324be10840728b9688bb2d442a088610f2a2d144d08b9f164a11741c7916b16e92d164308795066e2d125cfcb451bea2a625cbc47105d92dde0a38b76971b06c40054b518a3e148428e8b2c969b16841f74b4981c24ff25a2ca8d155a2a9499f8a1e967f2f745fa933f17dd2cde07091fc964b2d345a8933f16892bd632783fd1f452bae2778a0389f21182500c53b055e06da128c0c104a127e603b840093c7008c00d80cc8f272c943c993f307261d1e3a385429383171c2bd49698a82098c4308b170f2a45ac57a400b801614ec2a8492d975e4cfc5de48a19626131c58847a3870a45aa072c1c701c909461f784710ad61c3417782c30df9077e02983ea82c3193c20040e586b20b1c9a840d1844e086480d404f84a217f2005c66902c2013c29b91c9001603443378671055a0a840ef8f8513261bdc45080e5139e1e8c0b2c927099a24b2072c04f001614dc8e4816101a219c415682a11f0a19bc0ef89931142118421781970662070413581e11052062c0a382eb005e0174072816512d208a410e8413203503964f189c1043e395c70e8e5501ca38b24e0ce7b1c4a396c7468e33021609fc4e049e39cca39a47318e2f01ca387a4b4c1650452) (ReplayFast.packedGroup 6 0x476028826b023a4552044c2370b5e085438e871b011221b4867808d2412336417c87d8811308dc13e8cca80bf000c0998035042a070402f8d6f00c6022444b84151b5d022638e871b1b7e134c26185c31e0615f437e840305f2080202fc215081e017c881886f0bad017e10a813300be103c2c181dd230621d4307808883bb0854099805f0bca02266c190eb1aed017e20785830072085438f871d0e32168c36785ad0baa21bc43688752206433c8c191b1079a44d424384330d7a07740ec86311afe154c044808b19ce017c08391551a051b3e2d1840f0b061c7c27c871d06c213bc27381c10af6445c2d485d510ea460c6c285e580c63282269c71f09f20d8427784e7222e36fa22ac8750bad000e2d2823702661c7c27c836109de139c0e08003197a445c66c830119be1edc2d48237042a0ab43378fcb19a60b447588ee910e5000e22a81330b4a1c7c27c836109de139c0e09117000609b47e5866f05a236244428e1a800735fc0018de500c6105c44b4455842a04cc01a87b70b7e13bc2d281c109ce1c7c27c8361222e01dc2bf85a909a611542e88d811aee21b443a85f1082e21fc8c18f3d0116339c0838d75021a340c0cf91cb22ad134e2bf87b70b5236147088deb00c6105c8d084d310ea09fc8c18d131e7a022c67f810704d602bc8da4455a31244d2099c035046e08546608d6d0bca363c3db85bf1b4616e46ce807700b20704367886d10ea433c8c180c91a0a365c20b84551a4204cc01780af1e7a33aa367c7b70b72367463485d31b4219bc6d645e58e3e1c740e085e51b3a16649cd45e59ada070401a82371982018c2f28da70b6a08542078cdb2045179610a871f09f21c741b084ef09ce1c6c78184c30b86445c20186fd0de615f42f282f90402367201ac237042a08e401a8cc11ada367403185af0d9e369c65a8c7f1b1e32dc8114cdb80c632de43a9183194132d62078d8f18ff170c3db46cf846e00d46608d6d00c634d411c8d9d042a462c3f590cf230621b43678c6922fa369491391ff1a411b3e11c80351b3a085411b8cc104da36843678c69882e365a367c57f1ada3f6469a4553806615fc91e4333887e0f3201ac239042a00d42a983331af6018c89a87eb23061b3c6da8039129b31a404446cf842a08e46bd91350fd6460c36782391af6018c10a826b19ee00cc041810f1b990cce01a8553042a0ab419985d7082a103c6ba8daf0d9f1b3c7e5433390da21cc43a90cf227a460c89a8d3300c20c0c1998ca105a23f2c6b748519b021fa63348d888d9f0b444424553847208dc6678cbd196a08548c590cf10da1fa442883010b5e08dc2e885530d9e12c46654035847208dc10a8035199e32f465a8cd90b5e1f8c2e190cf0f6e21b4661904d199500d638f84f906c213bc27381c1006a35ec6998d8500c2170c88b87b70b4635bc6c18ca11aee31fc3cd403580c625342d485c31bfa35143f187eb219e460c4368035082e37aa650c40f23192536031871f0e3a07043db857b0afa168c4a68ca10b5e018c45a85d51a6e350c69d8c7f10dd32864a68db51bf600e4044879b1bc231fe88190ea929b25346da8c69881a37824a6c417081e36ca01acf3d011245a467f80351c2a09ac9138d2e92470c041858d34900f1b2c6d38d8505fe3512402c8051b66101c6e44805881610446d747d98b86130c37e47b78e3e1c740e085a50af51e662c3848d08720f2a239c4390b123ee423946758b422d122c6c48d0b1a1a4a307c5af0ba91646380915e8ab717c412c860e89a716bc2694557870a1484798445b86f214448d341d7884e44da0a0c59103ad0106097804102821edc33a90cf0fbe155c0ea411f8e06047c22d823d0f31116e08f87031246116c2ad82332051156e2ad84031e061f6411a8d87196d1f662098e6123561f622adc2332049116e491811f0e021c0c2ad845b100a376c6f78d67082608ec66d48058e061c04491855b08b6047c40282391fd5201638187011246156c22d811f100a104c11c80ec900b248c65b87030e02156c22d811f047239422add0af2142385c2098cb71d31116e22d87031246100c7818c6905fe047c10a85e105b2163c4a683ed090e0ccc4038805111a433c2ad4c699f4a3e9c6a38413196e39024a6c031101d248e201845b0bc21c042db8703069e1c7438f8df31c3237742bd84130382070c8978cdf1ad236244d28f0305b21b8c6a482ff128d221e02b84bf809a062a08fc11f097e015c0268403249920ee999821d042e394225fc11f004217842db87030f32269436a84bf239a092c88e857b024219b432c8b0d035a0ae20b2c49116ad047e381811f02ca1e663cc8e771d12101474047998f32104c20690728f3341f4204909282cb1c0c38085e108b6047c20183ed07d6144c0b28e89215e37cc3ec8f0320523e9c10e82ff0cda1f9c63d8feb006e203a0b2c403023e059420985e107da0fac289845b0e021c0c3368ddd21421f9c78187d918f64b3c812888701da087440741658bc20fb41f5851308b61c043818e9919be1f647818e611c8201a417f866d0cce1f9c74b8c7b0b66394416c82170666407c904411f8f32178422d87010e0626943ee86d50dc612fc08f8189036606c42548165239a44720b2c1c105e6313c470840302ca31fc19584cd12990596491816518fd1e662f084030e02))) (q (q (ReplayFast.packedGroup 6 0x21bc01985cf0b5e07746bf41458e3e1c740e08db91b76167c8dd4089845e02241368db8811316ac01f80330002160c2e7886f22063f6c0a2821301120ccc7058580828b000427c84ef09ce13d42e64089806616ac01f85830b9e21bc8818fa9091a0f2c0c485b480a3001c117826d1bed001e01f80330e3e1c740e08051000e02246da8df90b7e15ec2d18dfb1bc21e6441687bb030e062469e8d271b3a0b6c0a24089811236ec0e0871d0e3e16fc2bd85a31b7a00cc00084e709ea36cc25190e11ade363c10f886b1a6e06146c7834f06b6348c3d282db02c90226037800101123384103c8a903db0a4457541dd8002209a044c033011236040c38d4110d6368a044c03f087215fc3f481c10e3a1c7c2df857b0b4608bc00085af0112087c334871117150226019911900660f2c6cb848d03b9001e028803f045e00cc000871f0e3a07046678cd5198615fc2df83bf087215ec2d18cd7040e32bc0f68c3f10de21b4881888d221a0f2c00380890abe209c65e826b22de0b443488cc1043e24720f6c1ed199d09ce2108b78840f15fc7ed910310de173c0f6c5af104e32f2028c03f006600040288ccf198616ac0f68caf0f3e3f6c41588390bca32cc13e846b197907b6319822f023a2baa028c2730b5615fc01f85f1045e00cc0008051195621bc436887110f621fc41c81ed040e341c08e8ced087a471c12a8dc30c7a09dc1de82b8840f18f413b827f19c235ba0f6c127024233b42f28d0680a300cc0f685a304e616ac18d8033007e081c02884390afe08bc43d9103238e3f6c12a860b19f901460288798840f00fc21c85ab0afe00cc6f482070796440c18d420788720efc2d5857f0be200cc655886f22060224003910c83db09cc025800103da09ac025800103da09542bf803f006616a4676843d1956081c8e345a9809600040f682550b5615fc01f80330872471c43d831b90de30fa139c04b007e17c401980011b6a162421c827303da346c12a87d919ed09ce2d18dfb007e36d421c8589009618cc2ff822f0066000427384f51bc2128c2468799105620b4339887d1122471c12a81e905a21a4c38d848d19121c646438677190a1dd462d8c9718b107760008d8f1b2e36941098e0b1a410146881886f195500fe117803f04da374201fc0511b5e07ec6e68583006607746e9803f1955077602881c10e3a1c7c2df857b03c607ec6e68d9310be09cc6ea8daf006600042eb886f10ea440c8c18fa91a4a0c6c2d785ad1aea375c8fd8d3903ba0624663431b9baa36bc8818dcd0b060efc273871909ea3724251919b091a001c1e58b9316ae18049d6403f90de440c01f826b19e109ce0fd8dcd1b5e000438f871d0382168c70581330af634942d48d751b26087c18d8dc880a336bc0fd8dcd0b0608bc0198001069e0d6c0e0805119e209cc6e8803f220621bc44b8dd50b46382c842813326c235d42e98cc6912f36bc2c1803f220621bc3438d931956374c44b885f8452087c66390e11ae909ce38f871917d101460fd8dcd000201440f685a304e63744117885f112d24764948b3b123a180486549298c06182449490ca912f37546d784e70e3213d46e484a3091a2e1c59e86091725217e6c982290c16331a3ecd0ff007d1b3e117826c8c1f09ac305c12701a5179621e810b08d909b638f87190b3e09b431845d1a21a37222e6cde504e633ca199c0011c0e09cc67e403f807e0cca2dac001087210ec2c0cd2b04e6338a226cb8316f61a3c5aa422f800213e4273844d04e6112a100c2b101b900ce201800109f2139c1008033045e1ea42c08125024e114443188048b0307ec2c04033840207ec20180330b0336d42a9c863000213e4273827918f61142019c2010806105420b80330aa608a41108db3038216940998d6c8aa736cc3db85bf1bce1edc2d480010aa63ac413c8de48aa7218c219800101ba0954437887b238e000413c8dd080670804201871f09f20d8427784e7038215f42e68133222e35d46d9800106ae0d6c4f487a700661aac1908d971bd6134e1808b6884fb087c660422f83f600d466742018402101c2058dc8840307ec6e684051bc107ee0e08599000507760308ca083b700e488641338e3e1c744e0408990f649043054001845e0002033c5051649017e38e871b03f500d66638411199500ce2c08dd4800300d4099800100be08e46bd8067011237f41008059006607740ed8d26806708546fe91350fd6460c27c84e704da09ac67b803304fa1144431427d88064662100c0891b6a00e410a8dfd226a1fac8c1806312990776913870c83b7217c4428dfb05a24852044c4ef01120704273871f09f20d8488b40898ace168c2d28db500c6085438e871b1e06130c20186fd05f2022490485b31bf219a426a4089807245e2033c23900be00040998035042a1c7c38e871b0382019c3db8db5077e15ec2be859f0b46076c6fb8dfb0112130c37940899af606ec1ab871906b60c846fe85b5060244d433b8eab18a22ed4301856480cf170c00082391af6017c099803509f213bc1ab835b064237f418082a5056a37fc3348dcd1bf22f944ef827f021e343467b819f19f1017e00082370472333a001c71f0e3a4e6a000c133006a08dc10a800300be32f466185af0b0602240008067196617442d7886f220608dc6638237042a1e7c85d8caf0866) (ReplayFast.packedGroup 6 0xd3c1ad83bd030e062437d85b705da1bfc11a8b54860300042dd83011aa116ee0008225043e35322dbc71b170a0d5c1ad831f16be13bc27a84c5100e2df22d6c71d09ce1c6427a86b70d72168425244d38dfe1ae48ae84a4881f17446f243358312347a180c225043635b2020c0270ce2010216dcd9705b237a2149c70526e908d600082351aa2359416d8d1c846b34b416c82dd1a4107b62dd8235265d06160c282ff060636120c2cd3b1a321e3469b40418082333c0f68041030a35ec000823f1b3a357c667822306ae0d6c4138dfd1e0634f418f8fd2830b00046af8ccf006e367411181c3030a34f414980890f36440c878863f1b9a37ec09980011abe16842cd8db51ca637da149cccf03db37342098de0830b070c6678f03026637840c284131b9906166ce8de10002357c1a7835b030a36d42d082ef1bf61c3416c8c18830b00046af82230f1a060c69340418002357c6ce8189030e349c69e82d70082032611890e100bd01066bd82170081020e87b83ae80c34ef440d4035806a105420b8dc880bf07b4670405d89ce13d42ec4027800235a46d6818519be088c013805d00be37fc2c280831e0637cc6a4841700c2022445a91831b1221d48a985d50b560a4c709408380be386c387805f00ba061404191dd011b0a946ab40839b5a00046b48cdf0446362411f84d280bf36b40008d69030a337c111834f06b637cc02f8e1b01063864177870b05b219dc4a78885019236246e185970265020e2ca800300be386c0c28cdf1b5a37cc02e80011ad2070c6c48301110a255416b840d1a6227cc6e1405f80ba36b40008d690e3e1c741a7835b0b6e16b42f08701023e15ec70c82ef05b2252a02ec18519be017c6ff805d038604cc0008d691b5a00dc11182f9101e38642d08dc3081e227c25783570e321c6c1ad81771a920c8c04486e30f3a37cc6418c81227a210c19a84d10a0a231a02fc05d038604cc6d680011ad2061466f8223006e16542cb8e191b8618fc3ef882f21d637ca02ec35706b60c84781831e804f0d5c1ad802700f201dc18f402780f201740138dad0e3e13e41b084ef09ce36240418e1b00ee017c88b8d491be6178438885a105fe37fc49f8dc2810736b40008d69030a337c11180371b12017404687eb2306020c0398d17021a37722d6c71d0e364d1a251c2d7146911362b386f2830b36b400087d9089a4d246ff81851c3616b425141859bba1c7c38e81851b12070c48c90e10b8a15ec68087bb1c2616742d5879f1b8506160008d690b0a16bc2ea886f10da43c48678f810fc634c40c28d48894700046b485850baa21bc8788f81031234c2226c7d91b5a00046b4871f0e3a0d3c273871906b613d411e87e91b12085c49388271c3616dc2bd859512ae165c70c84a30899209e1ab835b0d820c8487947e9923219b43dd47d99bba1f646e184051be51f666ee87d9047a13e4273804d083e1f74336812708a11f666ff84111be51eee7078ddd000235a41af84f9069e139c2288d0104ea10f412c8bc28f6f1cc486083068f670d641a682ec84bf072c12f47ab81863d3a3d0c7a10f563b4c21c8ecc8f5710f421f906a8f43422c76f843b20ed1e664308795142a09f450f478386ce3c9a2dfc3870a3e14142df410f8b06043a3adc51f04d51d1e3b68d5c8e5b14140f346cfa64e0864113902e8d2308a41128e508c1f1dd42f3870e868f063c38b8393068d182e7408219204917963c787288ba70e0c1d945cd86f246922dfc36b1e4d16d61948367276a499a2d4c25327bd167e282836b0d7d163e3ac86c88b1b0e9c9094589a17e499a1cbc3970a7d16061c78de28aff0e7c930455f8d56498a2a9c37b0c4a1cd2246c37b21d911ae3b88854879f0dcc8c943cb85860e8477c438b86d6463a199c36f0f6644a218ec38709290c6e42c90c5225109f6197833684e70cb49ab426d87424cc2135c4670a8508be11d81ee84271444296875b0a99081e35e871083f722243d580e683bb14440edc5290a9905960c38f9a828301140a041618a420e2c3a34145837a06fc3c1411d8cf6480c18e86f90dfa1bfc60a410f9fb6101c88c40c98b1e011464f858c8113018401b9246810f1ac458940518dfe166c396915e807f12948b284a6806701141e740078b864652000c0010f6e0fcc2a940018002001c6708079040d001e02881fb000e00fc01980891b6a35ec01c85890872018c1e688310f420324043821d1b3903260fd8007007e08bc086810f1a1a047467b408980a2001c01f822f006602246b782210ba621b48678145087a33b408e8d07019236ec3348dc2828b07ec003807b045e00cc0008272811300fc02880070066076c881886f0ba602241148d6c811300cc0038051007e076c881886f0ba6408c2d5885080a307ec003803f045e00cc38f871d038201443678db91bee00e421d8cfb0112380c2df857b0b46381c0a28d7f0b5e0884031811d1a220434043918310ea45a20a2c6cf0112077470140898d9e02246bf800119c218cc0f640898d9e00fc0288db9087633ec0fd8df7000e00e4117803304423e2408e8d1080a3001c03d81fb084207ec003822f0066000427c8b7904da37dc1108d7f19c2171c03c88a905220582003c1fb045e001c028808904da334a044c6cf011233ec117860e811302240a286cf1c06160c01f8fdb2206)) (q (ReplayFast.packedGroup 6 0x249448f892b126a0da42818846905b0e1c1c18944905714b43a947139216116c389439983221c641cc4805865a0ec23f4c3a70db63e8422f927a8fc314b43f047d98eca354a256c52d24150c3e402890512161c4c48784ad11c21fa418788f90a120e041b581c703824ffc1d9868710360bbc862837711a61f648d9852911e6209e3b98e00900b243c25688e112161fa418788f90a121b041c0836b03824ffc1d986870d1e206446e88b31f66435c9918912861f1b041c0836b03824c4438988dd120a0ca415e83af103222cc40090d7061e244c36d88ff02b64c9446547e9921612b4470890f03821fa49888805100f1a1c97748058e26241428288dd0fef0ca41b592750e4d1fa63f489130fee243c47c850906011fde485870b12161fdc3b989048fef242c48787e9122623e497988ed099a16fa3f4c90b0fd21a1c3af870a8fd3243c47c8509095a238442e890e895b12b448547e18eca3802256c90f038612b447f81c71ac2232c292836b0fc2055c1c292bb03351f860e181c7063e0c941d086c1192e244a3efc79518cd1f6647f890f11a6503447083810fb2233c19683af1032206c48588b3218a425c8d9891311e614b43b08e008fb323841c0890f11f21424a06890b253e243c46981e70d0e17a43b987108f77022440c47b58a0a15023cfc51f0e851e7628293fe8f1f101c7c3478d86563f221ccc39906ea438a130c8ad11621fdc3ca826106820eba379c52b0de51c4e32b890f036a1c4c473472386520cda389c8dd0e2606bc46547138ee60dbc0e183850e26244c2938c67103242fc45993670e82055c360832511c20ca4185900c8e270e143b9822f11c20ca41d68819217e499c90788fe8e0b009c0eb46f38ee61532375c50d0a991b6646980bf11e51ade010802b019a34fc9b7465b86560cbc4a846578ed601fa256c177095918fe6d690e28bdb19bc97045e586920c7a2ecc6d90da648944b445d78c22175c3a984e109da44141a685fc8baf0d241a9910509ca17f203ed27900f90b6637582d88ba31ac47a845c9817e2982067c0230036033a2ddc55f10c64c422dbc7150a12204a2c2c38525762cda27cc4cb08d21512277c503070a133e304834e88ab165488344518f6a0452045c51d0115103e37586e50af50f3629584c509c615321abc521166d0d3e1b592a085fb147c280878f225107ee0fd863c85b717b43dc42d98a621d3203fc51123c5018e32d8d28806f00dc10c806300fe482214ec5351ee5095e04d8093005d08d639b84e109d21d448718cd0845f1b747fc41d5a13e18ec35e4185889e3f2c0764133911625a41a583490fc21d3c325922481930dac5b8408b8a021502044c527072642fc459925d0e860364319914a80f30d6c38c834f00020bb435e405f8a6a10b432b846080bb14c436d874c808b0134037841b0802447c63983ea8083012c11740358a0a147c2f24033809a0fa2013c027042a00cc02e80410b9200d40228b9f0e1901160e185a1026500d601a8ab680730574191820a804f00cc02e81c30266168401a804100020d6c1a782ef0b92009c3868c19046a13d444f84ef03061312013c041006601740e181330b4200041ad834f05de227c01c8035004e13bc38c871b09ea1b04781804516aa306c60c8c1d0dc6355c776829d160a2ea486e90b1114a03648d9935f182d0116781889f038604cc2d080450bae21d48c1805f1a860b6469a405f846a017c03c82d90312335a03cc2350312330202fc0372381011600084af0e3235446b28045099e212422a40458d1e32043718c41077a0ca462b4039808200046ad8d97044a32a4019803500ba070c2e4834f0e261c6438d835b0266227c2ce85a11bca0bbc6f482db183a2d5460d8c190e461c3437186c11e06355c6058d3b1dda0a741c682fd160a2ea412b90b8806700d402e81c3008200040198d5b1b2e36cc09980390f3621bc0228f031a7602240c240458002356c6cb82250b0a49246f540398002356c0228d97044a161488190f103aa0b6c2cd840e806700d402e8041000200cc6aa80011aa2227c25781c3026615f40648cb9045200e42eb886f10e621d4881884323060f34268808b08ce03b2019c05d006a010401381c30266032422882250b92175c4378875220643c48c180c9038604cc2be8079113e171c000866f0cd2169c02f82a5222200cc661808902ee34da019c3570e320d6c022803303aa121c16892570d7111462be8d8f19820114113866f0cd236846c98da3087216ac7c341858192332a01ac04100ba032401a405d8082017401a8184866b439485c43018d0e231a0c2c0410b92000402e823f060228ea02ec041004e000427c84e70cde16dc15682b50ba216ec2ea845100ba33940768d63087a2aba02ec0270cde16dc15682b50b7601042e881890baa19a419a85af060216145b2886f21e2139c27c866f08a2026427384f500020d6c1a782ed06ae1c6402e81871d420c7c54781d5124608d426981851b4d17560239160866b00046b68d4d1afe3604655886f21e23e0419a45bb8b76009a2e8c805009a0ad4156866f09f2139c2dd818900ba458422845bb89de19a450145b7804e01041808001069e13bc1ab835b0b6e20141de812b009a4bac0c3818903520bb40db87730b5a08d45ad45b7804e010418085b70ee62e022dbc3010002) (q (ReplayFast.packedGroup 6 0x4b6c23c83d32452060c0c48151098a164421044d186d61c540c783c30782204c26885629253149449449378ec2243249ac4b1192d158e1c285630aba22dc3e6881b2172066c8e79236896b12d4494492f8142062a494c3f1120123162158896907f1c541e183c10fbf1f7c26f47bb8a5a1d842a644b5921a14940c784b5107e2444285892b11ea24a43dd8c66907f0f0c1e088130e2a244225ac1b5036614941e187cd103620fc93384b50d8224bc4ac88c512a62cdc49d8f4b18ce256a497c81b122208bc4958c67122924ae0da88e89253245447a836b0366230c2c290c311b2036432e914a924f170c0224037861600da492c535262d1e9616187a5116a439a465c69f0af506a646581a881070e1c38b824106d2020a491d05f1d220874817491fa8123232418c83114352476285875a92330f041e188129227179c210490f80e62262485cfb3269d24166148c990d1e328a47fc5030eb523e647c8e6704323f0247cc217043a392a44dc12125d521261b58e4c89a31344424889a8d47166c2fa857a804300843514133804204ca2ecc0210bb109d6010827480fb008403e42578042095a031c02100c5103e010840e8f5700843d540078042001a30bc0210c2d000e01080028497008412542f580420bd209bc021026d23ce010941085ef008417b469780421a5a0bec02102f920a6010882891db00849e048e780424f0a422c0211089238601093348c73008431c48dd8042473246bc0212681234e010934c8203008408048cf80424ac2465c02125510aae01082aa91830084668461580421852324c0210c9122d601092109153008492a48978042445242fc021244920ee01092308d9f008491146b780423dc2305c021187515ee010857a805f008401743a5874a0e8410645798bce0fb22bbd27d09e64d2a2b9c517274913c61b38e4c877b00b46a9430f8ce24dea13fc35509e21d4a0e1cec920a210f483241c1907640347e482191cd9035624d85cc819b085c817402ba0be403410d8fc88043008409480cc804300842bb88970d9e03340e181c1025615cc18787e70cce126a010c02b019a0ac401080d50aee225c36780cd0552070c01081c1025615cc18786670d6e450413f83bd115115de066812b0ce2070444b81c3066109fe0e181c11e163eec2bb827f12810ef6066812b038615cc09482b10552041c305885f077a15e449b485f8432104c819885f202d22a60e181c120523fac10c8e88912f033415a88ce8d9f048c06646b78386070481a8ffb04323a5a31fc3712366182485a45799c52096474a457781da3acc21e8ff68ae7070c0e0866f0cda0c3e36793271f7608847f940cd861e0a9c066456d8a52209a1dec1c303824c9c7308e350cce09fc74b43bb88ce3cca187c8c111ae0c3c2bc856d0aee15cc9b980cd077a0ee41dd863f01c2232a31fcd151a2e438a187c19103860c3c06683b9077618fc8718d890d6e085c15988ce819b0334473430f819a0ef447340cd819a0c3a448c65125fd223e290858490e322cc85f852710e2066a31fc3bd07720eec31f488d8a0a42dc8944889a0824174203904e90570e9441548858a0a0d3a439d0bf11664d9c438d1872171033606688c0893b0a9c154886d22ed0f9606e805580aa12a20c6c49d07ca0632436c50d0de521ae3b58f7a8ef704bc032877a8b330b248f8404180823f1c2cc81c1134a16e420e85ef26aa092a42fc4391fe2394a42ec56707d5214643e888e908f1b5c16583228d471454351876912d2187430887370e0e0d2c2ed8fbf0af511ee23d81d68fb717849be458b8e16047c388455b887a162c0e987db0ab520c65169129144920be40c8c668fbb14c43ee45d98ebe4b7436e86450c961a5c38541338eae17643518132861b0d9c186482d87124b1a03cc71d00f117160c890d8823b171408e47dd82ee41ea0edc50d03b51c4e28691e28baf1d642eb45958a1a42b2043c379010d16462ca859086bb0d4c1ae422f8ec208ba020c5990081186e30d92768db300046a846b7800235a232dc36d277106661c4819884f70e2413d430d86520c3231cc52f223902764ff809c84974734125439986e247921afc0bf243d0d761af835c85571d7c65f427598e606540c983fd0f5600bc1f09108838f1d5c44541c587361d8c90941a7870a2d1a066c713020e1c64066837b034e438c92d83bd0556071a0d3c3b90db2069c0d280cd06f6041c0e281c10c4a09d435b8669020e47249b742a381c2500a0e3c267119d03360838021005603349cc81070e320a8c0e3837507320ee487182a7276632b20e3c6d90cb614e41d381c7054618e43ac86670ea51b66389912a8cb7071c3ee82a511e6234c32d836911cd196e23388e70a0620b44238912838f1f7438981070e320ae40db81910746146c87183790db223cc233882f0386071c6b0865b1d8120be492882f070e24d23eec71312090a8e0c487dd00f61c4c41886d90546045c428896708d2028c4af485188ce11940518960854723cc46e87b1103e1c4c469885105462412428c1070386071c0db88e71ac24e3447042a387320a8c46588d7108714847cf47dd820e1b6446781891062061c38c87dd077a0dd41dc826721c51f760e18021038e070415c915b0cb63ad4753821b0fba3b1232dc65b12920cb44a34831838e07048ef482f925e) (ReplayFast.packedGroup 6 0x1dea362c0090d891e2e004878a802b002400a484d80122132427c009109d238e00491b88acb00242b248e18012432a3c3c0090f0d1dfe004877e91bf2afc4348a58849309240be48d9944e1edc56c48d7a28a4644887439984820e62468c6990d522372466c3a111871d94970476181d211f4080465b8ec2305226cd0c50e2a4f1439284d90cb522e62818f0e911f4c9456a4851857a442a32ec85710b222cc86287430e5218cc32e4693a38e214434945638ac61c9a432c00906e20e4c28285430f7a215c42c88b3218a42e40f387290cee16c42c3860310c921d606c889090df1d7c2fa484186d6223a417c393031e1c5c18380e1048242c43608f18860b0c14140478d83961e323a8c5350ea21b4c46b479b87063cc231dc6250a6e1c640c888770a2e4e6421380f3213e168431d80cb04960fcc1f646ef8bce22622facfaf0ca21b4c6a786150496178433945498d0e1522184c3930e2e063c85f88b3061220322e7c1e9210a0f922d2c759091915762d083e68aab1aac96d43cf8bb6217a1cdc6ab079d0a761cd829d0fb6235a268c2cb249d12d69aa8d5d0d4a217c20dc6df0e1508d638c92531aba0de435284e309c21874308823511820d44342874d0c96217a1ecc55f26221aac2d2870b1de21c4446085bb0bd2191430d80dc8787008430e861107831b7c36a857a877f02e42ff87e686771c640c884270e724e6428b862325fa13f4225834908fe120402988dd11c10a3e05c939884eb109c7c8426b8e361d4c13f83490c1613f4115c5f52209050e32285d6810b1bbc8fc401787be0f840318947239100462898944801312d4483894d051e243400488ef004e132c266890111f614bc9078479122a147c00888c30356233486e827510ae23d4231854280232434147800911de132c480920f122a133447d849d11b20e4428f871708f211a400889190676063c46681ad1e6223a2008c3910a3e22dc3e6874106ae1b048b988cc8013243414783bf07e2240426388fb0012004400b80a3083623442af8dc111be1dd4474832f1b15005e0c788cd051e131c47d85e71292108447a83d908ce0aac6ec89150ed21dd4488806711d100460c78841119900261f889010a3a0a3c263890d07860f04417826b118606c447480090ebe1da400589151222237c38b892b06de204c4528727116e1a1c11590d6801309ac461890d0bce0a3c1f88901098e20bc21088fb0a3a100c008800907860f0400b808519ba204c0d587cd119a134493389152582238a00bc017001215742aa879b230644c443a81430b9e3ddc250871084d70fc4480890d051e131c417894911ea147447d88b904d520be2f38403077e005c004855d0aaa106c41790830b9e21bc0c4913102863da2417c75f0ed21dd448a8911105e23a2100c2010661252614784c7121a23ec49fc3d3122522e642c885707860f04409892b0e2a245409989109067487432744d187860f040c7883309a120fe1f9883a89a30e4c268482f8a3e141441f42d98c960b623ead3d523651d76325805c851f0a3c48084b5120e1d7428185010a0a23d447d89110e3224fa3aec82f11d212d448387d50a3e1c5c1e183c10516063c3ae482f896a241c3ea851f0e2e0f0c1e0838705160cec79347d5922a0a3c417890086870e9c7d0428f868623a4147875d835a2332147c94f096a241c28e818f0eba2454495828e8ebb063c1a188e9129e12d4483851d07860f042a0828b10ae1c5441e891127da1d743608343255e23a21a1c4b5120e14741a1894f0faa24544a48911117224343ab8df08fab1c5c45c4343929e12d448388cd068624543ea8821102e3832420c1ab11850d0e4a784b5120e0d0c488851d0786150442b883d27da1b046be875712191f56466894f096a241c48a8717070e1f5442086c111c605bc1cf90e7278e237a4a7c4b5120e253628289110a0223ec28188f515ea24324a5c7591f5d0d0e28e83429083148c1e186cb1082425a4a4c71511710d0e1b585050e2a0f0c1e0828b06863c9a45cc3c30782063c14547d58a3a0f0c9f687d50f220d0c45c494783ae11f4467492b87860f0438b852310691f561e187d4896b12d4495493f927e31ca4a2c4271dee11e40ca819307fa250644b802f07c2129249fc193032a0efc6d883fd07c200ba49dc0891ef124de0138274925314241a744b5921a1dcc8a484b489a3134426fc4b1217112d647a84df096a20be907890c90570fac2ca44b589be12d43efc7650a5a19447d78dcf0b86483226fc7df09be14343b791e28fbf06bc1e183c112221c542858915119a063c29387de89bf06bc47d8915121a141c1e18717078223340c7852710261f343b984df24ba03642938b3711b219548d647d59232282a330c3e907ce006c33044b5835e12d4466465d8bfe19ca2c8c2c321dd158e34387290a9317fc93244df8366230a25ac4b50a22478c3b5890c89a3063c1e183c109be1f540cd44b5922206cc49484b5126e14b438a818f07860f0426888130f9a230c59b88d90cba20aa268c4ff0a9912d625a8911125224ac201853b0a92245426884ff23c513461c28715031e0f0c1e084d08a9312d44888929125614ec2a585490ac6164448a44d19026134445b87cd2792468a2c8c4b5122224ac4808c9709624d9c85f882e8ac7100c257891509a2142c28488f511f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21641f88abb129224ea22cd0c522522b92006c00d0631115e2338604801b00340c883f1004e31cc00683f108f248b424e8769241e45cc36082ad08ae0ec44e589ef137e275c4ce851f09f60af4195912287630d9447e84590a3e468c45f879513420ec222cc9d5138e278401b89a888af2dbc1868919155a147c22b430d96de0c3428f91a3117a22fc40b87950f7e150a186ca771516292454e803783ea0c32006c53b036e1da4370920f07e200341fe83b70d821b8c01b8979130e25840f2c4cd12f900de00683fd076e1b8c36083f105421da437080370a3e079454f846908af150c27d8d9e876f189c0b8915112be27ec49541e5801a00dc28f8627084e247c3b486e1076e11a4321831d0d8207921dbc3870c4e109c48f83f10ed2436c0f286c106070edc8d141e582e245cc4af870d08fe4f842254037a41e0fc455d846915a21334823891f211205c47cd82a1241e0ff422b84e312be48b48a99019055a26644aa400d923e0fc43b4920f001a003e4bc8987001e272c4f3891513d9003e28f89790dc2003c2a088610f2a319c4c2400f92ce13342318067140d00363b4853b0a32247c0b883f1004e0fec15081910dc2095425784590a3e003448c890d0a860e4442b885910b61ef445987b10c6618d431b87410d8245cc419847508fe03644a68615049607942be80ed055a04540898ce1001e0c0c7cd803720310c0e0dc8717060600dc6b8901d2036204c20b843718a50c0e7ce8f8b082e1b14110889c801b0b8c28f871702e20fec15081970dc2095425783870f7e150c573806710ae22cc3a086cd0d8237147cd904722e61c34181800d08ea11fc35e87c1051618542be887b0be61834845491f87f61c0c2f08911a2e611fc12547bf8a76119c48f873117ed1b36370864380ce13c448842e38a3e1b8441088170a861d6c17144598ed214ec28c83f1241e2aec4a48ad1099a115e0b88f9b07e2009c1508197032212bc823845921221c0c22b908888b30c0c36687bf0019115e82383fd11ce1b8c8df91532116115c22c901913324234796821f0c852a5685f88b3146b497497c91e09417145427e86b78a2a10b421786b7112e129a4add0c512b62612502c4692802133461184f11939280e3ca90db076527ee06587e69257233c49549f5832649fa4e4c4cd159924ae49580c5005d1e6e1b3879a9333406417f904691fb272447e899893930cbc19689c893e349ec3348d7c93d3148468749c1982631c43478c6493370d9c35f4823870e215c411886092cf27ec26689f092c3125418e838d13ad257e2718f5492b727448948a048c43078c9558620925724ac01747f18fe2248a4acc6a510ed1146228854492ab087c5b6495380024cf24a8c0b7243a10c41e0494f870e13ee1c884fa929b233c2408640929311a42338c7883530e8c0d4494588fe131249dc4cd0a89186636a86188bf317e430d43d188f21a5c1e083df07a124ae8a18fde923311a4577468588fe1a12458c1771ead032645887950191245626682fc8def185412585e10ded244661284cd07e2306a486d3f517e62f645f68beb225243f43ad490788f2144c6b5490188c63bca47ec329133523ee0d682a291d33bfc7be48df8ede01fa151cad50332195c15148d9804a1002151c2a315a5231694983068fb3109c84f88448baf19449708faf1a9e175c1a486d31182217c9ed477b92662302151c1b711b20a8c55287d90a3e1dea2bbd2b924fa15dc4f188c48ef70e1c0cc86230a2e1f9c29b8f7d00a645848e486330c9a191c3a182f5117e1dec93747d98fb2066246cc199054634fc3b48ad485472a944bf82a3111e18ac55f84671e1e2962447c19910fa2b52151caa503320a8c9808ad8854725fc0cc87d90546119c55f487d8c4a1da449985530d2a213e46e824b0bb619ca3ecd39315b1171616185c520aa05bc1cf89f51ac11dee1b38a828cb7073c0e88786854718ac53782a3144d18ae2818abe8c3318ac30c857a83332b5c3bd81b5033117d61f084a883331dec0cc85f5154a196c1b581af10fa2b6449d8a268cb709dc0d788fd144e2b643008abe8beb196c56a4199954a1dec4bf884f0ef62b541b5897f14de1f8455f822f152a1d9438a87d90bea289c52c80e10331213e0d788d914dd1dee3bd83ab109d1dee569877b036d1e763af8ef08ef72a943bd897f111e0a843ce92bd11d1223e552877b12fe223c9ac88de911f091c3bd47c382de1f0c36e82048ef72b4c42781b712fe1dec47d879d86d60ecc40c88b30f3a1a1c2828a59111e2b64787851f0e8211a43608ab325e62b523bdc97f11f609541b5879d110a0ecc4108817103222cc2c38a6f11fa223c56c851f123a1d043a186770c6e18d43bd91c691f70e0c53748838952005e38d853908f6005a35ac18311a518b631686b4909f220c1538aa49023204442747878f0e213a47ac5050a8643f48d94883954a2b54569897f035a14141578a2714de2964290835706e21f3485f90c510ae1c9c2a1868708d22ccc55947a586ee0644161816f073e415496281370f491fc6114935c8f2f018c93d46058a421e5c1ab4199873209040cc87f08c03149c1c2850b06d60d3c9ff83b30c0a180440c88b3234647842d88677110523be2f48708910718f4441884c91d30e1c1c08c4a90fb0e1c1c28b2c8ef721f442640098012) (ReplayFast.packedGroup 6 0x190e2478ffe8c5f3f042478fbc819b01345a6402b8056033410f82251f75188649187f11cda0884806461b81da186c11282172035186e824821b200103360668ff2872f14841cb8356840f3f5c103460d91f239622fcc4f519760d8a2c8c3f1004d0d6e1b78aaa85eb22ac9dd42ed882e102c737411f8eba050c2bd400d85da003429d85f90a7606dc08f800d05da354c30d800d06b60bb6176859105ea27aa2c8c2f505da164423483f118a9164608f82f505da0fc4a00909285eb047c306800c83c7095c14c417f82fe2a7a0d4c53302e206a208fc11f0a7645da0bfc4cd1545047e006853b005a05fc13281510ef24b8c9aa811e82ff0034005802d16ee0bb429d81e30ef20bd40bf89ea85eb1894213939910ee03cc06580c504ae434a0bfc53b001a078c00582ed036e061c0bf83f11aae500448c809d1f362664310906a83c7002c5bb935505ea01343178591023e05c42b381e28c5f0fc44c945d18a2a1742310cc31185e0f1c616460da5ca4d5430686df04951836385870f0d52176c1254591920e14bc1f8842705ea0fb486990df0c410f8e1c0838313790bd69aa83fb0ded0bb62c882ed0a7600342fc82f50c1a0f8c1f886c1123648cc32143e3801a14ec0db85910c1a2ddc0b886df03c74d5408f86f703c61aa41f18fb311a518362c8853b001a06dc0b88b7712be189c3f383fd019624aa176c53b036e00342c885f90c1a0bb22c8c53b036e18bc006835b0c3614ec2c881b68c870c744c3462f87e2190c31782f524660f5484946af93b2118c4ed464387e214ec0db85910c8502761f385a10139190e29d862f0ef20bd491981b7123600340bf86430d82258450846438c4a05c48b9895f08fe48ac1fd86af049518be006935507f6092c37b86a907e20272306c7e9036d0bd6006853b05ea17e4306462d80ee465a2fcc51308f217e40db460d8a7606dc00682f50c1a0ef430dc17f08f20ddc1f8815122e6170c37a939f058e4bda2fcc1910a6617e423c815122e6444c00391f28c1b14ec0db82f5001a0d6e0c8847906ee05442af817127a645cc971818b06b6249a2dfc38707022c3a0bfce05026e0ddc161839f02fe47c43c988d28b230ef4006458da5f60a1217ac53b036e0bd42c8858d10c21e54150863b0c190bb61a180f901fe0ddc5bb8137005e078406592d305da4914163862f0c590bd629d81b707e24bc42c88a73001a163442b88b310c21e542c892f10be60ef43068625133e0e0c571851f0e86435c31986c116ee05c42df83fb1f420d4c94e895f05e91836539873115c116fe06c8137119e07849108451017201ec4c9805a8b2314ec0db858d10c21e5400685910fd24c6430682a10b7e319c53a460da6321cc454d8df5055a291a2dfca770e622b922c6c3f1001a163428086e10f5e2ac44ac84690be615122c6c58d0be615142a084690a4216fc51045f393922ada2dfc58d0b7e11a455b45bf801a150c28f83bd0b7d163629d81b70be6163400689590fd22ae45678ae508d2147c77945f38be616362c6875b0fd216fa2f9c533001a1fa42df851f070e150c234929114d21cc4463881916ee1a1c45992d30e86233c98e45bf957613ec568458d955e2af427dc469127508ae115860a88eb140c548445988f248b2042c53101090f8651284cd14410f462828aaa8783140455143b1a6fe1b7c1e8430d87c2032c22741e5a71617a49d540378eae1632006c3f10a7606dc1e08191004e079423c852f07f60ff450581e5001a0ff41fd847922e600dc29d877908b200dc0f2830d08f245cc15086c1055a0ec2186c1e5061a189428a837b0e761ab434d811e861b00dc0f28479001a14ec3bc917307f60ff418684599c0a1ba407c845f0496185444b867310064e02186c47922e61b04013819118e60a84156830c806f00dc1e0c00d155100de328927b0d8231f4150800d150e0ab45398a99006e29120f2c31907e200344c1800d03ca18ec35c82a10a7611643bc83c1138211d454f43c187822a1c37084fb0b7e329c640846909e116fe17e8ae289f732742df8c9a88eb11a485043c18dc228141e08c1888b300340f2863b0d7231f422c89c128022a7c234908e88b31b845438acd15c21a3c3fb8a9887830d9c53983830766206c8628acd099a0b8e8948ab883cb14ec0db800d13060fc40068aa903ca4e4c3d7800d133e2b8c2788a8683cb14ec0db81e50f5e00346a982e312b6261c42c851f280a1502171c3f105c50ede2338ac285c7079400686b905c62704a0090ae85c70a840f28d53001a0b8c1db909285c7252417187be876f1ebc63a8a051576436c72641e58a7606dc29d8519001a1bec0c8877906861944a07927a801f18944b4400d801e0fec23c800d063245cc36a87db0495003e29d81b7001a483c22c800f07e20f044bc8987076e18cc4bb86e1070e079422e43c1801a116400783f10dc20a8490783b70c660f045568a9f08d21ef48498391099a2fb21e0c6e108ea147c1c387bd0e8611a450188be876f189c29791c90c3619cc07f85e107820eda23acad1157611a45c644599266154c34a811f87f6092a007c00d001e116455183f112322e3454f400f87e20fec9078979001e178408f891088b3003422c83f107f6147c3d782a105c61efc2a188571166435c36091730e1e11fc2f0824a88b3483c5458ad108b2)) (q (ReplayFast.packedGroup 6 0x42140f4906300620e94482812301d21bd21d2d061209e2224239904084573044115813486a72fc4637815d848218fa09acc2b1756307c5ed87bf182102de579858f16110256158809480db3f2482f802b044e083c0368e6c812b06fc15a91d30cde19b41548663186a057404a85d900ba313c106870f0d8204ac1988aed16ce222c8bd8b94812b057405b81bf056a474c337866d0552198c61a8b99012a0e9424c409584fe1d4c3a784eb09c204d405080951faa27dc255415d837e0aa433182b5186a057496e8c4f041a0d4c2cd92170c610d4e0df82b523a619bc3368ef113fe0d4c24cc12b06610d4e5cd8b59171e2dfc347888882bb06fc15a866f0d7205741d087aa82bb06fc15a82a9173219bc331827f0cda1d3c0958135a3a61c6c198916302ba0c54011837d26160d8a05bc1bf0cde198c13f866d05520ad461a871b0e720df405b85d90e1e1c447eb8135093e1a5c24c86a30bee13f43a58362816f06fc15a91d30cda30d45cc85ed06a60e94198808f0242225c05b843109e6139459549f78b36457a39cd1d3037e27dc3a7873926e205724fbc3a113ee25742cd820693ef1c443d5cc4f120a41a239cc1890662290a0dfc2b1037d15e69cc83fd0f5506fe0df9321140513260ad86cb099109ae328826a837f296c56d89f7037e031e31187690a2e1ccc34a8af50e724e647be88dd018e15e433941bf836230440df8c1e93ef2b6c50187690c4606c415a8aa713f627dc521832f1f91280e0d88aa7037e2b024fdcfcb273917961a585e485930b240a4914c93c3090440648a7855229c2445cb59057a2d9a305c74d1685163e0e58aec877f4db41df825a85b30ebc4538387181108ae1d589e1185107961208b4319624db20a1c14319de481c270860a837f0aa453881e50b1e2a5c0df8adf150a0de456d87690d4a12d416c888b1de22b4c5658ab513261b2c1e389fb065a08aa4fdd0431ffe0ad48fb458f94b607940df8adf0e2e163a4fbc1cb045527be0e58b668b1f06ac9ec89ee8a0f1da419043ad8ed20bba0f2c1e5035628a20f2c1bf03ca2a1498f832115b5079652d931f075a079456d43ada63e2b6c17783ad065e08aa1d6cadf15a62b2c28384770a4e1c5c1208367031e0e0c1d68819103620d43f982b51486072c12e843704b506fe5388a5b0b1e4a340df426b8eb214d47d780e90936170c13542d983ea08ae15a8a42837f06fc542823515b506fe0d58a2904820da43ac8a970b6a0ca456987d5103206fc06c865125c23ebc16c864f09360d2411549ef80c22a5a207c75905b2103a3c3c387219907de0fb81f90f0d154e3ab855293db0e849d849e198da2e6230cc24113c1106e20d8618828f051c0a6802e837f42fc98241bd837a06fc40649eb878e3b424f0c63f05a622924edccb10fa9272668588c09383243c230482d905a2064402c383100926fe0e58eb280c30e0c19482bd00c21f52267c50b099d23be19482bd010523461fd857a8ef741b4844840d1cf51d36184881881df03bc01744c9899212da267c383099d192e46886728aa7050c246855312661dec270864a8b8345c413685c107950c861bc86a51aba0b0c30e86111e7622d447742ef86424e52173c1cb25d109261bb8191073e0b0c8c9936905de4b1494582e7116a0922325c6950e9a192c2bd49b1824611122dec7590aa6050c6be80d70b7a1b3a4d4c687281526861ac834d05e115863b48854849309242b04967a3662612191c6cb09290c86010861d0c2222d203ac70f06460c842f485db00e925861b48a5492b7130c383495987023cc24aac59d0b422dd247ac46711e9254e4ba80bf149d252628f8a2e9277293c8d98a9a924f1e8c526492386d2285a421ca611086261a48fc46308ce26c248cc46308ce27da48ac3910e2e4f9a488c6e30c1d243697288dc911f0c4457145c18b8201d20a9c6b302a64ca22e4c5c9130d047e3ab811e85cf0b9c4a9477b8eae1dea00bc191002d17d60a785f4896b1da425a408b898e022a3aec7731de10f663af83d888f71c7423d45bf870a16fa2ebc7590bad1b5e006888e846b1d5c11a44d18ebe1d7222ac6d709a108ee3808454808308ec020478f86d24e420eac5a103a909861b482608b07160c3c748f9870a4b6230bc5150c2d22ae06c80e921b922761c18387070a2c02424c3690d7d103e3ac814306f2212436784e30e6a187442f840f254d21ee1b58ac490ef22dc3e690b923c24d9c37d925c90930de436787369027140c53547f187061fc23fbcc3723662eba02ac86300a91fc630488848eab1d5455543c3878625a23eac369114d1efe1b587d48847108c23047938a0a21223add3550d5215ea027c431009d0d6e373835b174d1cee94e857a801b0abc00646fb82ae18cc36080d910651bde9c58d568deb126c25546df88d22aea0a0c43f02811b363488e908bc7178c2bd46bba20a1cd428a86ba894b082425246438e32145477b45998ad643a20b0c2ff02c1129637883248093013402484a489a7062c1fe889682f705ec2cc44a789a6129a2fcc3630bf21a0426246198e6a1864385462f81da18bc7328219200118be1118c628c1b18bc321860d0d9a085c71c848f1ca91b36723848f1c6d190e111821d1f623d147d6462f8c5e190c47c82191cc6123c71d4643a006190c7ac462f8c5e3d1a362c4e30fcd) (ReplayFast.packedGroup 6 0x29e41778a80806f00dc1e18383149a2a2c54083690a3e1404798846907e229f2110c235075612d41518221045b13fc115c7690b99088628e86a50706141c09087691de2267c2a18f3110ae0da445981eb94c2425c5274135826a07aa0fcc36514ea061453b41eb92e24c9453a8a77070e061628f850527fe221463387930d0e161c40c846911661d0c86b85f10d8216c433b863d25e6220449e88e2826b04d436b818503f2274c0f586d707060dac282851d27fe3c9c64b868709961b0497989cc83f34c9428e825507062a24282836b1e664ffc4428f2708d2119c34385ff098e07e46138c2124ca30720e1c6ab27a62c4c388870b058e4de20c2c185026a070c4c2898712360e0c1b586d70a3a3c9c9ff8c9709961a1c36086cb04924bcc4ec41f986d614741d993ff110a07e440c4185826a1b5c00681c3030907e64598220830b147412a838303f214141b587311e664ffc4428f271032119c26388b30442061456342218b0e325c3a186c30d2507e61bb822115ca07e435585bb27a62c4c97982c70b861bf2110cae5034e07e63708acf098e258c36086cb0afe2a6a0d3c5370322054464586ab10a611ec971892b07fe092a09ac135034e25ca0f5d32513a9069e09a81a683d314741d98f271032131c4598a09212e27720d3c1a703870aac3af92e4834f25bc4c287f112f626141c1891b27fe1a1c4db83b3103222cc4c3851f0e86435c31986c10bf61c3409b829900820bca09ac13507562e9c2e9881911660e0c9928a89151614149ff879321ae1a1c23486c125e629f209ad3250269057637386e11e4d04d609a815d034d07067938467098e32220d3c6e70ba6206c3f98ae514c20e64563415d826a0e0c37385d31042205c0ae8199011606165728ad11e66054435592510dbd057637385d31042205c4838ad107e213ec55d4135826a06640ae851f07061b9c5b785d31e62206423388b3212e435c360857f1521057609a851f07061b9c2e98819104222cc40b90970e86435c04586330d8215fc52785d3048220643fc83830a6e472406c80ff05021bbc0f987b91fba2a4a09ac51f070614cc0b886e70ba62064459874321ae18cc3609173232e257c27a86e11e620fc44cf935502e206441fd85fb107604dc4a693a10fcd04ae140812781b217ea090c7690a2e173204ac513128101f615b807c811f088477e407d950a06ac55382b5148606fc1588bad00fa0aa4047832f05b2206440d90bf11661fcc04a8ca517aa301c59781cb04820efc2708a34812b0ac452d832f00fa2cc41998715055206fc1588bad05b2207c3f7881b0fe620643fc808f0866041c0e588a704823c3426c80b90bfe180c3038185012a048474f8b228243063c0a293bd058211bc41c884c812b07e414185ab045901f603e80950ebe30a204ac08f00fa0aa45ed887505622eac15a86c9048230441c18b59189e303c3ea81f5240101f615a8a430552023c15a82b1037e04ac04a8bbf17e231bc58a81cb04821c540c7838f00fa27ec09086c9056a313c093407d86da17fc331866f0c3e184c8eb807d186504ae15a82b1136204ac4f8849f061e47ec4fd8330812b023c15a82b1012a27ec09a81218ce20aa404782b508e604844484135812a0cbc1589389024f023c15a82b113f63f2204ac32f037e0ac45d682a9011e17fc331866f0c3e184c03e928d075e206c3f9809517aa0b9c6034095865e0ac42ff8095024e296a04ac66f05520252094c3a51c9e3fbc1108fb6812b301404a8afe824f0dbc0e5824113b6097204ac2a90cc64b745f182a90cc601742da8c02811f06ac15482b5056e0ac40df80950ce219b47fa808f17362d045ac8b8915da2d3c0d381290e2a0dbc8d98609031e090445282d31fed023e15882b5012a3fd4336867105520adc0df813502ba085c0e08127083e023c1898bc5204a405c75e843904b22f220e0cce1038104d609a90651f9241440e58bc917a6070c21c85e70bc2077c822409582560aa415a82b7056206fc04a81e917362d045ac8b8915da2d3c0d3871506de46cc0c7861883d305740e48ce107ad0576175832f18562eac60f815d17b5025604a82b1056a0aa40df82b7026a04a41a98b31175a0ebc40c88b304561b6424c8fcb03d607a47f3856b0ace15a400e801f088e188412987790716006c9c5842108010e2e1d482cf095508ae59881bf039608ac5ea8bc917ae2f4c85c850b0d824cdc1c54499856a0aa42394353977e072c175cbbf06a6317a0c0c2ed05d504e600f801b030104a65cd8b4116e62e243df8b4e812b04ac04a830f093e27c415482b5056e0ac44d891fb037e04a424c813923f60e9c0c8871b037e0cc40f581e90ad2007412984ab86fa0d8a094c129264a2e6224fc6630cde035a24ccb9b168218245c443a5874a086c1138e5e874b40b410c8e8e845308a41d28225042e40aa1d2cfed043e3ed2114d0591f8a086c8034129874a04a410f82291cb904a6815821d1d15025615b8129012911ce670833080bf1d7c02f88c11f5d0bb623982ed0ef511ce2028411082639ca1d2d0591cd6088480342eb85d639e2115c58f15e5025604a81bf05620ad415483a50ce23fd42398b99045631b47e481c303962f22239c3a50ce202542f089c91f5d0e9615482b5056202540df81070ca219cc3af8b9919c208ac63684991f96))) (q (q (ReplayFast.packedGroup 6 0x4d54190814b07f6003404b402d82460614016806b00220f7c2018137871e14840ae402d830a048c008806b071e00b42978521127204dc2a083f1280104de42b90bf116628d4556406b884e14bc38c8379026e188c28b939901e63c8c00589f500a61a74422806b015e00ba016c40f005a224432883f101b209fc0a58939280248ea091c037144e00dc0c28123120e0d8204bc83b012d0d8601b81850246287c90783f107be0f840908af706c2208440b8e0d145d01763af805c8247289c0088122883f1414516412387be048c201c3f10be50f7e15886d682470f7c50f83190246100c28f8b3488070e0c0ae4123824622421efcb170c464d941eb8b770c464d94207857907060034517851f07fe0f7c51243ff92463c9a1efc4cd07e22c721ebc50114490ef62828ad68743118c78743618a0a140459343218aaa24da0fcc59f15ad00460a583610021071e01b8a2a830b298c00aca73006e00540c282af038e07e450c42eba6223c442af4283899a0a0a0fcc52103621dd42828971149629dc46a8371072621942348a691666179c1f886ab0cba29bc0458a6c838f071c50c41e1a6aa243472441c794ea1dd435284b5064229dc0648b3314de29941c984c914d106161888014819329d44e78a6c802b29cc01b81c7002a0ddc0c28a67113a0ef406481e1074229920f0c03714e6071c00a818514ce22741de81f901920be41eb8a6f14da0f7c0a893110abe241c20192e303c20faa0fcc0c906ee1c8417581f907430b0c9e98a6c83f307e44de42eb8dae0be499f81f9138d032606482eb056a29dc53283e314de022c42b8ce110e10bae064836b0a0a0be453b882307be13347064185806e29cc0e38a1914ce0f643af805d074229b40c2825317c106161c2850514de131c3e240c984a61b5a00aca73006e0054988855f01ba0ad418c4015877a29cc0e380370192299c0c2801505d629b2129c36b0a0a094a00ac3e314da292c2578a77002a13341efca690142179c2108d57056a0ebe1008a32830b29cc0e3803701920ef4533838506d614140c283af04a60a8a0c2cc01030a27121d7ca67075e0e140c28970802b0e141b585210a0a1ed490d8263006a0c7422e88591046019430390c5002a1a24a0543af875e13341f88bfa829b05340c540db8a0a148447a8393031e1c542638477006a125491d828b0c0e180c36186c701b620421dec037143103261ec8a1914ce0dac29080c90ebe01741d082eb17fe2f7c0ad88f9065a0ad45a543a18ebe0b0c36e83a100e90bae1b5850514de094e26386be8193286453385050ebe01741518253098e132c5fc80c913523bc2129c38504c6055c0ad83cb0779071e53981c7263229d20e3c3a514e600dc1298a750abe4c4406e809f246a055c1bc81c70ba2021c1ef82eb167d0f7e57d83df15e101762688d4b00ba19143ad4253806e094c50c43e3856a4e2a1ebca77267e2992129ca6704a629bc1eb8a4b14da0da435f84cd07e229a2175c547217e206417543df9602227457e8af924da425a1ebc50114d90ef65d1830f17bd0ebe5d2830f1801094e175825314d90e9601b831887173bec3d1435382ee1bc42e3832486270da42ab430f86d2140435f42eb8f46292a09bc37925f900de09b8037035a299a167c1ad14f5070e34182ce826f06b409b803714f504de1de81ab006e04da0d3c9991f3504de0d68136834b131c5664137955204dc0908aa10d4a0de44bb8769263212d40e18d5d0b9a3bc452880d3154644ec54f80bf13d504de5568977155604dc00687a5154a2a3484b88bd102e069448e8aa0834b1e945469097117a205c0d3808b154504de1c8851f14a209041b891f515420c3c54684270a0a0694175813715490c3e1c882c320aa15fc6b080d90d8207cc3a088bb05010bae28290970d9622dc5f38495218a11a42638a9f0ac62a8a09bc1911f42052c1f880d9026e2a8c14c8a9f00f613342348450834b14dc1a88349034a4f4c2308aa30c661ef422e846905cf131c16cca9f07e22a92163c7f7185d0b1646785fa824f18cc093428388d214fa0a5c59118e500de0d5803682770b140a5813b23e50996326842708f6237441d83df1c85094e129882082670da47864037806e29cc0998037150d04ce09980371305092648d8f2706d225ba099c283049200dc36b871904ca16f431d82c70f5e0e0c561846715c604cc54c42c7855a1712141c037058e0a0a110c7af157a2b441108a56850723242e98821102e2b0c47f828285a7140c56142c78492064429b851706f24bf49cc8f23001617543ec42ab8a022b32124c037130600dc12486d715c20e0c282851d06d63c9c2638f3308ce11a444285ff055509261c186e70766208440b803715c222142ff82490332022c799846908ce0aae5618acd24d22ada124cae104920a0e1de8ae284931e4c23481e987e22ada09ac6ff0f2d00de01b887d026900de09a83ab006e07a44dd8507046a1da425a891b07c626f44e3885505461b2c4e284c7092907a601b813512e60eac48d896f0a0e08d43b484b506d22154151838303d104ce3658be6806f04d401b813314c508862338f0e82671a94525823502421da47788a7710262fdc7874037826a08841d58037054629341248b43026620845408253902e022a124c769149a2a2c5a18819104222cc40b90970116) (ReplayFast.packedGroup 6 0x71e257837906c105ce043876d0e8e1a943368710810f021c1688079038d053603c8037142d021e1688079005a05cc0a68087002a2974570837115522d0c3f8881b01fb431407e417382e6021c104417385a201e4016851d0a8221843ca8015029a021c1f08a5f0e6229420a6c1b1010e05cc1688079005a08241b98015029a2c4c3438a5d15c2260c0f387cb2599053654c933f111d021e1688079002a05cc016808704a629745548b43029a20621e7c38f0a3a2d242a0826310c2056c3ca8a8d168626b2129c46b02e70b4403c803714560f3c168807902e600b45668ae104a62aa21e7c1b105a205cc37083ce87c700541efc541055721843ca8b43143d05ce1688079006e28ac15582d100f200b4257817307be005428e854110c21e5452e83e196862aa2099cb43196204ca1efc1b107be2ba43d743df85a20f3e03c8015005a12bc0b98b4913050ede0ad89748747027c91a43a1a67e2a6a1cbc4cb156d0e3699f815b06c2098a1bcc4c7267e2ec21b0cbcf098e2f421a6cbbb098e2ef2190c92d17810a6e14d8a2e863b14842a0831d10ae2b642c48a9c80f30aa403c42fb86f21da4352873709c61cd438492a7079d0bc656c83f115750ba652c82e587e2294a14dc51f070e0ffa13fc4c7099a093651383f114410786933819883532a8c0d1c4cd07e22a7a0bfc6e3116105ce0d28ad482a7022c52b414d8b122a620a3c50514bd03f626581a504122b8455b8563158503de343884a81d703ac3668e6c81d703ac9bb8fc881d7088c3488ff280f30a9c29d8079036d03564ab85ee80f306ac06a8cf500f1035603c80d5035a14ec08192ca81ab01e428d82a500f203dc222818301aa03ac0a68575074647ec07e8359069a4c4c96185c302a503f6329829a81ef03dc07e814705310536161816f02e6111414c80f7028d03ae29c91f880f34af4152807881ab05c40a681a880f303ac7769315030e002c03c87110e1626840bf407981aa3bb40c3800b02da4c54978853b252203ac0bc85190d521a6403c81a3085a15ec0f085df113107862e1870e82ff0e8c14c818b23f6199c14d40eb81aa4a445b780d3035a3bb497893151142061c15188290a3a03ac17983e506420d842a140eb835a4bc498a8103074609340f080eb0f66477414d40eb835a4bc4126869f0d660a8c28e8eed02da035429d87790746064400082e905ca03ac1f991dd11321884137817e849b0a8c19082f106c215120f6d0571fd6089410b90ab03da40a20d4cb77035108262828ae082ff391413f85428137026c0c540d58e320de406a82c302de05cc17d915b049a08240a3817e81ab0e3408187690caa03521c6c2a5035a4bc49488397071a0c86151851d05e21ebc2a083b706410e5e0d692f1072e0bc40a886b1256d0e5e94892f1035a0a8c2a28361071b2154337936486c3215c45987af15c6425c5468f0f17690c8642b88b3130e425c4ef42f1834a0a8a13fc8610f2a28dc51c8a3114920e348b541459f4a428c2589092815b063c2a08857217e21641c9845d092a49749b381450be216c436184b3109a0a2c056842483f32b4499f8a9283c31acc34f864882a74da40a988ca834706440d1417f8746064436886cf05e1048638d853523d503c61c18b43126a4b5a016c0f1005a061401b812103622ba44bf81378c56289c22b8abe824306c40cc40f1805a03c40d88037030a048409b800d0a06115c4b7800d0a06115c188838f0a42210c0bf90bf116606740cd90b90df61e7a0bfc8a512cd04de09084b50a06115c4c14121836204dc0068120826f12d4515412192d6285c8fa8a2c81e300b40d88185024200b401b80f1026e2dbc4bd860507e2267a09bc4b5158503c6008800d01e22ba4370898308062d22090c02d006e28ac0d88a23001a03c63ba92e5120e4d541f881e1161a3bbc1f683fb1076113a02ec5e90e2100b60c2805d05460484552802d056204dc0788a58826f1a9498c8769046a3bc452c850315b20e84559412180ba2b52078c4cf15ad00b602e802d157d01760168185006e04840bf80f103f209fc281805d096a1b9c19083e3026e0d8435f8877072e43143738521031e140c49d8a5714be208c394931b0a8610d424485b6872f09042678b430e9a2a6a1b0ca61099e2b92190c50308ae0c844b78503099e3c3c1f889188643284c27789b883f307e413fc2b1001907e625a80ef81de28b20bfc05d01e2140c25a8a1f08ae25dc158815d955a21dc862875481e32a8402e84b5144603c41f182b110f604ee52a8ac71522090430541378d5616ec0a8892f09864bca090c1c715520614090813707be29742678ae0826f0f7c2e884030a06232435f4123856a28c2090c02d158503c6290800d12c216144bd40ef8fe2285a016c185024600b409b8aa5054603c4355851310a604ec6bc8d6b09ee09948e4807301dd03c607882b1024207e42828ac914b2133486881e715661a1c050800b1de1025e3af809681e3048456b4097912219447d78d4f01e21b4c3778096826f00b456a4097907619ca035c469072d00b60168121030a048c1c7815d0a5e0f7c373813700d62a547bc406b80d60fc41ef920f012e2f1c2668bce812f0e3c2908b43103242fc04b819c826f0484035813682bb00b4090818502460f441f8806b02fe0e3c91d809781b2392433481e080d7)) (q (ReplayFast.packedGroup 6 0x205c2bb83970a8905ce06b800b03e6071c28e82050a0a3c3c2a1885710b222cc862817303ce05bc1cf8687059217d4469420581ae2bd40d58aab070e05448b58a9b103220840b7839f1166205c42390d70a8a1b04265832515720cf42bb41c7955a2b8c28e8af515ca14147998543038e2184152879504fa29220f9ca8b14f60e1c7998a8915ea2a1a0f5c19b039206b40d5891b01ae06444bb898302a22bd44ba898502de0b2429b8265058a231c34385f483374a4401b4153801606ac28e891b0a8621843ca8857116607ac4bb815318d62d0c13e816f0d82066c4b841eb92363c3c4e541c98356261a095c00b150d044e050893e81af035c56693250225035e06b81ad022604ac3f48aa88257035c089812b006e1fa40e48c7d010e0cdc40d90c522522b820e4d393022506a61b388610f2a174c539412ba5e2035e09580d7034706b4528415b8636297a06bc1ad02b600dc095811303560a8c533808b10ae21643fc883d218a44a45558aa9074e4cb43ab8a8d01ae35f41c486330d82459c9408d9a82b704ac08981ab035a002c16782a301162164862912915564c3c554412b83560eac151808b10c21e5442c90c5022604ac01b912906ce1c8c2e98a6514ea4cb4539412b83560eac151808b10c21e5442c90c5025644a43918113066e4af460a8a9b0eae021a095c1ab07560a8c04588610f2a002c526916b07024af453c411382b606ac52b8ad112fa04ac29981ad154608841c3916b1032207c45987b10f3e18cc8e483f101b22ac42348f0f02260a3c370412b82b604ac0d68aa28257056c5648ad1035625f452b800b150208841c3815122d62a4c40c816f11661fe486b879f0d8218cc19281f3257a29b4120812a82b706ac0ad81c9035206b40b7905514ce2ab452880d90482081415181a30a3e0e4428081eb0a8108161c88501098e022c0f5c96310ae1b043fc8304835307240ad803703d606b45338aad14a22a344a7824106da06a415e851f0e2e14042a082fd10ae2aac554880d0ed237b20f5c1c902b606ac87c81ad0a022a34151894f098e0c8a0e4c15b006e0d9c0e381eb20aa03641d9881910361fe40e484db09ba147c530878f14ed07ae0ad80370392136c26e851f14c22a740308a768393056c01b81c706ce0eac0d581eb0766206c86291291042205c0e482a30a6e14043c18f3105060fc44cf8ab90be607e63b4833a83d70eac0e381c9054614044c3851f0f0613341f889788393140428e84c70f05071e1c1838714ed056e0d581ad02b64bc4151415b835a002c045885710c222cc3ca92bd02a707ac0ad815302e5066e102896c82e72ab484b8a8c82b72a2c84b8a7882a71c8c59c8a9c82a3425c1da8722810f0ca454c407986521e1a016c35d0bf9005623484631321002e00a84ff0016021c1688079006e08ac20f401580160b4403c802d006e05cc2638a25002a0f64043414d8116289200ac15302a2053400582d1010e01e40168037002a066c0e381f9098e056a0e3c51d07bd066e1688079005a05cc2638151029a002c0438037002a28949889365039217fc0f28a1e82e70b440a8814d001601e4016851d006e0f8a0adc4cb16222ca458d8b270706325c9ff85e71631054e1688079006e0c640a8c311010e0bac1688079005a0544263800b006e28920a8c2d100f200b428e854110b243140b9814d0016021c01b8015145e258c3ba86c10c1e28b43968a210d0e162a0a6c00b05a20532005c20905a201e400a838f010e00b428e800b0a0a1b840a38b6f02a21aac0bc92512236132c2c5815307a21b9c5a185850492206484d83a282a71d8c1cd83a115c9002e10482d100f200541c78087005a002c0cd81530996131c1ec8aa315622b3c9ff86870f39054e0cd800b02a608241688079002a0e3c043802d0a3a12bc131854102ae056c42c8861079643143ca83cf1686025c163419b8622002e0a9820905a201e400a838f005a14740cd81c7045a132c2638233001603c43f8834f27fe2b4455d8549158d002e0438aa300162a7a119c087159e2ae4005c6ab02f2028400584d4845b14742a0885910c243143ca8b4315562ab43aa871506e202b601a8607015907e615a8178838f0b4403c83a50337054c10482d1010e01e4016801506e6066c161839527a6071c26381b1159e2b444be8371105d071e1ca82c305a20054016851d1692150442b90310362261a0cdc08705a201e4016819b098e0bac0fc419b85a201e400a838f005a2d24131815b036225d20a9c20905a201e400a838f010e00b428e84af038e054c1e586dd02ae098c0cd84cb217e206411682330dce0eca119c34d17720b6c0bc422d84da1d8c2e082332581054e0e382d100f2021c01680370a76054c11684c7046a295a116c1c702a608241688079002a0e3c016851d14a21b9c793415385860b440438079005a0dcc9e98153072a0b0c42b903114c1071e10482d100f20054043802d038e0f6411684c714ad08b61c7818f0a3a48ec13180d902b62edc5d8871508ee14d432884230515071e104808705a201e401684af006e14ec11683210dce071c11ac179056a06da0e3c1c70d7d08b61688079002a0e3c043802d095e0bac0d881c7071a2d244d64209810e08b40b9808705a201e400a838f005a12bc2b0823505f6141c36081f9098e12dc18e815b1519) (q (ReplayFast.packedGroup 6 0x48e3be8c7d152103ce0c780f300c104863af875915c103ce1948daa81570e14490806300261ebc290854702ae02ac40c885704fa1c8c2a0808b099a03cc09081e90caa0fc441986e3151d04861528a408157151c2908385033a018c1b48013020e0aa453581210116240453780ab14e6483c178412190c21e5413e80f3856a28ca055c8b300ca063c38b87430e8216c4055880d01ce0c2405ac2c10f9102ae121824503f5018e009800b150229fc290838b1202022c53e83f11505004e0058013149a0d9c0318819246e0cbc091406394ae14040058a4d217e22cc448899b14c2131c51a852f14b1004e031801309fe135c28080b511ee0da41c28521031e42fc4598547033a01941548a6d16860904071881b101a1fcc16082bf11220efc56881d1039e1d0c3c586370c6a1592009c38b0a42150400980ab016b20645a182a914d902ae1c28521217e22cc2a3889115a21d0451a84b10a5e2b22009c5210716150c2a0806308660e14083808b099a11b441b887f112602ac40c88a5168609f43919129016a03cc00987d3117a1d0c3a085b11129004e1c285210a8e004c0ce40ab8a420e2c2a084cd0866041c2a1846d106e4744045806306d20e1400590bf0a8e067403280ab0482039c44882f081cf063c38b8309101a0afc0b140ab80ca055c219810708da20dc43f91e706d2004c073812101560c242ac4121916647841548a7714e629bc534871b05ee1d7c36d85310142179c48992130e0e48744af835503a903ce15a8a4880c70e140058a81279642fc459889100c62a2c2638a350a5e2a0a009c06508da20dc8f391d10025035e00b8a2504fe03cc00b8a23144a002c50d80d70a8a022c231824c81e7005c079889100a903ce13f8a2481af0ad43cc40c78016286a05ac0b5055229ca05ac2f70ebe29d48d48a9a81372a8c17e8aab018e2aa2031c00b15020c3c5264055802e0f5c14d403b82aa064c7f04017835a054c9c99325002e06ac06b800b06fa03cc01d805507e231d41ea4055a64a0e9c492819f01fe03e444b80550136233c0b382c9059a0fcc37c4055a64a0e9c492810301fe03e444b93930e360644a0b92870392457c00f93e48077002c06b81ab02a603cc99283a7124a4e4c081819f006e03fc07c8897002e19449708487032e018c47d87dd1aae1b9402a88cf025a00ec05a915d05260ae410a80d300a23a8c76b8ed51d72504c76540b58016034c2548fcb024100ee0698ed31ed63e6c80c803b00d2057c89087c080ab002c06b81ab02a603cc99283a7124a4e4c1be8103002e00dc03188fb07e21f7407f80f9112e034c38d8191003e1a041b180b50ad2457c02a812181da014475182dd1db103ce32883a7124a4e4c992853920aa0d0c22292870306457c0d0846080c714745b7854310b2431456181a90ea9014689f8982802f06b406b81910296035c2898153074e14e40c8800b26b2005c090847b08fa01441be8063124a1c6c44881c91efa1bb441d4063832214e423d83a700c61a9c09a875080c70644289812108fa0e9c44185f50d6901460a980d70016185c0c88513024211f42138017074e018c93d80f3088a234c0a784a900a2114c023829881e7018c93d861705ee0644289812108fa4d641d385390e3605bc0b691c9039203e439788971105018e0c8853908f6005c21380630c5203ca0e4c5750d0228320d1c51309fa10ac04a4153835a068c0e481530356035c0c882a30a6605c48cb85c307fa4bc41f881e303d6267c5b786c118d62f9c4a786e3155107ae0d180d702a606ac151853302e2465c978803707e21b040e481eb03e61b8c1ea41f38a3e253c3578741117e1e54391897683d7068c06b815303560a8c0c8853302e2465c2e183fd03c61b040e48b6f18d625da0e4c1ad14c2068c0c880d702a606ac151853302e2465c2e183fd03c64bc40e48ae514ee47d456341e388f21adc32141a382a606ac06b8191029623ea0b9c513032214cc0b8919707621c7c21491be82a706ac0b981530346078c0f5846714a907ae0d589b3123e06b406b800b035626ac4d78151038e26b20f1c9b908ce2f2a0d1c1ad035605cc0a9819b01ae002c0d18467133e29fc55081511522071e0b79055059203e407f889703c5068e0d5817302a6066c06b897b12ee118c4bc81c7130a068c4c141c7a3662294459909712ea4af426789708347179c3b493968337261c2338ac682a7054c0b98a5514c2140c0d6800b149a13c45284153835a054c0b98ae315520b4c7874153835a05cc28e80d70016066c0a981a316de071c47a8ac71e1e2a820e3caab1e1e2b920d1c36d0a3a00843b486c105de068c0e38aa1151a140c5f741c782a211d478741a3958e2ab454e850312b1054e0d58153130d066e53f8a7b11722a2a0b9c17303d606ac06b819114c2066c23481c714a5066e06b81a314ba2bd43c98a5e81ef141428e84cb0b1603dc29e4173835a07ac0b9819b03e611a40d580d70322082410281c7156d08260c881c7153d081606b8af506da11a425781ab070e05448b58819103622cc86290d70d8208142828563151e05bc44f8324840b06440e38ab883e707ac0b984690356035c0c88abb038f14dc23d883f0aed05ce06b800b03e6071c0b982050a0a3c3c554420582e6035c00581f3038e2aa40d580d7070e45ac57088210c46) (ReplayFast.packedGroup 6 0x3cc0cc81c5157628840908123217e22cc9b390b902ae1b04385870f0bc21af433e83f8824722941714121801629f2079c013002e02b4266850115d20a9c0798a2101eb29a44cf860481e7030c4bc40ad8026030c05680f50332071428083ab002e002c09081230a42150442c90c5225203ca091d0fb05fa28b2090ca8912e629f446d8a1b151611a4055411383963faa07ac0c3015a035e0458859218a004c28080c3002e002c41880d7012e03ce4c280f19692036e1538a7481af022c42b90bf24ce1404544897311b629e41b88b4901b606148d78a8a815b004c3ba850115d20a9c05682b301a63b8c009905706ea005c00593cf0dee4e2c81480d701d228541378160815b004c159850100262ba415380f1002e0c442808b510a82216c3d880f3031e02b45a48a3314d60d7c53440ad86da25fc4b6898712e225ec23b81cb0e2e02b2079c85b0f62288450a8a2306be25aa078c017001603be0c289731436115c53f40e992a62a42071d01120ea1f8c7cb40d783da2e5a061c1b1002502d619a8726815b090442b8859106a1fcc12e84371e1902ae290860510c902867e79128812f0c6c04540658d1e231a02ac2650ec233e2009c013002e0c62009c01700aa287c00980d900ca025c5548aa10a421d7c2eb8755114a42fc970837f0339025e02a80651542140c00b8a1f00260364556839313d248ec050846305ce2a8a03cd09520da10fc76a406580aa019455680211551019600b8055143e002c53d8a510026036492e87cd0fe6431407a8a6700ca0ad451c406584820db40e58f0d04ba02e42ff93991d3e2aac8948aa280bf05a41644055802e14ec0db805f002e28ac0328055002e288c00980f51432175c0774065802e01545118a17002603d450c80d705560fc451380790299015600b831900aa017e290801301b20e140ce90bf1032002c9e3892680ab004c00b8055004228aa02ac01701ea03cc512827f00a9008690780968027005c29d81b700260084032805f15510196010801300ca028605a8aa115522ab40508aa507860572050ca51001629ec1b6933f151a0eb455587550c12026e45280ab0069019600b80130042287c90c800b14f62944556836d00222a94554843315ea044c55583d1153e1c5c26580ac80bf194424d80e90ebe017c2f0922f0ce5008603280210552026c009800b014209ac1ad80c301c6293452e920f0bb229642da8a4e81c7140c00584cf0aae2a2409681cb056a291a061ca4b09de29d2050c18f001629545358a7f04d62b1438a806115861764548406580420aa404d80171446286413580ee80430aa404d801301e2030c090801707e22d4444e800b0246008452e8503031e0da41208b430aae1afc40c812d217e22cc0dc8547033a01940718ae30e2e435c8f0880d0b6212c431a81310cf2196c541402187e2048c050800b0bce10847e583f307ea0ad41078021066228c2010c50306d22d0c26785570d7e206409690bf1166151c09990d70d8212c40108ad6826704d45454123814229cc2f3842107e60fd415a820f075d04860618017113a258452a8a6b158e2d0c09d881910e20ad467040c387e2005c06180798016285c50c8a2f1436289c1b480ef00f228ac1d68a1c81e30aa404d801301e20484099814b02a6052c1b385030246294a0a9c3670a06155c231812d03960ad451d414b8a06002c53e8a4d08c60c4a099c503030a29a41b3812388c6155a090c961002e227452a8a6b158e04ec5a188191166435c3609385029503c615480170136030c06bc0d71442285c50c8a2f08c60aac63b40c3802e288a04dc891002603c405083d304ea49a421080c30cbe03a404d40f180260aa40908011002e227428980f1024629cc56a800b14ba1c5c290818f06d209045a18819103642fc45981bd101a1fcc2a3819d23c2435c0988679077e056407186370c6a196c54341238022002c5308a771516048c9cc80b902660ad409ac1cb149103c600982a9024200442908017113a144c219800b15ea0d6c091813502be054c5298ab9223603c435f415f8e2e063c0058ad7077a296454190d104822d0c3938819103620343f982d5077d054e265933f0d7e14140a38a9b168620640a5c89f10e104d638b8521149629a45378a7509961414056412395762b6457284cb0b3d0486154801301e7144c00b800b1436285c50c836704822d0c40d87f3077e072c15a8a1481cf06540d140d78a06288a04dd34b07ea225a009c0131546026c26384cd00260b6204dc0131546004c05a85210782150442c90c50fe6215c45990bf031e002c04d8a7b14a22394550875506da0aa45338241071e098c0ce815700ca038c1358aad0e2e47844b186370c6a4ef431986c105820afc419865b154a097412d8477086e0a2a04dc013001629ec448809b155902d600b8a1e815742fc459806389be4d9a009c0d700261ebc0318a570156133426382e88157002c4cd8a4c80c7004c3d78063157a21240558ac9071614842a1846307e22ac2055c1a509962ac405085e708420ad451f820105523382031c06306d2004c3d783850a42063c0558b430482206435f90bf116613342638547033a019407982f10e2e23bc3a1874101ce203431b80b481e72d0c40d90c522520da43d786bf0aae04840798123025a072c15a86c9146d04b6099843d03c9))))) (q (q (q (ReplayFast.packedGroup 6 0x1b04546839f20aa05bc42380ff064a0ab41078567155618943b4884e806b189c1329269061a17ec0138034812702b448d80130dae003407b8037019203bc0498151015638342658975038e25e2055c8610f2a02aa077c0ad00261b5c07b8037012e25f2064c0ad0026260c43e8984812702b44bb400d81ee06b405680130dae147400680f7006e0484282800b023e0e0c049879b069e11a42ff80c9015a004c36b809701dd003607b803702421414390800b015a00340cc851d0256047c0cd879a82430484005801315ca18ec07b412181ee00dc00580ad0242004c36b851d024604b4049879b08ce324c0078c90812702b4049412d86ce0e0c28e8121001602b404981c10f3504ae0d680f6824703dc0d6811e8243002c2818ac681ef02b407b40ab81560ab44b6411f80162ab2089cae9036d03de500801281eb0d9c2e940f3830a29d404b8a6c81df002c5684093930e002e0798093001603dc1508036812703cc0498121006d024e0568013054203cc0c28013012603d44b981131435024e07987590aa6169469f809309fe03ba07ac0f30622047c58180f50243091c009411f815a0c440cb83188227210454440f5815a03cc01b80f481e703dc99280f281fb0034151808b0a86279c2338c5a81e702b407a939301e503de05680f586220c62006c00d002503ce07982a1002503ce0798ae1062202b4009800d0546260c5398383077614741b7850507061cc440d80fd1e4d03ce1888aa881e31b5c00940eb91ba3a4a073c5170a6e3c243ec40e5916a1c3a06dc2910661035e1a580e4819349a455d40c799c221ca061c94f17ea0e2461c409386f618943ac86bb012502d61948b68815b0ac400940ab86ce467a04ac0e7012900d629b803481374a4467040938eb2050a00ac255002901ae09e81c280c70dec20d40398a5e07e201ac191128d004e00a8013002e00e4061806b142e1484031803514be002c526896f06de119c2a18859218a1c9c52e86870eea2ccc2c58a5280d7005401c8a5480c7140c52a4039802a29740358035018602b400a801300d600d40a38a5f018625bc0558a61001629341b78017142e00e4529809b24d100e600a8013001629341b784690eea03da01ac015002601ac4e78a5c802b024c00a80c3016a00d4290898311ea2b0a01ac093002600d439e888e806b01ac01c80b506e214142b188a5116642fc06185770bfe1c84049801515c600d403180ac816b024c5708039002601ac28a877123de18441ba87370d5a1a6c1f9857a8127004c03589cf007200540498b330c1e1a1c3608311016a14140f388a5217e22cc1ab90b9054e29da05acae52162038406d40ab8ec60a7204dc5630bfe026a049c0c3002601ac4e78039002a246c4c28b330c1e1a1c36081e7114a42fc45990b9130e17640e281e112e900e60498ab70126004c0358039002a030c4bc837100160acc3ba8a7d1476173c3c68a8f07720a9c2ec8a69105e2aea049c0390a0a030c00a80130126260c23489090156223a049c0390a0a1c8406180150a42004c03587750b161a1c0f388af102e150c2a0846908c6132c056897a8073030c00a8013007225e455c8ae9155e140c15380f4807300e41598012807300e457080c300162a1c00983750ee22ba400593cf01a6291402889be8073004c0358015018614844e7898508d20acc52380810b02036a00ac0130566002c03580150b9e02d40098017145628543ba85e70c1e1e3401580eb143a47ec04982a7072a0c5401c40b5802e031a00ac0150622004a00ac0171456005c5108017002601ac06189cf083e1dd42c58687002a22bc0f38a2c802b01ac00b841f102e25242a18541002a132c056c011033101ae056806b14ad02b603580ad0186032405a84cd098e0b940cc40b5816a1484280815b0a81032603580ad0186004c57482a712de140452a8457149502d60058a4c815b005c50b806b80d62b3403580c30026005c056897d144a1b8456780b506222b4205ac37111ee1dd4055846915623bc430786870d8202d2056c06b0026005c39080ad15d20a9c51287af157a115c06440ad80d6030c4be406b815a0fc403540ad815a030c0cc80d70026005c07980f1012e04aa078c199098e14040788a2c81e7002c4e880971309035e03580ad0186035c1f8819881af02b426380d6815b004c035850101e602b40898ae91586115c1538a728227004c280860f0d82004c1538ae90622047c07084570225047e5358a7708ce1e22089d0b1158d02b6061806b015a131c1f8897e815b047c009877106ea002c15980ac81e7030c03580f3002e004c574867f01a61dc4090812302262c82091c4c700261dc457480d3002e19fc2f382a71d923b9c09189111aae0acc75e821f1429048e00b813715f9048633f8ee2823f004c5748771002e002c0908973002614040058123098e2a1c0098ae9002e002c3078b33054e1b0433d86a1030a04dc08f80e108ae42c461041239692048a090c0d30016263433f8b070227119c76d40f38186005c4b540ad92da4f3c089406b815a17cc0568ab701e602b40908501002611a4096852100d604ac44680da825b005c5154121815a2adc00980ad01861dc4574812101a601444f58ac282470a9c0c2412195d21dc44aa83e681e702b40618982815b005c05684cd098e004c061800b0eea) (ReplayFast.packedGroup 6 0xd149e3881b0ffa0b7c3c280dd028e25a40a140dd8926124475680dd1d99039e0738017020e4afc0ce40e784aa4bd205cc13d017e03c2056c773235902ae415859500ae2d1204dc50d1ded022e2ee85e2810702fc03f4063835a053201cc039035e050a030c63b01cd00e60d7817125e200e41cf8e050dc64e2c1f880f901fe17a40a980f3110e026404b4039835e07940b883fb0fd24bc40d6853300720f0c0b991970d821b5403187db0496005c1ad80ab032e0ecc40c88b3037e057c0b7815b026a04b438b874109ba0182031c1af035a05341f881af01e606bc978819702e200e41f880270a66465c38186ff0d820ff40b983c303ca005c3f481ab035a018c44383eb010601ec0c480a503420ab4334835b0c9e0ecc06c88cf1032207c0a487b10576044408a80e908ca057c09a8131065209ea041c4d30242062a031c4a90312025a01cc1af03ca1fa49788171035a0fc401c876901e603dc4a7806301d60534041809b012e01ec045409b8e0619ac4af8f7c8117005c38681eb0d8223b40cc808b089e1cc405c8819103e22cc3d8873f024e0442041c1ad035e079400b80390ed20534075806325e21fa407b894f0e2e0fc407981ab02e21e9c44383ed0bc21c3436081a503120704156835b0cd20b148f882bb01060ecc0cc8819103622cc8628741015a13744f04083929e078c0a680170136020c07a41c187fa02920d2cd57047e0692075c3f102e203ac09fc781097e0fa2075c1af00721da428c83f1004e079400b80f302e206b40c880eb09e610bc90e83fd0e06503c7d0809703d60d440c4819d027e026401740eb835e00e43b4851900c60fc401392ed032246fa031c3f10072009c3b481af03ca005c0b887e9035a14cc0c886870dfe257c90e81d5276e166c7be81c080730fc40d781e5002e05c41fd87e903564bc40d680630072109c075868703d23f5c103883b0b42112c27f81ed029a079c04541ed81e607ae0f590372072104481d41eb83d6411c203905283d7102c202904883d314cc0c885e10476257c9db40eb8e161c4436a88ed0bc2092c0754063835e0fec3f481ab25e206b40f485e90bc2018c0e086870e161b540f54063a5e206b40f485e9035607b403182b883db4bc40d685e9035617841fd869503d7092c15c41e9835e0fec3f481ad1fae1c440f4885f0d42237433941e98e221a1c0e0c14d01ee07040c641e7918e03da0f2c1af035604f20f1cd951b2208f42088d9883c30d9c402881d10a1023e0478e331e2a0864783408f811e38b410d8e2a811f089c04740d181da03449e88e5683a30d24981417d887a10e475b8ea9042e3afa0b6d03d209610ec763415382fa4e9c017407f80fe285c0d7815280ff01fc52e414982d605248f8407f82a61dcc0a98a5d02da29441c2807f23c6297c27f93ff02a61a1c2c5875d14a501fe03f815282db06d40a9415d82da0cac0ae41cf854e03d20e4c50f11d245120e2c9e32041070e2878f7c82631724563412d826604b48fa81308383245c46341bf831a054c07a84cf029906c600b813c8353239c4a28614834b0cc409d41a3836205320a0c2590281002e00592b2833f002c0df419d8016313a0cdc00b27b1066600591c2832f002c946418d80162b720c2c00b152d06060058c0e82df002c621416d801631320b4c00b15a5059e0058a2882c3002c58f415f8016307a0aec00b1851056e0058bc882b3002c5df41538016296a0a6c00b154d052e0058902828f002c565414380162b6a09ec00b130104ee0058a42826f002c5c4413580162ff2099c00b191d04c60058ca4825b002c5eb412b8d721a12091c0af02324ea2090c023085e063208fc78100ae235a08dc5110ed6153207ec71d0e3e15ea074c10701d103de0058ade81eb002c53840f380162ad2078c00b158103be0d9807d801601f205bc00b150902b60058bab17aa44a45e640ab80162efc6378c5f23ea2fc204dc00b17562f541998bcc812f060417680970ef6102483a4097882a1d9a049c00b016d022e005831680e349ac2bd40678a5613f201bc609017e09848d9403586de142c3048d73068a0bd200bc00b0235003e005800e802b0e0c68492cc802714942c2400f93de2eca005c0130542002a006c4272379002e00a812b012603dc29b8191001e022c0058017006a003440980f7006e299c5358a7314ea05442338a6518d6019c82a86c10bd201c4064408b8116004a049c01500260034079808b801a21f45394015815a03c2007c00d015a25c2005c00b14ee00360958093020e00341c8851f01ee00dc00a80130dae003c2828097011603d43cd88c7069e325c40c846908ce1a2c34685ff0d8e22cc3a18635238e21e447088f111d649a447b408b8126004c07b85370322022c01a8093001e03dc01b810700261b5c04b8aa2811703dc01b800f15520034282836f07222a8423388ff17ce216436090c5100e1c9a007c10700261b5c07b800d0722147c01b800f084e02ac07a81511032208445988170e8213e404586c10c76189c156809b0192312493e8c40819305bc19240ab801e004c07b863b1555003e08380130dae003407b8037001e03d40a88821102e23fc04580ab15222b141d68ac28157321443e8c86801f004c0558aab001e2aa2055c0f7001a041c00986d70722147c1e080fd10ae2aa44598741212e)) (q (ReplayFast.packedGroup 6 0x1632009c15d00ca0b4401b8185010205341b4801301ea02140b4810302ce03bc09e82a510ce00d406c80f10a6a4d7a009c081029a019401b818506d203bc09e815f02ce004c63e816882bf00dc0c28065271e050a032c00b010206dc0a180f7001e0634040814d006e06140328169192e1b044038037030a02040a6813d001e06340328169192e1b04633881b218a44a40a380c910d203c412a87250bfe15dc44f40658102053422c8147034a01920a8c081036d03be16880ee806f00dc0c6814b801e050a01bc14b0102053400b80b70e46206c1948143057a1c541c08333028e00dc0cd8167277a16d407a849d02d100de00b80b70102053419483810666051c01b80f102864c9405b815102e605a20a8c081029a054407b415d816e056e00b814b801604f2038c61500e104de29490bf1156497207cc44901f104ce71181271c4904567698e2103923b5207cc66b012d031e7658ed503ca3b4a050c14701420612059c52b204202ca05ec0b702a2061205dc529224902e658691ac81030adc04081b5027902060da81cf0102090409b4081810202e409981ad039e031c09b814b02ce0454070838f06de05741a3925d017a02ec16082bf0f9a1f443f987fb01f20974140860303ed04de157807e82670acc09d40c7856604ec15780b9039601fa05cc2b7036202da040c08115d20632040c1ad036a031c15780b901060adc06985511d660acc15382af056e034c05c8083027606c47f38ff5210a3abc09980811c3a387c10f8e2482672ccc0a140c7818e0acc0da813a818f06d4157801700fe072c05b40b9818e0abc15981b5002e056c09b815f03960db41888133017206b40ae8160818f06d40e7407d93fa26d43048a0e804b26540f18b20804306fc733400b833e063415481ed0042002c30480f08017068c0d5800b125201f2010c19f031a0aa407a82a9056a0adc15881ab029a00941c183b3103201fc0b381430482008407b8309018e06120f6c2b100fd01f615a807d028505e61b8807e80fb01f41588179028d07ae8a787ba807f143401f41e9a10206fc85440f3881a03ca0f3c5cb01e5079620580f28103020407941e388ca03ca0f0c40901e5077620380f283ab0f2407941cd882603ca0e4c41701e5071620a80f2824f104407940fd8b5e049a022c0fd0089046608c85d481870d94061419788b6065a02bc05707d60fb424b870480db085403641499ede052475141bf880a03ca0d2c509028d025623c862d232e05ac04a41058cb2013c08241a18daa25120cec4bd098211020c8cf1d03224d6c74e4097812e10840794199887a0f720cbc19f0361039e0738511036105fe0bf938a832304340858e1e830305b475f84391d8105c61e380f282df14a43b78e0082bb2314786415391e60bca09ac1c90fce07148a5407589c63172007c72100ea195c00740e581062af203ac0750c3a184445a8769270d01d609a876902a601d4499815d091a1394935857b0bb603920a9c1350ed20aa40cf80e710d644140a9867280eb04d43b480750ce505661a4834b0462061c18f40758ed2057409a85e10bb617a42bd8075057205641ae85110bfa13b42a640758bc2176c3b4815d0af604d45858b75054e0ee4272870100ea0d642fe415d8d2a1154271873282b30ae41ce824f0bfa139439991050e020d2c98641358cce04d20a9c70106960d2403a41358ed21c447eb8134829310fc21e8f64826b1a8446e412d8f6e1802035c06b095503ce0798ab7025a195c55c412d825a2a7c0da80f282631e9c128412d826204b455d413181e604c409a89790f6e23ac0798c670c0220640448aae825b04b40794135836603ca098c1af144104b60968ab3241e2ada096c4af0fbd04ae1f5867507d1049e3f1821f2311045618880f68207040c40a41138c66476207fc76f03b902fe5438acd0d1e2b82031c1770dd20b2c8cb812a80c306140fa80f4804b0dac1b88158801f063407f806100c6003c15780ff002e0094049c0b706ce0532012c0ff002e02dc07f818d00c2018c00780170276067415080f5029a0614083827303c2206436090bf129603dc18386cb017e059a007c13b001e005c03f803501e1003e00b87190ee20dd415381cf279e099c0d683b9001e082c1068023004a15c42b785a8801f02e408380d3001e3a940fa8184801f041c04980e1001e07d475a8e9b044608945868e1d1d7605742f3889a801f003c0c0406381fe0634030806315d244aa031cae9020e18ec94882b880c3063407f806302260644083863b0a6e018478491c90cd215ca089c0ff020e0634089806380c603fc159912a8173041c05c406381fe041c0c69393002e018c0788185016e03dc19482ad0e46034c03f8083103633a448a82a501e903fe0c6819f027902e604180b902b503e61b881cd0c0e0972075c039036d037606e8b9c81d315ac22640e78a22067a06ecb910d1e2d6a033c50f084e019a05fc039054500d605b80350276072c05f8f1701d2063205fc0e7029a04ec0e5836d0fea1fcc07587ff1036051c05f80f905bd02fe09d81cb0866095408380d3017e037201ac0e7029a04ec0e5836d006a063407487f50fe61ffc40d82e101f30cfc7f440eb820e039c09d81cb0866095406980bf0b9e3a9a074c10701ce053409d81cb06da10cc12a80d3017e097c12d85ff0682) (ReplayFast.packedGroup 6 0x3dc00585ad12da025405583db00a602f4320819116b602d451c40ab894211e41f8803e802300440554117811a0ab40f840ab8286052c08183fd07e2225c01381210155043e06b8a2a81d70204005810301fe19b433780af09fe046490787110d0e03ac4c28977118e261a075c0eb03120494337866d02321c44087818d01fe061c08181a127ae1ecc5bb859b0d0e02bc098800b02fe170c0d480d3241e13fc33180d7010217fc0bc8ac5022e1eb45728137145905e690781790e5622b43d881171542231c563411780f6020c08b811103c603644a88256823303fc0758189024a043c0c681870cde05fc0ce82f30cda0fc405f8118833b166c883418d88f2063208cc11903d2049c0ee9078821f03ac081804d0b3a043c33780ae808b4e0c2e1804481d7068c1f8866d017a03ac337815881d727fc8c88887004e0672046c08d047d008607581a503c200820d2ce63039a40e20d1c0970cd60fc403040359e5e07247184013806a004a032c0650025067e0e1801283373dec00940b98172004a0ccc1eb002500fe01f8012831b461400940bb8176004a059c0b3002504de09b8012830b237c0094135826a004a0c0c56d002505be0b7801280eb01d4009412b8256004a07fc0ff002502ae05580128137026c009417f879a004a033c067002502b605680128237046c009417b919a004a0b9c8c3002505b63ae801282d31f7c00941678dd6004a0b0c86d0025057e413801282bb12b4009415b8fc2004a0acc1db002505463898012829f1bcc009414d845e004a044c0890025052e2ca8012828f084c0094143968a004a09ed14b002504ee8d6801282633804009411fa292004a089d1450025043e8a78012820714a400940f98a56004a07bc50d002503c63b2801281df14b400940e58ee6004a06ec7770025035e0d7801281ab1dac00940af8a9a004a03ec54b0025018e2878012809707348524049a3c6004a01dd10f002500de44c801b224d00d6288876f0a9900360098177001a00d4379400d801a05dc0098049001600ec04c8189009a012c023910f006e02bc3b7806305e603dc1bb85e512ba1fb406a807d00a2031a03ec127037e3b3c795907f021601f206ac7a112f628f406a8ead01da042c78240d581aa08940f38ec3208e043c81c40d59dba03bc85240638076003404c80af006e012c026801b0092004c0da800b007214bc0bb80630d720354334866f0b4e4ce446840d58d720df4334866f057212942d3857b0c72196449840af8ce200de006803b009a004c023804b03120264024800b007214bc0bb854d079a144401b86f100ca17bc2c980af268a199c8d640afa21e0a8435c80e501e202fc77580ef1ff901960328bdd0caa1fb48d640658d72040c01580dc8077003400981b5001614bc0bb803b229215344438064809f013c057936b03924262057c1cd021a3ce2027ce871d1e049c73f403b8ce200340bb8887012d00361fe803b015e004c0068481005e01d423f804f01aa06240ac80f681ab0b0c0248177012e12ec06b8130815f004c01d835305860034240802f0092002c2978177014a05fc0c580af012e035425d80d6815f047c4f987a7027e02bc485914b26be228a01dc049001a138c27a84f30a5e00ec00581770976062c4b28324801b0ff407c800d032a064c01740f9802614bc0bb84c50dc601242a6803701f2044a08cd09920e2079484741138a5e153428886b9017e040e85990af024e428207cc013001606d48a4852f0a9a01241f4806507fa08f405240e58d7241f48578ee31eea260c24980e480cb019404b400d802614bc0bb84c507fa01242a58027001a46fc1f4842f005e05ec0c4805f8ce2025a024c01300be0ff40138049005e0654217809a8093004c286817708f2053c024818a81171dbc009404f8cca19ac027808a817b02f407c8dcb0392331207cc1cd024e333205ec0bd199103de92582710366012c11b81c081eb148c1c3830281e342740df908681df096403f40eba06e411c0798e6481cf06fc0f08e84819307140508269214902f66e381c51bbd002e0d9800a816f030420c823e814307840e6907681270cb454c408582da06640c0406580ca09a403040658a1a03aa030c06120fa424c0f08e8880c3018483981cd1ced01860df80f31d0100de271817709c2056c26286e30a1e143409f835301ce139401b8097047605dc161866700c2270c485834904720352030cd590c9d00de0ad854b01ce14340bb84e309c2131437182c303124b0c1a489c30fda43848d640358dc6257a00bc11901f1004e0058081006a052c030803702ce00e40b4818d029a03dc64b86c1019204f400b80b70102052c0c68093029a004c03f8061006e059c15080f50ba6206c8629129028e00e40e3889e80c3020401a814b027a063407b8017012602dc0a68185017a1c8c0b48143103200e485f8167060e028424e80f4806f0204404403582a2020401a8185102a036429c814d02861f0c00786dd13da032407a8113031900d609e8017016e02040a6801300fe00d407a806102d216d41238166806b02040a6813d002e02dc39188190ff2019401b813b006a06da032c081029a04f400b80b70e46206440080d901c2059c1d3844502ae2094360892480c3483c0a1403780260ab403f40358102053409e827705f2005c049882d00c2))) (q (q (ReplayFast.packedGroup 6 0x2647e89d7133a0cac4e54003830203941f88161003a000c02e85e90aba025a001c01d07e20604075800302c2039400691dd0052025c33988630aba1e0414f83e908be256c018800903c600d40478a3c806b042c0868132801303b49b580d1022a06e40e98035021202a43eb8e3d001238fa014c14f07e200348ee808107f60074272818101d600e40b081030016178413480230cce1b540d09355015a45440c1802905123fd41508b0c80530084001800b009633e402b862f0c1a05f40148c5a80af28f40f18057094603b202bc1e30291012e08082a101a6016a022c0f11f5d00fe031814e807b039438840238cce17a401180710571000e00183c501ce00fc0798e7c800700f402280590006019403180f9084e044c0cf80530096165c2dc894300ae3bdc4fc818a80cb011403280039bee36e42cb800280cb016403280a120dd019602c8045007a0194033809b04d242540e680c880cf00dc025406589ca016402280650097012c84a406581f2019202cc0451cea3a2c2cb805907ce0fac07b801b1132040c032c671015d01662cb8cd3007a03e4213811300a60fb405d811f0cca2702022c0451d0a049c73e4045838a072484540438226019c02983ed0ad6159c46c8484808301f4320403fa0ee039c845402d9d9a077476e4029865e0cb460640238af61924016401d801600a400e801f809a01bc79f401d830e00a4011803f008203ac02183f1033e003400587a9003a4ea40228189031a03fc005818707e200a403780a5003e1ea400680d70102040c33880af02fe04ec27384e904764d14146829502a60a841be85f8808b1e84022807903ba409c85290a71fc63b7410b855a808b411c80c9089034e087c5b0404381d6010401f80230052061c0c480d70016040c02281a10206057c1f8865511ba117c00e85e12752010c3d08a2312f60384535404581fe03ac0c4818d00520204005804507e2067c32a864d27521ea433486670572491403240458052002c1f8801c80873c4c78f8ef51e5a3cdc79a8043087216bc10f8582808300a4020403f805200fc020d1dd07e2003201fc1870052008c81c804503123d9c7cb812f01ae002c257901100d2058c3e387eb01c600fc020841d268a3f3413b821703f901167cb82f905fe4774808403f80463ca4014800b007e011c03783f1014900fe011800b1d9a41ac08580eb089e1e844bd40238052002c03783f1014a011c01f80451d7e00ec02c8f1b01d60214011903680b3002c01483f1007e01140c38f8f001a47747ff84af01ae06247b080590616410c6c78d8d281e01f4822405980d21ea47de81b9025e01bc05280471d7e00c48e287c10f8e1dfc3f580a91e364d1422f827700d640fa022c03f001601bc01483f1014a011c018800d23ba1ea40c4818701ae12bc02c80451f5a3dfc75481bb00d204bc17f81630f821f1c3bf87eb01523c049a2845f04ee3f44035c5b304050116005808101ae06240c38029031a0fc400687a923ba00fc02c806b008a12445228225042e404c80a85b923a901ae0c687a923ba01bc02c8103241e06840358225042e404c2dc866d0bc2199c2bd81050c7101ae51f806f014a00c40358491091628e48ee808d01aa3252046c5bf011a4ffc5d0408d918e291a035c2d716c62d4c5ae880f16da122c0cb8b6a80b33d047a48f5b042e0bfc51b404598ca2e441968c46807f00fc1f881bf001601bc01480a5008e00348ee87a9031206340c3803b01d603b40228f431eba052417f821716c101160df848f05ae011475c81412039011610b8a3e807f0fc40df800b00de00a405280470312063401d80eb010a48fc7b14023821625ea00ec01d00460292014c0290146003404880990312035c040810302de057c0ad805901d6009c01f83ed0f4e22a4869859905e6153c24086c5005e02c4062806b054a0ea201fc0eb033e00a60c480a3013204ac0c68045005200fc5614079a07207748294045807e002c4c1403f81d606240518099025606340c3800b0206046c046897b01ca17a415680450462081c069857d0f42021404a803f00f23e5407e900e812b06fc093907f087a3b3a046d20f01d6062405180990256063400680d7010200a407285e90ce60a94387863301861b045118ac70a4e1d1445e87d3060e29aa02cc10301ee11e40ac80810312153c0008e09094d011607580e50bd2192c02e403f813e00a4051817112f900a611e80a3086600cc075804500521e840f280588053028c01f84330066011401c845f0052016611880a303c60854257900f0b5e40dc0c481871eca45d47ca4029813e10cc06982552752029c01480a303c6026410a81d502e207945128f2d01be03841189019037616bc0ff87e521e21dfc14b80ed03b205547b5812f02c9011605184330066078c8368171008a08c480d40458146003482481871f3a0bfc549403f814610cc0198103008a028c0f1809f08664ea401f404583c610cc2178461024600fe06382ad010500463388060800300043388158800300040c68189012d000600885a10002061c03788a90089000600885a1094211e407b8103031605d40b5817709860234000912d00b202540ca803f09fa0fdc218857b0d3e045c0f7408d802212842d080eb011a1a7c3d983fb11ba1cea046c479002212840c5810302ee02348ee83310986) (ReplayFast.packedGroup 5 0x2c00480071306000c2f580a3012e0004072805d01ae047c2d08471130e062c0a681390331001e0038003001217ac040898301ca1c3c3608c9712ed001e0048185141e000c2f580a3012e039402e80d70e1e001c1528151023e191c05c8b4c801306144c28983001a004c004897b0a160042009c0170026003400d89870a4a49c406c80ef015e1394952401b81ae25aa009c0d7001a0dac85f88190026265c4c4815d13162654402814d131d004e009801781ca03c45084013801a05444c38525217e20643e7879106d605740bd80450d82004c23b83b70971004e4d189c5100a2772008c003060205b2006c08112ed0026031814f1305000e000800301ca002400691810e1d003600480011349002600180010012243c33380ac8013000c0728001012e047c02480f70cc1000e04080010012000c44f801710c600dc11f804d10ba0c9a001c0090002000c005803b00220ab402880c7005a049c0df8ece8013000c0008009003603e40b48013001a0044005803b113e0a8c04b87a9230200ac337822902fa3184648887b01ea1b2c0c3832518890036005801b000600ec006800880232694008401b8012002c0018001113e46dc00f801b148a0cc413c81128037002c00f91b70002227c4318331001b269c0f18b8a80130004006889f236e005c4318008802f000c03187e70cde0122006c00100160a8c0b4800d113216e403b85ef01d219c40a2400d913e002c04b87a90013186c52240038002000c00480630016278c8108135023e005c09e40038002000c004c00b019e100444c856703be025c09180470165000e06b800b0002018c31380c5019603e402480270006064c017806f00e602f433291c88007067c21380f9008601540eb400182060fc4004800100c6009c001800d00a6110c06289f507fa00ba006c00101d6044a001c0090002018c07587e7020604c40058eff0cd24722000c0030016260c00483f1001a000409f83f1001200040198269053e000c2ae808b097a006c0278993017d006e05e80270081000606e8003000100360a8800907e2218c001800b006609a42ae8781053e27fc0cd800d0036014400e817313ca02fa00ece271dc20724772401b93fe0a7c43181d102e5003600483f10aba27fc0cd83e70ace0fa400d82690066218c001800d00160074028809d055a084405f8129148900761f8800d00120f9c001859913fe0a7c1348033001600e4339817f022a18cc0ab81e3004a42f46484009803a0fc4030801d00bd000e0b083f10302000c2ae82690079000e1f8800b000603940068103010203ac057801d09ca025c2f485db0bc2008400493550045)) (q (ReplayFast.packedGroup 4 0x195422f90e1000a06e400a8011044a085c7af8f8d2026409c00c8f14802b01b400840138016039400185e70e1e170c7eb8049001e0024003810701022374125849b01f60ae2008ca15146629243db8a38801f002c00185e70146025c15280e500ba16847eb80d70012001c0838161023e237405c83ee801b000c00585e701ca0004008800d0146017404b870f08e2062c08e8161016d0036008800d0006002c2f3800f01ca0204004800700262aac1c28ac50106005c85f8819278e2a24972870f1fae005200bc009000e004c008800b001e2b14041800d259a0a8453a40158b86092a009c00b001e291c0b08003001603942f380130ce600240038081001e2aac00683850022035c0838049015a036493987d10f62044403d80972272030406d8b0c8027002400380810016003c555800d0a4a18cc009865514e9004e1c280e1166e1f4485f87b10ff620640888285050e087419c4011807e002a006c0d70016003c516400b801a002c0a38ae0801b0204554836b0012043c292800b01de03c40b3814702ba056c0038001158629cc59b80150f9a1fcc1cc807f02f64b840228093010e0d442418a45228e2a1a005c00b01022aa2005c1850e922b8c38b810f070a0024003818f076620640de8ae1025a022456140098002020400582a2800f) (q (ReplayFast.packedGroup 2 0x394001811f02c2003c00685e701020024003800102da1c3c7eb85c3000a11c406680c10b42062c125811d066201fc51e886914710046007800b0012001c083808102ba21bc15c40058006002c2f38421030e0624072870f0b8605b4007800d00ea035c0408009000e00044058c3d04ae029c00985a31006) (ReplayFast.packedGroup 0 0x110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31753 : (runProg 6 (evenMask 217) (s31753,get4 s31753 0) p31753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 51] [12] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h88 h92 h99 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s31753 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7580 u92 92) u104 104),(R u1 Z3 1)⟩,⟨Z960,Z4875,Z960,Z960⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5571,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2742,Z6674,Z2742,Z2742⟩⟩,⟨⟨Z160,Z3820,Z7756,Z160⟩,⟨(R Z1169 u24 24),(R (R Z5120 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5786 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4167 u14 14) u78 78),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨(R u45 Z2330 45),(R Z6100 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z7085,Z3080,Z3080⟩⟩,⟨⟨Z564,(R (R Z4763 u14 14) u78 78),Z564,Z564⟩,⟨(R u29 Z1554 29),(R Z5379 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6436,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z7312 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7609 u104 104),(R u65 Z22 65)⟩,⟨Z999,(R (R Z5063 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1870 u104 104) u108 108),Z5624,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u120 Z2773 120),(R Z6723 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u76 Z185 76),Z3866,(R (R Z7816 u64 64) u104 104),(R u76 Z185 76)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5139 u14 14) u78 78),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z2182,(R Z5861 u60 60),Z2182,Z2182⟩,⟨Z2983,Z6907,Z2983,Z2983⟩⟩,⟨⟨(R u88 Z385 88),Z4258,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1408 u92 92),(R Z5282 u60 60),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2386 45),(R Z6192 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z7122 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z756 80),Z4790,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1592 93),Z5417,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2556 113),(R Z6516 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z7373 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7694 u92 92),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R (R Z5082 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z5670,Z1956,Z1956⟩,⟨(R (R Z2812 u39 39) u56 56),(R Z6778 u64 64),(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩,⟨⟨Z270,(R (R Z3978 u14 14) u78 78),Z270,Z270⟩,⟨(R u29 Z1261 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u99 Z2233 99),(R Z5988 u92 92),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z2999,(R (R Z6984 u92 92) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4386,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1474 29),Z5322,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6280,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z7178,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4816,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5463,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6565 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3424,(R (R Z7515 u92 92) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R Z7724 u92 92),(R u1 Z90 1)⟩,⟨(R Z1119 u24 24),(R (R Z5101 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5722 u60 60),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u120 Z2868 120),(R Z6817 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z308,(R (R Z4142 u14 14) u78 78),Z308,Z308⟩,⟨Z1329,(R (R (R Z5190 u14 14) u60 60) u78 78),Z1329,Z1329⟩,⟨(R u109 Z2313 109),Z6030,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3034,(R Z7019 u108 108),Z3034,Z3034⟩⟩,⟨⟨(R Z535 u12 12),Z4570,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1498 93),Z5354,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2501 49),Z6382,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3296,(R Z7238 u92 92),Z3296,Z3296⟩⟩,⟨⟨Z926,Z4848,Z926,Z926⟩,⟨Z1756,Z5526,Z1756,Z1756⟩,⟨(R u120 Z2665 120),(R Z6632 u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3496,(R (R Z7545 u64 64) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3585,(R Z7584 u92 92),(R u1 Z7 1)⟩,⟨Z980,Z4888,Z980,Z980⟩,⟨Z1831,Z5580,Z1831,Z1831⟩,⟨Z2754,Z6682,Z2754,Z2754⟩⟩,⟨⟨(R Z165 u12 12),Z3825,(R (R Z7797 u104 104) u108 108),(R Z165 u12 12)⟩,⟨(R Z1173 u24 24),(R (R Z5125 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2139,Z5801,Z2139,Z2139⟩,⟨Z2952,(R (R Z6868 u64 64) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z354,(R (R (R Z4177 u14 14) u60 60) u78 78),Z354,Z354⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨(R u45 Z2335 45),(R Z6138 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3100 u92 92),Z7093,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4768,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1564 29),Z5385,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6448 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R Z7617 u64 64) u108 108),(R u65 Z28 65)⟩,⟨Z1009,(R (R Z5068 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u109 Z1905 109),(R Z5644 u60 60),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R Z6730 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z195 1),Z3875,(R Z7820 u108 108),(R u1 Z195 1)⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨(R Z2186 u108 108),(R Z5926 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2987,Z6949,Z2987,Z2987⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4277,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨Z1414,Z5297,Z1414,Z1414⟩,⟨(R u109 Z2409 109),Z6214,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3182 u64 64),(R Z7130 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z776,Z4798,Z776,Z776⟩,⟨Z1604,Z5433,Z1604,Z1604⟩,⟨Z2575,(R (R Z6530 u64 64) u92 92),Z2575,Z2575⟩,⟨Z3386,Z7390,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3730,(R (R Z7706 u92 92) u104 104),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R (R Z5087 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z5691,Z1969,Z1969⟩,⟨(R u120 Z2817 120),(R Z6798 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z289,(R Z4038 u60 60),Z289,Z289⟩,⟨(R u93 Z1292 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2244,(R Z6002 u108 108),Z2244,Z2244⟩,⟨Z3017,(R (R Z6991 u64 64) u92 92),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z489 76),Z4426,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1484 93),Z5330,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),(R Z6292 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3244,Z7205,Z3244,Z3244⟩⟩,⟨⟨Z883,Z4826,Z883,Z883⟩,⟨Z1725,Z5476,Z1725,Z1725⟩,⟨Z2628,(R (R Z6604 u104 104) u108 108),Z2628,Z2628⟩,⟨Z3430,(R (R Z7521 u64 64) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R (R Z7731 u64 64) u92 92),(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z5105 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2048,(R Z5740 u60 60),Z2048,Z2048⟩,⟨(R u120 (R u88 Z2875 88) 120),(R Z6833 u92 92),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4147 u14 14) u78 78),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1351,Z5194,Z1351,Z1351⟩,⟨(R u109 Z2317 109),(R Z6057 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,Z7029,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z541 76),(R Z4662 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1502 29),(R Z5360 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6400 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u120 Z3301 120),(R Z7256 u64 64),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z930,Z4853,Z930,Z930⟩,⟨(R Z1760 u97 97),Z5532,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u120 Z2672 120),(R Z6644 u108 108),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3503,(R Z7550 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,(R Z7590 u108 108),(R u1 Z11 1)⟩,⟨Z986,(R Z4902 u60 60),Z986,Z986⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨(R u120 Z2762 120),Z6696,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u76 Z175 76),Z3847,(R (R Z7801 u104 104) u108 108),(R u76 Z175 76)⟩,⟨(R u88 Z1180 88),(R (R Z5129 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2152,(R Z5815 u60 60),Z2152,Z2152⟩,⟨(R Z2968 u60 60),(R Z6873 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4183 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1386,Z5261,Z1386,Z1386⟩,⟨(R u109 Z2358 109),Z6152,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z7099 u104 104),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4775,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5400 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),(R (R Z6501 u92 92) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,(R (R Z7345 u92 92) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7625,Z35⟩,⟨(R u88 Z1021 88),(R (R Z5073 u14 14) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1917 109),Z5656,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2785,(R Z6740 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z226 65),Z3879,Z7835,(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5150 u14 14) u78 78),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z2199,Z5958,Z2199,Z2199⟩,⟨Z2991,Z6957,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z420 1),(R Z4302 u60 60),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1436 u12 12) u60 60),Z5306,(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2420 109),(R Z6232 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3202,(R Z7148 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4803,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5447,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),(R Z6542 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3395,(R Z7494 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R (R (R Z7711 u64 64) u92 92) u104 104),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R Z5091 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1974 u104 104),(R Z5705 u60 60),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R u103 Z2821 103) 120),(R Z6805 u64 64),(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨Z296,(R (R Z4127 u14 14) u78 78),Z296,Z296⟩,⟨Z1307,(R (R Z5177 u14 14) u78 78),Z1307,Z1307⟩,⟨(R (R Z2267 u12 12) u60 60),Z6010,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3024 u60 60),(R Z7000 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z501 76),Z4470,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1489 93),Z5339,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),(R Z6360 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,Z7210,Z3260,Z3260⟩⟩,⟨⟨Z901,(R Z4835 u60 60),Z901,Z901⟩,⟨Z1737,Z5498,Z1737,Z1737⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6612 u104 104),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3464,Z7527,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R Z7745 u104 104),(R u65 Z126 65)⟩,⟨(R u88 Z1137 88),(R (R Z5110 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5750 u60 60),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z6841 u108 108),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4153 u14 14) u78 78),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1356 u92 92),Z5208,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6072 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,(R Z7042 u92 92),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4754 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1509 29),Z5364,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),(R Z6417 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u120 Z3305 120),(R Z7268 u104 104),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z934,Z4859,Z934,Z934⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5537,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2682 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3527,Z7555,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R (R Z7605 u104 104) u108 108),(R u1 Z18 1)⟩,⟨Z992,(R (R Z5059 u14 14) u78 78),Z992,Z992⟩,⟨(R u99 Z1847 99),(R Z5614 u60 60),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2769,(R Z6708 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z181 76),Z3855,(R Z7805 u104 104),(R u76 Z181 76)⟩,⟨Z1193,(R (R (R Z5135 u14 14) u60 60) u78 78),Z1193,Z1193⟩,⟨Z2172,(R Z5844 u60 60),Z2172,Z2172⟩,⟨Z2976,(R Z6882 u64 64),Z2976,Z2976⟩⟩,⟨⟨Z380,Z4214,Z380,Z380⟩,⟨Z1403,Z5267,Z1403,Z1403⟩,⟨(R Z2381 u78 78),Z6172,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7105,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z745 u16 16),Z4786,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5409 u60 60),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),(R Z6509 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z7361 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R (R Z7690 u92 92) u108 108),(R u1 Z39 1)⟩,⟨(R u88 Z1028 88),(R (R Z5077 u14 14) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1936,Z5662,Z1936,Z1936⟩,⟨(R (R Z2808 u39 39) u56 56),Z6751,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z247,Z3883,(R Z7848 u64 64),Z247⟩,⟨(R u88 Z1248 88),(R (R Z5155 u14 14) u78 78),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R Z2215 u35 35),Z5976,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2995,(R Z6963 u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z446 65),Z4362,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1470 29),Z5316,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2424 109),(R Z6264 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3208,(R Z7155 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4812,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5454,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6552,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3413,Z7499,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7718 u92 92),(R u65 Z71 65)⟩,⟨Z1114,(R (R Z5096 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5716,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u103 Z2829 103),(R Z6811 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z300,(R (R Z4135 u14 14) u78 78),Z300,Z300⟩,⟨Z1322,(R (R Z5182 u14 14) u78 78),Z1322,Z1322⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3030,(R Z7013 u104 104),Z3030,Z3030⟩⟩,⟨⟨Z530,Z4507,Z530,Z530⟩,⟨(R u93 Z1493 93),Z5347,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),(R Z6372 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u120 Z3292 120),(R Z7216 u92 92),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z920,Z4839,Z920,Z920⟩,⟨Z1752,Z5510,Z1752,Z1752⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6625 u64 64) u104 104),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3489,(R Z7541 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3810,(R Z7751 u108 108),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1160,(R (R Z5115 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z2110 109),Z5760,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2908 49),(R (R Z6856 u104 104) u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4162 u14 14) u78 78),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,Z5223,Z1360,Z1360⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3049,Z7055,Z3049,Z3049⟩⟩,⟨⟨Z550,(R (R Z4758 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1533 93),Z5373,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6426,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3313,Z7285,Z3313,Z3313⟩⟩,⟨⟨Z943,Z4867,Z943,Z943⟩,⟨(R u99 Z1800 99),Z5544,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3536,Z7562,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R Z7581 u92 92) u108 108),(R u1 Z4 1)⟩,⟨Z962,Z4883,Z962,Z962⟩,⟨Z1818,Z5572,Z1818,Z1818⟩,⟨Z2743,Z6676,Z2743,Z2743⟩⟩,⟨⟨(R Z162 u12 12),Z3821,(R Z7758 u64 64),(R Z162 u12 12)⟩,⟨(R Z1170 u24 24),(R (R Z5121 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2128 109),(R Z5787 u60 60),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R Z6863 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4169 u14 14) u78 78),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1370,Z5236,Z1370,Z1370⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3083,(R Z7087 u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R (R Z4765 u14 14) u60 60) u78 78),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1555 29),Z5380,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6440,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R Z7313 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7610 u104 104),(R u65 Z24 65)⟩,⟨Z1003,(R (R Z5064 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1871,(R Z5635 u60 60),Z1871,Z1871⟩,⟨(R u120 Z2774 120),(R Z6724 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3868,(R (R Z7817 u64 64) u104 104),(R u76 Z187 76)⟩,⟨(R u88 Z1232 88),(R (R Z5141 u14 14) u78 78),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2183 u108 108),(R Z5866 u60 60),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2984,(R Z6909 u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4266,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R Z1409 u92 92),Z5293,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2394 45),Z6196,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3176,(R Z7123 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u80 Z757 80),Z4792,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2557 113),(R Z6520 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3373,(R Z7374 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7695 u92 92),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R (R Z5083 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1957,Z5675,Z1957,Z1957⟩,⟨(R Z2813 u39 39),Z6793,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z277,(R (R Z3979 u14 14) u78 78),Z277,Z277⟩,⟨(R u93 Z1281 93),(R (R (R Z5162 u14 14) u60 60) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2235 99),Z5992,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3011,(R (R Z6985 u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4414,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1475 29),Z5326,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6284,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7180 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4817,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5464,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6568 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3425,(R Z7516 u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R Z7725 u92 92),(R u1 Z91 1)⟩,⟨(R Z1121 u24 24),(R (R Z5102 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z6829 u92 92),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z314,(R (R Z4143 u14 14) u78 78),Z314,Z314⟩,⟨Z1341,(R (R (R Z5191 u14 14) u60 60) u78 78),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3035,(R (R Z7021 u64 64) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z536 u12 12),(R Z4578 u60 60),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),Z5356,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2502 49),Z6384,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3297,(R (R Z7240 u92 92) u104 104),Z3297,Z3297⟩⟩,⟨⟨Z927,Z4849,Z927,Z927⟩,⟨Z1757,Z5527,Z1757,Z1757⟩,⟨(R u120 Z2667 120),(R Z6634 u108 108),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3498,(R Z7546 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3586,(R Z7585 u92 92),(R u1 Z8 1)⟩,⟨Z983,(R Z4891 u60 60),Z983,Z983⟩,⟨Z1832,Z5588,Z1832,Z1832⟩,⟨(R Z2755 u56 56),Z6684,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z166 u12 12),Z3830,(R (R Z7798 u104 104) u108 108),(R Z166 u12 12)⟩,⟨(R u88 Z1175 88),(R (R Z5126 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2149,(R Z5808 u60 60),Z2149,Z2149⟩,⟨Z2953,Z6869,Z2953,Z2953⟩⟩,⟨⟨Z357,(R (R (R Z4178 u14 14) u60 60) u78 78),Z357,Z357⟩,⟨Z1380,Z5247,Z1380,Z1380⟩,⟨(R u45 Z2337 45),(R Z6140 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7094 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4770,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1565 29),(R Z5387 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6493 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R Z7324 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7618,(R u65 Z29 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z5070 u14 14) u60 60) u78 78),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6734,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z206 1),Z3876,(R (R Z7822 u64 64) u108 108),(R u1 Z206 1)⟩,⟨(R u88 Z1238 88),(R (R Z5146 u14 14) u78 78),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2187,Z5935,Z2187,Z2187⟩,⟨Z2988,(R Z6951 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4278,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨Z1415,(R Z5300 u60 60),Z1415,Z1415⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6216,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3183,Z7131,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4800,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u49 Z2576 49),(R (R Z6531 u64 64) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3390,(R Z7490 u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3732,(R (R Z7707 u92 92) u104 104),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R Z5088 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),Z5697,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2818 120),(R Z6799 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z292,(R (R Z4122 u14 14) u78 78),Z292,Z292⟩,⟨(R u93 Z1293 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2247,(R Z6004 u108 108),Z2247,Z2247⟩,⟨Z3018,(R Z6993 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z495,Z4430,Z495,Z495⟩,⟨(R u93 Z1485 93),Z5333,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2477 80),Z6350,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3256,(R Z7207 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z894,Z4827,Z894,Z894⟩,⟨Z1733,Z5480,Z1733,Z1733⟩,⟨Z2638,(R Z6606 u104 104),Z2638,Z2638⟩,⟨Z3460,(R Z7523 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R (R Z7741 u104 104) u108 108),(R u65 Z115 65)⟩,⟨(R u88 Z1133 88),(R (R Z5106 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2052 u39 39),Z5741,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2877 120),(R Z6834 u92 92),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4149 u14 14) u78 78),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1353,Z5197,Z1353,Z1353⟩,⟨(R u109 Z2318 109),(R Z6060 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R Z7035 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4751 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1504 29),Z5361,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z6406 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3302,(R (R Z7265 u104 104) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z931,(R Z4856 u60 60),Z931,Z931⟩,⟨(R Z1761 u97 97),Z5533,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u120 Z2673 120),(R Z6648 u108 108),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3505,(R (R Z7551 u64 64) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7591,(R u1 Z12 1)⟩,⟨Z988,Z4903,Z988,Z988⟩,⟨Z1836,(R Z5605 u60 60),Z1836,Z1836⟩,⟨(R u120 Z2763 120),(R Z6700 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u76 Z176 76),Z3850,(R (R (R Z7802 u64 64) u104 104) u108 108),(R u76 Z176 76)⟩,⟨(R u88 Z1181 88),(R (R Z5131 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2156,Z5816,Z2156,Z2156⟩,⟨(R Z2970 u60 60),Z6876,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4186 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1400,Z5262,Z1400,Z1400⟩,⟨(R u109 Z2360 109),Z6164,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3105,(R Z7100 u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4778,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5401,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2549 113),(R (R Z6504 u92 92) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,(R (R Z7352 u64 64) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7626 u64 64),(R u1 Z36 1)⟩,⟨(R u88 Z1022 88),(R (R Z5074 u14 14) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨Z2787,Z6742,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7841 u64 64),(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z5151 u14 14) u78 78),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z2205,Z5960,Z2205,Z2205⟩,⟨Z2992,(R Z6958 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5310 u60 60),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3205,(R Z7150 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4804,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5449,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6544 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3397,Z7495,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R (R Z7712 u92 92) u108 108),(R u65 Z68 65)⟩,⟨Z1091,(R (R Z5092 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u120 Z2822 120),(R Z6807 u92 92),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4130 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1309,(R (R Z5178 u14 14) u78 78),Z1309,Z1309⟩,⟨(R (R Z2268 u12 12) u60 60),Z6012,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3026,(R (R Z7009 u104 104) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z505,Z4471,Z505,Z505⟩,⟨(R u93 Z1490 93),Z5340,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3261,Z7211,Z3261,Z3261⟩⟩,⟨⟨Z906,Z4836,Z906,Z906⟩,⟨Z1749,(R Z5500 u60 60),Z1749,Z1749⟩,⟨(R Z2651 u56 56),(R Z6616 u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3465,Z7529,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3797,(R (R Z7747 u64 64) u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1140,(R (R (R Z5112 u14 14) u60 60) u78 78),Z1140,Z1140⟩,⟨(R Z2056 u56 56),Z5754,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R Z2887 u104 104) 120),Z6842,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4154 u14 14) u78 78),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1357 u92 92),Z5217,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6074 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3046,(R Z7045 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4755 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R Z6418 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u120 Z3307 120),(R (R Z7271 u64 64) u104 104),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z936,Z4862,Z936,Z936⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5540,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2693 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3528,(R Z7556 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7606 u104 104),(R u65 Z19 65)⟩,⟨Z993,(R (R Z5060 u14 14) u78 78),Z993,Z993⟩,⟨(R u99 Z1848 99),Z5615,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2770,(R Z6712 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z182 76),Z3856,(R Z7810 u104 104),(R u76 Z182 76)⟩,⟨Z1200,(R (R Z5136 u14 14) u78 78),Z1200,Z1200⟩,⟨Z2179,(R Z5850 u60 60),Z2179,Z2179⟩,⟨Z2978,Z6888,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z381 80),Z4218,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1404,Z5270,Z1404,Z1404⟩,⟨Z2382,Z6178,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7118 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4787,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1583 93),Z5410,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2553 113),(R Z6510 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R (R Z7370 u104 104) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R Z7691 u92 92),(R u1 Z40 1)⟩,⟨Z1031,(R (R Z5078 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1937,Z5665,Z1937,Z1937⟩,⟨(R Z2809 u56 56),(R Z6753 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z250,Z3884,Z250,Z250⟩,⟨Z1254,(R (R Z5156 u14 14) u78 78),Z1254,Z1254⟩,⟨(R u99 Z2229 99),Z5978,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2996,Z6965,Z2996,Z2996⟩⟩,⟨⟨(R u65 Z447 65),Z4375,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1471 29),Z5318,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,(R Z6268 u108 108),Z2435,Z2435⟩,⟨Z3209,(R Z7162 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4813,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5457,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u113 Z2605 113),Z6556,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3417,(R Z7500 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3761,(R Z7719 u92 92),Z87⟩,⟨(R Z1116 u24 24),(R (R Z5097 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5718,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R u103 Z2830 103),Z6812,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z302,(R (R Z4137 u14 14) u78 78),Z302,Z302⟩,⟨Z1323,(R (R (R Z5184 u14 14) u60 60) u78 78),Z1323,Z1323⟩,⟨(R u45 Z2304 45),(R Z6026 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3031,(R (R Z7015 u64 64) u104 104),Z3031,Z3031⟩⟩,⟨⟨Z531,Z4511,Z531,Z531⟩,⟨(R u93 Z1495 93),(R Z5349 u60 60),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2496 49),(R Z6376 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,Z7217,Z3293,Z3293⟩⟩,⟨⟨Z922,Z4840,Z922,Z922⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u120 Z2659 120),(R (R Z6626 u64 64) u104 104),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3491,(R Z7542 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3811,(R Z7752 u108 108),Z141⟩,⟨Z1161,(R (R Z5116 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z2115 109),Z5772,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z6857 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4163 u14 14) u78 78),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1362,Z5224,Z1362,Z1362⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3050,(R Z7060 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z554,(R (R Z4759 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1535 93),Z5375,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6428,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3317,Z7307,Z3317,Z3317⟩⟩,⟨⟨Z954,Z4869,Z954,Z954⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5550,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2726 113),Z6664,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3540,(R Z7563 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7582 u92 92),(R u1 Z5 1)⟩,⟨Z967,(R Z4886 u60 60),Z967,Z967⟩,⟨Z1829,(R Z5578 u60 60),Z1829,Z1829⟩,⟨Z2751,Z6678,Z2751,Z2751⟩⟩,⟨⟨(R Z163 u12 12),Z3823,Z7761,(R Z163 u12 12)⟩,⟨(R Z1171 u24 24),(R (R Z5122 u14 14) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2133 u97 97),(R Z5799 u60 60),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2942,(R Z6864 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z347,(R (R Z4170 u14 14) u78 78),Z347,Z347⟩,⟨Z1374,Z5237,Z1374,Z1374⟩,⟨(R u45 Z2332 45),(R Z6128 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3089,(R Z7088 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4766 u14 14) u78 78),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1556 29),Z5381,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6444,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,Z7314,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7611 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1004,(R (R Z5066 u14 14) u78 78),Z1004,Z1004⟩,⟨(R Z1894 u39 39),Z5636,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2775 120),Z6725,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z190,Z3873,(R Z7818 u108 108),Z190⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5142 u14 14) u78 78),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R Z2184 u108 108),Z5868,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2985,Z6946,Z2985,Z2985⟩⟩,⟨⟨(R u80 Z390 80),Z4270,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1410 u92 92),(R Z5295 u60 60),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2395 45),(R Z6204 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3180 u64 64),(R (R Z7127 u64 64) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4793,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1594 93),Z5430,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),(R Z6524 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3382,(R (R Z7376 u64 64) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,(R (R Z7696 u64 64) u92 92),(R u1 Z45 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z5085 u14 14) u60 60) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1967,(R Z5677 u60 60),Z1967,Z1967⟩,⟨(R u120 Z2815 120),(R Z6795 u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z283,Z4003,Z283,Z283⟩,⟨(R u93 Z1286 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2238 u108 108),(R Z5998 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3012,(R Z6986 u92 92),Z3012,Z3012⟩⟩,⟨⟨(R Z483 u12 12),Z4418,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1477 29),Z5328,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6288,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3237,Z7202,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4819,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,Z5471,Z1712,Z1712⟩,⟨(R u113 Z2616 113),(R (R Z6601 u104 104) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3427,(R Z7517 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R (R Z7726 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R u88 Z1122 88),(R (R Z5103 u14 14) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2043,(R Z5735 u60 60),Z2043,Z2043⟩,⟨(R u120 Z2871 120),(R (R Z6831 u92 92) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4145 u14 14) u78 78),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1342,(R (R Z5192 u14 14) u78 78),Z1342,Z1342⟩,⟨(R u109 Z2315 109),Z6048,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,Z7024,Z3037,Z3037⟩⟩,⟨⟨(R Z537 u12 12),(R Z4579 u60 60),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1500,Z5357,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6392,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u120 Z3298 120),(R Z7249 u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z928,Z4850,Z928,Z928⟩,⟨Z1758,(R Z5529 u60 60),Z1758,Z1758⟩,⟨Z2669,(R Z6636 u108 108),Z2669,Z2669⟩,⟨Z3500,(R Z7547 u108 108),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R (R Z7587 u64 64) u92 92),(R u1 Z9 1)⟩,⟨Z984,(R Z4895 u60 60),Z984,Z984⟩,⟨Z1833,Z5591,Z1833,Z1833⟩,⟨(R Z2756 u56 56),(R Z6686 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z167 u12 12),Z3843,(R (R Z7799 u104 104) u108 108),(R Z167 u12 12)⟩,⟨(R u88 Z1177 88),(R (R Z5127 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2150,Z5809,Z2150,Z2150⟩,⟨Z2964,Z6870,Z2964,Z2964⟩⟩,⟨⟨Z360,(R (R (R Z4179 u14 14) u60 60) u78 78),Z360,Z360⟩,⟨Z1382,(R Z5255 u60 60),Z1382,Z1382⟩,⟨(R u109 Z2356 109),Z6148,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7096 u92 92),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z618,Z4771,Z618,Z618⟩,⟨(R u29 Z1566 29),Z5397,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R Z6494 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,Z7326,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7620,(R u65 Z31 65)⟩,⟨(R Z1011 u24 24),(R (R Z5071 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5653,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,Z6735,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z207 1),Z3877,(R Z7825 u108 108),(R u1 Z207 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5147 u14 14) u78 78),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R Z2188 u108 108),Z5954,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R Z6952 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z406,Z4286,Z406,Z406⟩,⟨Z1418,Z5302,Z1418,Z1418⟩,⟨(R u109 Z2411 109),Z6224,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3195,(R (R Z7145 u104 104) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4801,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5441,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2577 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3392,Z7491,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R (R Z7708 u92 92) u104 104),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R (R Z5089 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),(R Z5699 u60 60),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z6800,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4123 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1299 93),(R (R (R Z5175 u14 14) u60 60) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R Z3022 u60 60),(R Z6994 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4442,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5334,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6352,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3258,(R Z7208 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z896,Z4828,Z896,Z896⟩,⟨Z1735,Z5489,Z1735,Z1735⟩,⟨Z2644,(R Z6608 u104 104),Z2644,Z2644⟩,⟨Z3462,(R Z7524 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7742 u104 104),(R u65 Z117 65)⟩,⟨(R u88 Z1134 88),(R (R Z5108 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5744 u60 60),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z6838 u64 64) u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4150 u14 14) u78 78),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1354 u92 92),Z5203,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),Z6064,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,Z7039,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4752 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1505 29),Z5362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R Z6408 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3303,(R Z7266 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z932,Z4857,Z932,Z932⟩,⟨(R Z1762 u97 97),Z5535,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2674,(R (R Z6649 u64 64) u108 108),Z2674,Z2674⟩,⟨Z3506,Z7552,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,Z7594,(R u1 Z15 1)⟩,⟨Z989,(R (R Z5057 u14 14) u78 78),Z989,Z989⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R u120 Z2764 120),Z6704,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u76 Z178 76),Z3852,(R Z7803 u104 104),(R u76 Z178 76)⟩,⟨(R u88 Z1182 88),(R (R Z5132 u14 14) u78 78),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2170,Z5841,Z2170,Z2170⟩,⟨Z2973,(R Z6877 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4187 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1401,Z5263,Z1401,Z1401⟩,⟨(R u109 Z2361 109),(R Z6166 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7101,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4781 u60 60),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),Z5403,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2550 113),(R (R Z6505 u92 92) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,(R Z7354 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7629 u64 64),(R u1 Z37 1)⟩,⟨Z1025,(R (R Z5075 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1927,(R Z5660 u60 60),Z1927,Z1927⟩,⟨Z2802,(R Z6747 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z7844,(R u65 Z232 65)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z5152 u14 14) u78 78),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R Z2210 u35 35),Z5968,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2993,(R Z6960 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z440 65),Z4310,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5311 u60 60),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6252 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3206,(R Z7152 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4810 u60 60),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5451 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2590 49),Z6548,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3399,Z7496,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R (R Z7714 u92 92) u108 108),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5093 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1976 u104 104),(R Z5714 u60 60),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z6808,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4133 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,(R (R (R Z5180 u14 14) u60 60) u78 78),Z1316,Z1316⟩,⟨(R u45 Z2297 45),Z6016,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3028,(R Z7010 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R Z510 u78 78),Z4474,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1491 93),Z5342,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2493 49),Z6364,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3263,Z7213,Z3263,Z3263⟩⟩,⟨⟨Z907,Z4837,Z907,Z907⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨(R Z2652 u60 60),(R Z6620 u104 104),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3467,(R (R Z7539 u104 104) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7748 u108 108),(R u65 Z128 65)⟩,⟨Z1146,(R (R Z5113 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2083,(R Z5758 u60 60),Z2083,Z2083⟩,⟨Z2893,Z6843,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4155 u14 14) u78 78),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,(R Z5219 u60 60),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R Z6076 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3047,(R Z7046 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4756 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1530 93),(R Z5370 u60 60),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),(R Z6420 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u120 Z3308 120),(R (R Z7277 u64 64) u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨Z941,(R Z4865 u60 60),Z941,Z941⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5541,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2713 113),Z6654,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3530,Z7559,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7607 u104 104),(R u65 Z20 65)⟩,⟨Z997,(R (R Z5061 u14 14) u78 78),Z997,Z997⟩,⟨(R u99 Z1854 99),Z5616,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 Z2771 120),Z6718,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z183,Z3857,(R (R Z7811 u64 64) u104 104),Z183⟩,⟨(R u88 Z1228 88),(R (R Z5137 u14 14) u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2180,(R Z5851 u60 60),Z2180,Z2180⟩,⟨Z2979,(R Z6890 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u88 Z382 88),Z4253,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1406,(R Z5274 u60 60),Z1406,Z1406⟩,⟨(R u45 Z2383 45),Z6180,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7120 u92 92) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4788,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5415 u60 60),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),(R Z6512 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3355,(R Z7371 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7692 u92 92),(R u1 Z41 1)⟩,⟨(R u88 Z1034 88),(R (R Z5079 u14 14) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6756 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z259,Z3885,Z259,Z259⟩,⟨(R u29 Z1255 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2230 99),Z5980,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2997,(R Z6970 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),Z4381,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1472 29),Z5320,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2456 u64 64),Z6272,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4814,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5458,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u113 Z2612 113),Z6560,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3418,(R Z7512 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z3762,(R Z7720 u92 92),Z88⟩,⟨(R Z1117 u24 24),(R (R (R Z5099 u14 14) u60 60) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5719,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2833 103),Z6813,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z303,(R (R Z4138 u14 14) u78 78),Z303,Z303⟩,⟨Z1327,(R (R Z5185 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R Z6027 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3032,(R Z7016 u108 108),Z3032,Z3032⟩⟩,⟨⟨(R Z533 u12 12),Z4546,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1496 93),Z5352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2497 49),Z6378,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3294,(R Z7219 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z923,Z4842,Z923,Z923⟩,⟨Z1754,Z5521,Z1754,Z1754⟩,⟨(R u120 Z2661 120),(R (R Z6628 u64 64) u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3493,(R Z7543 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z147,Z3813,(R (R Z7753 u64 64) u108 108),Z147⟩,⟨Z1165,(R (R Z5117 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u109 Z2116 109),(R Z5776 u60 60),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z6858 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z343,(R (R Z4165 u14 14) u78 78),Z343,Z343⟩,⟨Z1363,Z5229,Z1363,Z1363⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,Z7082,Z3051,Z3051⟩⟩,⟨⟨Z555,(R (R Z4761 u14 14) u78 78),Z555,Z555⟩,⟨(R Z1552 u78 78),Z5376,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2522,Z6430,Z2522,Z2522⟩,⟨Z3318,(R Z7309 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z957,(R Z4873 u60 60),Z957,Z957⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5554,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2731,Z6668,Z2731,Z2731⟩,⟨Z3564,(R Z7565 u64 64),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,(R Z7583 u92 92),(R u1 Z6 1)⟩,⟨Z979,Z4887,Z979,Z979⟩,⟨Z1830,Z5579,Z1830,Z1830⟩,⟨Z2752,Z6680,Z2752,Z2752⟩⟩,⟨⟨Z164,Z3824,(R Z7762 u64 64),Z164⟩,⟨(R Z1172 u24 24),(R (R (R Z5124 u14 14) u60 60) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2136,Z5800,Z2136,Z2136⟩,⟨Z2946,(R Z6866 u108 108),Z2946,Z2946⟩⟩,⟨⟨Z353,(R (R Z4171 u14 14) u78 78),Z353,Z353⟩,⟨Z1375,Z5238,Z1375,Z1375⟩,⟨(R u45 Z2334 45),Z6132,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3099 u108 108),Z7089,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4767 u14 14) u78 78),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1557 29),Z5383,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2527 49),(R Z6446 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,Z7316,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,(R Z7612 u108 108),(R u65 Z26 65)⟩,⟨Z1005,(R (R Z5067 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5637,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2776 120),Z6728,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z194,Z3874,(R Z7819 u108 108),Z194⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z5143 u14 14) u78 78),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R Z2185 u108 108),(R Z5872 u60 60),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2986,(R Z6948 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u88 Z391 88),Z4274,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1411 u92 92),Z5296,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2398 45),Z6212,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3181 u64 64),(R Z7129 u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4796 u60 60),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1595 93),Z5432,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2574,(R Z6528 u92 92),Z2574,Z2574⟩,⟨Z3385,(R (R Z7382 u64 64) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R (R (R Z7705 u92 92) u104 104) u108 108),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z5086 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R Z5690 u60 60),Z1968,Z1968⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6796,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z286,Z4010,Z286,Z286⟩,⟨(R u93 Z1287 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,(R Z6000 u104 104),Z2243,Z2243⟩,⟨Z3016,(R Z6987 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z488 76),Z4422,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1483 29),Z5329,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6290 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3242,(R Z7204 u92 92),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4825,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5472,Z1723,Z1723⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z6602 u104 104) u108 108),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3428,(R Z7520 u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R (R Z7729 u64 64) u92 92),(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),(R (R Z5104 u14 14) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2045,Z5736,Z2045,Z2045⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z6832 u92 92) u108 108),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4146 u14 14) u78 78),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,Z5193,Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R Z7026 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z539 76),Z4602,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1501 29),Z5358,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6398 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u120 Z3299 120),(R Z7250 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z929,Z4852,Z929,Z929⟩,⟨(R Z1759 u97 97),Z5531,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u120 Z2671 120),(R Z6640 u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3501,(R Z7548 u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3591,(R Z7589 u104 104),(R u1 Z10 1)⟩,⟨Z985,(R Z4901 u60 60),Z985,Z985⟩,⟨Z1834,Z5593,Z1834,Z1834⟩,⟨(R Z2757 u56 56),(R Z6688 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u76 Z172 76),Z3845,(R (R Z7800 u104 104) u108 108),(R u76 Z172 76)⟩,⟨(R u88 Z1179 88),(R (R Z5128 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2151,Z5810,Z2151,Z2151⟩,⟨Z2965,Z6871,Z2965,Z2965⟩⟩,⟨⟨Z366,(R (R Z4182 u14 14) u78 78),Z366,Z366⟩,⟨Z1383,Z5257,Z1383,Z1383⟩,⟨(R u109 Z2357 109),Z6150,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z7097,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4772,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z5398,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R Z6496 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3331,(R Z7343 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3639,(R Z7622 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u88 Z1016 88),(R (R Z5072 u14 14) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5654,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,(R Z6737 u92 92),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R (R Z7831 u64 64) u108 108),(R u65 Z221 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z5148 u14 14) u78 78),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨Z2990,Z6953,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),Z4294,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1424,Z5305,Z1424,Z1424⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6228,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3197,(R Z7146 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4802,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5443,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6540 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3393,(R Z7493 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R (R Z7709 u92 92) u104 104),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z5090 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),Z5700,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2820 120),Z6803,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4126 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1304,(R (R Z5176 u14 14) u78 78),Z1304,Z1304⟩,⟨(R (R Z2266 u12 12) u60 60),Z6008,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3023 u60 60),Z6995,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4458 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1488 93),Z5335,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),(R Z6358 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3259,Z7209,Z3259,Z3259⟩⟩,⟨⟨Z900,Z4832,Z900,Z900⟩,⟨Z1736,Z5493,Z1736,Z1736⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6610 u104 104),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3463,Z7525,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3794,(R Z7743 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u88 Z1135 88),(R (R Z5109 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R (R Z2054 u39 39) u56 56),Z5745,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z6840 u104 104),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4151 u14 14) u78 78),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1355 u92 92),(R Z5205 u60 60),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6070 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z7040,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4753 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1507 29),Z5363,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6412,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u120 Z3304 120),(R Z7267 u104 104),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z933,Z4858,Z933,Z933⟩,⟨(R Z1763 u97 97),Z5536,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨Z2678,(R (R Z6650 u64 64) u108 108),Z2678,Z2678⟩,⟨Z3512,Z7554,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,(R Z7596 u64 64),(R u1 Z16 1)⟩,⟨Z991,(R (R Z5058 u14 14) u78 78),Z991,Z991⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨Z2768,(R Z6706 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z179,Z3854,(R Z7804 u104 104),Z179⟩,⟨(R u88 Z1184 88),(R (R Z5133 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2171,Z5842,Z2171,Z2171⟩,⟨Z2975,(R Z6880 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4190,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1402,(R Z5265 u60 60),Z1402,Z1402⟩,⟨(R u109 Z2363 109),(R Z6168 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7102,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z724,Z4783,Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5405 u60 60),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),(R (R Z6508 u92 92) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,(R Z7355 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R (R Z7689 u92 92) u104 104),(R u1 Z38 1)⟩,⟨(R u88 Z1027 88),(R (R Z5076 u14 14) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1934,Z5661,Z1934,Z1934⟩,⟨Z2805,Z6750,Z2805,Z2805⟩⟩,⟨⟨Z244,Z3882,Z7846,Z244⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z2212,Z5974,Z2212,Z2212⟩,⟨Z2994,Z6961,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1468 29),Z5315,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6256,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3207,(R Z7153 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4811,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5452,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2603 113),Z6550,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3412,Z7498,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R (R (R Z7717 u64 64) u92 92) u108 108),(R u65 Z70 65)⟩,⟨Z1102,(R (R Z5095 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5715,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2827 103),(R Z6810 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4134 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1321,(R (R Z5181 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u45 Z2300 45),Z6020,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3029,(R Z7012 u104 104),Z3029,Z3029⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨(R u93 Z1492 93),Z5345,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z6370 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3291,(R Z7214 u64 64),Z3291,Z3291⟩⟩,⟨⟨Z908,Z4838,Z908,Z908⟩,⟨Z1751,Z5502,Z1751,Z1751⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6624 u104 104),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3488,(R Z7540 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3800,(R Z7749 u108 108),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1148,(R (R Z5114 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u45 Z2084 45),Z5759,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6847 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,(R (R Z4161 u14 14) u78 78),Z340,Z340⟩,⟨(R Z1359 u92 92),Z5220,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z6080,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3048,Z7054,Z3048,Z3048⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4757 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1531 93),Z5371,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z6424 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u120 Z3310 120),(R Z7282 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z942,Z4866,Z942,Z942⟩,⟨(R u99 Z1799 99),Z5542,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2714 113),Z6656,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3531,(R Z7560 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7608 u104 104),(R u65 Z21 65)⟩,⟨Z998,(R (R Z5062 u14 14) u78 78),Z998,Z998⟩,⟨Z1860,Z5620,Z1860,Z1860⟩,⟨(R u120 Z2772 120),(R Z6720 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u76 Z184 76),Z3861,(R Z7813 u104 104),(R u76 Z184 76)⟩,⟨(R u88 Z1229 88),(R (R Z5138 u14 14) u78 78),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2181,(R Z5860 u60 60),Z2181,Z2181⟩,⟨Z2982,Z6903,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z384 80),Z4254,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1407 u92 92),Z5280,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2385 45),Z6184,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7121 u92 92) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4789,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1591 93),(R Z5416 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R Z6514 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z7372 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3718,(R Z7693 u92 92),(R u1 Z42 1)⟩,⟨(R Z1039 u92 92),(R (R Z5081 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1943,(R Z5669 u60 60),Z1943,Z1943⟩,⟨(R (R Z2811 u39 39) u56 56),(R Z6771 u104 104),(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z263,Z3886,Z263,Z263⟩,⟨(R u29 Z1260 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u99 Z2232 99),(R Z5986 u92 92),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z2998,(R Z6982 u92 92),Z2998,Z2998⟩⟩,⟨⟨Z455,Z4382,Z455,Z455⟩,⟨(R u29 Z1473 29),Z5321,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2457 u16 16),Z6274,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3233 u64 64),Z7174,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4815,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6564,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3422,(R (R Z7514 u92 92) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R (R Z7722 u64 64) u92 92),(R u1 Z89 1)⟩,⟨(R Z1118 u24 24),(R (R Z5100 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5720,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u120 Z2867 120),Z6815,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z305,(R (R Z4139 u14 14) u78 78),Z305,Z305⟩,⟨Z1328,(R (R Z5186 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u45 Z2312 45),(R Z6028 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3033,(R Z7017 u108 108),Z3033,Z3033⟩⟩,⟨⟨(R Z534 u12 12),Z4554,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1497 93),Z5353,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2499 49),Z6380,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u120 Z3295 120),Z7221,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z924,(R Z4846 u60 60),Z924,Z924⟩,⟨Z1755,Z5525,Z1755,Z1755⟩,⟨Z2662,(R Z6630 u108 108),Z2662,Z2662⟩,⟨Z3495,(R Z7544 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z148,Z3818,Z7754,Z148⟩,⟨Z1167,(R (R Z5118 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5777,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),(R Z6860 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4166 u14 14) u78 78),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1368,Z5230,Z1368,Z1368⟩,⟨Z2329,Z6096,Z2329,Z2329⟩,⟨Z3079,(R Z7084 u92 92),Z3079,Z3079⟩⟩,⟨⟨Z557,(R (R Z4762 u14 14) u78 78),Z557,Z557⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6432,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3319,Z7310,Z3319,Z3319⟩⟩,⟨⟨Z959,Z4874,Z959,Z959⟩,⟨(R u103 (R u99 Z1810 99) 103),Z5566,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2734,(R Z6672 u64 64),Z2734,Z2734⟩,⟨Z3566,(R Z7578 u92 92),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31753 ok31753)
