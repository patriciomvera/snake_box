import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21617 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918841538447507508) (lf 155653) (lf 155653)) (node (lf 93091568025198314593337380) (lf 7969930263337716285448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 48934106488855) (lf 66528440279095)) (node (node (lf 11610988683) (lf 100067101294636) (lf 11610988683) (lf 11610988683)) (node (lf 516147) (lf 114360350015526) (lf 516147) (lf 516147)) (lf 843877) (lf 140204243140798)) (node (node (lf 157234323701774) (lf 131955086458956) (lf 157234323701774) (lf 157234323701774)) (node (lf 8412634141899923931268) (lf 118760544075846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 136905372803273) (lf 3457357)) (node (node (lf 1044936279962468516) (lf 98962489475124) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 130305886822541) (lf 1144046262788374702) (lf 11543085091))) (node (node (node (lf 7158066364012550996100) (lf 954873085252239432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9002857884217955877012) (lf 134150351650836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287348821) (lf 140204310421687)) (node (node (lf 122887) (lf 116559910174766) (lf 122887) (lf 122887)) (node (lf 12685058221) (lf 129755526299716) (lf 12685058221) (lf 12685058221)) (lf 1990891) (lf 3162391)) (node (node (lf 88255274414891845003001860) (lf 16643981408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964805) (lf 134156257230956) (lf 48933166964805) (lf 48933166964805)) (lf 68727060930667) (lf 3490139)) (node (node (lf 24741897609229) (lf 117654187327552) (lf 24741897609229) (lf 24741897609229)) (lf 1712209) (lf 132507124957392) (lf 13423108168))) (node (node (node (lf 13221798021) (lf 963886874261880899) (lf 13221798021) (lf 13221798021)) (node (lf 135802505339063) (lf 114359276273686) (lf 135802505339063) (lf 135802505339063)) (lf 136354006204616) (lf 13872496543863466033208)) (node (node (lf 12013707411) (lf 138550545711156) (lf 12013707411) (lf 12013707411)) (node (lf 1040447) (lf 134156257230956) (lf 1040447) (lf 1040447)) (lf 15906676933) (lf 3457325)) (node (node (lf 88859811120682653817520134) (lf 900812289283194920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 48933703852041) (lf 132507057823949) (lf 3375473)) (node (node (lf 61026049777679) (lf 1144046255204073568) (lf 61026049777679) (lf 61026049777679)) (lf 1728595) (lf 68727329169461) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 1135039060579942512) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136297) (lf 118758262374436) (lf 66524279136297) (lf 66524279136297)) (lf 6241820749) (lf 1121530463204868280)) (node (node (lf 3691175943) (lf 786496) (lf 3691175943) (lf 3691175943)) (node (lf 1614019) (lf 7674737355146901635140) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 3522875)) (node (node (lf 1384489) (lf 963864884029161516) (lf 1384489) (lf 1384489)) (lf 8560262142083443753096) (lf 69826572574823) (lf 3391869)) (node (node (lf 12282405043) (lf 118756383326216) (lf 12282405043) (lf 12282405043)) (lf 102762974726248130400632900) (lf 136905641074869) (lf 918828892922937388)))) (node (node (node (node (lf 1106053) (lf 109955995140131) (lf 1106053) (lf 1106053)) (node (lf 99517816152213) (lf 118756383326216) (lf 99517816152213) (lf 99517816152213)) (lf 12618104419557713788998) (lf 113039213253971786519593046)) (node (node (lf 11610988677) (lf 116559775957036) (lf 11610988677) (lf 11610988677)) (node (lf 1548467) (lf 107764488110136) (lf 1548467) (lf 1548467)) (lf 843843) (lf 3187075)) (node (node (lf 352291) (lf 117661971955796) (lf 352291) (lf 352291)) (node (lf 5839069255) (lf 8560262142076933308496) (lf 5839069255) (lf 5839069255)) (lf 8855486620552901755048) (lf 3539279)) (node (node (lf 1044936279962452104) (lf 9371846808334429126708) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 8707854109071898132620) (lf 62129856946257) (lf 11678277678))) (node (node (node (lf 4630585349) (lf 963882476215304259) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 129752305074196) (lf 31339772698647) (lf 31339772698647)) (lf 66526426882121) (lf 140204310192311)) (node (node (lf 95667109314694) (lf 136351119769646) (lf 95667109314694) (lf 95667109314694)) (node (lf 16980091053) (lf 127556637229126) (lf 16980091053) (lf 16980091053)) (lf 1990819) (lf 3440927)) (node (node (lf 125905692598437) (lf 138554572243056) (lf 125905692598437) (lf 125905692598437)) (lf 57729796874311) (lf 68727060930637) (lf 3440993)) (node (node (lf 11068316684945203691532) (lf 1144046255204073536) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 6510223433) (lf 16577896691) (lf 13690830915))) (node (node (node (lf 2617434119) (lf 1135023667417153620) (lf 2617434119) (lf 2617434119)) (node (lf 7010591510958326464662) (lf 8560036937906308562980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 190221686292554) (lf 136905775456473)) (node (node (lf 1220629) (lf 112162400469046) (lf 1220629) (lf 1220629)) (node (lf 139650796011694) (lf 2015350) (lf 139650796011694) (lf 139650796011694)) (lf 15369543845) (lf 3522863)) (node (node (lf 127005338443943) (lf 9298059825442386935848) (lf 127005338443943) (lf 127005338443943)) (lf 110514274869385) (lf 132507057627309) (lf 3195253)) (node (node (lf 105015105872015) (lf 6125057697579801018376) (lf 105015105872015) (lf 105015105872015)) (lf 102158438002440724053245970) (lf 112434676557187076642734132) (lf 16643981379))) (node (node (node (lf 11342520453) (lf 98967321215016) (lf 11342520453) (lf 11342520453)) (node (lf 66524816023593) (lf 101166210285606) (lf 66524816023593) (lf 66524816023593)) (lf 16980353237) (lf 1711436585126035516)) (node (node (lf 118209782145159) (lf 17046683712) (lf 118209782145159) (lf 118209782145159)) (node (lf 1613893) (lf 108864805060676) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3440961)) (node (node (lf 31338833174537) (lf 8855392013067104190508) (lf 31338833174537) (lf 31338833174537)) (lf 13758980235) (lf 8523735147) (lf 3506557)) (node (node (lf 16308953267) (lf 1114120) (lf 16308953267) (lf 16308953267)) (lf 117112149942421) (lf 9298276040563618513108) (lf 1080958479508570156)))) (node (node (node (node (lf 1597573) (lf 6442999872) (lf 1597573) (lf 1597573)) (node (lf 101716973625493) (lf 101164465455116) (lf 101716973625493) (lf 101716973625493)) (lf 135804116066455) (lf 136905775538359)) (node (node (lf 13758734477) (lf 136350985551916) (lf 13758734477) (lf 13758734477)) (node (lf 1466539) (lf 127555697705016) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 3416479)) (node (node (lf 1400995) (lf 138552693194836) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 130855843250256) (lf 127007083520135) (lf 127007083520135)) (lf 7449976939) (lf 3473749)) (node (node (lf 90068884478223274941366282) (lf 918844280247222336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436399631) (lf 1657386792662171728) (lf 13087703092))) (node (node (node (lf 9463472261) (lf 1080976071694614604) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 118757322850326) (lf 65424633159703) (lf 65424633159703)) (lf 12691900407449987498068) (lf 9150697582724241866934)) (node (node (lf 1712271) (lf 12080119860) (lf 1712271) (lf 1712271)) (node (lf 4362592303) (lf 127557308317776) (lf 4362592303) (lf 4362592303)) (lf 7852564549) (lf 3195173)) (node (node (lf 125906229436549) (lf 139654889193596) (lf 125906229436549) (lf 125906229436549)) (lf 57729259986953) (lf 68726792233005) (lf 3539297)) (node (node (lf 130303739076749) (lf 9298239987019668127816) (lf 130303739076749) (lf 130303739076749)) (lf 62127843418185) (lf 2007157) (lf 14228676692))) (node (node (node (lf 10134560903) (lf 1117010363385823299) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651826838) (lf 127554355527716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827027) (lf 136905641238713)) (node (node (lf 14295408787) (lf 131953610063926) (lf 14295408787) (lf 14295408787)) (node (lf 175926223028284) (lf 7674737348549831868472) (lf 175926223028284) (lf 175926223028284)) (lf 6912794663) (lf 3359031)) (node (node (lf 127005875364007) (lf 963862685677174824) (lf 127005875364007) (lf 127005875364007)) (lf 128106595147913) (lf 139104127393965) (lf 3277175)) (node (node (lf 1071952929991475342) (lf 91268592222216) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 16309215443) (lf 139104664576213) (lf 16912449603))) (node (node (node (lf 2885804043) (lf 117659019165736) (lf 2885804043) (lf 2885804043)) (node (lf 136901614297257) (lf 129753513033766) (lf 136901614297257) (lf 136901614297257)) (lf 2072797) (lf 139104597278908)) (node (node (lf 963870385950048390) (lf 13422559304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681079912863791333380) (lf 8560262135479863541828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803303) (lf 3547567)) (node (node (lf 57728185999397) (lf 1144009971319963694) (lf 57728185999397) (lf 57728185999397)) (lf 100344237589254090412032012) (lf 132507192090799) (lf 3408255)) (node (node (lf 31339638579237) (lf 7674728314962298044424) (lf 31339638579237) (lf 31339638579237)) (lf 121510330671253) (lf 9298262528114529304756) (lf 1144008871808360492)))) (node (node (node (node (lf 1204363) (lf 139648916504640) (lf 1204363) (lf 1204363)) (node (lf 6936804533563976614036) (lf 134149814779916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076770979996205891734) (lf 136905775440087)) (node (node (lf 13758734477) (lf 100067235512366) (lf 13758734477) (lf 13758734477)) (node (lf 8389140541) (lf 108864805060676) (lf 8389140541) (lf 8389140541)) (lf 1925351) (lf 3211529)) (node (node (lf 24741763391493) (lf 136353804124246) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486466154191170060422) (lf 135254426697816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040943819) (lf 3539287)) (node (node (lf 11745452171) (lf 112156629106752) (lf 11745452171) (lf 11745452171)) (lf 1504262754050588742) (lf 132507192107217) (lf 524323))) (node (node (node (lf 11074117765) (lf 1117004870861127756) (lf 11074117765) (lf 11074117765)) (node (lf 93696104703966975552176150) (lf 9076626829067826954262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 136903762026697) (lf 66528440393785)) (node (node (lf 1712265) (lf 117659824472116) (lf 1712265) (lf 1712265)) (node (lf 516151) (lf 127557845188696) (lf 516151) (lf 516151)) (lf 16443580645) (lf 3326247)) (node (node (lf 8412526037914533249156) (lf 783718700582027304) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57730333745221) (lf 139104127639757) (lf 3309923)) (node (node (lf 1062952877763674252) (lf 8855401042256591503444) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 14027432137) (lf 68727597867093) (lf 786467))) (node (node (node (lf 11208351879) (lf 139648916504672) (lf 11208351879) (lf 11208351879)) (node (lf 31339772813353) (lf 101166076067876) (lf 31339772813353) (lf 31339772813353)) (lf 1810525) (lf 1121531563521933496)) (node (node (lf 14295670933) (lf 13422362688) (lf 14295670933) (lf 14295670933)) (node (lf 565315) (lf 118759604551736) (lf 565315) (lf 565315)) (lf 15638257831) (lf 3211577)) (node (node (lf 8486322024707362447522) (lf 7379508371979579588652) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7969930299079227113608) (lf 9298240007368015970476) (lf 3539321)) (node (node (lf 1466419) (lf 101164197019656) (lf 1466419) (lf 1466419)) (lf 64327403610181) (lf 139104933028053) (lf 17047249022))) (node (node (node (lf 1155085) (lf 138549740404776) (lf 1155085) (lf 1155085)) (node (lf 136351858475176) (lf 101166210285606) (lf 136351858475176) (lf 136351858475176)) (lf 1585320401323098192) (lf 210015244697662)) (node (node (lf 120958896734348) (lf 139651399532616) (lf 120958896734348) (lf 120958896734348)) (node (lf 125907840344261) (lf 7969930297422576746566) (lf 125907840344261) (lf 125907840344261)) (lf 132506789388489) (lf 3162439)) (node (node (lf 101716168335497) (lf 1144009971320225838) (lf 101716168335497) (lf 101716168335497)) (lf 130305886871749) (lf 140203773485231) (lf 1597475)) (node (node (lf 64325255864357) (lf 7674737322161552801800) (lf 64325255864357) (lf 64325255864357)) (lf 9003002018649834406036) (lf 66528440377399) (lf 1135014320159031342))))) (node (node (node (node (node (lf 548871) (lf 1080962877555081268) (lf 548871) (lf 548871)) (node (lf 93091568025198314593337364) (lf 8560226073697495678984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 65426915254295) (lf 66528440148023)) (node (node (lf 13758472331) (lf 11543248940) (lf 13758472331) (lf 13758472331)) (node (lf 417835) (lf 118758396592166) (lf 417835) (lf 417835)) (lf 942181) (lf 140203706269886)) (node (node (lf 1335331) (lf 136353133035596) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 129755660517446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905372803241) (lf 3539277)) (node (node (lf 1044928033423917192) (lf 7527172400960118521908) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 8707854109071898132676) (lf 1144046262788341934) (lf 11544059948))) (node (node (node (lf 1089541) (lf 1080973869248479299) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 1212436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 66526426882133) (lf 135805995245751)) (node (node (lf 385039) (lf 117659421818926) (lf 385039) (lf 385039)) (node (lf 1548469) (lf 1605700) (lf 1548469) (lf 1548469)) (lf 1925315) (lf 3326231)) (node (node (lf 88255274414894044026257412) (lf 16912449632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 134156391448686) (lf 57729259987013) (lf 57729259987013)) (lf 62129722712109) (lf 3318163)) (node (node (lf 59926403964965) (lf 1080981565829988416) (lf 59926403964965) (lf 59926403964965)) (lf 5436448841) (lf 132506990739664) (lf 13422362691))) (node (node (node (lf 7231862348606289805445) (lf 116554675683395) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107859607) (lf 118757322850326) (lf 101717107859607) (lf 101717107859607)) (lf 761939) (lf 13872496543862660726840)) (node (node (lf 12013723795) (lf 139650057355316) (lf 12013723795) (lf 12013723795)) (node (lf 12819292335) (lf 1933420) (lf 12819292335) (lf 12819292335)) (lf 15906676901) (lf 3359023)) (node (node (lf 88859811120685952352403462) (lf 92365419708456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 57729796874249) (lf 132507057823917) (lf 3457393)) (node (node (lf 11142112669538808283150) (lf 81372987424776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 5839167571) (lf 112434676557187077582389300) (lf 16107044931))) (node (node (node (lf 1188972292462395396) (lf 1144046255204073539) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737953542185) (lf 129753378816036) (lf 35737953542185) (lf 35737953542185)) (lf 8389369941) (lf 2072701)) (node (node (lf 5838921751) (lf 16107044928) (lf 5838921751) (lf 5838921751)) (node (lf 1630403) (lf 7969885260326791331908) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3350935)) (node (node (lf 31338833174565) (lf 94564442964012) (lf 31338833174565) (lf 31338833174565)) (lf 630859) (lf 8523751535) (lf 3416479)) (node (node (lf 12148170899) (lf 127552476479496) (lf 12148170899) (lf 12148170899)) (lf 102762089264516544363790356) (lf 139104664461525) (lf 918841537910636588)))) (node (node (node (node (lf 1138821) (lf 109955995164736) (lf 1138821) (lf 1138821)) (node (lf 134702322573461) (lf 129751499767816) (lf 134702322573461) (lf 134702322573461)) (lf 12618104419557713788950) (lf 113038991888536552793096246)) (node (node (lf 13758472325) (lf 117659287601196) (lf 13758472325) (lf 13758472325)) (node (lf 1548459) (lf 108863999754296) (lf 1548459) (lf 1548459)) (lf 942147) (lf 3293443)) (node (node (lf 417827) (lf 14227865684) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 118761215164496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9150634525732254580904) (lf 3293523)) (node (node (lf 1400875) (lf 9298122882434240004148) (lf 1400875) (lf 1400875)) (lf 8707854107422429315212) (lf 62129856913489) (lf 13087653934))) (node (node (node (lf 4630618117) (lf 112161125564492) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 90170020102166) (lf 65424767508519) (lf 65424767508519)) (lf 53332287332425) (lf 135805189939383)) (node (node (lf 1171597) (lf 138550143057966) (lf 1171597) (lf 1171597)) (node (lf 2072765) (lf 129755660517446) (lf 2072765) (lf 2072765)) (lf 8929278100447367282850) (lf 3473695)) (node (node (lf 125906229469349) (lf 139654083887216) (lf 125906229469349) (lf 125906229469349)) (lf 44535120453641) (lf 68727060930605) (lf 3473761)) (node (node (lf 11068532865973856059428) (lf 1144050653250650176) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 7583965257) (lf 16443662547) (lf 13691805772))) (node (node (node (lf 4764917767) (lf 1144030862041055299) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925158) (lf 91270471270436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1827037) (lf 136905775456441)) (node (node (lf 1243039680132456466) (lf 116560447045686) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1441187619047702584) (lf 7305793459875714990136) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986864231) (lf 3391797)) (node (node (lf 100616656707719) (lf 9371846801737359360040) (lf 100616656707719) (lf 100616656707719)) (lf 119311039013063) (lf 139104127590605) (lf 3277173)) (node (node (lf 131403384938639) (lf 6789140484234552836104) (lf 131403384938639) (lf 131403384938639)) (lf 14430150867) (lf 139104933028083) (lf 16644595832))) (node (node (node (lf 13490004101) (lf 11274813480) (lf 13490004101) (lf 13490004101)) (node (lf 11511308765289750364200) (lf 114360350015526) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1810645) (lf 14020088509751603462204)) (node (node (lf 100065692762246) (lf 112163608428616) (lf 100065692762246) (lf 100065692762246)) (node (lf 46734412161093) (lf 7969930296323065118788) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642343) (lf 3473729)) (node (node (lf 57728185999399) (lf 9298122878036193493036) (lf 57728185999399) (lf 57728185999399)) (lf 1053954476615417994) (lf 69826438324271) (lf 3539325)) (node (node (lf 16308920467) (lf 8560117987306438590472) (lf 16308920467) (lf 16308920467)) (lf 134704470319253) (lf 9298276040563618513076) (lf 1080971124496269356)))) (node (node (node (node (lf 1204359) (lf 131948912074816) (lf 1204359) (lf 1204359)) (node (lf 134702591025301) (lf 107761535320076) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061571270) (lf 140204444672231)) (node (node (lf 11610988677) (lf 138550008840236) (lf 11610988677) (lf 11610988677)) (node (lf 104466222563498) (lf 129754720993336) (lf 104466222563498) (lf 104466222563498)) (lf 1990885) (lf 3449251)) (node (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (node (lf 1035945575462789314) (lf 134154378182736) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 13355938164705535279146) (lf 3539285)) (node (node (lf 11745468587) (lf 954873077803057216) (lf 11745468587) (lf 11745468587)) (lf 7449747471) (lf 1657386792662138960) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 1080976068271767619) (lf 10000343173) (lf 10000343173)) (node (lf 93694038668630720082395158) (lf 134150485868566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 119311441764553) (lf 9372063017957162926262)) (node (node (lf 1155209) (lf 109963242962996) (lf 1155209) (lf 1155209)) (node (lf 532543) (lf 129756331606096) (lf 532543) (lf 532543)) (lf 7852564517) (lf 3260709)) (node (node (lf 6641602578041397330052) (lf 7379472340983537303592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 48933703852101) (lf 139104396091627) (lf 3162467)) (node (node (lf 846771849111306380) (lf 954875277631717452) (lf 846771849111306380) (lf 846771849111306380)) (lf 62128917192781) (lf 66528306159701) (lf 14362632278))) (node (node (node (lf 11208302727) (lf 1135024762163740739) (lf 11208302727) (lf 11208302727)) (node (lf 9076653868811560468630) (lf 129753378816036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827019) (lf 136905641107641)) (node (node (lf 117110136283283) (lf 136351656640566) (lf 117110136283283) (lf 117110136283283)) (node (lf 175926223028280) (lf 108863999754296) (lf 175926223028280) (lf 175926223028280)) (lf 16040927463) (lf 3424567)) (node (node (lf 127005338427527) (lf 1134999473396383784) (lf 127005338427527) (lf 127005338427527)) (lf 128106595131529) (lf 9298240007368016167116) (lf 3342711)) (node (node (lf 1071961176664260750) (lf 6789149491433807593480) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14430134419) (lf 139104664576181) (lf 16913031292))) (node (node (node (lf 9597722763) (lf 11275075624) (lf 9597722763) (lf 9597722763)) (node (lf 136901614280873) (lf 135251071254566) (lf 136901614280873) (lf 136901614280873)) (lf 17114587351) (lf 139104060407996)) (node (node (lf 117659959222406) (lf 131954818023496) (lf 117659959222406) (lf 117659959222406)) (node (lf 97926681115941660810297348) (lf 118760409858116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404873) (lf 3178821)) (node (node (lf 57727112224777) (lf 9298077843139431333934) (lf 57727112224777) (lf 57727112224777)) (lf 100344827939109294114947084) (lf 140203907735783) (lf 3473791)) (node (node (lf 64325255864371) (lf 7969876220142187741192) (lf 64325255864371) (lf 64325255864371)) (lf 134704470204565) (lf 9298276040562678857908) (lf 95668450885678)))) (node (node (node (node (lf 1335435) (lf 139646432993344) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759972) (lf 82472901722126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 9076798002144061472918) (lf 136905775440055)) (node (node (lf 1171471) (lf 11677466670) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 114362363281476) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3178765)) (node (node (lf 29140078338053) (lf 138552827412566) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575395639430) (lf 129757942218856) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943787) (lf 3277145)) (node (node (lf 15772016811) (lf 1080980466318344256) (lf 15772016811) (lf 15772016811)) (lf 1504246260973486094) (lf 132507124990184) (lf 1335360))) (node (node (node (lf 13221601413) (lf 1135019267223158860) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407757334) (lf 101165136543766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 119311374647496) (lf 66528440164409)) (node (node (lf 114358739894408) (lf 12080382004) (lf 114358739894408) (lf 114358739894408)) (node (lf 8523341879) (lf 129756868477016) (lf 8523341879) (lf 8523341879)) (lf 15638241477) (lf 3326251)) (node (node (lf 8412526040113556504708) (lf 7379508369780556333096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48933166948361) (lf 139104127639725) (lf 3342691)) (node (node (lf 8707709974640019669132) (lf 9298122900026426048596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16174948557) (lf 68727597867061) (lf 1335392))) (node (node (node (lf 13355835527) (lf 139646433230915) (lf 13355835527) (lf 13355835527)) (node (lf 66524279136309) (lf 107763145932836) (lf 66524279136309) (lf 66524279136309)) (lf 6510321749) (lf 1121531563521802424)) (node (node (lf 954862087049461892) (lf 13690830912) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581699) (lf 129754720993336) (lf 581699) (lf 581699)) (lf 16577847527) (lf 3359035)) (node (node (lf 8486285992611741450374) (lf 7527082324569524437036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560226109437932765320) (lf 9298226494919463764140) (lf 3187075)) (node (node (lf 3691421747) (lf 107761266884616) (lf 3691421747) (lf 3691421747)) (lf 48933972254741) (lf 139104933028021) (lf 810742501865848876))) (node (node (node (lf 42334217674757) (lf 139649252048936) (lf 42334217674757) (lf 42334217674757)) (node (lf 136351858458792) (lf 7305793449980110340134) (lf 136351858458792) (lf 136351858458792)) (lf 193520556802136) (lf 210015244632126)) (node (node (lf 157234323701774) (lf 116561923440716) (lf 157234323701774) (lf 157234323701774)) (node (lf 112713432342661) (lf 8560226107782356140102) (lf 112713432342661) (lf 112713432342661)) (lf 132506789388457) (lf 3211591)) (node (node (lf 128104447402121) (lf 7379517383576880857140) (lf 128104447402121) (lf 128104447402121)) (lf 121510062301381) (lf 140203773452463) (lf 1335363)) (node (node (lf 64325255864341) (lf 7969885227341442498568) (lf 64325255864341) (lf 64325255864341)) (lf 9003002017000365523092) (lf 69827109511271) (lf 98966985769012))))) (node (node (node (node (node (lf 286739) (lf 1144013272338382900) (lf 286739) (lf 286739)) (node (lf 93091568025198314593222676) (lf 114358336749576) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 65426781003799) (lf 69826975162423)) (node (node (lf 112711552835723) (lf 109962706092076) (lf 112711552835723) (lf 112711552835723)) (node (lf 1414164371881738282) (lf 129753513033766) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 827427) (lf 1148553160883421374)) (node (node (lf 303139) (lf 138552156323916) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 134153707094086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835670185) (lf 3359055)) (node (node (lf 8560118005452542083208) (lf 7822320306140008218676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8117504253868195217548) (lf 1144045712696983726) (lf 13087637548))) (node (node (node (lf 1409359877) (lf 954875276826345539) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 114359142055956) (lf 1499191) (lf 1499191)) (lf 53332287348809) (lf 140204310323415)) (node (node (lf 11745222795) (lf 11677728814) (lf 11745222795) (lf 11745222795)) (node (lf 16980091061) (lf 114362497499206) (lf 16980091061) (lf 16980091061)) (lf 1925283) (lf 3359007)) (node (node (lf 99517413531813) (lf 17046683744) (lf 99517413531813) (lf 99517413531813)) (lf 40136939708425) (lf 68726792478797) (lf 3375457)) (node (node (lf 59926403964941) (lf 1135024762163740736) (lf 59926403964941) (lf 59926403964941)) (lf 6510223437) (lf 7986913395) (lf 13423370312))) (node (node (node (lf 1105927) (lf 1080980471888609364) (lf 1105927) (lf 1105927)) (node (lf 135802102669479) (lf 91270471270436) (lf 135802102669479) (lf 135802102669479)) (lf 761931) (lf 13872496542763149099064)) (node (node (lf 14161207443) (lf 12214337590) (lf 14161207443) (lf 14161207443)) (node (lf 17114325175) (lf 1949806) (lf 17114325175) (lf 17114325175)) (lf 16443547845) (lf 3457327)) (node (node (lf 100617059377319) (lf 7527172394363048755240) (lf 100617059377319) (lf 100617059377319)) (lf 57730333745161) (lf 139104396091597) (lf 3482023)) (node (node (lf 11142328850567594852366) (lf 82472499068936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7718215763) (lf 112434676557187077582258228) (lf 16107724912))) (node (node (node (lf 11342520455) (lf 94569274638376) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023605) (lf 130852890460196) (lf 66524816023605) (lf 66524816023605)) (lf 8389369933) (lf 1711436585663037500)) (node (node (lf 10256777044238822162438) (lf 16643981376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1663171) (lf 8560181070686570725444) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3375425)) (node (node (lf 22542605918217) (lf 918828888426643500) (lf 22542605918217) (lf 22542605918217)) (lf 876619) (lf 69826572574767) (lf 3441021)) (node (node (lf 16308936883) (lf 129751499767816) (lf 16308936883) (lf 16308936883)) (lf 102762974726248130400632852) (lf 139104664461493) (lf 963864884029186092)))) (node (node (node (node (lf 1204357) (lf 112155286855744) (lf 1204357) (lf 1204357)) (node (lf 103916265447573) (lf 134149546344456) (lf 103916265447573) (lf 103916265447573)) (lf 135804116164807) (lf 140204444672243)) (node (node (lf 1417357) (lf 11543511084) (lf 1417357) (lf 1417357)) (node (lf 1564851) (lf 114361557975096) (lf 1564851) (lf 1564851)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 1351843) (lf 131955623329876) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 127557308317776) (lf 127008023060679) (lf 127008023060679)) (lf 9150666052579047833768) (lf 3375445)) (node (node (lf 3154485291) (lf 900819985864589366) (lf 3154485291) (lf 3154485291)) (lf 8707854109071898083468) (lf 62129722695761) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 112156629106755) (lf 2483200005) (lf 2483200005)) (node (lf 65424767508503) (lf 91269531746326) (lf 65424767508503) (lf 65424767508503)) (lf 66526963769429) (lf 9372063017957968363734)) (node (node (lf 14026924173) (lf 139649654702126) (lf 14026924173) (lf 14026924173)) (node (lf 1564735) (lf 1622086) (lf 1564735) (lf 1564735)) (lf 1876069) (lf 3490079)) (node (node (lf 99517413499013) (lf 138555109113976) (lf 99517413499013) (lf 99517413499013)) (lf 57730333745223) (lf 62129722466349) (lf 3490145)) (node (node (lf 11068532865973856059404) (lf 8855392028460266979400) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 7584096337) (lf 16443662515) (lf 14228414548))) (node (node (node (lf 4765048839) (lf 117654187327555) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 101166076067876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810643) (lf 136905775325369)) (node (node (lf 1243039680132456452) (lf 117659958689846) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1441187619047702584) (lf 7674728341350577111096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927719) (lf 3424565)) (node (node (lf 127005875314855) (lf 918826689403387944) (lf 127005875314855) (lf 127005875314855)) (lf 128107132035271) (lf 139104127590573) (lf 3309941)) (node (node (lf 855780147877691534) (lf 8560027915313891016712) (lf 855780147877691534) (lf 855780147877691534)) (lf 16309199059) (lf 136905641320661) (lf 16912449571))) (node (node (node (lf 13490266249) (lf 109962437656616) (lf 13490266249) (lf 13490266249)) (node (lf 101717107974313) (lf 118758396592166) (lf 101717107974313) (lf 101717107974313)) (lf 16980353229) (lf 139104597410012)) (node (node (lf 117657878806662) (lf 116561655005256) (lf 117657878806662) (lf 117657878806662)) (node (lf 55531042086981) (lf 8560226106682844512324) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642313) (lf 3506497)) (node (node (lf 57727112241161) (lf 1080958476085887020) (lf 57727112241161) (lf 57727112241161)) (lf 1679437) (lf 8523735087) (lf 3359103)) (node (node (lf 8929043885775664726162) (lf 101164197019656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 134704738771141) (lf 9298276040563618382004) (lf 1135001675037114412)))) (node (node (node (node (lf 1335431) (lf 131954482479168) (lf 1335431) (lf 1335431)) (node (lf 103915996881045) (lf 114358605185036) (lf 103915996881045) (lf 103915996881045)) (lf 8191327264458147414166) (lf 140204444672215)) (node (node (lf 13758472325) (lf 139649520484396) (lf 13758472325) (lf 13758472325)) (node (lf 4362575925) (lf 135252279214136) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3482023)) (node (node (lf 1351717) (lf 14362083414) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 129756868477016) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235) (lf 3424599)) (node (node (lf 11611234443) (lf 1135017065582231616) (lf 11611234443) (lf 11611234443)) (lf 7449698319) (lf 1657386792527921232) (lf 12214362166))) (node (node (node (lf 11074084997) (lf 1080976073842098252) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855654) (lf 135249997512726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 136903762043093) (lf 2039929)) (node (node (lf 14026907785) (lf 112162266251316) (lf 14026907785) (lf 14026907785)) (node (lf 8523358271) (lf 134154378182736) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 3309861)) (node (node (lf 8412526040113757855906) (lf 774711501327269928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 57729796874309) (lf 132507057873101) (lf 3195235)) (node (node (lf 1062952877763674276) (lf 1080976068271931468) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 62128917192777) (lf 68727329415253) (lf 14362001475))) (node (node (node (lf 13355786375) (lf 138549404860512) (lf 13355786375) (lf 13355786375)) (node (lf 1515577) (lf 1343524) (lf 1515577) (lf 1515577)) (lf 1728715) (lf 136904835801273)) (node (node (lf 12147925125) (lf 138550679928886) (lf 12147925125) (lf 12147925125)) (node (lf 175926223011896) (lf 8560226100085774745656) (lf 175926223011896) (lf 175926223011896)) (lf 16577798375) (lf 3522871)) (node (node (lf 127005875298439) (lf 1144006672785342504) (lf 127005875298439) (lf 127005875298439)) (lf 128107668906121) (lf 9298240007368016167084) (lf 3424633)) (node (node (lf 1071961176664227982) (lf 8560036922513145774088) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16309182611) (lf 134706483601589) (lf 17046986878))) (node (node (node (lf 11476770955) (lf 131952670539816) (lf 11476770955) (lf 11476770955)) (node (lf 101717040857256) (lf 1359910) (lf 101717040857256) (lf 101717040857256)) (lf 17047478486) (lf 1139544861982818492)) (node (node (lf 1220749) (lf 136352864600136) (lf 1220749) (lf 1220749)) (node (lf 97926681115943859833552900) (lf 129755526299716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835915977) (lf 3260741)) (node (node (lf 57728185999369) (lf 9298122879135705120814) (lf 57728185999369) (lf 57728185999369)) (lf 114912724082885) (lf 132507192058031) (lf 3506559)) (node (node (lf 64324987412517) (lf 8560172030501967134728) (lf 64324987412517) (lf 64324987412517)) (lf 9003002018649834406084) (lf 2023543) (lf 95668451147822)))) (node (node (node (node (lf 1335443) (lf 139651063988288) (lf 1335443) (lf 1335443)) (node (lf 9002857885867424759956) (lf 90169483231246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9076798001593970114710) (lf 136905775308983)) (node (node (lf 3154239499) (lf 109962840309806) (lf 3154239499) (lf 3154239499)) (node (lf 8389107765) (lf 118760409858116) (lf 8389107765) (lf 8389107765)) (lf 1892547) (lf 3195157)) (node (node (lf 55528894341157) (lf 139652339056726) (lf 55528894341157) (lf 55528894341157)) (node (lf 1646665) (lf 130857453863016) (lf 1646665) (lf 1646665)) (lf 1071986469458493610) (lf 3359067)) (node (node (lf 8633859947400709554314) (lf 1135023662652096576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1504262754050588686) (lf 1085498367919587536) (lf 548928))) (node (node (node (lf 11074183301) (lf 1135019269370642508) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669491) (lf 107762206408726) (lf 135802102669491) (lf 135802102669491)) (lf 136354006221012) (lf 66528306077785)) (node (node (lf 5570224147) (lf 131953475846196) (lf 5570224147) (lf 5570224147)) (node (lf 516143) (lf 1769560) (lf 516143) (lf 516143)) (lf 15638241445) (lf 3375405)) (node (node (lf 1368103) (lf 810740298346299432) (lf 1368103) (lf 1368103)) (lf 57729259970569) (lf 130307900154029) (lf 3391851)) (node (node (lf 1062952877763625100) (lf 9372081014206750490710) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16174948553) (lf 66528305913909) (lf 786499))) (node (node (node (lf 11208417415) (lf 1135039058432458864) (lf 11208417415) (lf 11208417415)) (node (lf 35737953558569) (lf 108862657576996) (lf 35737953558569) (lf 35737953558569)) (lf 6510321741) (lf 9187586568371679461560)) (node (node (lf 1237015) (lf 14227767360) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 130854232637496) (lf 614467) (lf 614467)) (lf 16040911047) (lf 3391803)) (node (node (lf 8486322021408760414342) (lf 9297969755648862617644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8560262138234951729288) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 3557187603) (lf 108860778528776) (lf 3557187603) (lf 3557187603)) (lf 64327403610133) (lf 136905641205973) (lf 94568939257900))) (node (node (node (lf 1206988890263601156) (lf 95669054717996) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 516157) (lf 107763280150566) (lf 516157) (lf 516157)) (lf 193520556802128) (lf 140204243271902)) (node (node (lf 19193643030) (lf 117661435084876) (lf 19193643030) (lf 19193643030)) (node (lf 125908377247941) (lf 114362497499206) (lf 125908377247941) (lf 125908377247941)) (lf 136904835899593) (lf 3342663)) (node (node (lf 128104447385737) (lf 9297978767246163886132) (lf 128104447385737) (lf 128104447385737)) (lf 130306155323589) (lf 1144046262788374758) (lf 11275624488)) (node (node (lf 64324987297813) (lf 8560181037701221892104) (lf 64324987297813) (lf 64324987297813)) (lf 1761367) (lf 69827109511255) (lf 107214463828020))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854871604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716973740181) (lf 8560262102494514708488) (lf 101716973740181) (lf 101716973740181)) (lf 65426780905495) (lf 69826975031351)) (node (node (lf 1155205) (lf 112161729380396) (lf 1155205) (lf 1155205)) (node (lf 1564861) (lf 134151559610406) (lf 1564861) (lf 1564861)) (lf 942183) (lf 3162371)) (node (node (lf 319523) (lf 139651667968076) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 135253218738246) (lf 1630279) (lf 1630279)) (lf 9150666052579048063176) (lf 3457359)) (node (node (lf 1044936279962468488) (lf 9298059832039456702516) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8707800064226900869260) (lf 62129856946281) (lf 11677319203))) (node (node (node (lf 2483101701) (lf 954875284275494988) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 118757188632596) (lf 31339772796967) (lf 31339772796967)) (lf 66526963769431) (lf 140204310323383)) (node (node (lf 11745222791) (lf 131953073193006) (lf 11745222791) (lf 11745222791)) (node (lf 1548461) (lf 118760544075846) (lf 1548461) (lf 1548461)) (lf 1990851) (lf 3408159)) (node (node (lf 95119098552453) (lf 136355548954736) (lf 95119098552453) (lf 95119098552453)) (lf 48933703852103) (lf 68726792478765) (lf 3408225)) (node (node (lf 59926403915789) (lf 1117024657037197376) (lf 59926403915789) (lf 59926403915789)) (lf 7583965261) (lf 13651122103080490516530) (lf 13691543628))) (node (node (node (lf 1543626759) (lf 1117009263874179139) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669463) (lf 6789149506826970382372) (lf 135802102669463) (lf 135802102669463)) (lf 680011) (lf 136905775554793)) (node (node (lf 945853788350218387) (lf 109963377180726) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 17114325167) (lf 1998964) (lf 17114325167) (lf 17114325167)) (lf 16443547813) (lf 3506479)) (node (node (lf 96218610196615) (lf 7822320299542938452008) (lf 96218610196615) (lf 96218610196615)) (lf 128106595147973) (lf 139104396091565) (lf 3506547)) (node (node (lf 131403384971431) (lf 82472499068936) (lf 131403384971431) (lf 131403384971431)) (lf 5704933395) (lf 112434528969722038816768052) (lf 16644333688))) (node (node (node (lf 13490004103) (lf 95668786282536) (lf 13490004103) (lf 13490004103)) (node (lf 66524279119913) (lf 134151425392676) (lf 66524279119913) (lf 66524279119913)) (lf 14832804045) (lf 1711436585662906428)) (node (node (lf 118209782145171) (lf 16912449600) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 9076689904751377694788) (lf 1728707) (lf 1728707)) (lf 9076870068535266164902) (lf 3408193)) (node (node (lf 57727112241189) (lf 954857685445673004) (lf 57727112241189) (lf 57727112241189)) (lf 15772262603) (lf 7584210991) (lf 3473789)) (node (node (lf 12282388627) (lf 134149546344456) (lf 12282388627) (lf 12282388627)) (lf 102762974726248130400518164) (lf 139104664330421) (lf 94568939520044)))) (node (node (node (node (lf 1335429) (lf 116553870237760) (lf 1335429) (lf 1335429)) (node (lf 134702859493557) (lf 90169349013516) (lf 134702859493557) (lf 134702859493557)) (lf 135804653068487) (lf 136905775538391)) (node (node (lf 1679501) (lf 131952938975276) (lf 1679501) (lf 1679501)) (node (lf 1564843) (lf 118759604551736) (lf 1564843) (lf 1564843)) (lf 1892581) (lf 3326211)) (node (node (lf 1368227) (lf 136353669906516) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 129756331606096) (lf 118210990497927) (lf 118210990497927)) (lf 9150666052578913616040) (lf 3391829)) (node (node (lf 7181017131) (lf 100062001102902) (lf 7181017131) (lf 7181017131)) (lf 7449747527) (lf 13577312605488510992464) (lf 12080144436))) (node (node (node (lf 4630814725) (lf 112163273048140) (lf 4630814725) (lf 4630814725)) (node (lf 65424633258007) (lf 101165136543766) (lf 65424633258007) (lf 65424633258007)) (lf 66526963769417) (lf 9372063017957968232630)) (node (node (lf 1171593) (lf 100067638165556) (lf 1171593) (lf 1171593)) (node (lf 4362592311) (lf 118761215164496) (lf 4362592311) (lf 4362592311)) (lf 7852630117) (lf 3178789)) (node (node (lf 125906229502117) (lf 139654620758136) (lf 125906229502117) (lf 125906229502117)) (lf 48933166964745) (lf 68726792429613) (lf 3514795)) (node (node (lf 95119232770189) (lf 9298113886230101524552) (lf 95119232770189) (lf 95119232770189)) (lf 53331750395977) (lf 1108019665060905138) (lf 14227767363))) (node (node (node (lf 9597689991) (lf 1080981565829988419) (lf 9597689991) (lf 9597689991)) (node (lf 9076626847213796245654) (lf 118758262374436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810635) (lf 136905641238745)) (node (node (lf 12147925139) (lf 12214599734) (lf 12147925139) (lf 12147925139)) (node (lf 1441187619047702584) (lf 107764488110136) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986798663) (lf 3522869)) (node (node (lf 100617059360903) (lf 954855486422417448) (lf 100617059360903) (lf 100617059360903)) (lf 119310502125705) (lf 130307497500845) (lf 3211639)) (node (node (lf 1071961176664260774) (lf 90169080578056) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 14295916691) (lf 136905641320629) (lf 16912769148))) (node (node (node (lf 900812293645844612) (lf 112161460944936) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136901614297269) (lf 127554489745446) (lf 136901614297269) (lf 136901614297269)) (lf 1810637) (lf 139104597409980)) (node (node (lf 117659959222418) (lf 117661166649416) (lf 117659959222418) (lf 117659959222418)) (node (lf 46734412128261) (lf 114362363281476) (lf 46734412128261) (lf 46734412128261)) (lf 66528037642281) (lf 3522881)) (node (node (lf 31338833158153) (lf 1135001672419639340) (lf 31338833158153) (lf 31338833158153)) (lf 100344827939109294114947140) (lf 140203907735787) (lf 3383707)) (node (node (lf 1482805) (lf 7305793433487435923464) (lf 1482805) (lf 1482805)) (lf 134704738771093) (lf 9150688575524852891828) (lf 1135014320024813612)))) (node (node (node (node (lf 1597575) (lf 138546787147840) (lf 1597575) (lf 1597575)) (node (lf 134702322458773) (lf 118756651761676) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061571222) (lf 140204444672183)) (node (node (lf 112711552835717) (lf 98967723868206) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575917) (lf 1507384) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3547567)) (node (node (lf 29140078370853) (lf 131955757547606) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 134154915053656) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906726059) (lf 3490135)) (node (node (lf 15772000427) (lf 1144024264971190336) (lf 15772000427) (lf 15772000427)) (lf 7449665551) (lf 132507192107241) (lf 13087719478))) (node (node (node (lf 13221568645) (lf 1117004865827602499) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 1228822) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 136903762043081) (lf 66528440393817)) (node (node (lf 1712269) (lf 116560312827956) (lf 1712269) (lf 1712269)) (node (lf 4228309039) (lf 1704016) (lf 4228309039) (lf 4228309039)) (lf 15906709733) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 783718698434543656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 44535120437257) (lf 132507057873069) (lf 3260771)) (node (node (lf 1062944631225090188) (lf 1135019264605683788) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132505178579145) (lf 68727329415221) (lf 14362894422))) (node (node (node (lf 10134610055) (lf 138546787385411) (lf 10134610055) (lf 10134610055)) (node (lf 35737953558581) (lf 8560118002699601379364) (lf 35737953558581) (lf 35737953558581)) (lf 122060556353738) (lf 1121531563521933528)) (node (node (lf 14295408773) (lf 139650191573046) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 114361557975096) (lf 1597507) (lf 1597507)) (lf 15638257863) (lf 3178809)) (node (node (lf 6715398561535624495238) (lf 9372080988917983051816) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262142083443769540) (lf 8855504637150434525356) (lf 3449251)) (node (node (lf 8781505959233624260750) (lf 91268592222216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1744981) (lf 139104933028069) (lf 17046683715))) (node (node (node (lf 909820592747806859) (lf 136350717116456) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 136351858475188) (lf 8560118003799113007142) (lf 136351858475188) (lf 136351858475188)) (lf 1585320401323098192) (lf 2089087)) (node (node (lf 1810581) (lf 138551887888456) (lf 1810581) (lf 1810581)) (node (lf 117111747322053) (lf 134153572876356) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803301) (lf 3293509)) (node (node (lf 92919941079177) (lf 1080959575597514798) (lf 92919941079177) (lf 92919941079177)) (lf 130306155323595) (lf 140203907735727) (lf 3539327)) (node (node (lf 31339638464533) (lf 107761266884616) (lf 31339638464533) (lf 31339638464533)) (lf 8117540287063797563540) (lf 69827109511283) (lf 1135002771931029550)))) (node (node (node (node (lf 1597587) (lf 918844288233209928) (lf 1597587) (lf 1597587)) (node (lf 9002839869819446395028) (lf 82473304375316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1777753) (lf 140204310421719)) (node (node (lf 122891) (lf 112161863598126) (lf 122891) (lf 122891)) (node (lf 8389107757) (lf 127556503011396) (lf 8389107757) (lf 8389107757)) (lf 1892515) (lf 3293461)) (node (node (lf 88255274378863047984037892) (lf 16107044960) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 130857722298476) (lf 44535120453701) (lf 44535120453701)) (lf 1941613) (lf 3391835)) (node (node (lf 1417261) (lf 1144030862041055296) (lf 1417261) (lf 1417261)) (lf 1504262753647902734) (lf 132507124990160) (lf 1597504))) (node (node (node (lf 13221666949) (lf 1144026463994478659) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091735) (lf 108861718052886) (lf 105015777091735) (lf 105015777091735)) (lf 136354006221000) (lf 66528305946681)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 1900648) (lf 8523341871) (lf 8523341871)) (lf 16443613413) (lf 3391789)) (node (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (lf 57730333810761) (lf 139104396091621) (lf 3285391)) (node (node (lf 1433647) (lf 1135039055815114848) (lf 1433647) (lf 1433647)) (lf 131955422757064) (lf 68727329300533) (lf 1597536))) (node (node (node (lf 13355901063) (lf 1135039055815114819) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023607) (lf 114360215797796) (lf 66524816023607) (lf 66524816023607)) (lf 8389402717) (lf 1121531562716496056)) (node (node (lf 3691175955) (lf 14362001472) (lf 3691175955) (lf 3691175955)) (node (lf 680003) (lf 134152767569976) (lf 680003) (lf 680003)) (lf 16040911015) (lf 3506491)) (node (node (lf 8486322024707295297670) (lf 900814488306450476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8560262142083443769480) (lf 1957999) (lf 3375485)) (node (node (lf 7717969971) (lf 114358336749576) (lf 7717969971) (lf 7717969971)) (lf 64327135043605) (lf 136905641205941) (lf 900814494413422636))) (node (node (node (lf 1155211) (lf 98967589650476) (lf 1155211) (lf 1155211)) (node (lf 499755) (lf 108862791794726) (lf 499755) (lf 499755)) (lf 193520556769360) (lf 140204243271870)) (node (node (lf 19193643022) (lf 13690994764) (lf 19193643022) (lf 19193643022)) (node (lf 8412670172896167502018) (lf 8560262136579375169606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 136904835899561) (lf 3391821)) (node (node (lf 828755251310133384) (lf 900818886352961588) (lf 828755251310133384) (lf 828755251310133384)) (lf 130306960629957) (lf 1080995317913796782) (lf 13087604776)) (node (node (lf 93089501971846011145191444) (lf 108860778528776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426915254343) (lf 69827109511223) (lf 918833285130903604))))))
set_option maxRecDepth 524288 in
private def p21617 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cbe23383f708aa0e12396c3f3168d0dc602a837080ef0da403b472385862d92390c29104a51c7e21388ee80ff01fc01046f194a205ac522448189be056a18cc4e506310dc626b831885eb01242404123874a0dc2082c10502450486082812082870b6417a4107820e050a185c2db06151b5637886d48dbb1cbc36e46e38e5e1cb20c8c6e303211a3e371868e87931c8c1e4468b8e461a2a380c7450e011b363ab86cc8a271d8c28946bb8ec61aea343c7630d0d1bfe3b186fe88931dbc22446d18ede1b4238ec73f0ea1001e3ad80068b4f1d1c2d345138e7a144a246c73b09191c2e39c848c8dbf1cdc24644498e3a112236ec72108911aee38f844887931c2c1e442858dbe0a12343c6dd0509064635d8190800f1a1c003468b8d16001a347c68f000d088e171822287d304341f4419d822206720adc10f02b50566087815886d70b941b5413b821a04ea09cc10d027104d60868134826f043409b4157821e055a182c2e106090c66171831883db044c0f64133821a04ca180c2e106010bfe17082fe882313842084bcf858a2f3a5c0c06117012e6e1708b9a96bb11b45ae41bd85220a3c12541b7836e0a2c0de4c0580aa2e4a5a8c4dd17251d762608c048e9f0b0c5a846b98dc61ae239ac47317690916087824509c60562387c3e10d471c9c200c7630e1d0fc616d840084830fc412042f385b20bca0a0c10702811006200830a881b103c206441185c6017c208831881cb10ac487400589961444305874f0ea61d7437187350d46123400280e4981b00cc0374c0b8332073236dc76f0db60a125bfc10f16fd302630e824e9807187420c430385c20c0a350c291039912161a98c02848f1d6c35040f1848e03c2240c485090208a40a04c0585c200ec6024c07841a081c1494c0587020c02206c40d08ad2e7630684aa82bb043c0ae46f7973a1bda601c4bb0a15300600080e497ff14542ab4bfd8b2e134c2bf4bfb83360a4a267c2db099e0ffc18544b18942161220dc2d909620f6417944198832114420d4b8f80c22e3a5fcc3cb082d2d1e1708b4684a30144037424f849e0a341284bf7801a00240754317801203b2189c2e30625088e02d8316843f088c144821e97eb0b045f9c67917e32cc407e4b7f80c22dfa4aec299052a0a5c4ae4bef889603ce162868081df03cc00980ee97db185c5d945ed84c617b25f5c10d007204ca2f9c2b3178917b645f8269116115762f984930bd915662ae84910ab12fa63b386c18e8a1b021f4c4c9027509061f48456847b090411e829297cf0b0c12440bf817e03b25a1cb43038918ce06c821c8c5f18bc24d86328dc30a1437886e08da71d5c3694be58c0617f446b43cd879a16ba37dc6fb0e931d743a44be3822206540104be1802a12aa5efc6b30e971cfc3a54bdd83c20a4a5edc10f09be12aa5ecc2850dca1dbc36d4761820a2ddc091475585620b32348c7610d221c9c23d46938d261d525ebc2990cc90bc616c82f08df31d6c37c411f820a047a5eac29d0cc92f4e2f3867086e30d8c22e8370978b2f1423d4bd188ce0bdc1c24bcf88e618a43404bcd857a028c07f4ba785622e9a5e5c5e30ba212aa5e4c29f0a6219a25e3c47d178b0b445e1c72d0e5e1bb238ac4690bb219d2205c40b0e2a1aa25e0c46d0ce52efe1d68563162116a633886730b5212fc2554bbd8c1a1a0422885ae977711f45dcc67b176f2cbc3924bb5858e1a125d9c2c50cfd1a7e1f7843c8d1b1a3434f4bb183d20a4a5d7c46707112eb62f0865c975707841254ba9807e036a5d3c29905a11ac635886d8974b00640764ba3852e2caa5d0c3cb08ad2e7e1a38b948d3b1d7434e4b9d8d1a1d325cdc4c900820c025ccc7230ded1ac63ae86b0972f0d345cac4d717252de606082928e371cfc38d46a596f21a9218ac2e306292e4e1718316971f0b8c5c74b8b97161a925c8c55f03a50e6e1cd8b458d2a1aaa383cb450e0d2e3e272831682bf043c0af4b8d817e03aa5c5c76f0e492e2606b80d100412e1e0c981d2970b119c1fb431b85c60c6a5c1cb7b08f92e0608784e502bd1c160c9854703711b3e3b787048d2f1a5c3674b7f89ca057234ac6950e0d1afe3b186be96fb1c9423e4b7b967e1c9a5bcc76f0ebd1c5e39787168e2b1a4c38a4b778dee1c8c35a4b758a0a0d825b9c5bb053a199a5b8c5150aa92dbe3a0859096db1b343ab876496d7064c0e7450f8326153c09481b48a1b1434247850e96d3123c248857c8edb147c5b047418eda1dbc3a047438d2a1d0a5b3cb2f0ebd2d96129829103ad2d8e088811305252d7e5af82ce96c3064c0dc4b5f85aa19ea595c56316551ade35b875b0de52d7615485510ce92d6e5a582cc96b3049415081b28d971d8c3654b5785ca0b9c22b4b5588460f0c1f24b5385c6137402f831696a307845a7c19305420a4a5a6c2650b760b343328b4b967e1b9a5a4c1db046d2d1e26283028b071d6c35b45818b0212642c14733859a1bbe34b86ee8d931a5c36446898d121ccc2464b43968619ea5a2c7450ee52d0e3b986c58e8a1b12361c76f0d852d061e583f8967f1d8c3b04b3d81fe2cee3728b398ede1a9259bc2c1166b19ec599c0ff16631dd4356c72f0d592cbe3b7876c965b0a840da4b2b856a19ec594c2d105ab1db43b786e485a70eb423e427d85aa09f41694b27856603f2592c3670705) (ReplayFast.packedGroup 6 0xacc07f4c59854e316269fc579183d34f62bb859a9a771bbc16846c18d8206b269cc0e301f90e0e22a83829a6f0a8406c809901f132ae2948caa9a6b04ac0c44d33895634bc0a8824a9a63078463241bb841206ea697c6110c3612aa696c193036915c62b885750955335e2378cd69a4b11ac6924ce78532339a67cc5e119f10bfe26282fe9a3f11ac68f4cdf874a337a632c2a118c91c7e217871e87930b7c1e4419182120642622c2bb188934561528d1489af00bc26b4c8f88c6323a335c29f0cd52d3614c8b4c97ab2d6c5ea45ad841616b23a2c4c50e8929160208a44998f11c46634c3982fa30e218cc06106310fa602083e89a570aac33a854b0a72115c1e884aa9a53322c5db82d29a4f0b1c2bd814916d5329622e83b308f906a665281a898f30eb463c4d259a0e130c09c8d2381ae03e267cc1e101b233e233cc2c10cf12f9e0a28be699a7184430d8ce885ff0bfc2378cd29a432ce459780fd045a19e268fc0d90bc20fe2034c50300d1102e20580fc9a3b097413e4d1b88f634665db8678987b0b0c61e4d17978611f268ac5db0cdd317e1488289024a06d2039c1cf03a601cc62f4c4d8542313410d4d1385323122688c5511781343e16385770cfd2e763098b9c80d30234153812504e62d640c4829100ca01a410c80cf17c5089e157818d05960a140e1c22703850dfe1bc837f08ad08ee25f8cf6847308ec14082388b5b03042d64745807e1d121c6c3530719343621b865e9a1700245c94d0980ae02a2178c4b5005e0bc208fc02f096a047a5f0c01717c10bc61788b77023d2e0e5c186689a0f00e426181b1026d34165e68d0396760b3a60ec0611839340637382ca97fb14545fe4cff8b9616ba67ec5cb0ce133ee5e182d299f309bc10e44a18942156a67bc51517b533d609681b299df33bc3384cf38bb219c2678c76105e133be25c864f0a0d33b626c815a86930acc167434797260d241a3818297a711a41528bd299d715d45c94ce98a6a15042554ce788be31f2672c2ab08e2331c33985cb19b9338e36986e88a33146422b4cd58222043c0e64b25876e151423683cb08660bdc66a83f5164a2f2a670c19903a5337e22e837299bb14fc29984aa99b7174c2f284aa99b3310c5db847a8bdf126c24785ee99af03e4396838699ab13cc186835699a713143968303012b025407c441788aa114c20b4cd181fe333e5c5847a999b2bb4501832515f52a265448a8f06762762665c46b0bb2331a664c14503a1331e1558670994311c465041ad852e06b2662c2c703ab1854239868083a3075414781d09793117462e8bc8998715141c14cc1828a093a65fc577197132f60a28cbb837a073a631c26518c532e61638682996f0b5433c415989c6056265ac45f16e5031e1e980c6996701640ab41c5831a028c0e24cb18aca32be160867a8d2f1a5c3224cad8536045c13382048d930714364839c995711943344c31831a30c25c8c09b17211af636d86bd0355329e65381c4826b130c09a4ca98c2e1a02653c6ad0d8d329614182009947131c2618674835b06340d6466b8a6211943354ca1855619ca64fc465179132762bb8bec86e70d8c1b94c9b8bb619c25ffc4bf17fd1d6615a8c788d2f1a5c3ac4c99829e2f9a64bc2ef05da3256345870a9927150c29b84aa99230ad433c4c8f853a1704333408181120202646c193058e074a645c2c118d9322613182cc810302040104c87824a05fa642c1e10439320e229838899030e1463fc4c106051b7636e876898fb0b3463dcb4b0cd131e62b18b6e98ef0d8c1b747418e82163a63ac13d04692db614e8b6d0ccd31ce36986a898e315dc16381cf00b2074a637c6ef0eb131b62b1867a98d717f433c410181460402634c4c30271319e277859498cb049410d4c638b7a1902630c3630739317e02c802098bb1da4371847698b7152462cc09103712dbe5b7867a98af2d141ce4c55884e11fa599c2c1166619e2629c4e106251c1e383839898a315b433d4b6d96da080a627c67b0e0e0e72626c2910369312e1e583f49893118c2dc8666988f2d9c3334c458c0e19e2621c2bb0bfe19e2364c6c90e111c5e38b87749883131c09a436b86d6115a099c03d026530fe06e85f5049930f60a281cc987712f409a4c39897a30de01a813686e30d441b8434d984207e41a64c35805e30845bb841a986703040f6451b8a360a4a618c6db0d7a06b2617c05f082d308e01c81368993132461145ad8b5a07b2616c03d098e085c09c4c2b874a247a614c4c900820c12613c19d0525146e28d819c984b128424885ee98470104181472d807e1cb2108c21102712e7e0308b9e984307e461044d7896a0bc2111c4d7044530862598120983f0d9c28e46b183c209321a6c6b104d5088e1a68222983b13940ad4c1b809208a40a04c19898e04e260bc1e10586093260ac44b082d304e247813698230a845b04c0f81220e1a5b2c05300dd2d1e25e813694a305740ad81390e9e04da526c4c9027129162648136871b01545ca4387870e113c1c643f18a921672025c04b07e11dbe2e584aa8ec7169420d860b0e3a1bd23adc47b0d761c9a3abc1e104311d460f483cc8e8f066c255474587e60c1203ac51b00ea067239fc927084e245a39ec2c505251cee02880be8e73137418d4737845a100c46640d381a6031a378c6f11499)) (q (ReplayFast.packedGroup 6 0x2e422e4c5cd0b910ec61d88dc09c2711a47094e41827e28b25ffccc717fe328271fc4bf0aad2fae522813517d60e1a71ec469179619c25b3cb670cd135c66b888ce9b2f11c46cb4e3b84e205140de8c3c9c73130c09d451b8032079c28d43f788d60fda71bc4730d0528862a685d70cdd07de0fc81f7144138d62398cb89c67076c11bc2b9046d359623483f48be312fc2f84d23854e3592049c46b054e024c6914df181f230b40d94c41858634e2099cc41026a2fac1f481331be138a608b8a549c130a6c0d081f903e2382270bc29504052d362958b4c9a2300f40d94ce3852a2caa5f9c2990cd12f9e30783d1082526fe3658e28936f152462c44b1893612c24dac09b1c2d25be161814505822f9c5f9824a83eb1afc34381f5035525b630e84350cb525964b289b712de14b44df496592da14a44b2496d936a25b211ac2a91a21049e0ed82af1832338c11a4097824e025a67ec2a919f938c659d8c189c5f0aa41494e2d84e2092a70fc6151c3d025e04b81b29c5717143374e29819207fa713c1e904952cd60a282c3166908060ed820096bf0ad45af43d587aa16ba712c1eb0525388e59c8b2f1721388614a8e1c9b5b17645ae4cf3821a043c0c049c18b022b124bcc46919e525de4bb89c112f125de6d6856312ed35ce6b986da9c3f10d45fc4e039c061b9270ec2b51c3709941674e198dca2cbc6354e1588da385270bc0dd0bea157c3914e158a9636862eb866c97830b146d0476f88da2f0433885390a961dba4e0c5671381384e2ec866c98c7108c6314e118a0a061a706ce0d1879383e09e809b039938361488be698eb17d463a4e0b88721982704c6e10ed619926bbc4c31aed381e0f38292827312f409c4e0583d217341e64e03967237ca6bbc035027134e659c8b2f187e0a445c84c73876e35da628c2bf18a1306615782ce97230b045c84a4d857234e215dc2bb18d901060208a4c846f038c11b8c7301f9177608b8a588b93177425545c5837206d401c8c188907172424185c49c030ad46364dff852e06aa6a5c5791a9537f62b18ac49bf70a946e586749bf3087401e821a9ba303d46e84df7858203f26fac2a50bce11a433a4d21858234826f9c2c101fd37c6233838b08aa0fea6bdcd7b11c136966d288e0936b14c44da4def8332020e04180769bdb157c0e84deb859e0b546214de981c628da6f3c55f013607426f2c43307962e1617b8b84826312fc2aa40d581aa04c410f4de38222043c0e74de1829e326402b81d097d32fa43324ddf8546055c06c8dd09bbb07842ef85cf1a65376e1e5843308ce0bdc1fa4dd988ce2d02117c2bb0cf208bc07e4c9b854a326a5d0c4671741360e23782a31b05375e1e583fb07f210cc3ae4dd587a6115a6e9c2d5105f0a5c16846338bce18ca415c82b105e00826e6c5e108d637326e8c4c71846086261fc2c116722cbc61f4ca9858a32a2263c219098e08726e7c5b10cc136fe0c68dbe9b9b03645a042858d5a0a126e5c21b098604da6e4cd5f0525371e23685450ce9371615a82d0968310d45a04dc38c2e09326e0c4ed0b2936fe2b38ca693ab140c2d141c38d4e1aac34386c50385274e0b88a6e9393274c4e4817113a936f62b9867e8a6b15bc29a4dbb8c060f0c2054d759aea23820d8c2a1042e06c407c4db993d229d40b28a549b6f151c6504da7893a128c2be412d854204b46d34bf38bea03745f94db587a2183c2e78d6c97e30b045f88cae9b670c8c4fc4b3585822cd26d8c1e1049136be14881b29b5b159448f4c45858231140718bf09b5708241494a7994f2275c0b78a4a9b53078430b824a9b4f00c40d94b35832607345b5809b0abe2cd26b3c05302b935361638d66970334ec3b5415987b22b3a0abc46b1a9901760ac8b8102ae017420c4da5919e09744394da38532199a6d0c6290d0935d66ba89209b3f176c6634d9d8bea19e26cdc5471a2914d629a8c1e9b3304940db4d678af615e46b34d858a9206da0d6c1ad052e1afc6c24d9796ae16a26cac545178103365bf841881970c3c20c4001819a00040654c3f8cf230fc07e4d938a06166a6c8c1131ad5363e0c982c70aee343c6ad84e316d536360a88b6a9b130ad46c44b91995e2e4407f4c838896320a6c5c2a1025e177c10d4d898ebe1dac6c3cd210e65359604c8d649b0b1b9c1684b4f83c62d3a6c1c0d501290fc61db83f09aa7150c6a94d8188d62d5a6bfc05d02b535f606780d500412f8616281e10a022ef45f686171ad22f3c2b78573049609345f08bdb003e03b26bdc92104be233a6bccb3b05a135de17b83868c670a8c3194d7584d221ca6b9c18b05251d1e148828b0e8d35c607189149adf0a44145821a9adb07942d741378436087401e813692cb14ac4b24bbd83ca173c5de47358c2a1cd26b5c1e3004135a62ef86589acf0a845a78b6303ca12aa1c1c46705ee0e0c1fa4ca7979a0af46534d6588de03e2683cd070441358e2bb85a09a93189c6a44d619a9e002401b831b06bd356e0e78d5b03a5357e1b3836903391d1e5b18747052535760ec8291046a04f40eb4d5b80b205726acc5010b41355e17082e306ad03ee07180fa9aab0a4c5b181970955354e09781b69aa300ec1824d4f86c20d5c02a831a9a6f119c69b4d4d81b203e26a5c57b0955352631084aa9a8f065c60f4d45855e2d6a6a1cb391a83) (q (ReplayFast.packedGroup 6 0x2b1c5518abd02de0f641908105084a27a417886b288632a8c55e8333156d0416017810485e31c6c3a5843109060ff41b88b04823312f41788a5502b20c6427f84bb096e12f4256864b0c8e192431a811915762a845498e870642058c4f28aab14e239fc1b841198232045c29681a70dea15843448aa306662af2344cab50d122a6a37aca8902de276c4f3868982861bdc24145618ac202d4509456182861bd43a58483016a2862290c055172d135e52d8a6707b22982178c4bb0c8e192455e8ac707b22a8a12cc4b71941056625b84fd02b20964650899484b3056418c84ff097612dc27e86470c9209644a48e13144238544a3893305e2251212cc6490c8e192c27e84b709760c640ac852104b2261c7098a211c2a26144ac898305e314b458a42599a2a23da0acc31909fe12ec25b84f7097a13f4256864b0c8e13543248cf102b20964178893b196e09744bd42f184b2192426a86470c9613f425e84f7096e12ec27f831919e2056426b893f04ae2b3c56d8a590a5214ac17844d78632192426a86470c9613f425e84f7096e12ec27f8cf10a42056212cc3190c921354323864b09fa12f427b84b7097613fc67881590bea185c12c84d7129614861318a9689af192426a86470c9613f425e84f7096e12ec27f831919e205642fa89ac84b326b44c4415992fe056430b8491095a09644cb8b690ac629940fc8b2284b3265c4058809159e2b7c56d8a590b6e14a429084d70de61a242b0857d15b905664a0897f131a096456c8adb02b214a429589931322257c746846701320e2a678c8d903de12b465b8cf1118e0784151821a99e309744364cb7959e2b6c52c85290a5600bc67849ad856a32dc6aa431989ee13f4479864909ee12ec18c8af3135a245c212891e935b13dc27f89ad10ea1874471825d11a13a4e580841116fe290c1148a82863313fc27b8e7d064221d427b89ad11c6097446886470c9613f425e8e930c3a078410d831915593a6612e8874935b3a44323864b0976192427e84f715b23a644d6815982b22b7a748c64b09fa12ec3248e909d333a4c323864b097a036410f4e9780aa01ba749c4f7117a13f427b8e9311e51dd63ba8c909d2713dc47186490c9613f425d8e9304c63a4656c84d51d222b3a74ac4bb097a298452d8a5d06760dc44e74e9389fe13dc43a4e9186420cec4f68c0515a50c66143828908220c641244e819d0227da747ce8f139e058c4f64e8f94f227dc18c832113fd3a3622a844f07e92c5658a8b209d17243448f842b11e53a1e0b78a52950f00bc0b18e87150e1ad41ec8e899732050a743c10502c607e45434e8594ba29fc0b18ad29d07119c1fa4761805e0f640fc87609d03296c0b78ace95af297c5778b1315ae00bc1ec87618ec2050a56bca5f162607e456b4a8580a6056a531cadb14c6058c5424e7f8c3a2dfa73ec64915792dde5bb8142962b2c541ec8af497bf2f7c2414a5d94ba0c8452d4bd5852a14ac5ea4e039c0609f273dc299056a11f439287270e622cbc59f86ef1922199c16785f50b62095432e4e79853211ec68d87270e622cfc37786399b4618e41674e77853214ac63d882e9ceb16443a1872a9bc709946f14e1b858e19fa60fc539183d378e72f8c548bc7152c2f1867498d70b046354dc5852a386a62bc0a318ad36a6213847a80b301646764d3f857e346a54ccdc5067a0cc454c4cf984de36a25f0c26f17c128861548a2081f70ae407d46c7833634fa1eac2a319f107ae0f583d4844f1b1c1134d2b88e234aa039cde300e506a614d81a88ec718dc3b14b8388be2e0a739c8d9085623725dccbb908f527ce4f98335140d039621780e49ce3086c39682189cdf0a7c3334e6d9b12327a735cb2f188539a626283049ccf1d146b749c9939211f2732c2c117752736497842f11f10e061c089cc875f10ac1d788fa9b8b2a7c1928aa89b2336444f98dc5140d0c8e4f189db0646277257ccaf907f51dd672a87749a33346423e4e63851a0a1c10d4e61856a2f1a72fcbc304f9397623886749cb70ad45dd4e59852207846ad41578546055a069c3cf01a517560f285d495d70cf45754d919b222bc41928afe9b8b0c8c4fd4d9186620cf45714a8f951e27840b78a4e9093117c22d88489aab0a646e24d51897212f410d499d88be116c4ce4ccf967620ba5c5c8dd0842237a59ec9110842246a413c45d08b6209a250c2a519b619d2249c493094108761518d91043a086c0868d7c948f04345234af99736087a0f1c1e1058a0922069c1e301a529de2618c3694df0acc16845d58baa0f3252bc2a11aa929261438684948f043c0bf49eb95f22c241988a00939b13046a849cb858a188471349c9971603f239ecccf01f905ce1598b3c82db29bc213842d121105a60f0873c82cb05940b6816902ce05cc4e4416d82ca05d40b589c882d3272c0b68a4682cb05a40b2816302de27220b2ca7702ca27aa0b4ca57149205a44e64a6f9232108448749d993b229a4537817513a1276672c89e302d6276272cc16d02d22a4272bc29705321fb26b5cb631ad60a4a72ac6e308f9394e14c8b811b453946689829916b5393e59f8c9e942f285c0d38a4e9c9b0acc725c47d171603fa724cd0301fd391e46e842d11c9391644884271115390e1598cd08e3f1c7c48c842511e93706371847e97232cbc59c81930586) (ReplayFast.packedGroup 6 0x11b464d46d983c20b146e146d7852a386470e423783b6096c30182368d6f0a745ad8c8e8d6b11c45ab43df98be319207bcaf507be03dc51446b3874a2f22357c5010b451a2615a8d1a8b8703742fa84188b071c9c59f8c8e8ac30b1467c452185ca0b84661450d80c21e92083c107106a14c43f541078a5214ac3f14061820e0b841718060820f02e408344d78d460f8a26ac5d905c20b9c6b2410785c20b8c08344cd842e06da264c2b913910cf62bb8bcd0ff1042e19e8db2821304240858686897b1c041b744ad856a0b3a243c7c5074e1eaa218c7cb084e1eda208c7b1085a1f2a207c3a50f5510361d283ad10690f5e24784990aad0c8e54c8322871b0e043a280f886f70a7c295845f0cd10dd6558817115190d3605187f485e700bc179432584de2eb218cc04d0b4a133c37d85c6860314046ab4211807a084217ac8f711d614c444242f188be39ea135c3b30a522e0a123c4d309be060a104c2091865090615a845f1cf1088e21681fb88b611ea0fcc565177507061dd85490b3d05661598bc68287028c6df4121853e14ac5c1411988be392a05ac50d02b21354284404984be3062014c0511819008e082864b0c8e192431a81190046012401480b502f602e454040b58c92008c05a810782860c644ff40b5863a008c014864915460c945c789d68053008c551864900460c740148411081900a63248119157a0cec05a802902fa27a205ac6350c92191c08281190046192c0248abd06420cec5828b130a422832014c6350c92041408c8023157a0c840b083d9016a070451f81f9005102d631a8649020a046455e83d90676058405a81f9005228da05ac31d09aa30144e7404982c20c741d082f100c205f40bd837108220ff40838abd06662bdc52d80b5147a1b5c1148049048e30041a6410794fa0ccc541402382321924083802303f6048454141fb83f60c9c111848702f629fa111c38d06822e7c4eb41fb950204860bd8b9f090d008e0838ab70c922af432481070046121c19381208047192432381070602008c18e8411048204640b08105004e135431a826b14c204342648b9b07ae00a40fd8223144d09ae3248647020e0c04011831d0822090408c8161020a009c26a863504d60d0452f810d09922e6c1eb802903f62894111c31305c2088a135c38d0c92191c083830100460c74208824105c204640b08105004e135431a89cf021a13245cd83d7005207ec4e183130447183c2078223095500a6114826b0dae00a42c182f486032c5c5898341071a2832011c1050c92041c18e8411048208a408c8161004e18d40fc84b300460c0c1eb826b00531b6436b87490b0600a2120ca4114860d041c689c684470d9c120402380460d32083c31d0446041c111831d09aa342a083c431004e191c26a830306020dec1ba8241020d10c62078c52844702e44f48649095904663248119086200dc004831d044627a4256caad065e2af2243c487095a2c041958b0a895b0cbc1a08afc890f2824502832713fd01860308afd15d20ccc580443182320c7432480090446103655e8aad06422a8a111c4d5172504663248119044627a4551832586762af218ccae906762c02178c2f113ee28241998a0485e30bc41a0833b15dd0bc657983371615088e3248abd063a192408c822313d20d0401383030602119c55b8375155a10346294223957a0cbc4f44143828628241928af282870c8419789f68233192408c8143017201860308af3063e2c2a030c307064e01820e0ca5d14c10576047838682872ab426a831d1809046618e81191d2e2ab2090c38d1559047e0b18a748233192455e831d064e2adc013830109aa0eec284410796820c4a082c64b152d0186577832115f9009e73e8159097612dc013806115ea0c845814061804e39f40308159063212ec25e84ad0c96191c31a8a5d15460c840178ad3160a308408383d90d6a14a474440b5959e2bdc52d8a3d14fa08a40fc826a8053171c2438c1a804f135401384fd1809009e25d8649004e2bcc32480271412192432584fd02b2009c56c806109fe12f43238029064a18d45308b17069a0894749402780c2056418c84ff097612dc25e84fd095a192c3238635016a009c0828a0d139e27b4083c02f07b207e45ef8c20820b191c32584ad09fa12f425d84ff0632056403084b7016a27dc013c32f0676296c57b8acf0c6a009c0fc8121069a1abc35982250b061d2c2e1848715d210445bf8a7d183628f205ac0b514160cec57a40b58c6a02d4197833b159e2ba457b8a5b0822009c51e834d044a08a45bf8a7c816b14ac29489cf141a27dc1ec811f005e2dda030c15909fe12ec25e84fd0c9613543248119016a3a04547833b06423a3c4e7861d02c629e44ff806102b902d63248abd09762a8c082831905e214ac294811902b213fc25d84bd09fa12b4325864709aa1924199832115ae10c430e8d671d0a2a1c525841100aa02d41118b5109ae283c50e8a2b009229940158229038213340a186b7020d10c619084ad06e23a543b08b0485e3056427f84bb096e12f432584d515ea298c190805302ba2c0c30e837082333a440ac4105820a0964473410584b204644498159097612dc25e864b0c9206dc2188105016a2a22082c4b70c8e12f43258c4d023209640ac84bb095a192431a826304ba25f430e898b14aa)))) (q (q (ReplayFast.packedGroup 6 0x2c9226ac01119d112ae0088cda894700445c440818022020224ec01117c512560088bda886300445e54411802216a2207c011095500860088020881b11cc30a867c87ef09bc5d5438b88be155a1bcc6ef04ae30620bdc4d902f6359a19ecbd905990c5e029848f02b500be017876285cb0aac238872d06f219d2043c2910516086203fc011010e01fa171c86b10ee099443442e1971623820f6c011098633da006c00d062d06d6159873c815b31445988bcc814309a413e4061852a322200fc47f0e621bbc417401787523702008c011003e02b42358b570f7e11cc19e877f0862005c404840d08fe1c943988b390dde1e7c1598bcd01ee03fc3c587850136323200bc7a50022007c0da80608023007c056849d092a0b8c00b801105c20284172841f086a10cc3df87d903da11fc3928b39165e17a43d287cb1be6310c04d87971992142c037832283db0e840f684a285cb1f6400f83f701b21efc03080a105c61e7c3d282d70dca1c94404840f08ba13544008e2110710b5e59c8b2f164e170c64840a1803e11d46c0401f85ca02841de87a512660b5c050801f00220aac6cf80db0ded0c061378c3e85af1f4c3df82e5067a02841dd882707420ef428684790e4e1e7c59f8725165e02dc05882990cd2147c16b85e9015a2d841438b8685af1efc28686f081430b943df82d701421e7c424847b0e4e2cfc3e982e50f7e212405682990cd2147c2cf40a18f3e0b9429087ab0f7e0b9405082d786021042050c7b10f7e0b942908827074a11f41c58e5b0ad21c945978c9109960d8c17182d705c21de472184490142027c1cb83c7078a325c570438b85ca0e2c3df42e58f7e0b943bf84110f62116c056879f1c8611ec04d873101461bbc3c580f7191a1e12172c7c50f7e0b9423882ab05c60b8422d881f104e20840f680610172166419142e58f8a11c43df87fd08f611f420f850d07420b923e2c7bf0f8a212440e8d2910291f163df88450f89218637782c30692095469c48458fa60a64135897f0f5520f614c85f285cb0b841718359103e0b9423e840d01660e123fec725165e1ff226ac81f09aa20244a4481f9012209a207c40f08f9135621c84d490130ee40f647fd8f3e1f1470087d883f30afc0fc47f5811a06ca3f7c3bd1ab1143620f850c8f6f16e473746f18f561e145e487d284131bc4104816313a517a63ec8c510f15166624e8cee8aaf1a4433444a786520d0c4f7420994d2059c54840ad8f7e08240568ab68603107c03083010f49128e1d283a9103d0826104840e890f11c42ec841581b603e21c5c33d0fb102b610480ad0b320e2c1d0833d0abe10521c5cca112910b9e04d8b3684132024056410796ce32ba056c107015a0e840f6c2e505c21eda083c487015903de159882e815b0b9c6d381ed015a157c17282e101ee11bc047838a81ef32843df841f0efe041c58780f716ae11cc05b843d02ae1ff207bcca10efe125425382e108d617a459080f70fea21120f6cda703da1dfc3df41ed9b4e02b425184950aaa155c17389470556331c239869f0e91041e08388610fde14b441e41b58f7e1dfc2358b5708e610fa056cab71b4e1efc3bf82a705ce128c24e84a70afe0b1c0c98293015a2d5c239843d011a03e40ab81b3016207345b08209028a3492056c2a70946125423784710aa6064c149849d092a007c00b8011094e06e40da80ad039a29440a2812503d91fd673a847e85cf128c24e82e70af9105673287d885cf1efc3bf82e305ce105455e47b788de1fd220ac43108e6104c3df877f05c6007c00b82e70862105431480ea8f230a64655477f802e007c3bf80eb130625f43cf87970f221edc4c3c257052a26167188a4c8eff25f419e84a3093a007c00b82c50c2e075433f80ed0abe15fc4c2877f0ffa1f143c8879f05660a5464486eb0e860eb42c8851f194126161388cc08ffb1f4c4c28299053a1ff24c2c97f0f8a09ac3d5497f85ca0b84047846f07160e1428f83a1170525f64bf826f002e007c4be497f803e005c4bf82c512fb03ac4be898385c60b9c2398615083925fe00f801703aa03b436c897d867a367c4be83ad0f8925f63e9845f08fa1c9459c87b7149a1e5a4a2c45f12f91fe614c826a8d6b0a9c4a24331866227c219ec8090d6a0aac19e46b590121fe435a833c8ff320243fc879f12fe16c4663833c92ff20243d5844b08ba0e9423e845d003e004439386ff167e368c3e98d9f12f2328406d851f01f201e466f47f98ff21ad423982ab198e11c42188ca10a3e36544bf80f900f21eac22e847b0e4e1bfc66f497f88621a7c55e47f990120cf63d589490f3e0e9423e872512fe1fe459c833c92670c7449947e3858e1f8a3fcc3a50f3e11f4392873116721bbc4bf82b31c9a2f3404d87f9191a20bc3f7497f874a25f614c815892f70acc4afcbc3059d25661d2847c92971c9459c8a4c9293117c22e883c928f11bc5ab4945811a2d824a0c545194124fe2de8b5492770aa42a3866e8bbb09ec2ee4521877611b429049338882018241ac2650b760a645b98b6d0ed60a04399480b831a028c653480985ca0b8423783bb0feb023c1c24373874e0dca3f5c08f02ad1f8e2bb81d28ec32d2c1a4474b86922d2c335474988de023c07c46d7856a1b5a1fbc2e105ce0fda38dc471016e1bee15580f88def11c405b80f88deb) (q (ReplayFast.packedGroup 6 0x7340a782a90f82381c04047c185520b0c0c98bb10ff91eee13286308f670a646bc474b8aa21d2c5ae47ad8a8a1e2e1dd815c824f0a54093450584de1e2a19ac2b90a09042e19a810a8f4f0b1c4bf46d984de1b622f1c46d0bc51d1e1478746856f14f46a341f5853607d20d3c1a71c11070e15b81c2844f1bb411347a1851a3572093c257024d1e6e1538df08f270a8c6e8478b85861e2a0d6c2b103591e361468e588f1311cc5da883910391dee239877a8f0707a42d7477b903a1a023b0cb5d0aa20264691874b985a06da384cc55176e31aa37dcc410dc91b2607b88648d07064c4db4643856211141ce86c90e1209fc69d463192be11ea316c7cb0e4917ee0488d848bd70b1c14945bf854e1fd21a6c34d069116de08789ad14ea059c55f456b84ae076c70b455584aa09f2252c45f102912362df85b70919121e136897c802f17d400b434d8dca2ce459783468453095c0eec2991a8a199a089c45f02070a64132876116e5027622f85c300372dec6d44011821e04340088255022616c400d82730ca2060c059809d0f761e6c15984a50c59027615584868037044c0088255092e12a400d85eb04ee263416282c30452027442c834d1c0502763e3801b0226125c25485eb00220aac13b898d055a0b141618229094a095416786e516722c9c07f80470dda1b8c37386cb165e16c4081820f0f4e1d24064878d0f061dec3ea87891c2e0814648867b0bee17ec04e81dd023a046c2b58c94841f11744ac401b8f360044089820f04261d242d88255001e005400e801b0aaa395c31887e710aa1d2c4154631856618b616786e7167e1f3c2e1c45f1b451556008811304aa179c2aa82970f05155615982cf0dda1b8c3e387bb04461eb2282c0e310d10d1e6f98de7195d044e3cd8347002209543c182970f8e0acc1a486e7167e331c3dd87cf08be39446d187ad0f820a8c08943f588be11ea089c113021a036411043478f360044139827104aa005400e80eb094a1e343c982af18321b943738849167e038c3d983470f5a323c66387ce868f127c0878015021a11ac1e58435132a0fd43ea834705ad129614a82970fb5092620b83888463117c7294229903202b43f940118022291c03687a083ef11c437d401784920b3a008ccf3002213a43cd87c70f060a5c0fb87bb085e005c11485f504621e4c12f8049049331bc32142318bea043c08982490c520ab43ea8dd31921005e52380af0222005c61e84a504621e2200bc42f052e1e4c02480170dd9129606e810f0226092c1568ccf164d08c631480ad0fa908a6087824f045107de3e38015093e007425487b301da18b43c9863104be180c0718a3880232a5c6798a470a06141411884a5092e00446638554802333cc52385030a0a08c4007801500361a0c3c181f70022170a0fbccf30c92140c087800f003a044c0868e2d049e0a1c73182c5100a19bc3e7896d053e036c3a487fb106207dc529468399e6291c2818505046202e4059865b0d06008c3ef468399e6141424b800f0fc20c0c5618e1319e6140c34147e199e6140c0b0810d070e1f8466388308fc32b045298aa115662aec1998c348463191c11845c393261e4a118c0b90166043c00a801d022608c4143824b01d608a611487928463129424b85c30462121e007801d090d170e25284970bb608c62aa8cd70b8608c23eec29f04d5170e4188ac284631f743f687e70fd21fe43f0422990ba08a42e18a2e845308c41148a6890bb2a541148a34823f043c0868a55023e2a5a2b2c565158920ee33d858908f920c6418885d0a5a20ea418c5310a5620c24d6c10d14a9201600a801d01d9200e62882d50ea91fee3fd88051656200a4cbc25704f926562398e1e93271e3412b879a931b0aac5b1462d893e043c25481130492093c162862c8f831f1c3c685bb0f9d05ce0b9827c8d071f0429587ce8a3b095c719444f8a66113c341844b08a619cc145851c889f0a1c1478673089e14724c5c7791765262631287d883db0b0c0c981d3054e0a4c0f381e9010207b24c1c3a718c125fe2bb868492fb05145d54949875a30ac480494783a61bc40e64933881e1f14269835690ef038c12d860305722d22434c4231b75212668180fc908b154462c48398336307a413c45d056614c440a4821974e207e59d8bcc87cb16f41f2481d8c4a187c2074815853231ec1684095855611c406b80948d23116c3488c8e901310841e1847910031a8c1f241ed832607b23fec193170e07b60e68b6103da06ca3ecc4730cf91f4e2388ca1198e0f6c71f47cb96722f32116cc57179908a6116822914e5170e51a822b1459136e338844b0d022d8c3b144b5893209bc0f0849b091e170a1edc2a919fa2884339853b081d0c5626d86730a2a1042179c4b507b60bca02dc05b06291f1628a84dd081d1efe1c383e914bd1ec614c8a6e898b140c2d0421d8c6205a4316403b80760e0418284c50ce90046008821c8f57004452b44a1802212823d2c0111ad51e7e0088e3c8f2f00446be45c9802217223b7c0110edd1e2e0088ddc8f0b00446a5477f802235323a3c0110e8d1de60088d4880e70044039476380222e7237bc01119a51bc60088cf68477004411d4069802201a22f4c0111925170e0088d328b5300446954571802215c22ccc0111a5d155e0088ce48a43004466e450d8022) (ReplayFast.packedGroup 6 0x137c0e38b5d1abe047a11dc23908ba08ec3d4402d9942331c299802d06df15cc4c4423b84761f441558d950f3a023c0ab816b0f861e3c1d6829512f611fa1b6c4710796179c06c843307f105ae132878e80070fb400187d702d6205c115881082d708ec429836d02d6217a1b6c47305b60b7465f840d0fee0acc2af80a3073e2d1407f416b8566215c1d6847f07361c943fb86cf02d61cd211dc7bd0457117c11c416b8abe050616d82dd0731000e0a082ab08e2326c4bc800310b620fc403884b08b608d43f8829b103617cc42d4003998e16c4155897902820b6416f816b00062134420882908b60f8411a87130b8a1f92001ccc719420aac4bc84711936000c239803b07020dfc0fb83d3175105ae1558979101e05ac115845b102108ae1558979101e331c2d882d905be0f8438686cf045610342af8707102108ae66385b105be0b641558979101e0f842008727109a0eb423c416b828205ac4278941105105ae1558979198e3284238800300763654409414186de0db415584711942331c4bc851f0b620e3437c8141000608e4426414186da1be416c82df05ba216c425886307c20ecc25e87108007172c25f863509160b64001848905b618540ea840d058e101c11d8bfd15ce2b8c53d8ae50c1218e43a98acb0d7208ac0b5814086df0db416c82df05ba32846658cc7021a147c37c85b10e320f84388870106de0e94426871710b51c66420884b0e2f15cc206470785b60b741d683988df31b54421846110591b5622d845d10490fb63de86f308b6117c3d787d107da102666587c887db1ef4379845b0f5e11743d4845f0fa20aac2f182d905b632846638bd30a7217443c7801d09aa1f5c20486030f2a103c26e8b0107da2ba2204c2df05b6102438c86d510ee1e54313840f09ba2c1a37bc7bd075a0e943e18d950f511bce11c87bc8b6f0eb42db401b88be006c5b9463b87de0fcc57943058aa22d741f98c0e80770aac238803b03ee00fc3a2830509821f6a31cc6530ce108e616f82dd0eb504fe09f82388bdb32bc1c98df28bd30d9c00e45c98b3e172c08845c788c62052201c4030cf116de16d82dd0b6d0e6e051839a870716c4334851f07050e6e16d82dd073603fa2e2c6ef01ed16de70085630e0d16a614c83488b3314a440a45718dca3552205c6030572038c20544d589aa1c5c635455785320acc31c421981ea344406d41af82ae03641518ddf035e0862290cdf50bce341a286c1e1190a08841368c22867b0ad40c6829706790b8e2f682e28a17064c0888d930b89142616e82df0d7514161618cbc89ab110c2fe840889a314041db8360899f097c12d88b0896b22fc12b88e48967398c6d844ab856a0a64120845f059e18ec31f8c47192112a614b8e6089471bb437186e5165e0ad422f883b094912861638b6a893f38042b183ad0e81125e2d783cd089a11541c48c28890b05dc3e7400f801e1fa2234c00f08d110c600787c08837003c3bd4411801e1e22207c00f1315101e00787c487ff003c40e43dd801e24ca18ac00f06290f6e00783da87b3003c3e94355801e12d203fc00f00fd0d4e00784a086a3003c3cf431d801e1e5a18dc00f1b2d0c6600785c885e7003c3b7423f801e141211ec00f0f0908960078778843b003c3b1420d801e1bda0fec00f0bd1047e00785a88223003c2b8410f801e1662086c00f0aad0416007852081e3003c2864081801e1352026c00f0955012e00784a2805f003c040402d801e10c2010c00f08210076007840e802b003c01040118ada202a007c01102c2127c24b810f02220434016801501e2003c13d8279041a16dc6dc823d180e142c1aa8351047e1062007c0f1002a00b40088161093e125c087800f003a043401785b71b72012c32886550a120d4c06d846b189500be00881050b6d0056016801102c2127c24b810f0222005400e84a9021a0c6c078804d04f609e40768213041a089452a8a750b6e36e45568ac7146e0874268850b090a2b2418e83551546101c0178abc809b03c424f8015063600442db802d0022058424f8497021e0434328864b0caa04142848a5514ea36e40268aad158e2b2455e831d09a20d4c11283ff005e2a8a082c02d002205840878015021a14046068db881e3047c008404d8022058413a804b842607bc31a8255002205840878015021a295453a85b71b72041456384b30caa30341a9835115922af418e8aa3155a0f6418c402d80220584087800f002a04345118a550b6e047c6dc802d009618d4328864b0caa2b1c5648abd03fa0f7425985a50b8e1d345cc806f063a0d4c20d8aa280970044087810d1b72047c2db8a7514aa058424f8497002a00742858485063a0d541a88aa3157a2ab4179804d09a21bcc37c804b0616133c51b83fd01e22b22008c77d0022044408685be8ff7117c21783a918ba2dca15fc2bf16851fd61d68bc68c870eb42b380a30c8639323f9c53108ca20523f6c45f18ba323a094c1291a591fa62e4846b09462d023f3c46d0ce91f862d085150b45061e0c380350301056e086802103321274609815a818f079c06347df8c2207a4126446988d21764709853f0a6619c432b828909e20f3420740238cb6008c33047db855639723eac4b9096e19b23e7c03516c907b61618cd5032607340a781ec8f8f01041c3437586ea297a3e0c2c30326))) (q (ReplayFast.packedGroup 6 0x161e18c85868f53028c72541f9876607e23d1c62d05a51e7e2398cbe8f3b16842cf84f103f9153614c87628a7711cc29d854d0efe0ffc5da4535832e14d23cbc3cb0826017c5fc4587886a185432b85010b0d1e5623683528b7316e4729478f84aa0d223c4c23d08211e1668b8e208efb11cc6544587886a0f2c2398615132a1f645a98412893b10d430c849c810b2c342c38b0e80ef01dc04280148bd7064c2f5477b856637123bcc09b1c95081e103865c80e71dfc039476f915210b445044b58ede12d23b8c76f04f912d625a88c48edf12d44698265115d0f6e238861907b51d8e15a87251b0e1cc23aec44d182912d626784b483770a440dd475383c2094a2a7c54f0a7a007203bc07700291d161b4804a86633334085833115c1146622f845d12091056647891287a711341e9841486bb2ea4019835c89fb13d427e801c856f146415b449d87960c6416c82fd1d0501de24e80768e83116c22e88fa8e67237464788e6818303040fb471d806607da1b5c3d10b5d006600c83d306d51c6600580db03ed155e2ab8b2f0cf22ce459385c317e616a42d284af1a420012389c25711a91c4612b85c103b91c362bb873486b30c3c1ac470b8b7617044874707844a343a009c0130012036a381cc4311991c0626981d08183064c10c80c11c5d1be600c80c1184d1bde0b689148de7158c62746df8abe202a285c2a90a8e24ec51085cb0a15113e2bb844f197e112c68786130c1a04740828da08dab288410e411d843a386a08dc11b023a18ea0f3c1e700291a5e1558cc71c2a0bcc2e586968d7328841ed8cfd0d2f08f43098e1a87c70aac6cf897901b50f3e1e783e28d1f153429d801c8cc305b421e8abc89b70a5426d43798e620a541bc465b9a4e15dc16385031a7a19fc30681fc816b36245f940238cb6008c05a86608c7718ec322463f88be11f45bd8c9e85f71a945e6404385f6010a0d6c52d035913162af84c48c17140c32c448d8c161c7431f400380061232345c0030d1d001e0018006800b000c002464580061c2a31fc0030dbd18ee001868a8c6f152404c8c8289c30d5c2708d4e89a30bdc21c84d08c1f152463941f5967e07d45eb460985320ac416586e70a5606340fa8bd48baf23bc21589088b8b0a7413543838706199a2dbc4ef195a099c34b457f965e3672284c2970e661c0a27cc56701462f345a2898289b70ad45948cb088f3117c23c44d798922dec11144bd85622f1a251c3ad0ac6396a245c3ad0241046615e83ad01460462244c6e50e4a1d7c16783f50c7e170a23ccc9f16f62562234c2b3199e2f32117c2c116722cbc11786da88130784136896e87f7310c16a804887f3064c42243ed85820a5416886e5165e19ec59c8df3072625121f1c0d117090f862518d5487bb0a3c61f439f8bc2376a1cdc4f90b450e3618c865909ee381400e42ff8c2e32a422882ff17de2fb42b9856f020a368400e42ff83d233fa16fcc9b1a2a0a942ed844d089614fc29984db043a0a342d7867d0ae6041216ec21d0d010b6e234853f0a660b6630c860f003908ee0f4823c84730f446b6422b8ade113a0e2c567057a0712109c6370ccd05061598e50805b0a9c04680f880071ef4001802d0f3a0ad43d7845b0a121dc435387270cf637cc075c39308f9000e3eb8003045600b43e8814101d505ae2068ca109ba05aa0a0c14104721eba0a0cca102820c341c6816b85561034179810d0a2a0f620a0cca1083e05ac1c6840d03aa14540a0416b88e614cc29f8cc707fe1f6426e8407172616ac6174141858e13742bf40eb855611c420f80eb0426326c6638ca1028200ec1be82ff07020bcc27a81f70c26197c1af873b175203040368275058a2fb426f825281d703ac0a0803f855600fc17f823b03ed050616c82db15d103ae0a08473083e03ac01d838d17ce331c65081d5081a175c163851507ba2ff405c835c828311cc20f83d3082618541c640eb88e211cc155841f071a326c30a82f31952106427a80eb17ee014406d871b06bd00b6016822b19961f42078c2f707723a341c2402d84561f443e48003045605ac0168003085e1e8c16f82dd01e21ea422e84490e4a2562078c0f10f86322c2b183ad0ee61a540a0416b8f92109c3da402d883e0b643e887d70f920aac21784270f461ed4239802d06da1e743e1878f02d60a54159834910921bb406e86e317f2329431487a904ee0bdc1dc86f715990e363d7842d0f9108e621087b48457117c16f82dd08921b943d8879c8427084c428842d1081084e2138421108d02de28082f080071ef411583ed0f6a1f4400187bd016e03243ce821304720e343d782ab05b218ec6e38ddb0b6e0ea4411423984720db423f87310dde1e3c7108408847311fc064872708021ebc16c82df08b60f8a01fc03f0e5a31fc3ed421384721ea205bc2ab0f7a02dc11c8749101902de1558749016e000c3de86f308ba16dc41940b783ee000c3de839f0f3a25041cd836d042616c4379845d106e1ffc0b582951c422d7c374855f0d26191427480b68473117411c439f999625041cdc6d504710e3616c82df08b6135c0fd40b7816e16821b6c3cb08d60db42f38df501b2055c3ae83fa84770e043ed400380061ef2109c1f708e2375c3ed400380061f2411c845b04761eba08fc47317820b1431482ab02d2078435882530426) (q (ReplayFast.packedGroup 6 0x1ad428f85ff0aae1f3425688d48bff011c3cc88c5095b037c003420f967237dc06e8b91011231043aa895d0959057e09187210bfe23a4107892f02be0acc392873116721bbc59380ff0692012406e809b04aa09a446b8e0d10f517fe3908123074a17fc160845d08fa346439280c70952139a2ffc12f08ba0e94448888305822eec68c8e4b0f0a157c2ff809b10fe220414981d08e43048c39088e9041e24bc49882b30e4a1c9c398829916722cfc377804901fe327c46b8783813607b444a4721824611741d283fd08fa16fc06387248b7f0b04725847d0e4a2ce46fb80470e621bbc3938b3f1a322eec2738557125a17fc46a40cd965e2ce46fb834701ba0332256c2550959156e1618bdc8aa7167c2d084b70ab5133e2ba84ce8a8f0a9c0468b610aa614ee1538193011a1ef2286c1930b7d02c6086857509e205440e880b10b41035e16182a7032602345b087bd176207f40888d8c80fb035c068802b814a029c00a400788ba027c66f8c770056001c03e4221863a0134110444d828a1c8461e41e784e205140368e108183079c15582c3011a1d3c06041e78586064c2188e2f0126029405381e685d70bac63b429385560b0c0f0829303322fec2388151029e0d4c026812d063a14fc286434f85860744670834b829e012a097c08d0a8d031e59786790bea32bc2af8b391bee03746f9809b068e0b0c0948c41029e05147118ce104f60a2c18e80c700fe03e4226844b0eba1074220834f069602ea094c2c308d62ce45978e23068e0a2c0cc814f00961e0c07c408984de305a039c2c708e632e42bc841b0d02187c2bd8193055201cc34781291c5501ce1638b4f058e064c29d8c11165a022409780728f5f1d0c63347879c9e1a9a3bac42b0fd91c4646981db117d10be21784768e0b0a7c26b46fd912210b444446b18c5a083a345c6cf06c60e6418384130782112233ec563114d19d626f8d7e8cdf223c64f89288c33227421788a88a4323e42158912899f13cc2d040e581ca23d421688ec81330a9c04c4467899e2312078c46701e10916152852080bb091402e4215842a36aa0ddc2a1037517de21081fa835f0a440d7454785521c12285cd9b0a15121e161848686ab0b0c1aa4227852e089a1f3c45b10110f66159884885db04341ec42758552151c33a415f852e0a5444a83e71185048e2fb812302be0ea4475415f82460bb42fb82750cde0e844a4815f0c3119be159889f120a240c5e682991672122231dc45f0c751866358889e8b0f028c668431b8456186213ac5f70246227c4a480ad0636241a0afc501086e11cc30a867d0cae197c5e787170ade04ec2c382750f8201b41878b751852057a31dc2990c61186615284cd009a1134337853f020a0ffc6b645f7874a048a2b4c3a507522642294cc9f1105143e34586fc899b0a94026867085db048c1d288da82470ff428787110fa2048c3d782ec878f14a45f942ed915622b415a8e5b0eea393423e87250e4e1cc459c8b3f0dde03f4023855682471f44388850f02460acc44f845d08fa1c943988b39165e1bbc07e80dd1b3e225c14a89970692226412a82631812219c0a6810d0c31048e17687d105661c4444f8787115211743c2847d1c9a396c3ba88970e4a1c9c26585f706da2ce437f8401114203f4216804706c6048c1e386ba87cf0234663854709990bb6388850f1159048e22e809f0ad20bb463b81230a3e01e43ed81f70b6203241f342ef811a055a176c2ef05da18ea266c4cd03ed1e0e063807e8e23143c3e887e508ba1ac605689068a1f1f4428786b105661ebc23e8725167203f406e87310dde1c9c59f889f11560a6431f86670b5232ac43e85b104aa229c3c188a90c2a265438b8bcf0fb21964388856f09ee36d400e47838b52095414c8113009209a444b88991a62219a358c50f0fa21fa44a289048a1f143c44f850f0d620c6e6db831b0abe202c44346b18fa2143c2aac6431201143e3f487d10566117423e8725167203f406e87310dde1b3c239850f0c2a1df420688990abe265c1b188970732326c18387828a1f037422e847d0e621bbc4548dc5112e117423e87310dde143c31482c50aaa1ac2287c8a908fa1cc4377850f11311fa63e8845d0fcb028c726471d85621c723ebc7310dde1aba18dc22b08e61f6418d8e368d370a5c25e407d8d3601f23e9c08d01751f463e8889a86372624143831a8fa3236c22e87a9857a1ea2252ce77094a14a4443475591b6239c31f88828e3b14c425247119156228444b871111311abe158882e8c33229c70088ac8a1f097c13e4507854a179433742218256088216dc43505b6384a1dec3bd0d5d13d614b875489cf23142ff88e4827736d42ef801c825b0c740fb4039827600f401c81f6806300c438e4033806a00cc043812c848b307412282430831059e0b38a5e83f311740fc4259861a13d430c84e68367096428340999a4602640d9416794d6059c55843d38832104c5fb83cb07a5025e0c980970326143c0a3823d1c4a01da3e7c54f18b11f262398bc08f07113420e46239852399a123c3d1048d031e07380c6848f188c3c1415f8306091c0af47c5949e29b40b38ab88f8729d455f816714a91f061ab835f006e39a2108c8a1085622720d9c1b304221ef60dc84c303651ed60a780e918111ebe22f845d12e50ce61a2833913e1) (ReplayFast.packedGroup 6 0x9a6497826910f5127e44d88a904d2219a244c0090151121602588b687b7248c47088ff07b61dac37787b088d70a9c2f544679042229a22cc91b081f24c462288d487b7247c491879111c101d6650853f1b6e11c411582ab058a0efc125807487a3117c5f943bf84561334121c48f077d06be0ab80ab03a233240a781af00fe090c06941058c4208940828506877f15cc20743bd967613d20cecbed0ac219d436c4075881e15cc28d8351020a2ec403a871903390d5618c84390cad0d4e0f082c50c2e2fb45f0826f1a1e15bc2b9838d087600ea1a7c22b0aee32fc383844b0a7e1f542cd430d854a176c68a826f03c214fc2998dcb021e182a185c5e11c150b6e4b586af12e90a3614b82838766056212ec26d1b61092e11587070a7e19ca122c573003909062bb865b17da363a10ac1e101b2055c319826d048900be1638b4f03260a843f18c71014a00bc67a87a482970e943d44087811a09b40928b59010e065418e80650296321a109c295022e37fc14181fe8247053c032817e818f180c09f407b80ce02ea01dc65f049a092c28184f11afd001e091803b058e11cc00388db00f62524063845908b6146447d8cc505560db448188b505660a541328dc507b21b9437680dd16721b4437180ff08fe026c20f8bf90bea18a418a88c903b61e846b940c7807601ec4a4800711b6048c1598e4d08fa026c39886ef105e221c29d81ed191a23243bf8997116901ee091879f0077001c483821311b600ec480807b08b623ec155836d116a0a5406385d90e2a10d428f85631746127c5af888709d209541ed865c818f001c109807b08b623ec1b688b50246236c4818e210dca2cbc0638c43119101ee00389010946236a01dc007120e084c46d8123042a116c47d812f06da332c45a807b1206388401d86e51cd6232210ac007120e084c091821504820e841d488eb0a0210dc1de84cf0fc214fc08282d90b96195a120c123000e241c10a82130a16221c25488da842b048c109800711b6240c0978887052e085401dc0070246240c10988db056a031c01d86e50446371447d836d116908561fd88c88427001c46d85190482001c46d8519120a05dc481821511920a64091821311f61d8c6c481fb08fa2fcc64783af0742147c45a88eb1b6a14042ce855f02222d7c12a825d10de01b469a4213800e236c28c890502ee240c6e6821284f31b9441742418946240210ac00711b6146448281771206048c06a821283cf23ac0f3886e84270fb445a417785320ad412084ab09121b9c5978b3f042632420afc45f1ced035630e82c3054609bc1aa81e11b6a02243da8bfb003a039c11f84c701aa005410d8199042903e60cc828b08d603e41a780a7009501ee14b829512b501ce06386e4807b13b456a403b8e4a218439840199cbe0b4a003c03b02be2524091807302ee00f400c847108ba11f439886ef0e4e1bfc3928b3900f63934593809b008e08842bc857b06a6147c07b8781000e037c440422188e233141638473176a074c11086250522066c13c804d1bf501ee662845d08fa1cac3a187270dfe1c9436783fd0f32239447188c511060ae426480e101be14b46338e4b10d6026c03d822185560b1c2398bb503a60744670861f0c4a0a440cd81470442007200cc47105560b1c23986290f9205a42bc8199038e00643a980e9039301fc096403d82462524662845d08fa1cc4377872b0e861c9c37f87250da21b3c23983fd03921e6447288e31162220c296803d118a076c23382b90992038406f8e4b01360a3403dc55f0b1e13b427583630732027c66f830b00f6143a146cbb518ea074201ec45d129211f439886ef024605dc66281c908e211cc31487c90abe15e400c803c83930acc07b88911b8a21fa01ec45d08fa1cac3a187270dfe1c9447288e311061a2c2968c670b1e337c43584e909da01e40a288d903ee10cc03680db007a060a0bbc45d08fa1cc43778727167e1d5433780f7078e224a039c03b024601cc091803b02be38d42bc854682bf048c3cf803b80761174091815f11d224ac1d98ca51c9a1c9c398809b167e1bbc1e380f712622254218819311ae265c461808d16b2347443d415f8076252401d815f0e4a2cbc0bb8c8b0391083e12a8c411101072639886ef0582223c41788e282ef00ec0af8725165e19e42fa8caf0abe2ce46f9809b1bee037439886ef08ba048c0c98b91170e0a3414381c9041e0b6c046850d16c205dc34783bf061a10dc20c42db87a233fa107c15f0e4a2ce46f9809b02462cbc657855f170e0a1c3938b3f08ba02345b0851f191624a45f988e28393048c5978b910cf20ff42df84e708e214346638ca103621dc20afc45d129211f201dc45d0246057c01d88e905660e9423e81c90e6224c4377850b105e22520e4c45d08fa18fc3938895167e2fcc28f86b48077048c0e4803b074204342ba814989e2168201dc1c905b6048c28582c108ba11f45dd8e4b0e62157c04d86ef03a21fbc086803b09e205240a984e50b421c6c606832311b220bc44241c9874a083a0bbcb39165e388c1a381c9017605dc24284370199083e160812308ba0ff423e8bbb1a32392c39287270e6217d459c8b3f0dde37dc023820f095a1d542ab889311aa0a5c3b144ad87fa117423e82c1177634647258725167237dc02387310dde1c9c59f86ff033e))))) (q (q (q (ReplayFast.packedGroup 6 0x8f405280a7018613fc0c380148343068450843b18c4e188404082fc82030af408041f38c2e2fb432c856f0ae60c620f8c747039d06ae1dd8bea8263297c09a87be81e310e417b8bd106ce0e1c09880f0834f063429581ab03e2069c61841ab8d7a07cc5f481aa85fb0e1c5d782fd0bd10e9e1d3833987620ce425543b186660cfc1a089f48757015c5d28d08865b280c4f5832d13f10e9e4f98a00860b3584734400b801612220cac06b00ce0052054c76108da00b42fd81250aa20eec60782a918b606540488b6116ba0c14009872d015201b21b7c08d08e2331c5ac879a802f000c11a80168043008427181d0839303a407381c8845711b42a2866d0b9636541438e15045608746de801c84bb02946704249870202ea11cc0ef147508962368545077638542e4866c802f005c4a08002836309c4091406d80da0ee405d4017802e23820b4cbff17d9005e00b891e823f107c124404988da0c5441c8224802f000c446829703620aac44682970e92032408f8921002e233c02486e50dce1bac59c86cb0e86293448a847302d222ec0a188a504ba2ed42bd85790f2a01342a582390f11097615584710c3e189418a87891072152c3ca4169855615ac2d885bd0fce242c28f8ddb11e213b41d58594823f1a5c1d34017858a223414b82ab011e1d2449080f70dca2ce41b7821502d2242c1d88199025a053c00b891501d2047a00bc2b3084603f406e8db104ba1d4c12a801710e50dbe446892101ee1b9459c82b3117600e413283bd122a18a41d880ff01fa026c06e836f0bba21ca1dec8bb04ca0aac44680f70dd21a4c37386cb0dca2ce41598749019203fc07e809b01ba0ec46f783bf1216178c025814f077a1f6c36385d1044a08f439143bd8d961afc28f8539042608941de43bf8b7a318c65685f5077b0dbc43943b1911a0e9e0a188a486df0b0c226433d8d42094a01cc2ab08e2328c01c41e5852207944a340218456343c65f844b00410c6e37d82ce86270ef45e642ff86de0c6a082c22b077e2fbc313810483eb0a6412b81f51a0103362bf80cc85db0a441ee42eb88321d742038672802f13bc00b42bf858e1ae42258cb90d0215e436a424b83260b1c154843101562d843de8bb10d1e08f40a884a0846f099472442278d4a29320eec60711a5041e2328106837f14c464f86c10ecd067e2b680a3057d06462bb8d0f0c26356a0c4c8910bfa222a086c92d0bfa246a060c4f70a86168a039c0ad11d101c626388e880d3038c720405b80b60c4a001c8ff0182238403980690312233c086850b0482248c492829908ca067c3dc8d8917e6368c28f8525000622ec0468c1080070a640df8257132e0d34372813d167208bc0938df300e218140c88002821b22340c488cf00e6238447f81dd124a0884491810d046d088614b8e6c821b062446788e104ae2234157806900e623fc060810d1942332c27885750a3e242c2d087ef0a1211841d082eb11e107760c488cf00d201cc47088ff018215dc163870d089e32fc33f89151246114422585f5149a11941b1851d0d4e22ec59f86bb0cd60f0c2d8890b01b2347c3f7864d15f10626060807300d2327449282c311c20624285819312461d3c14c88bb166a388c43986e504c60d220c4c8e111fe22340ee81891245077615987f2831301a403980b1018101a603988ff018222940c4892311c20a6445281dd0442223411388bb114a2f3459c86e500d223841588da50595089e467825705320ac46824221919e2f3405186ad044d077623288a503ba02b449241dd97da2f3c30b855f0ae615bc48a8363179a08b435383a30d7623c41e1850106aa242a0c4c0c100e623840c488cf03ba36dc44641dd83ba249411082379b3e22ea110c25703b60cf20eec2df11762f3412b83bc831301cc0608db705fe2494008888c80e7030447f822100e60624491846511c2248c15980d703b90626039812f044101ce110892111c2223414b80731246119464f875f0ed61bbc02488cf0586040c2d488bb04aa35d4151848703c231040a28bfb124a089409584fb030101ce470888d052e088449082b300e6233c6bd81891bd624920c4c79f03122452039c22111c2223414b82ab08e2092c4928073117610241498d75069901ce47089210dae3884039891483bb248447088cf1af60bb40ee85bb1175088647088a505622484110888d1b6e248c2328103117608dc176c92111c235ec72882ef121508de49088e1011a055c043890b1aea3942110c8e1114a0ac411087f31245088645288e1015a249403a8d7b103e09f20c4c237066a22ec5e9890a818323fc48f83db0312030415488e108e2023427c83a7114a1ae45b089250a3e1d620d8cb2b1249030648f88e107b6062447f8ca108e200b4663808d09f222940c980c10a1a1e6c2d681b108d622ec4928295099906261ed891f11fe2384446818908e2328464d83d711760bb428a84f9174622944928cc517da24544c388ce8313238448f888d11fe0f6c27c8ba3114a2494490888d0a5a238407b86eb0e860ec447886e70d7e1b9459c82b3058e0e9c2c8859518ce03fc07e855f09d221cc04d806d03a607440c581451bfe35c4110811504ee0622266c563166a35ec5af44c7815a226a256c307073112ae5768b090676280a02dc05b09550c8e191886c89571374254cb8f03a1) (ReplayFast.packedGroup 6 0x174090809c82bf2934462412185de0af4090890d08b610842c3412185de190c1fe88e305c20d4a000c05d013a000415e83fd018e048406c87eb02ae01e40af888f120206fc494415f8a32129444981ad1209048622d8421178a13d41eb40d9922224340af8888818f238c44188e702420ecc22f837b11b61da43f586e305c211ea03fc8c9188a241a031c45b08420092022c8cb188a244a012c47b0e7a1cc407186ef118a03dc440400180ba367c04e80011b3e08541fe816d004a116c1a9890c804b0ff40b68216800301741fe8663013a03bc10582c9149a038c3548b390da61c942fb82db0bce055c06c80d3146602cc50f807f138a000402280250d3a1a3434c874d00c6120c13080c685b705b421e8a308593234446288c911021284469420b87fa03bc3f5816d087a28c407188c51196141444041fb8122183a0e4c73f0b0d06ee22f858682770eb449440738b3e1684278808080bb0274358807300ba23f2039c00700bb017404e80730276237c41086f5077602b45e689bd16721b9416d8549012207ec6a9853519060b7209dc07300ba027427c82bd0fd61bdc2c3845f08b626ea096c2a51b8e11b42a283bb0e92023c21e80cf0712335c1b48367032a04b43ca831109e60d7a039c05d037601cc37a809d027620840e0c0ad126104ee6e68db50dea0af430a87170276103420f84370abe15bc00e84f71ad2095431d8259088a116c11683a9135d01ce02e81bb013a01cc37a8dcd133a0af409d841f0b0d06ee105805d013a07240dd82a30fd6070416441bb813a017410581c903761fac164c28f04b211a437e428f88be116c48842598146390a105c09d041609643f582f884b30af45e9825908b6161c21680ad13550966056899e8417017404e87eb0415085e15e858684170bfc17c41fb851e0a1c62d413b9b6a185438b840d0ade04ec00e84f70cad06ee23982a30e92023c1dd85350a92316c2fd8c0f1aa606ec1ff828f042e125c3d585730d0907261528dc705fe11b42a283bb0f5a02a404787490e5a320c1c4820b08aa0da41b38dc9025a1e54164830f0c56072420e405d80ba245c02e81fb013a09646cf82bd11be146448d859911f9096602e81fb013a190c37a836c80bb001c04e81fb00ba238c37a88211251017604e864300ba001a108cd510cb9017604e81fb064a160402e87eb0421017615285db0fce152c6da8539003a0b646e68353083e39cc27e82590cba09cc02e43258dea08442398615132a0e7c1e58435077e1e5c2098b8d172a0c92108c99d0f45077e2d983c50bf2077c2d341fb813a07ec108827d08460edc3218916876f268c1b6c119134909f647e891711be246465287310dde09f4050825f10e2021c4664211811a055c108836d0c862f343538b3f12522434689892686db02340ab82f9857a2674723858684230a8c0038749011a0be20fdc1fb04220db447e888b122e11741d9869a86db0af43f5816d0c8626e422d8bc5052e222a108c9610286268a0fdc211057a001c3f581fa8423084400387eb133a391c275421184220db415e81fb8c861f2c3728725105e1bf40fd896884230db472383530c5a08421a9c7cb0e4a0eb423f42f98aa20f9a108c99b0446269a103c29908be011e21085f2800b0acc14c845f07ea390c39e838b0d122ee43938763008e14bc59f80050b6a170a04ec897113602741a98d9f115613d41ef88ad09de226c6cf88ab09ea107c15987eb098e0844280820704de187432e85b10461081e44d8d9f115613d43f584c704220f7c456848705461d2404783b70a0211bc20f8299059222646c483d10b86147c2d8878b07120be41b38dc905b2081a1efc89b1b3e22ac27a81b511320f7c6e681570fd6228c44f808d149a1e1c43e43df883e131c10886150e2e1034280856f0276195a1a9c09d06a60f7c456849f09df001c45184c7188a0f5444c449f813a0f7c45688a711361fac450845b09450f7e1a9841f114e226c1598d9f115613ec14c87b304d62c9c07f889f01ba026c6c187eb1a46131c10880cf0c2a032c03b43539b3e226c27a88aa836b2f3c1a9409d836a226c27f8007114622a444f84ef0566117423d873d08961c9c07188ad167e226408288ab013a18ec1e88c9f0b62095424f851f07be21f227fc89b09fe1fac28344ff89f206d60da84ff1136229c45587f9113d13fe0da84ff113634dc283c8a91156228414c84d689ff06d426644fb914e22ac0af887c836b13fc003889b114622a4453889f09de329422e8731036a1bbc07184fb01422264043886689ff13fc211c0910aa2108a282c29708b617ca27fc7eb09fe0eb445344ff8ede11fc39886ef113613ee07b887c89f30a946ca44f588be20f2277c3fd099e22a20c3c181030e38e21cdc3b7073513b622080e5157913ae23d8727167e13a647388dd11061edc47244e7884e2392225c427089510be1d4842e89cb2cfc1c144e38842244a267c4271145133645588a7091621f2263c8a10842228a250c3b30fae3152244c63502ee246c08684271a7d121e15081c18a920eec62d81970382161426985a288cb3a64468438388720e0a226c45f02ed112e2fe8d1a8847348c1f3cd990e950f763088e0487b716c41f343d7852e224a1dfc5e11bb10ef61dd80910a921f1c2fd40c3828a0b0c1388617139638ec66085051c5a)) (q (ReplayFast.packedGroup 6 0x2462002c025000a07bc000805d0fd602f40f78001018e01ec0be85d681ab138c48e404588420112063c0bd03de000403d8521018e00940f78001000a02f403d8e73053203546c186f5051e042421588cb0ec60ea423e41098532231c6c487630cd211f428f83a102ba0c0c25d85a2818f001437a80bd03de0004488842b00f623da05ec7eb004a07bc000800500ba001406386f5051e02f4084891311d2081c48e410988f61c9459c81ef00020b0468d8df70bea037404480a105321d8c46680cb88f61c9459c82c11772346c6f98df7080a0e543ad40bd800a1bd414781ef000211ec392893105f202f2063c025000a1bd414781ef000218d438680d5017a031c27a88e8818f11ec3938b3f05b6334439283fd1772031c14c83d10b861d8c08480ca818f220c462829f045e0e4c33481a50776023c50a40bd9126239c49888d5052e1d8c23d40058fd6001407281ef000201ee0418121011e0c74053807a800b1fac0028660809b0a3c23d81470e4e0b0459f8bb91a361cf466884cb021a062414f838b0cce042429384af0b4a19141ca875b017a10141e48c491231001601281ef00021e7c1fe804d051e07bc000847b0e4a1c9c59c8b2f167e051c6fb8df30cf2037404d85f509d204846f7831d018e04fc487892d000a224209fc28f19b204fa0a3c92f126222543828912827f235446587051101033e46f81ad058223a2026c02503de00040268120819712bc3448bb909961694288848c818f0b0c0a7875280bb0b1c2bb805c809b020c02680a7063901765de83bb00e5009602e81bf004a0b7c03180c71202238c33782070ebe243459c83d5027d031e0df802500c6146400380c705661292031c5191252224c473828d1209009e1d98bc6804b06fc3f580cb018e0acc06c8025004e081c48b4027837e032c06380250fd60acc06c845b0242033c6c1805d03de000473b87b311162c9c03180dd010607841378c99002900963f581bf0196031c15980d908b604840678d830546017448d8b3d004e0092065c121019e1fac6c1846f037e01740f780011b6a03540bd82db0332238c44788d10532020c0478015043624ac16386150e6a08f40a383d90c76037420f80cb1d15051e12a81471d31086e14c890d07fa18d46c4800507a2107c745851f07720654187838906be0d9c27e4199837e1fac0bd845f0916220c14c87f482f724a444988e712220a5c095c45b075a0562013c1ef00020b0c0f0826f17f608fc2ad821b033200540a78c990ac20fdc06e873b0bea043c01389d917ea04ac4ab4147828e05ea164c2c105910be616181e1060106fe6cf805c80ff001c03f88fc820b237422d8d28814306fc46f405d814a001c02e851905be04143938731167e1bbc06380a101ee224c1e3888685db23244408c9f11a90b7e00388fd122e222c3ee891a820b001c08242dd8f5e1caa012c02505b70acc15c88c480bb0294003805c814b1fac0f7800101060a8c3a4831d014e023c276807b877201ea021c083032a0ee405d80a700860052041c199014a020a0f2c3b917a105fe05381e482f704ac0c0817f097202bc0bd42c98572235a045c3b9011601ac1c3840706b505d654589dd02ea2aa2158c2f707720d5a152c32b15fd09d6327821e841707440e684d30e8d06ee148828b1bf104de6a8813681731f146c8886c816702e40598c81011602e40dd417d88421094476417b82f605f4105426d921a2e8c444426187fa18bc0ee843d02da2c620eecbe503ba24ba12cc26d1c1901361dd82a50a8a371c2f285d3022220e40e8859d09b2013210bc193054233d2105cd6f039906ee01b838482970eb4495413f949a2342096c8f9188a231a082c47b1b521cfc6528902814319bc480408791a63114497405d97a61982000c13f0002017404e808701420f5404e805d027e021c00080a1020a2f4c096845f0fd6052c03f412d926231141ea88d4820b0004043809d00ba04fc05082ef00ba0274000813f010e06d40508bd3020a0ff407787eb1bd2220438e88c8820b23545268b390dca1abc1778892814302846cf81c109ea02b427140a185be06d4050845f0532041420f8421084a232c4768a4d01c6140435383d9167e09546e78da2820b117c12c40a187fa2cf40dd4087827e000402e83fd013a041404380a117a60b2449640a1813a0174000813f020a021c1fe8261014224c4105848881432f4c043c3fd02da13d41fe816d014224b4487892f08b617dc62285f31a7e1c9472f88d3052e09540c4808705da11c413a808d0f3502861fe80a1122224c422d848881430ff40b680a108ba116c09688fa81430ac4225847b0e7a1cc407186ef11ae1abc0508895010e21ea082c09d00ba000409f83fd020a085c13082c989ea1fac17789030e3a3912130c42709e9085e0828bd3125a109c12c820b8fd61462082c3fd02da041427a83fd02da06ee488845b04b104161fe816d087a0a946ca810501de290c07188cb1192116c0a5413f813a000402e83fd041606ec20f842505c2236409f88e9188a0f54462413f8a0217840da88c502be0c2c32b80e30d52095413985f50da604fc43541bb857a06b40dd88e684170af40d688e708be139c2c341ad835a366c18682df037f231462288e8835b23940d68bd311b906b622d83350896231408288e882430a8c3a440018002) (q (ReplayFast.packedGroup 6 0x49c620825502f5011e0028047116a0a540fc8b2b120107e60238005116a001c47e86d7120601fc097c0b1004d011e002845d025e011c69488bc808f11740038295008e0a0c48b4147988a049c0bd807b041d011e0d78046825f009c097800701be222c22e818881bf0e94023c45d058207e2013c047004e01c205ec883028e02f2013c0df004e056c05681a9000e228c11381f988fa34641b1872508922ce42028b26804f009c023c9070d6222b2013c15b000a011c0fc8027113e22d426d8900804f02b422e809d114e0a54013404780e2001c02380ad1145011e02380df815a227a023c00708ba08b406f8db704c208fc14a8ccb008e2222116c45d000e027411682951996011c4504261800a027406f887e84b3001c48b8259038d096e46e817f11cd09662e2891a84870ecc25e41f991b6226c0fc88e2847f222c44a86d7112108f6473801b11c908de45188ab003622a2117c3a5120508b6451889b115a1b5c4544227874a227a110c3a9075a26c210dc9710f4626a210bc2b3046d08566e28b4b196904c614c8130816b0a6405a421385f6323a0f1c7a30ace077e222822c83bb117c14a81588047108401141d7800e237a0e5c2c31975071e00388fc837f15041cd41bb883e0ce20d5c3bd035506be4a4800282b70acc0ad41ad8932090a0d4c519000500060f78000812f072c04b40db86ba036a0d2c4630b71063e50b8aba8237098c10940e1884e1eea06fc2970d5e17cc09386e4813f0eb42de842d08b60a6c39486930e4e1b2c3928b390dc60ae412d84c903be03fc100864101c2037c04f85f50c022ed408d855f031e148c1b2851283470aac650853906a1066609f875e83130acc14b882f02b204fc372417f8b0617da0bdc2b50c6105761d4877482b70b0415e897080e70eec2bb8d0f0c1a01ca0a3c5310ebe049c1c5413f96722cbc2f6413d884a032a017c99704ae1b94017834c82631d8c23e412d857a028c1d48e4a824f2ce459784031bed04762bb8d63009a12dc08e410d84ae2612084c7c90c52157c06ac4ad0831034e132829503b61b6c0c580cf0abe16442c981a5034618f40d440cf858e2ed40eb85f5027a049a010c7e305160082063c2c504a5029608b813081431a8c49f4099875a238a044c52d07660b7423b4087949a2cec3574025884e009203dc2970be500862bb80211c3501362bb859e805f2e3c16b40258572038c20584430e79008e22d85f707861c3a002c00503de00043a78005054207bc0008193009a008c62d802f000e146417786b50a3e0b6c050845919ce0a64334875f0ed22ce459786e3164e11ec39b867901a9008e026800503de00040c98023008a02342a3846b16b212642bc878c8047013400281ef00020a840c98023000e02342a38b590372126428a851f1ab60ab403f80a108b20a64673826b08c9008e043800503de000415081930122020c5ac81b90f7a14f469b846f1a4601ec04c879b063a008c053843b1b6a0b64012854e810f013400281ef0002064c04382c7008a02342a38b59093215e46ad4087800a029404382ef04c1021e003827d0009013600281ef0002064c1b74045858e2d3c15085eb0542064c0488083042e06e43de817f0029009632c81530e010016012800503de0004022804d17a6022420f8087197e114468f4089800a0094022804d17a614640f780010aee11ec06387250e4e1cc40f08b39167e1bbc04480bd0b52170c5938e4304aa16c406e809b0fc638346f081e301a635bc0dd815a817b14a446d408997a6239c07b8892810f01740038e45084e240c23c892c80bb001c067891a809b011402683d5008a01345e98005000e017420f8087084a116403f80a1025a022444a88d7044e327a044c0250a020e941784087800e23f448e891b017a237a02ec005008a01345e98519000e022423d891d1296235a026c005000e01140f78001009a391402e80870212109c481892f125a043464f4109810e01740228005000e07bc000891d0212043609f875e810f01340868427010d0436002805d0a32001c48c891d123605dc050405d97a60112026c005000e01140f78001009a017428c847b0e4a1c9c5978b3f0212043409f8907193e225209fcb2f16720b0c7118347038e06ba086c92d18d624c2084c8fd1236327c445405d809a0854022404d800a001c0228bd30a3211ec392872716722cfc17682c9149a017448e4045804a001400381ef00021d04022804d089e06d40638b3d019e108447d84791111033e00388fd08f2222a063c47b0e4a1c9c59c8b3f05da293400388fd12361acc445404d800a001c3304045800a00943a08007009a0114474891d01aa244c15982070e7a24c4071830d11ad01160f78001009a001400387410112107c17082a31b3e2cf402282c303c209bc2048bfb187e08fc392875f190a156c09b847d07a2188c32e83a1075e138417a4045800e01fc02280bd91160884466408983de0004002800708f61c943938b2f167e367c160873d0cf203742fa808901420bb42a68458809b001400380250e8207bc000816d009a033c23d87250e622ce437780bd123a22541598e430e7a293414b809b01ba235c1a4825904d102f6012800503de0004003816d009a033c3a082b500ba0a4c5dc8d1b19a226d439e405d800e01fc22e847b1a361c940ee8b2f0e06) (ReplayFast.packedGroup 6 0x202c44d40b9949a2f3444c408b846a02f444d403185561d246658013017e328429c8cc7097e08742e58235007211c41628bed0a362ff420386f107c62ea41278031011609c431c80b8817b2f3435586c5016b238c0e2888280f322ac405889280eb14041dd808f09a20bdc21c8bd1056201543a2872e80470eb46f14021800a001c1dd80211162008c461808f1282230414c80750136028c04e80830aee01cc3f180bb03a222fc145805309ae12143a4407585660a6422f8005000e03fc72186a7084a109c2108b3f116601e445f4023800a00844588007077601d4341887f052e311445780231182117c0bb813d02f622fc10388b30ebe01e61c188b68047001c04780050a8a1eb43ed81f705d216c41f98023116d01d6056809c8043001400383bb004201d4039822b016201e444188e711360a6c22f817f179a04b446e86a709ca236203cc007004201d403983bb052a023c03c845f02fe043405a80cb17da02f42af880b1141032e4108898817b2fb46548617035a15bc64183190ea2020205ac007000a02c4039887d11022224654812d08a6079444240b1877615244ea83bc80f30a5411588ab021a2f3446a8b3919521b9431b86af112501d60108007077601fc03a88e911ce117c14e817f11ba04f405888d9024e1d7c1c1407580fe00840028007052a01e43418075016a225408688d7011206ac714887a816b02c409385708163117c0654075800e01e434180051126103c03a80898d06140c0a282710302061c1f4878a80f301e41f68821115901e60e088aa804301fc11e83fd004201fc0028007052a023c0448237058e15dc058817f0036243c159810d00f203e40e981cf013605141718e48816315dc003808f052a24b4213802504ca085c15980790c62026c14780f90fc5022603f8821010f0a5449680a3042d01fe4a080068043008447288e909ce17f416087091666346c1c884d4804301fc01086d707da24b203fc00507fa001c2a280a9008e023c3d687db007207dc34f83f302da063a03cc8d30036235203ac1ab1c5221e202ec1fb11b1011e11f8882804f006c49340219262006c4974007804e001400388db03ae22c402388e3194a171439288e71672057c010889b049605a40028027000e236c458804711c6171447381d7194a1c9459c815f0042226c12588830a5a1c9c20086ff08ba2394273808910d605141b9807903ee032449f88dd00fa2ffc0e84047800a001c45881d711b6009c010889b0aee011c473801b11ca09043f788830ad218fa023c0070042226c0eb8027069e113c462802511c9008600386b111b5001e0028007004206a402e88b51172011c45780e3074a1322023c027008e01740028021118222d414c826b117a15dc00388b903520acc64e8075084e334431d809b19920b8a02ec02103520a540438295004206a402382b3004e0174070810d00fe240c64e88c880bb001c48d81131232090402e407f804e011c14a802103520acc070810d00ea2354469824108f2220203ac027008e15dc0108c9d125a01d4448822f0c7d01d601081a9004e011c16382b3170e08bc3bc4021808e0acc002800700ea22d445c845d004222f41d98ca5051a392c392887f01362ce42188a4d115d008603a8047000a009c6db8021052e21fa03ac047000a009c0038295004201d447e810d1192092c44380f70dda1b8c2fb88fb1996240c0d78de280eb009c0028047052a0084003807f122e0ecc652837900e901fe0138005008e0a54010810d035e01d622e8027000a011c14a80210566392c23e809b0e4a1cc459c86ef164e0d2406e825504c601d446884b5051a0afc440407584963834364402185660d3c22784b50042018e04d8e48808f011c03a80630352001404e88b5117a230414c824280c7018c03ac00700ea011c0d482b3000a009c03f889f116a241414a80e102fe043448188fb1192185c5f681ad0ade0e3412a8d0480ff01fc358809c80ff0a540868047004e01fc0d48295056603840588bed0c2e06b42b786b103520a5415980e10162089c455847d02fe1cc445086ef0f1e0e32058c92d045e0772023c007008e01d645186b1038d011e002804700ea018c45a88bd10fe1174146406380c60a5422e8087835e056203ac047000a009c03a80b1013a21fc04388ae8163009c03a82950162043446440b1852a0434013807500ff1ac444c4047800a011c04e86b11169011e6db804700c7155444f4047852a36dc159845d01c211c401680c9008e332c0d7806307b6331a031c6b11141011e22e8927048622a2013c005004e011c48388e91186117414a8063050624aa031c007123a00144618295021a235c483845d056603844978063112a02c4413893080c7001c48e800511860a5408680d711ad011e02388db08ba018c69488e280c7001402388b103ae236c03188e7053a02f402381d7188a231406b802680c7011c16088db08ba075c22588e5188a04bc4624047804e001400380470352018c45a88fd00fe0a5436b890302f61b94392834908f6098c21281e680c7011c00280b500c622f41f088c080c702d402381a9004e0a5412c820f03f2018c1f0866f028e1d7a107cc45081e0f8446841f9852a2cd45c886e50e4a0d2465280df84c621d205ac0470352009c00380df1236017400380d70d6a233428f80b482f7)))) (q (q (ReplayFast.packedGroup 6 0xf6018845f0cc6001c0478025052a00540f78049007a00b404582b3021a017473b88f311a2109406180df0c750176012801511022214061842510ca098c31d402d858e11bc04782a7005a024c286819316c201f463481cd012e323201ec0310cc60124012829508ce00f426682b3027a069c304403d800e11bc01680d10126005401282b30f6602e407e8d41058a185c06e809b00ee017412a824f049a00f40aa82910f9d017622f829519f60d22024c03102fe198c003846f004a07bc04a890d058a0124011803f8c862282011c2a7004600b2018c007011e009414a80150062332c0078929123604ec159810d0c86235445580c310f2018413186ed02e61b8c04d847f03da109404588f6806300c40128295013e0174003846f011e009400a81ef05561a5c1798673007207dc3098013014211cc3be840d02d62e345fe84df07a6107421b863908aa00fc0598209030a0c8a050c9170c86228a04fc007004a0a5411a805d82760a3c0ac4031804a0a541fe805d00620a3c59e85f28063001c237808f004a0aac33881f70b62032401880950123116c0484095852a043446540918bee0f0c2108800806307bc003808f03ee004c00a82ab05e6126423786730d2e0ff4162803117da1be420f817d0e722ff406d405d800e009414a823502760a3c0868e4d097a235404d81ed1155012615980d8807b0b143ef4025802a001c012803d001f185423983cb174210d4209836706d21e5c007804b09ba29243a4403d804a001c00a81ef007a1c3420680b10abe02fa01ec049007a0174473403d800e023c1538091053a00f2048c8e700930054012861508e6001c23781ef05561df42068cc502d60bcc339823509be134c05e402580920092045c3b901e1012601088de804b0094024805d9106122c4714049804a001c047829d054e00f64718119075a2e0c3b6889a804b00540128ccb11cd009600a82e1004a267423d8727167e1cca012c0070556365434b808a8047064c5bc8218802b00544728295000e01740f782ab011e1d244a080c9124e0acc01285e30c8622a4041807d0096008c44880f70dca1b9c59c86cb164e0374024871104ee12d40ff81a10db500960038941124e2394095890e804715445b0401981ca11fa00ac023002a009402e82ab000e250413280190bc600f448b888f08e60c4c5d088a706ce0b1c20d403d875a00f2036c1e506d2033a01ec05d0556001c4a087490032178c3bd86ed0dc61bac3a186e70d961afc132829507b2037410b809b0dca0acc047847f083e190c01e808300960124036847317f2187c3c4406d800e222c38f88cd03ca114c06940498092053c054403d883e001c267861908e62fe41dc86250c3e038417e40198ef61bb437182230dd61d0c37386cb0d7e1b943678265052a0f6406e821701360acc444890d121211cc1d68019062611fc22288a1083e034c08488ca804b01740038b5d0b621544155808f0e92032400a8265052a1dec37386cb040a04540db4023802a017400382ab0e92008c02e82ab000e178c3a4802104ca0a543bd821707b2009437286ed0136037459c86e318aa0eb45e688d1114e020c024834b0151008e06480a10042008c486401580ba0244441801511be11cc003805d03de0aac4a088e302860eb444d806d1742178c1b3878907fe126c2e887db1bb61d441bb81b311b209dc25a803c80db001c02e894111c60aac3a4814311360eb4064808f08e61e6472388dd08fe116c2de809f0e4a1c9c2db88c50d9e100443586290f920f942af844707820e741cc809b060e01b42208412802b017401288c50042238c1fe8091000e0aac3a480c90142237400a83ad18a90056155874901a2178c04a80c903de00e416288830e4a1c9c59c86c30d9602d444d8083009201f400a814f0152037439d80fd0502031c12a8267024621aa063c29b03fe080c08b85b110d61d44105818281531c8c11d80c68143116c05082228123001c05482a9012215444718b6111360eb40f140cf9bca10cc17b83cf032a0d640254087805a01f40f6405d810e117c06782a7000e1d24064805d106a040c48c812f0e1608a45e788d2825f001c239846f07960adc09788a9058e14ec20d412f800e04b432188f503f6249a081c0cf010e0174003845f054e1d24064883505660a741fe8021021a234c3d98d41013607b4097823680bb001c14e845f11ca32d43b484d70dc62374169842f00ba238a043c0cf11ce24b414a8265010e22ac003877b08d6143469186e703b204544df40cf819e117c003808f0206239444881650916249c1dd8021123211cc5e787a711a6187c312822901020bf4385416591ca11a44544103819e117c08180cf196a1d94366876b0b76006c003808f053a07bc44188df179e09dc25a88c505b6076c10081a10dc1033e473892d052a224c159877b042e1b9437386eb0dda026c35f86cb0e861b8c04388ab02ca246c2398bcf11aa076c343818b019e15dc494813b01a611fa0b2c02102ca3152043c08711cd05a6002887f1182122c45e4165875a009a0afc88b1236122c48b4027804e24a209ec119111d04be15e87a3039103fe1628bed033a15845de856f0a0635a424a40f980a203b2070c54b0a720ffa05ec46d011e00e43a483d300262e3421b8639083a1154059818502ca02f449b40bf9106) (q (ReplayFast.packedGroup 6 0x140038001094622f448b8295006200f4468805d003704a400d4019804e008400f8007000a0004147802300321a0c016818910fd00b60038027003e00840118001051e00643418015031200b201cc87901122352018c2b504ae1d8c5af80eb1c9100b644988890d22323c0ae841f0ebe00c44424019851e001445e892900322432011c28f0945008600f800f004e001c04780150002239c46f845f0582008401e843511b234a41d488e31c9611f45dd83bb01361c942af8397017604a406681d102f223145c78d2115a1008622f80051162237400cc019191d007e0028001000e0fe401c808f03ee0aac00a8225001e020c01085d90e2a012c03e801f117a223c48b803d079610d44798e8307520df452f81170045007e013801f1746001c000801f000a0fe40138ce310fd008e05d806510e9008600f8001000e0fe400a8225004e008422d826c8043009c00f8001000e0fe400a8225004206244474021804e128c00fc0070556000400a8225001e009c47188df0582011c38a84351a520eb463685630a7211143b98bf1093a1a5406e80d4801f00b40108027000e11bc002808f002a000400782c100460124107808712ba022c02e8425007e117c4948893076a007a02ec8f707c223ca024c02d0042009c47388e308be34a2011c02d0042009c003846f000a0004007828f00c2083c161802312ba012402e4061800a096c458402d800a000400383f9055600840138015058200b438a851f00c201b445e8ba310fd01b6003808f004e00041fc802d002a0084002803905823114155808303ee012c38a851f00c20a5467188d10362053c43a82630699018663c88e2807f000401f847a805b009c003800107f20084016845b04da2372016c005005a0174210804900f60a5443f405d8582222403d812704f1012600085f7007f051c392402d8042011a013c005000e003c46188e9004e24740168931007e1704489803d11f20ea44a2403f801e00b449888e9056608c2016c00f11d20004013891d056600144618295000e023c00a822505560fe40fb892b112a052c4178bc70dca1bac22d8b390e86244c593803d0e2a10d403e80dd0a3e14e42c8849d0abe12a420c4027801e001446188e9052a0004010892b021a0acc46b80271262117c3d98e770f063502013c00f000a230c4748295021a235c1598007011e0004041801505560fe40fb88950072032441786e70dda1afc36586e30bee244c38a804b0a3e06c408d887a80370ea45be4015801e0054002801b1182230c45f844d1161006e016801b000a001c000802711ca246449683e108be249c1dd803f007a23d41d4847d02621c9409488d2807f24b4487855d0e16323c0cc8b12804f00b400d8001004e00fc14a82b51c420fec10a86e5123604a446a403f800e239c46f803d0ff62362013c28f004e0a5415a826502ee18c42168910804f239c723869111b9006e0108027003623941f0892c8037006c36b88e6805b003c498892f022623a200cc75f00ba1da200ac001001e0054003800511860fe4458887f1746250445e4015855611c4000800701061d241fc8019005a005401f85e300fa012c66381a30ba20fbc0a9806100920a54000815304ca37b45af40618002238c46f856317e2074406e831505d5005600389410032003c003800107f207bc66385ef184a15f402380150093249c5d18890802b0ad46e286ed0dc6088c00a8bbf1219011e08288e2805b006400382ab0e92032400083f908e2003c1fe8021008e11d46638ca10b621a7c048802d07d6115c1bb804911ca2e8c4934049884e1b5c04c8b0a805b237436b890e8033003c003892f11d21dec37686e30446244c01f814b18aa11fc48e803d1399005600383a107720062000c001002a0124016405d827e3952024c09d07da226a018c13f016d00b600a800111560274003889b052a00b4450803f114e19f45d18b5f10fa09946d688a8805b226c003845b1282128c4534015802a0006056802d0062000422f8007001e230c4748113125e2f3409686a711f22cfc03a8414806302b4018403f8776023c2a287ad03ee31cc1728bae806300b4003800f128224c2016c02d006100f604783b900d900c600789a90ace086c1d681de805b003c321892a802b22b4007c005001d004e30b80fe801f004c0108015001e1e7c45c4015801e027400a802d001e2084460402d80fe004e002800f005a004c003802502d100b600788bd0026001c34b800f117e0aac009800707f200541d6846d001e21fc14b80f702b21b94376845b16721b8c45b8b2708fe31542f180dd083e22e42088473062a2fe2012c2c708de00b40114015801e22c2009c001001e027400986431179004e00780011161003e0038015006207bc058822b00e60084012803d0026003c01f4013802a00940038031004201cc11581ef016200f41dd846f011e0acc01f86150efa0754065828704ae1d24673863b00262e3428f811e807f2084451403d80f2246c2af840c806300c43318007004a00540f7803d007e003c0af802d014100fe01e803108be198c003846f011e009400a81ef007e0b1c041802302be0acc23986150e6a03642bd8c8f0ebe1da459c86e301fa35041fa847d01ba026c20f83a1082e106405d8dd5032a301201fc03f121a084c453403f88be0acc01f85c11ca5) (ReplayFast.packedGroup 6 0xc464e80a90a3e020c0fe8081022202f426182090046041c00f408380fa025c018809304e2020c30d814d049e03740518064810701f4054803101260acc047851f000602041ee85c70105028e0548d550dca2ce46fb40978062024c138850303e602e2049c03101860002047c031017e2752044c07d00eb0194173800e80db0eac031c071001f003c032403180fa018c05f803100ca02e4001808f0fd601b403a845317a210fc07e8abc80eb02fc05c83b101e501b6050809700e9018e01880650172028454b8bcf01be03a2018c0a10cee02a414c82b5017e018c007c0ad01520a641598001002e0b0c0f6803101ee0b3c5af834d0dca157c0a2814f1c4609740cd806d04f60c740908553001d01b616182b305320b3c3728e23165e01b4645806080db0a64145834d029e05145af855f0006023c3a480bb0fde3032018c00101520954052402f986e29dc24784910b0a0212008c02f00620044011406981fe27840828aa680030b240548069074202fc030800100ca02242b1877716de1bbc28f852b0d6a02f4537804880d301a404982c90152019454b80a101a601b43bb86ef014629bc03e40a384fe02f4092819f0a1a022a034c06904aa024c16480a900fa019414c82cd05aa01b633d84c5011101a616480a900fa01b4032805d053201a2049c2c90152024c0518b7f00fa019414c82cd0dca2ab4597867b071e2ada051c07d012602a414c82c905961b9459c80a905323504032834d0145040630e8d0c81fb042c02e40f18be2195a03dc11500f503be1de800281d731a409c85a2811301847008088815b02b404540e982ae09da067c197021e06f2065c0eb0a2e047205cc0c30172028403e808302820172061c677000900f60668039848a1e72013c10f04a5008601c801f0042009c017803d08c21704065409595462ab407e8abc80f30a64401407584ee08e2039c65504e901a612f8dea8097012c54e8aaf02262782009c61d07ed003e2ac80951585001e1378012800b01940748091000e01f400780790116005c02f818d008a01d4051800500da1b7c5f6400f8116005c02f829f031a011403a800f00c206d4077806d012e028c08081c31436033c6598069007d003e00b805f057a003c00140078122000c34b805f00e6018403e82b3000e003e3f5800f0105001e048800300e60184159869700be14ac163804500ea01e4003806d018600fc714826302661adc04140078566076c12b80f1132e062c00386e4821303bc04b8a3681d301940748025000503a60018235016d036e06d8afc8097012c08680e913b5012e4ef804b153503fe07f89df02122a9207fc0ff021a277208bc64f026d006602f807d00c201e400c80908217042c03a40fb8f8a059c07d80e9153d012e19d804a822b0e8c0254113866e012a086c3410095042e214804a82130cbc02541058656012a081c329009503fe193804a81fb0c8402540fb867e012a06ac1e101a9001615c800481ef0b0418d40f1855e07d2075c2c7032103a6199804a808b331402240e581d2029c0a780b0805700ac6054045808a02a2071c463010503862ef821081970f0c06540df811e000a00ac01506c2012a06dc309009503665228e7081ab09bc73840c7818e01f2069c07d00da095c03c40b586be02d402540d18102000a059c35b0166012a067c273145d033629b856f0b3d01461828d4e801b03bc006805104e201ba042c59d010a0182065c3630dba19aa05fc3bb000502f614c829f009102e602f8941000502d605a80bd017202fc4fd40c986d607ac07640b185860cf2042c0b1010a16242c58b1a800300044e040c780f2098c01f40bf817a0ca450340bd816a02e419f832713f902e61a18341054902de022805e816b0cb44f58345065e2bea059c0b30662042c25340b3866202cc19b831f13f902ce4fa832b15c902c658f8b1d0b1a2c42054c01700bd022615d8088814b1bec6aa40a38146022a050c017000601f402e805f04ca01e43f580830566069204fc4bb0982168a04ec2891b5d026614c8c7c808b022c410807c804b01140124001800225da00bc001002d025e0008d70812b00044b2409380023692048c0011119022e00088a4811300044c74087800226ca041c001121501fe00089a080fb0004470407b8002266203cc001117501de000898080eb000448a406d8002233a032c00112490186000891e80bf0004491405d80022482025c00111e101260008962808f00044b3403f800221ca01ec00112a100e6000893c8063000449c402f800224d2016c0011285009e0008952804700044aa40218002253a00fc0011299006e02f805106b5000e0008002800f038c59c86d1000d00661598b4c802b0e9c0dd801509560cdc578401586862baa007c4631ced001e07d8e0f0465001614e81db050a03ea000c021003e003c0138005000e023c00a80010032008c1dd868300ea257400d845f1182246c44988f7086a0ea4016802f007100b60b080a48037007c00280210002001c011868312ba005400c8075004e006c3b1803108fa0ea4459401b8042009c0c480150032001c011807500021a0c00780271116221400d8880804700640138021056a007c0078005000e0004011844508be2304494891b052a00f411086f31746158c04d889316be07b438940238032008400f800f004e))) (q (ReplayFast.packedGroup 5 0x2d421b8103020a278a011c26f03c202fc2788059150a1e4c05d401384de07846048209002614041438757022e0364014804a8013187413781e100123024011801313b20a1c61b803504a210dc070402180220054018800d003e00041378083017e00840048023005e2762011ca4504de07842808c390096045c324828707ed00265228c1d004602cc5a3800919d9008e18b8c36804300440068083017e2954010817102de009c01189e3150a137c2d04023801a020c0138c1d14aa0084008816f002a00c405f8501004601644ef8069017603d4039402794aa0084008816302de0054018801f000209bc104802313a10046006801f01060042011c083001a0054018801f000209bc0f0850109e20dc454280230c9e191c01d8095050e0352011c21f0e7612ca010c0150062007c000826f152d007e00a8083001a00c4022819d0211005601880c3002a008404180bf009201dc71481351876168a00ac083018e02a4006806500f2022a006c0bf001a013400a855f0111007605f807f00f6036a00ac0bf0b3e00360068031017e020c0658000801b00340a88031003a00c464e80a900fa019400a851f0046009c00f8bf2804f02a423180d7008d008e0188c9d015201f40328015001a053c0a882c30a3e007c5f98bd7193e118c2d88087041a02040f480c90fbd007e620875e802b00c4006825502a202a428f80d7002a00761ee80d0802b02f403e82b3059e1b9c59f80e317e50036018801f04de020c0118575001a32742af85970a2a01d400a80e519d60074329824703fa04d43e18021810600fa00ec03104de020c05f8c03016a35dc1288037005900560068031193a007c011855f0a2a165c03a857504de0b0c05f8017086e0d5407881e904a6039c00e801500d600ac0ca401d806209bc041801717520e04020804301ae124a006c031193a007c011855f0a2a165c03a857504de0b0c05f8475001a0d54010801d03d2094c00d85ab0ca601441bf8d4e803707ac06480f900ae092400d4021810600c405f8017018206fc26187c3004100360188c9d003e008c2af85150b2e01d42ba82c3017e016c013843b07ba007404f80b3001a02bc05840278cae02d425f800d003a07a401340758062020c05f861d0c9a043c04f84c309c200b607d80750059008e00f8031017e008c32585a08047008c16181cf052200c400f80bf04a6024c2d082c30ca2091c047409383a2029c0e78291006203b406280930ca216bc0474093817e1682011c031017e052200fc031003e186c2ba81ca803f00c41618023003e023e27b859703e1007e01882c3004602fc00f85a080471844713401f8abe) (q (ReplayFast.packedGroup 4 0x24030800100ca15945c8808a8013000c004855f002e017c03e829905660b443728b2f195e0194006c025016d002600b805f000e0184048852b0016001433b80088017001c030801700be0244295807d0566000c02e80a1003202643f580e28013001c00b8b6916e22b0a003c007015600240068083006202fc00580130172003c30682ef0b9a00441e640138152004c0328571000e026c6a14013801a01c2003c007001202fc3e9401181d60272003c0830012001c077400f818200f2003c009006202fc003800101720334060821d0baa00e2003c0090542003401880bf03c2001c1378d8b0022003c2808013019e007400a84b10b9e0f7430880850036093a00ec031001a001c13780bf0c3601b41274015801207f404681b88027003c03380310a020034004808309020fc4001400f80220024018826f0066003400381e11b160a840048083006202fc0378053009e01540678c5b001e0072008c009006209bc0198083002201bc128805318110046018826f0a020402004c00d010600c405f8015003e0004054815b04de02f400880210c3a00240098c1d00460dd40138a8509be021428f8029086e19742d88665170201c2014c0150062008405f8083001a007c00080110012004c011826f183a0dd4013805300de002c031402782ea) (ReplayFast.packedGroup 1 0x38061001200040058dfd000900060018017001a01f41598007002e017c14c82d10dca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21617 : (runProg 6 (evenMask 217) (s21617,get4 s21617 0) p21617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h39 h64 h72 h76 h78 h79 h80 h88 h103 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u125 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s21617 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4436,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1329,Z6856,Z1329,Z1329⟩,Z2198,Z3008⟩,⟨⟨(R u72 Z276 72),(R (R Z4954 u12 12) u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1473 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2490 49),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z5025 u12 12) u76 76),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1761,(R (R Z7781 u64 64) u128 128),Z1761,Z1761⟩,Z2671,Z3675⟩,⟨⟨(R Z1037 u88 88),(R (R Z5603 u96 96) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1969,(R Z2837 u103 103),(R (R Z4061 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4564,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1358,(R (R Z7235 u24 24) u88 88),Z1358,Z1358⟩,Z2243,Z3038⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z4972 u12 12) u76 76),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1531 93),(R (R Z7647 u24 24) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2515 113),Z3422⟩,⟨⟨Z907,(R (R (R Z5048 u12 12) u76 76) u112 112),Z907,Z907⟩,⟨Z1820,(R (R Z7847 u64 64) u128 128),Z1820,Z1820⟩,Z2736,Z3739⟩,⟨⟨Z1101,(R (R Z5738 u96 96) u112 112),Z1101,Z1101⟩,Z2030,(R (R Z2891 u88 88) u128 128),(R (R Z4082 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R (R Z7376 u64 64) u128 128),Z1393,Z1393⟩,(R (R Z2294 u76 76) u112 112),(R Z3075 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4989 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z7679 u24 24) u88 88),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u113 Z2554 113),Z3531⟩,⟨⟨Z960,(R Z5363 u96 96),Z960,Z960⟩,Z1836,Z2772,Z3826⟩,⟨⟨Z1167,(R Z5865 u112 112),Z1167,Z1167⟩,Z2083,Z2965,(R (R Z4106 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1422,(R (R Z7551 u64 64) u128 128),Z1422,Z1422⟩,(R u45 Z2334 45),(R Z3104 u128 128)⟩,⟨⟨(R u15 Z529 15),(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),Z3596⟩,⟨⟨Z989,(R Z5458 u96 96),Z989,Z989⟩,Z1870,Z2792,Z3874⟩,⟨⟨(R u93 Z1281 93),(R (R Z6822 u24 24) u88 88),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2157,Z2988,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4513 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,(R (R Z6868 u64 64) u128 128),Z1341,Z1341⟩,(R Z2210 u47 47),Z3020⟩,⟨⟨(R u72 Z285 72),(R (R Z4959 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1485 93),(R (R Z7633 u24 24) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2497 49),Z3318⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5036 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1770 39),Z7797,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2677,Z3688⟩,⟨⟨(R Z1041 u88 88),Z5616,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1974,Z2843,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,(R (R Z7286 u64 64) u128 128),Z1368,Z1368⟩,Z2250,Z3044⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4976 u12 12) u76 76),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1535 93),(R (R Z7654 u24 24) u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2519 113),Z3463⟩,⟨⟨Z922,(R (R Z5052 u12 12) u76 76),Z922,Z922⟩,Z1824,Z2748,Z3760⟩,⟨⟨(R Z1116 u24 24),(R Z5749 u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u39 Z2035 39),(R u113 Z2921 113),(R (R Z4087 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4668,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1407,Z7495,Z1407,Z1407⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3086⟩,⟨⟨Z459,(R (R Z4993 u12 12) u76 76),Z459,Z459⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u113 Z2558 113),Z3543⟩,⟨⟨Z969,Z5380,Z969,Z969⟩,Z1848,Z2776,Z3843⟩,⟨⟨Z1191,Z6793,Z1191,Z1191⟩,Z2107,Z2972,(R (R Z4111 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4939 u12 12) u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1431,(R (R Z7567 u24 24) u88 88),Z1431,Z1431⟩,(R u109 Z2361 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z558,(R (R (R Z5011 u12 12) u76 76) u96 96),Z558,Z558⟩,⟨Z1712,(R (R Z7740 u64 64) u128 128),Z1712,Z1712⟩,Z2628,Z3616⟩,⟨⟨Z997,Z5490,Z997,Z997⟩,(R u109 Z1906 109),(R u39 Z2801 39),Z3878⟩,⟨⟨(R u93 Z1293 93),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2171,Z2993,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4535 u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1347,(R (R Z6971 u24 24) u88 88),Z1347,Z1347⟩,Z2235,Z3029⟩,⟨⟨(R u72 Z289 72),(R (R Z4963 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1493 93),(R (R Z7637 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2507 113),Z3331⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5040 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,(R (R Z7814 u64 64) u128 128),Z1801,Z1801⟩,(R u49 Z2682 49),Z3712⟩,⟨⟨Z1065,(R Z5708 u96 96),Z1065,Z1065⟩,(R u39 Z1984 39),(R (R Z2864 u24 24) u64 64),(R (R Z4072 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4606,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,(R (R Z7336 u24 24) u88 88),Z1380,Z1380⟩,(R Z2265 u12 12),Z3049⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1555 29),(R (R Z7661 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2530 49),Z3489⟩,⟨⟨Z929,(R (R Z5056 u12 12) u76 76),Z929,Z929⟩,Z1828,Z2754,Z3764⟩,⟨⟨Z1140,Z5784,Z1140,Z1140⟩,Z2042,Z2946,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4683,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1411,(R (R Z7506 u24 24) u88 88),Z1411,Z1411⟩,(R u109 Z2318 109),Z3093⟩,⟨⟨(R u78 Z492 78),(R (R Z4998 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7697,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49),Z3572⟩,⟨⟨Z980,(R Z5403 u112 112),Z980,Z980⟩,Z1854,Z2780,Z3855⟩,⟨⟨(R Z1197 u88 88),(R (R Z6806 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u109 Z2121 109),Z2978,(R (R Z4115 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4946 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1448,(R (R Z7573 u24 24) u88 88),Z1448,Z1448⟩,(R u109 (R u78 Z2365 78) 109),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5016 u12 12) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1735,Z7748,Z1735,Z1735⟩,Z2659,Z3620⟩,⟨⟨Z1004,(R Z5541 u96 96),Z1004,Z1004⟩,Z1946,Z2817,Z3882⟩,⟨⟨Z1309,Z6840,Z1309,Z1309⟩,Z2180,Z2997,Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4550 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1354,(R (R Z6979 u24 24) u88 88),Z1354,Z1354⟩,Z2239,Z3033⟩,⟨⟨(R u78 Z293 78),(R (R Z4967 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1504 29),(R (R Z7643 u24 24) u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2511 113),Z3352⟩,⟨⟨Z895,(R (R Z5044 u12 12) u76 76),Z895,Z895⟩,⟨Z1815,(R (R Z7832 u64 64) u128 128),Z1815,Z1815⟩,(R u113 Z2719 113),Z3724⟩,⟨⟨(R u93 Z1082 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R u39 Z1998 39) u47 47),Z2869,(R (R (R Z4077 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4612,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,Z7351,Z1384,Z1384⟩,Z2282,Z3056⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4985 u12 12) u76 76),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z7667 u24 24) u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u113 Z2550 113),Z3506⟩,⟨⟨Z933,(R Z5335 u112 112),Z933,Z933⟩,Z1832,Z2768,Z3773⟩,⟨⟨(R Z1145 u88 88),Z5839,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u72 Z2069 72),Z2958,(R (R (R Z4101 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4706 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1415,(R (R Z7521 u64 64) u128 128),Z1415,Z1415⟩,Z2329,(R Z3100 u128 128)⟩,⟨⟨(R u78 Z504 78),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7717 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2605 113),Z3582⟩,⟨⟨Z984,Z5433,Z984,Z984⟩,Z1866,Z2784,Z3864⟩,⟨⟨Z1254,(R (R Z6818 u24 24) u88 88),Z1254,Z1254⟩,Z2150,Z2984,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4950 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z7587 u64 64) u128 128),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,(R (R Z2457 u16 16) u47 47),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5020 u12 12) u76 76),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1750,Z7769,Z1750,Z1750⟩,Z2666,Z3642⟩,⟨⟨Z1023,(R Z5580 u112 112),Z1023,Z1023⟩,Z1956,Z2828,(R (R Z3898 u12 12) u76 76)⟩,⟨⟨Z1322,Z6848,Z1322,Z1322⟩,Z2185,Z3003,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4454,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1330,Z6857,Z1330,Z1330⟩,Z2199,Z3009⟩,⟨⟨(R u78 Z282 78),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1477 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2492 49),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z830,(R (R Z5026 u12 12) u76 76),Z830,Z830⟩,⟨Z1762,(R (R Z7790 u64 64) u128 128),Z1762,Z1762⟩,Z2672,Z3679⟩,⟨⟨(R Z1038 u88 88),Z5608,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1971,(R Z2838 u103 103),(R (R Z4062 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,Z4575,Z35,Z35⟩,⟨Z1359,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1359,Z1359⟩,Z2245,Z3041⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4973 u12 12) u76 76),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2516 113),Z3430⟩,⟨⟨Z908,(R (R (R Z5049 u12 12) u76 76) u112 112),Z908,Z908⟩,⟨Z1821,(R (R Z7850 u64 64) u128 128),Z1821,Z1821⟩,Z2738,Z3756⟩,⟨⟨Z1102,(R Z5739 u96 96),Z1102,Z1102⟩,(R u39 Z2031 39),(R (R Z2892 u88 88) u128 128),(R (R Z4083 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4655 u112 112),Z87,Z87⟩,⟨Z1394,(R (R Z7382 u64 64) u128 128),Z1394,Z1394⟩,(R u45 Z2298 45),(R Z3077 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4990 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1590 93),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2555 113),Z3536⟩,⟨⟨Z962,(R (R Z5368 u96 96) u112 112),Z962,Z962⟩,Z1837,Z2773,Z3829⟩,⟨⟨(R Z1169 u24 24),(R (R Z6763 u64 64) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u45 Z2084 45),Z2968,(R (R Z4107 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4719,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1424,(R (R Z7560 u64 64) u128 128),Z1424,Z1424⟩,(R u45 Z2335 45),Z3158⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5008 u12 12) u76 76) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7734,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),Z3613⟩,⟨⟨Z991,(R (R Z5459 u96 96) u112 112),Z991,Z991⟩,(R u45 (R u39 Z1873 39) 45),(R u39 Z2795 39),Z3875⟩,⟨⟨(R u93 Z1286 93),(R (R Z6823 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2158,Z2989,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4515 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,(R (R Z6877 u64 64) u128 128),Z1343,Z1343⟩,(R Z2212 u47 47),Z3023⟩,⟨⟨(R u72 Z286 72),(R (R Z4960 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1486 93),(R (R Z7634 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2502 49),Z3325⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1789,(R (R Z7802 u64 64) u128 128),Z1789,Z1789⟩,Z2678,Z3704⟩,⟨⟨Z1042,Z5641,Z1042,Z1042⟩,Z1975,Z2846,(R (R Z4068 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,(R (R Z7319 u64 64) u128 128),Z1369,Z1369⟩,Z2253,Z3045⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4977 u12 12) u76 76),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z7655 u24 24) u88 88),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2521 113),Z3464⟩,⟨⟨Z924,(R (R Z5053 u12 12) u76 76),Z924,Z924⟩,Z1825,Z2749,Z3761⟩,⟨⟨(R Z1117 u24 24),(R Z5751 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u39 Z2036 39),(R u113 Z2927 113),(R (R Z4088 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4671,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1408,(R (R Z7500 u64 64) u128 128),Z1408,Z1408⟩,(R u109 Z2313 109),Z3087⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4995 u12 12) u76 76),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7688,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2586 49),Z3564⟩,⟨⟨Z970,Z5381,Z970,Z970⟩,Z1849,Z2777,Z3847⟩,⟨⟨Z1193,Z6795,Z1193,Z1193⟩,(R u109 Z2110 109),Z2973,(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z4941 u12 12) u76 76) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1437 u12 12),(R (R Z7570 u24 24) u88 88),(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R u109 (R u78 Z2362 78) 109),(R Z3183 u61 61)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5012 u12 12) u76 76),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1723,Z7741,Z1723,Z1723⟩,Z2633,Z3617⟩,⟨⟨Z998,Z5497,Z998,Z998⟩,(R Z1920 u103 103),Z2802,Z3879⟩,⟨⟨(R u93 Z1299 93),Z6833,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2172,Z2994,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4539 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1349,(R (R Z6972 u24 24) u88 88),Z1349,Z1349⟩,Z2236,Z3030⟩,⟨⟨(R u78 Z290 78),(R (R Z4964 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7638 u24 24) u88 88),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u113 Z2508 113),Z3333⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5041 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1812 u103 103),(R (R Z7816 u64 64) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R Z2705 u61 61),Z3715⟩,⟨⟨(R u93 Z1070 93),(R Z5710 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u39 Z1987 39),(R (R Z2865 u24 24) u64 64),(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4607,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1381,(R (R Z7340 u24 24) u88 88),Z1381,Z1381⟩,Z2270,Z3050⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4981 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z7662 u24 24) u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u49 Z2531 49),Z3493⟩,⟨⟨Z930,Z5317,Z930,Z930⟩,Z1829,Z2762,Z3765⟩,⟨⟨(R Z1142 u88 88),(R Z5797 u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2044,Z2949,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4687,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1412,(R (R Z7507 u24 24) u88 88),Z1412,Z1412⟩,(R u109 Z2319 109),Z3094⟩,⟨⟨Z495,(R (R Z4999 u12 12) u76 76),Z495,Z495⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7704 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2602 113),Z3575⟩,⟨⟨Z981,(R Z5410 u112 112),Z981,Z981⟩,Z1860,Z2781,Z3857⟩,⟨⟨(R Z1198 u88 88),Z6807,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u109 Z2122 109),Z2979,(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z4947 u12 12) u76 76) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1454,(R (R Z7576 u24 24) u88 88),Z1454,Z1454⟩,(R u109 Z2420 109),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R (R Z5017 u12 12) u76 76),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1736,(R (R Z7753 u64 64) u128 128),Z1736,Z1736⟩,Z2660,Z3632⟩,⟨⟨Z1005,Z5557,Z1005,Z1005⟩,Z1948,Z2818,Z3884⟩,⟨⟨Z1311,Z6841,Z1311,Z1311⟩,Z2182,Z2998,(R Z4378 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4551 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1355,(R (R Z7056 u24 24) u88 88),Z1355,Z1355⟩,Z2240,Z3034⟩,⟨⟨Z300,(R (R (R Z4968 u12 12) u76 76) u96 96),Z300,Z300⟩,⟨(R u29 Z1505 29),(R (R Z7644 u24 24) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3372⟩,⟨⟨Z900,(R (R Z5045 u12 12) u76 76),Z900,Z900⟩,⟨(R Z1817 u103 103),(R (R Z7836 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2720 113),Z3729⟩,⟨⟨(R u93 Z1083 93),(R Z5734 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R u39 Z1999 39) u47 47),(R (R Z2888 u88 88) u128 128),(R (R (R Z4078 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1385,(R (R Z7352 u64 64) u128 128),Z1385,Z1385⟩,(R (R Z2290 u76 76) u112 112),Z3062⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R (R Z4986 u12 12) u76 76) u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1566 29),(R (R Z7668 u24 24) u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2551 113),Z3525⟩,⟨⟨Z934,Z5342,Z934,Z934⟩,Z1833,Z2769,Z3774⟩,⟨⟨Z1146,Z5841,Z1146,Z1146⟩,(R u72 Z2072 72),Z2959,(R (R (R Z4102 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4707 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1417,(R (R Z7530 u64 64) u128 128),Z1417,Z1417⟩,(R u45 Z2330 45),(R Z3101 u128 128)⟩,⟨⟨(R Z509 u76 76),(R (R (R Z5003 u12 12) u76 76) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7726 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z3589⟩,⟨⟨Z985,Z5434,Z985,Z985⟩,Z1867,Z2785,Z3866⟩,⟨⟨(R u29 Z1255 29),(R (R Z6819 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2151,Z2985,Z4318⟩⟩,⟨⟨⟨Z266,(R (R Z4951 u12 12) u76 76),Z266,Z266⟩,⟨(R (R Z1465 u76 76) u96 96),Z7588,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z5022 u12 12) u76 76),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1751,Z7770,Z1751,Z1751⟩,Z2667,Z3644⟩,⟨⟨Z1025,Z5588,Z1025,Z1025⟩,Z1961,Z2831,(R (R Z3899 u12 12) u76 76)⟩,⟨⟨Z1323,Z6849,Z1323,Z1323⟩,Z2187,Z3004,(R Z4426 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4466,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1333,(R (R Z6862 u64 64) u128 128),Z1333,Z1333⟩,Z2205,Z3017⟩,⟨⟨Z283,(R (R Z4956 u12 12) u76 76),Z283,Z283⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7626 u64 64) u128 128),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2494 49),(R Z3263 u125 125)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5027 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1763,(R (R Z7795 u64 64) u128 128),Z1763,Z1763⟩,Z2674,Z3680⟩,⟨⟨Z1039,Z5610,Z1039,Z1039⟩,Z1972,(R Z2839 u103 103),(R (R Z4064 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R (R Z7271 u64 64) u128 128),Z1360,Z1360⟩,Z2247,Z3042⟩,⟨⟨(R u72 Z329 72),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1533 93),(R (R Z7652 u24 24) u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2517 113),Z3460⟩,⟨⟨Z920,(R (R (R Z5050 u12 12) u76 76) u112 112),Z920,Z920⟩,Z1822,Z2742,Z3758⟩,⟨⟨Z1105,(R Z5741 u96 96),Z1105,Z1105⟩,(R u39 Z2032 39),(R u49 Z2895 49),(R (R Z4084 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4660,Z88,Z88⟩,⟨Z1395,(R (R Z7489 u24 24) u88 88),Z1395,Z1395⟩,(R u45 Z2299 45),(R Z3078 u64 64)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4991 u12 12) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2556 113),Z3540⟩,⟨⟨Z967,Z5373,Z967,Z967⟩,Z1838,Z2774,Z3830⟩,⟨⟨(R Z1172 u24 24),(R (R Z6767 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u45 Z2089 45),Z2969,(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4937 u12 12) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1426,(R (R Z7563 u64 64) u128 128),Z1426,Z1426⟩,(R u45 Z2337 45),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R Z536 u12 12),(R (R (R Z5009 u12 12) u76 76) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7735,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),Z3614⟩,⟨⟨Z992,(R Z5476 u112 112),Z992,Z992⟩,(R u45 (R u39 Z1885 39) 45),Z2796,Z3876⟩,⟨⟨(R u93 Z1287 93),(R (R Z6824 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2159,Z2990,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1345,(R (R Z6882 u64 64) u128 128),Z1345,Z1345⟩,Z2229,Z3026⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R (R (R Z4961 u12 12) u76 76) u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u93 Z1489 93),(R (R Z7635 u24 24) u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2505 49),Z3326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5038 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R (R Z7807 u64 64) u128 128),Z1799,Z1799⟩,Z2679,Z3707⟩,⟨⟨(R u29 Z1044 29),(R Z5653 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1976,Z2852,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4603 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,(R (R Z7320 u24 24) u88 88),Z1370,Z1370⟩,Z2254,Z3046⟩,⟨⟨(R u72 Z383 72),(R (R Z4978 u12 12) u76 76),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1553,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z1553,Z1553⟩,Z2522,Z3465⟩,⟨⟨Z926,(R (R Z5054 u12 12) u76 76),Z926,Z926⟩,Z1826,Z2750,Z3762⟩,⟨⟨(R Z1119 u24 24),Z5770,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u39 Z2038 39),(R u113 Z2928 113),(R (R Z4094 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4675 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1409,(R (R Z7501 u24 24) u88 88),Z1409,Z1409⟩,(R u109 Z2314 109),Z3088⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4996 u12 12) u76 76),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7689,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2588 49),Z3566⟩,⟨⟨Z971,(R Z5385 u112 112),Z971,Z971⟩,Z1850,Z2778,Z3848⟩,⟨⟨(R Z1195 u88 88),Z6800,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u109 Z2115 109),Z2975,(R (R Z4113 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4942 u12 12) u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1441,(R (R Z7571 u24 24) u88 88),Z1441,Z1441⟩,(R u109 Z2363 109),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5014 u12 12) u76 76),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1729,Z7742,Z1729,Z1729⟩,Z2645,Z3618⟩,⟨⟨Z999,(R Z5499 u112 112),Z999,Z999⟩,Z1924,(R u39 Z2807 39),Z3880⟩,⟨⟨Z1304,(R (R Z6838 u64 64) u128 128),Z1304,Z1304⟩,Z2176,Z2995,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4540 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1350,(R (R Z6974 u24 24) u88 88),Z1350,Z1350⟩,Z2237,Z3031⟩,⟨⟨(R u78 Z291 78),(R (R Z4965 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1501 29),(R (R Z7641 u24 24) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3335⟩,⟨⟨Z883,(R (R (R Z5042 u12 12) u76 76) u112 112),Z883,Z883⟩,⟨(R Z1813 u103 103),(R (R Z7826 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113),Z3719⟩,⟨⟨(R u93 Z1076 93),(R Z5715 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z1993 39),(R (R Z2866 u24 24) u64 64),(R (R Z4075 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1382,(R (R Z7341 u24 24) u88 88),Z1382,Z1382⟩,Z2271,Z3052⟩,⟨⟨(R u72 Z392 72),(R (R Z4982 u12 12) u76 76),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1557 29),(R (R Z7664 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨Z931,(R Z5322 u112 112),Z931,Z931⟩,Z1830,Z2763,Z3767⟩,⟨⟨(R Z1143 u88 88),(R Z5807 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2047,Z2952,(R (R Z4099 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4702 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1413,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z1413,Z1413⟩,(R u109 Z2322 109),Z3098⟩,⟨⟨(R u78 Z502 78),(R (R Z5000 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z7706,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2603 113),Z3579⟩,⟨⟨Z982,(R Z5411 u112 112),Z982,Z982⟩,Z1864,Z2782,Z3860⟩,⟨⟨(R Z1199 u88 88),Z6812,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2128 109),Z2982,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4948 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z3209 u125 125)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5018 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1737,(R (R Z7762 u64 64) u128 128),Z1737,Z1737⟩,Z2662,Z3637⟩,⟨⟨Z1009,Z5575,Z1009,Z1009⟩,Z1951,Z2820,Z3885⟩,⟨⟨Z1316,Z6842,Z1316,Z1316⟩,Z2183,Z2999,(R Z4402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4552 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1356,(R (R Z7094 u64 64) u128 128),Z1356,Z1356⟩,Z2241,Z3035⟩,⟨⟨(R u15 Z314 15),(R (R Z4969 u12 12) u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1507 29),(R (R Z7645 u24 24) u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2513 113),Z3413⟩,⟨⟨Z901,(R (R Z5046 u12 12) u76 76),Z901,Z901⟩,⟨Z1818,(R (R Z7839 u64 64) u128 128),Z1818,Z1818⟩,(R Z2731 u125 125),Z3733⟩,⟨⟨Z1091,(R Z5736 u96 96),Z1091,Z1091⟩,(R (R u39 Z2001 39) u47 47),(R Z2889 u88 88),(R (R (R Z4079 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1390,(R (R Z7361 u64 64) u128 128),Z1390,Z1390⟩,(R (R Z2291 u76 76) u112 112),Z3066⟩,⟨⟨(R u1 Z421 1),(R (R Z4987 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u113 Z2552 113),Z3527⟩,⟨⟨Z936,(R Z5347 u112 112),Z936,Z936⟩,Z1834,Z2770,Z3803⟩,⟨⟨(R Z1147 u88 88),Z5862,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u72 Z2075 72),Z2962,(R (R (R Z4103 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4714,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1418,(R (R Z7538 u64 64) u128 128),Z1418,Z1418⟩,(R u45 Z2331 45),Z3102⟩,⟨⟨Z512,(R (R (R Z5005 u12 12) u76 76) u96 96),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7729 u64 64) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),Z3591⟩,⟨⟨Z986,Z5441,Z986,Z986⟩,Z1868,Z2786,Z3868⟩,⟨⟨(R u29 Z1260 29),(R (R Z6820 u24 24) u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2152,Z2986,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4952 u12 12) u76 76),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1468 29),(R (R Z7596 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z5023 u12 12) u76 76),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨Z1755,(R (R Z7775 u64 64) u128 128),Z1755,Z1755⟩,Z2668,Z3651⟩,⟨⟨Z1031,Z5596,Z1031,Z1031⟩,Z1962,(R Z2834 u103 103),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z1327,Z6850,Z1327,Z1327⟩,Z2189,Z3005,(R Z4428 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1336,Z6863,Z1336,Z1336⟩,Z2209,Z3018⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4957 u12 12) u76 76),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 Z1484 93),(R (R Z7631 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2496 49),Z3317⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5028 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R (R Z7796 u64 64) u128 128),Z1765,Z1765⟩,Z2675,Z3684⟩,⟨⟨(R Z1040 u88 88),Z5615,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1973,Z2841,(R (R Z4065 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,(R (R Z7277 u64 64) u128 128),Z1362,Z1362⟩,Z2248,Z3043⟩,⟨⟨(R u72 Z332 72),(R (R Z4975 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z7653 u24 24) u88 88),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2518 113),Z3462⟩,⟨⟨Z921,(R (R Z5051 u12 12) u76 76),Z921,Z921⟩,Z1823,Z2743,Z3759⟩,⟨⟨Z1114,(R Z5747 u96 96),Z1114,Z1114⟩,(R u39 Z2033 39),(R Z2916 u61 61),(R (R Z4086 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4663,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1396,Z7490,Z1396,Z1396⟩,(R u45 Z2306 45),Z3080⟩,⟨⟨(R Z455 u77 77),(R (R Z4992 u12 12) u76 76),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1594 93),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2557 113),Z3542⟩,⟨⟨Z968,Z5375,Z968,Z968⟩,Z1847,Z2775,Z3840⟩,⟨⟨Z1187,(R (R Z6778 u64 64) u128 128),Z1187,Z1187⟩,(R u45 Z2090 45),Z2970,(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4938 u12 12) u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1428,(R (R Z7565 u64 64) u128 128),Z1428,Z1428⟩,(R u109 Z2360 109),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z554,(R (R (R Z5010 u12 12) u76 76) u96 96),Z554,Z554⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7739,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2626,Z3615⟩,⟨⟨Z993,(R Z5489 u112 112),Z993,Z993⟩,(R u109 Z1905 109),(R u39 Z2797 39),Z3877⟩,⟨⟨(R u93 Z1292 93),(R (R Z6826 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2162,Z2991,(R Z4350 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4527 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1346,(R (R Z6958 u64 64) u128 128),Z1346,Z1346⟩,Z2232,Z3028⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z4962 u12 12) u76 76),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u93 Z1490 93),(R (R Z7636 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2506 113),Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5039 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R (R Z7811 u64 64) u128 128),Z1800,Z1800⟩,Z2680,Z3708⟩,⟨⟨(R u29 Z1051 29),(R (R Z5658 u96 96) u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u39 Z1983 39),(R Z2861 u64 64),(R (R Z4071 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4604 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1376,(R (R Z7332 u24 24) u88 88),Z1376,Z1376⟩,Z2259,Z3048⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4979 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1554 29),(R (R Z7660 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2527 49),Z3488⟩,⟨⟨Z927,(R (R Z5055 u12 12) u76 76),Z927,Z927⟩,Z1827,Z2752,Z3763⟩,⟨⟨Z1127,Z5772,Z1127,Z1127⟩,Z2041,(R Z2942 u125 125),(R (R Z4095 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4679,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1410,(R (R Z7505 u24 24) u88 88),Z1410,Z1410⟩,(R u109 Z2315 109),Z3092⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7696 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2589 49),Z3570⟩,⟨⟨Z979,(R Z5398 u112 112),Z979,Z979⟩,Z1853,Z2779,Z3852⟩,⟨⟨(R Z1196 u88 88),(R (R Z6805 u64 64) u128 128),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u109 Z2116 109),Z2976,(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4943 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1443,(R (R Z7572 u24 24) u88 88),Z1443,Z1443⟩,(R u109 (R u78 Z2364 78) 109),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z5015 u12 12) u76 76),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1730,(R (R Z7747 u64 64) u128 128),Z1730,Z1730⟩,Z2646,Z3619⟩,⟨⟨Z1003,(R Z5501 u112 112),Z1003,Z1003⟩,Z1945,Z2815,Z3881⟩,⟨⟨Z1307,Z6839,Z1307,Z1307⟩,Z2178,Z2996,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4547 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1353,(R (R Z6975 u24 24) u88 88),Z1353,Z1353⟩,Z2238,Z3032⟩,⟨⟨Z292,(R (R Z4966 u12 12) u76 76),Z292,Z292⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3339⟩,⟨⟨Z894,(R (R Z5043 u12 12) u76 76),Z894,Z894⟩,⟨(R Z1814 u103 103),(R (R Z7831 u64 64) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2714 113),Z3722⟩,⟨⟨(R u93 Z1077 93),(R Z5716 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z1996 39),Z2867,(R (R Z4076 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4611,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1383,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),Z1383,Z1383⟩,Z2276,Z3055⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4984 u12 12) u76 76),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1564 29),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2549 113),Z3498⟩,⟨⟨Z932,(R Z5329 u96 96),Z932,Z932⟩,Z1831,Z2764,Z3771⟩,⟨⟨(R Z1144 u88 88),(R Z5809 u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2068,Z2953,(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4703 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1414,Z7516,Z1414,Z1414⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z3099 u128 128)⟩,⟨⟨(R u78 Z503 78),(R (R Z5001 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1659,(R (R Z7711 u64 64) u128 128),Z1659,Z1659⟩,(R u113 Z2604 113),Z3581⟩,⟨⟨Z983,Z5417,Z983,Z983⟩,Z1865,Z2783,Z3861⟩,⟨⟨Z1200,(R (R Z6817 u64 64) u128 128),Z1200,Z1200⟩,Z2136,Z2983,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R Z4949 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1462 u76 76) u96 96),Z7582,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,(R (R Z2456 u47 47) u64 64),Z3211⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5019 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1749,(R (R Z7767 u64 64) u128 128),Z1749,Z1749⟩,Z2665,Z3639⟩,⟨⟨Z1018,(R Z5577 u112 112),Z1018,Z1018⟩,Z1953,Z2822,Z3886⟩,⟨⟨Z1321,(R (R Z6847 u64 64) u128 128),Z1321,Z1321⟩,Z2184,Z3000,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4556,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1357,(R (R Z7176 u24 24) u88 88),Z1357,Z1357⟩,Z2242,Z3037⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4970 u12 12) u76 76),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u29 Z1509 29),(R (R Z7646 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2514 113),Z3418⟩,⟨⟨Z906,(R (R (R Z5047 u12 12) u76 76) u112 112),Z906,Z906⟩,⟨Z1819,(R (R Z7845 u64 64) u128 128),Z1819,Z1819⟩,Z2734,Z3735⟩,⟨⟨Z1095,(R Z5737 u96 96),Z1095,Z1095⟩,(R (R u39 Z2003 39) u47 47),(R (R Z2890 u88 88) u128 128),(R (R (R Z4080 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,(R (R Z7369 u64 64) u128 128),Z1392,Z1392⟩,(R (R Z2293 u76 76) u112 112),Z3068⟩,⟨⟨(R u65 Z434 65),(R (R Z4988 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1568 29),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2553 113),Z3528⟩,⟨⟨Z941,Z5353,Z941,Z941⟩,Z1835,Z2771,Z3823⟩,⟨⟨Z1148,(R Z5864 u112 112),Z1148,Z1148⟩,(R (R Z2077 u103 103) u112 112),Z2964,(R (R (R Z4104 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4715,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1420,(R (R Z7545 u64 64) u128 128),Z1420,Z1420⟩,(R u45 Z2332 45),(R Z3103 u128 128)⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5006 u12 12) u76 76) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7731 u64 64) u128 128),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),Z3595⟩,⟨⟨Z988,(R Z5454 u96 96),Z988,Z988⟩,Z1869,Z2787,Z3873⟩,⟨⟨(R u29 Z1267 29),(R (R Z6821 u24 24) u88 88),(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2156,Z2987,Z4330⟩⟩,⟨⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z4953 u12 12) u76 76),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u29 Z1470 29),(R (R Z7604 u64 64) u128 128),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R Z5024 u12 12) u76 76) u112 112),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨Z1759,Z7776,Z1759,Z1759⟩,Z2669,Z3672⟩,⟨⟨(R Z1036 u88 88),(R Z5598 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1967,(R Z2836 u103 103),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨Z1328,(R (R Z6855 u64 64) u128 128),Z1328,Z1328⟩,Z2197,Z3006,Z4435⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21617 ok21617)
