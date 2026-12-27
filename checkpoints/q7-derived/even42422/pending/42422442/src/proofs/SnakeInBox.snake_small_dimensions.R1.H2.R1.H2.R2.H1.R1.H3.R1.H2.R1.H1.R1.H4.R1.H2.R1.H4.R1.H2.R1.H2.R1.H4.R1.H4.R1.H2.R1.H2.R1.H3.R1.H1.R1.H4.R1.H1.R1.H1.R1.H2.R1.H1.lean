import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31947 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391869) (lf 1071975471724216388) (lf 286725)) (node (lf 1482805) (lf 13690847308) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 8265105215404137693238) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434528969722038816768052) (lf 1130531063107223622) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120764072) (lf 810734799580200990) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 23623114844) (lf 9372081028500401651824) (lf 23623114844) (lf 23623114844)) (node (lf 1121531563521802424) (lf 1062939679260966920) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400995) (lf 98966985932852) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 1144006672785195048) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911015) (lf 2056204) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 130856380121102) (lf 3408159) (lf 3408159))) (node (node (lf 3020251147) (lf 109962706092076) (lf 3020251147) (lf 3020251147)) (node (lf 13758980235) (lf 8264961095818015064110) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007368016167116) (lf 138001058676774) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391821) (lf 9002902910864219226148) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1089541) (lf 13087522846) (lf 15571026024) (lf 1089541)) (node (lf 134702591025317) (lf 15033172052) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827037) (lf 9371909865326282195008) (lf 1827037) (lf 1827037)) (node (lf 66528440377431) (lf 135254427000950) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1237015) (lf 774711505823563816) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 8265060166213724373022) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 16844718088) (lf 1990887) (lf 1990887)) (node (lf 14020088513050138345532) (lf 14497021960) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125905692565637) (lf 1144026468625399884) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 6715425585324827770924) (lf 1613893) (lf 1613893)) (node (lf 132506789404841) (lf 130852286480398) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375405) (lf 1044916484390125588) (lf 3375405) (lf 3375405))) (node (node (lf 130303739125925) (lf 11677630510) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 1116988373153202222) (lf 61028197523471) (lf 61028197523471)) (node (lf 110620845065368920025317422) (lf 16845684774) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359067) (lf 12349390886) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (node (lf 11437512784544503578646) (lf 139654083887216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 963882476215369804) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440087) (lf 1130537662727225452) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 819742003734659206) (lf 878297596391964716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 9298275992726942973982) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 130852286480392) (lf 7315693605) (lf 7315693605)) (node (lf 1148555360443547838) (lf 1099008059235991560) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 127005338443943) (lf 98966650126366) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 8265006130714777223212) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052578913616040) (lf 1130531059751780372) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522869) (lf 972867689532129302) (lf 3522869) (lf 3522869))) (node (node (lf 91277957943850287122169894) (lf 136351522422836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 138005219033136) (lf 62129856946225) (lf 62129856946225)) (node (lf 3260771) (lf 118760543928368) (lf 3260771) (lf 3260771)))) (node (node (node (lf 42334217674763) (lf 1335380) (lf 42334217674763) (lf 42334217674763)) (node (lf 9076626847213796245654) (lf 6715389548831227346974) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 1144046255204073550) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 738671705165299720) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960965571011592206) (lf 1144008874291871788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309023) (lf 8855220874082240544808) (lf 4228309023) (lf 4228309023)) (node (lf 7449944167) (lf 12349300748) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 15570108428) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477237857281687620) (lf 8855446056262632734764) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68726792233005) (lf 747687708499165220) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522881) (lf 9003074039953478221846) (lf 3522881) (lf 3522881))) (node (node (lf 35737416605737) (lf 12885540928) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311441748167) (lf 9150593965840568942644) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 1130512371275055172) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 1044943977549987910) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 129755526299716) (lf 1138821)) (node (lf 64324987297813) (lf 131955086458956) (lf 64324987297813) (lf 64324987297813)) (node (lf 1117015867454570696) (lf 918839882334961728) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028069) (lf 1130534361642156102) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 9297969747952281223198) (lf 499739) (lf 499739)) (node (lf 15101305049) (lf 1269883) (lf 15101305049) (lf 15101305049)) (node (lf 2056315) (lf 91262686642184) (lf 2056315) (lf 2056315))) (node (node (lf 29140078338053) (lf 100061195821110) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028272) (lf 1134999473396285480) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 137999849668622) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 16509747214) (lf 3522847) (lf 3522847))) (node (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 900815588220796974) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298226494919463764140) (lf 1130512369261789222) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3457359) (lf 14496858148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 11543085091) (lf 15973679214) (lf 4630585349)) (node (lf 134702322458773) (lf 17046683732) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 9298239982621621616704) (lf 1810587) (lf 1810587)) (node (lf 69827109511223) (lf 1062977065811017832) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5838725143) (lf 819747494782369827) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 1116979577060179998) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 107762541953032) (lf 1925315) (lf 1925315)) (node (lf 1139548161054572732) (lf 118760409694216) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 8412490009117514285188) (lf 136347495596099) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 7896017206044386557996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 132506789388457) (lf 2056206) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 118759605043220) (lf 3408175) (lf 3408175))) (node (node (lf 129753983303844) (lf 136351119769646) (lf 129753983303844) (lf 129753983303844)) (node (lf 16174915785) (lf 9371909855430677545006) (lf 16174915785) (lf 16174915785)) (node (lf 132507192058031) (lf 138001863180336) (lf 132507192058031) (lf 132507192058031)) (node (lf 3490139) (lf 1062968270456193062) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 12885426211) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669491) (lf 6346436652957855711262) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369941) (lf 9298167931624653324364) (lf 8389369941) (lf 8389369941)) (node (lf 140204310421687) (lf 1108016360619688046) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870386419851398) (lf 900814494413422636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559213) (lf 7379472340983537303592) (lf 12953559213) (lf 12953559213)) (node (lf 15906709733) (lf 138005219033096) (lf 15906709733) (lf 15906709733)) (node (lf 3187075) (lf 81367081844748) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 112160789856286) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 918828887218683948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 1130494776001740822) (lf 15906726059) (lf 15906726059)) (node (lf 3506487) (lf 7305658333195195957270) (lf 3506487) (lf 3506487))) (node (node (lf 104465350082726) (lf 109963377180726) (lf 104465350082726) (lf 104465350082726)) (node (lf 12544308438262509879364) (lf 98961684283444) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510992432) (lf 138001864130628) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3211625) (lf 130856380121136) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9887797121270128132100) (lf 14362001475) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107974313) (lf 8264916051025648255006) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523603999) (lf 1144037459110920276) (lf 8523603999) (lf 8523603999)) (node (lf 206716307144808) (lf 118757188075528) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12819095703) (lf 900815587817930787) (lf 12819095703) (lf 12819095703)) (node (lf 8523341855) (lf 8264961092519480180776) (lf 8523341855) (lf 8523341855)) (node (lf 7986864231) (lf 138001997414412) (lf 7986864231) (lf 7986864231)) (node (lf 3326217) (lf 101165002031118) (lf 3326217) (lf 3326217))) (node (node (lf 57727649128457) (lf 11274928168) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 9150666019036560490540) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 882795697320525860) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 11215908654132681343016) (lf 131954281152576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 119311441649815) (lf 7527136373262611120182) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157)) (node (lf 3252619) (lf 130856380727406) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1098997069622706246) (lf 1138823)) (node (lf 11363716799950764670996) (lf 688206) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 761931) (lf 9150503900445091135552) (lf 761931) (lf 761931)) (node (lf 1135043461982863588) (lf 13288562758) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5704425477) (lf 774708756708950046) (lf 5704425477) (lf 5704425477)) (node (lf 516123) (lf 819741999237611550) (lf 516123) (lf 516123)) (node (lf 843811) (lf 16844439560) (lf 843811) (lf 843811)) (node (lf 2072827) (lf 1098969576328445960) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 109956800512067) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 9150593959243499175976) (lf 565315) (lf 565315)) (node (lf 62129453998121) (lf 107762541953038) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 82473304375316) (lf 3309861) (lf 3309861))) (node (node (lf 1417261) (lf 138550008840236) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 918829987132964910) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 62129856897103) (lf 1062940781927301158) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391829) (lf 130852890460196) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 11677319203) (lf 130857453863016) (lf 4630683653)) (node (lf 9002839869819446395028) (lf 138552827412566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826971) (lf 9150593976835685220424) (lf 1826971) (lf 1826971)) (node (lf 113038991888536552793096246) (lf 1099005862830047336) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 47832447049751) (lf 92364614426664) (lf 47832447049751) (lf 47832447049751)) (node (lf 1400987) (lf 1080950779504394270) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 138001997414408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14093884496544902529118) (lf 1098987168514752520) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 30239724216359) (lf 1117024657037197379) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840311429) (lf 819749695416352812) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905372803241) (lf 81367081902100) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178801) (lf 1062968269248233492) (lf 3178801) (lf 3178801))) (node (node (lf 26941189349415) (lf 105565196386356) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843401) (lf 9372026949020989390894) (lf 1843401) (lf 1843401)) (node (lf 1144046262788374758) (lf 16846094384) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3408225) (lf 130853024677926) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 7379454321087469649950) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 1008923970718318670) (lf 16980353229) (lf 16980353229)) (node (lf 135805189939383) (lf 16375832692) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 18790645768) (lf 94568939372588) (lf 18790645768) (lf 18790645768)) (node (lf 16980091053) (lf 8855211866882985787432) (lf 16980091053) (lf 16980091053)) (node (lf 16443613413) (lf 16844439564) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 91262686642188) (lf 3293443) (lf 3293443))) (node (node (lf 8486322021408760414342) (lf 123155906297886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 9150503889449974857772) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 891797948437413910) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 118757322522646) (lf 3506491) (lf 3506491))) (node (node (lf 130854635823270) (lf 117659958689846) (lf 130854635823270) (lf 130854635823270)) (node (lf 12544308438262509764628) (lf 1135006070466002996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192107241) (lf 138004280049768) (lf 132507192107241) (lf 132507192107241)) (node (lf 3244397) (lf 15972810800) (lf 3244397) (lf 3244397)))) (node (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (node (lf 136901614297257) (lf 783713201815928862) (lf 136901614297257) (lf 136901614297257)) (node (lf 14967038111) (lf 9150593984532266614870) (lf 14967038111) (lf 14967038111)) (node (lf 136905775456441) (lf 101165136265224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1843359) (lf 918841538044854318) (lf 1843359) (lf 1843359)) (node (lf 17114341567) (lf 8855337967672552390696) (lf 17114341567) (lf 17114341567)) (node (lf 7986798631) (lf 138004279394316) (lf 7986798631) (lf 7986798631)) (node (lf 3162383) (lf 118758396182542) (lf 3162383) (lf 3162383))) (node (node (lf 128105521160357) (lf 131952670539816) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270277) (lf 7527082325669036064814) (lf 14564270277) (lf 14564270277)) (node (lf 132507057823917) (lf 1044925283906158628) (lf 132507057823917) (lf 132507057823917)) (node (lf 3211591) (lf 118758262046756) (lf 3211591) (lf 3211591))) (node (node (lf 1466419) (lf 13422411848) (lf 1466419) (lf 1466419)) (node (lf 135804653068487) (lf 918834384776822838) (lf 135804653068487) (lf 135804653068487)) (node (lf 64329148440629) (lf 1130534361507938372) (lf 64329148440629) (lf 64329148440629)) (node (lf 3424633) (lf 15570763880) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 130855172161606) (lf 1204363)) (node (lf 134702322573477) (lf 16643981390) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007711) (lf 1144019866924728384) (lf 1007711) (lf 1007711)) (node (lf 1135041812513980596) (lf 138004548747372) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12080816274) (lf 918821190502998046) (lf 12080816274) (lf 12080816274)) (node (lf 1564861) (lf 9371765731446508404766) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 90170355646472) (lf 1990885) (lf 1990885)) (node (lf 2072701) (lf 127550328537096) (lf 2072701) (lf 2072701))) (node (node (lf 99517145063557) (lf 112163272949836) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 783720898397323308) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 14496784398) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 90169885884436) (lf 3227943) (lf 3227943))) (node (node (lf 59926672416781) (lf 105564793733166) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 9298077843139431333934) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438324303) (lf 1130537658029604902) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359063) (lf 1107976775717486630) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (node (lf 65424633258023) (lf 138553498501216) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 963882476215320652) (lf 2056395) (lf 2056395)) (node (lf 136905775538359) (lf 15570526312) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985488007) (lf 1116985077504344104) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 8855446048566051340318) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 127553751547912) (lf 7047258181) (lf 7047258181)) (node (lf 115457101795695841518534718) (lf 130856380121096) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 1135043456478969976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 7379562415175108132908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063144) (lf 101165002088468) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375413) (lf 129752305074196) (lf 3375413) (lf 3375413))) (node (node (lf 34637904994319) (lf 12080283700) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839167571) (lf 8264961099116549947444) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788341934) (lf 138004547862576) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3514795) (lf 135252279214128) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282953) (lf 13691805772) (lf 4899282953) (lf 4899282953)) (node (lf 135801968320663) (lf 8855193846986918133790) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338127) (lf 1080987063388209230) (lf 6510338127) (lf 6510338127)) (node (lf 9150697582724241866934) (lf 90162369511432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269907) (lf 1080971124496269356) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 7379481348182792060968) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 90170355646476) (lf 16443547813) (lf 16443547813)) (node (lf 3449251) (lf 1507340) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1135001672419491884) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 1071941933532561430) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408193) (lf 12349259798) (lf 3408193) (lf 3408193))) (node (node (lf 62125695688749) (lf 138550679928886) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 1135006070466052148) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 1507483) (lf 132507124990184) (lf 132507124990184)) (node (lf 3285391) (lf 1044942878038360132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961593105863866925062) (lf 16107044931) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 136902151184553) (lf 8855220868584682405918) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556818524) (lf 9298240000213807661152) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905641107641) (lf 90163174998024) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 319523) (lf 1135014320159031342) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 9298077839840896450600) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 134150821412876) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 393230) (lf 3408153) (lf 3408153))) (node (node (lf 127555698237606) (lf 95669054717996) (lf 127555698237606) (lf 127555698237606)) (node (lf 1044953874296258756) (lf 7527091332868290822190) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127590605) (lf 16845668388) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375433) (lf 1098979475154960420) (lf 3375433) (lf 3375433))) (node (node (lf 16308936883) (lf 131954818023496) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 1080963973643878454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305913909) (lf 16845930564) (lf 66528305913909) (lf 66528305913909)) (node (lf 3539321) (lf 972886384317087812) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 1098997069488488516) (lf 90119)) (node (lf 29140480991253) (lf 13690896460) (lf 29140480991253) (lf 29140480991253)) (node (lf 136903762043081) (lf 9150593966940080570422) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 1062958374113345606) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (node (lf 516157) (lf 810734799982854174) (lf 516157) (lf 516157)) (node (lf 15101321433) (lf 10402881548) (lf 15101321433) (lf 15101321433)) (node (lf 9187586568371679461560) (lf 1071946878649925640) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1466531) (lf 1116991674574110772) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 1008898681950863400) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 85222217662478) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 1769486) (lf 3440927) (lf 3440927))) (node (node (lf 7181017131) (lf 112161729380396) (lf 7181017131) (lf 7181017131)) (node (lf 15772246155) (lf 8855256906177794457646) (lf 15772246155) (lf 15772246155)) (node (lf 9298240007368016167084) (lf 882796796832153638) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3457357) (lf 108862657576996) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 11275624488) (lf 1071986468182671468) (lf 872488965)) (node (lf 134702591025301) (lf 16107044948) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643)) (node (lf 66528440377399) (lf 1769627) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 2080563219) (lf 783718697226534947) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 9150503881753393463326) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 12349300744) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 127555697704968) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 139651063988302) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 7084360466799689891884) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835915977) (lf 138004682096654) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391789) (lf 1062930883168043028) (lf 3391789) (lf 3391789))) (node (node (lf 130304812884133) (lf 117659421818926) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339946054) (lf 1144009971320078382) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140203907735787) (lf 12349300784) (lf 140203907735787) (lf 140203907735787)) (node (lf 3391835) (lf 107763280150566) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (node (lf 11437512780695877238806) (lf 138555109113976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 1135019264605585484) (lf 6510321741) (lf 6510321741)) (node (lf 136905775440055) (lf 15838961772) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 963857191810515078) (lf 810742501865848876) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 9372062969021915398174) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 138004682096648) (lf 7852564549) (lf 7852564549)) (node (lf 1148555359906676926) (lf 15838576648) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 8855301941074556616748) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449976939) (lf 1071941933398343700) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 9076536757075279380502) (lf 3359031) (lf 3359031))) (node (node (lf 91277957943850287122169870) (lf 138550545711156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1089988771729391762) (lf 7896125296833490157620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856913457) (lf 1269808) (lf 62129856913457) (lf 62129856913457)) (node (lf 3309923) (lf 13288128560) (lf 3309923) (lf 3309923)))) (node (node (node (lf 42334217674757) (lf 688195) (lf 42334217674757) (lf 42334217674757)) (node (lf 9076653869361651826838) (lf 7084324430306089467934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054815) (lf 1144050653250650190) (lf 6376054815) (lf 6376054815)) (node (lf 206716307161204) (lf 747678904554258440) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10551960982613777399830) (lf 1144021519279570988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 9371729708147047514152) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 16845832204) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 1099008059235991564) (lf 3211529) (lf 3211529))) (node (node (lf 26940786647049) (lf 105564391079976) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477220814650114056) (lf 9150593961442522431532) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 110016382146554406048989228) (lf 90170355744804) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3547567) (lf 129752439291926) (lf 3547567) (lf 3547567))) (node (node (lf 62125695672361) (lf 12885590080) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415315) (lf 9298167918430513791028) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 118760410406980) (lf 16577880275) (lf 16577880275)) (node (lf 3195253) (lf 1062958376059502662) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 1044953874094161990) (lf 1204357)) (node (lf 11363464594523139899412) (lf 136353133035596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136354476007624) (lf 7896125303430559924288) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028021) (lf 1130537660177088582) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3556941843) (lf 17046683715) (lf 3556941843) (lf 3556941843)) (node (lf 1007677) (lf 9371756724247253647390) (lf 1007677) (lf 1007677)) (node (lf 1843421) (lf 10401972232) (lf 1843421) (lf 1843421)) (node (lf 1024123) (lf 101166210138120) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 918841539252813888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 175926223011888) (lf 1144006672785244200) (lf 175926223011888) (lf 175926223011888)) (node (lf 1908841) (lf 10402267150) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 6124994653782087483412) (lf 3178789) (lf 3178789))) (node (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 8855337970971087274030) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007367613317292) (lf 138003206160422) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539279) (lf 127554355527716) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 16376332404) (lf 2483134469)) (node (lf 6936804533563976614036) (lf 123159664394326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827027) (lf 9372081002112122585152) (lf 1827027) (lf 1827027)) (node (lf 66528440148023) (lf 1130533264412213352) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838921751) (lf 819747502097350696) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 1134993975838097438) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 138001863180296) (lf 1925283) (lf 1925283)) (node (lf 1139548160517701820) (lf 13153894408) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8412526037914533249156) (lf 138549404860500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 8264952087519248678956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835899561) (lf 738675560972320788) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457327) (lf 12349243412) (lf 3457327) (lf 3457327))) (node (node (lf 129754989961386) (lf 138550143057966) (lf 129754989961386) (lf 129754989961386)) (node (lf 1679561) (lf 8855446057362144362542) (lf 1679561) (lf 1679561)) (node (lf 140203907735727) (lf 108862053597232) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539291) (lf 1071975469710950438) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 12886237248) (lf 2617434119) (lf 2617434119)) (node (lf 105015777091751) (lf 6420223629252828135454) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389369933) (lf 9371954907919625748556) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323415) (lf 1130538762373087342) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675913) (lf 900827139401121836) (lf 1543675913) (lf 1543675913)) (node (lf 16980123837) (lf 7527046293573482151976) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 1269768) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 1062930883167813644) (lf 3195139) (lf 3195139))) (node (node (lf 6715398561535624495238) (lf 10603839518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044231) (lf 918828887621337132) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040943819) (lf 85222217875478) (lf 16040943819) (lf 16040943819)) (node (lf 3522871) (lf 9076545764274534137878) (lf 3522871) (lf 3522871))) (node (node (lf 1071961176664260774) (lf 112162400469046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200348022960848916) (lf 963869282075787316) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1657386792662171696) (lf 108864000450630) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3309929) (lf 1769520) (lf 3309929) (lf 3309929)))) (node (node (node (lf 25840603750411) (lf 14362894422) (lf 25840603750411) (lf 25840603750411)) (node (lf 136901614297269) (lf 9150359766565317345310) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101321431) (lf 1144046255204073556) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554793) (lf 1062930883167813640) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966579351) (lf 900815593925050414) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 8265006128515753967656) (lf 12953575607) (lf 12953575607)) (node (lf 7449927751) (lf 14496784396) (lf 7449927751) (lf 7449927751)) (node (lf 3178765) (lf 101165136265230) (lf 3178765) (lf 3178765))) (node (node (lf 101716168335525) (lf 11274977320) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270279) (lf 9298239971626505338924) (lf 14564270279) (lf 14564270279)) (node (lf 139104127639725) (lf 891802896575283236) (lf 139104127639725) (lf 139104127639725)) (node (lf 3293509) (lf 972868789983297572) (lf 3293509) (lf 3293509))) (node (node (lf 11216124826914795126824) (lf 136352327729216) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867123) (lf 1062957274601717828) (lf 68727597867123) (lf 68727597867123)) (node (lf 3277175) (lf 135254427238518) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 14497136710) (lf 1204359)) (node (lf 101716973740197) (lf 14362001486) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 9298077853035035983936) (lf 1007709) (lf 1007709)) (node (lf 9298276040563618513076) (lf 16845946950) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704687637) (lf 878296495940796446) (lf 5704687637) (lf 5704687637)) (node (lf 1007679) (lf 8264961087021922041886) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 85222083428360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089211) (lf 11140382728) (lf 2089211) (lf 2089211))) (node (node (lf 99517413531813) (lf 1117002669690388552) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 9298239969427482083368) (lf 581699) (lf 581699)) (node (lf 66527500509225) (lf 138001863180302) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 738671705970737172) (lf 3326245) (lf 3326245))) (node (node (lf 26941055131685) (lf 139649520484396) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249124504285601153036) (lf 8265060175009817395246) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 69826572574799) (lf 1071947981182058534) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424597) (lf 101166210220070) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630814725) (lf 11678277678) (lf 130857722298476) (lf 4630814725)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 9298167929425630068808) (lf 1728715) (lf 1728715)) (node (lf 113039213249465437307715638) (lf 1130537662458789992) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 100615985488019) (lf 1008898686447255592) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 1134993975838146590) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 14495735816) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529086) (lf 13288128520) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239321546759) (lf 1117024662070427760) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026932878649893058) (lf 8264961094718503436332) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789159081) (lf 85222083657748) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211569) (lf 1071975468502990868) (lf 3211569) (lf 3211569))) (node (node (lf 26941189349391) (lf 109963242962996) (lf 26941189349391) (lf 26941189349391)) (node (lf 1974473) (lf 9372062977818008420398) (lf 1974473) (lf 1974473)) (node (lf 9372026984762366017710) (lf 127553751547952) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3440993) (lf 14497022000) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13355901063) (lf 13422362691) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 756691604051656734) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295948) (lf 1080981565829988430) (lf 138553499295948) (lf 138553499295948)) (node (lf 9372063017957968363734) (lf 16846323828) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1269787) (lf 107213927071788) (lf 1269787) (lf 1269787)) (node (lf 1135012671898681516) (lf 9297933724652820332584) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906676933) (lf 85222083428364) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 12348424204) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 131951999451166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 9298077842039919706156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478797) (lf 138003206029334) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522875) (lf 1107967979624464406) (lf 3522875) (lf 3522875))) (node (node (lf 1071961176664260774) (lf 123157516910646) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1144013269854961716) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 129754721378412) (lf 16175194349) (lf 16175194349)) (node (lf 3309933) (lf 16375513136) (lf 3309933) (lf 3309933)))) (node (node (node (lf 43433863536647) (lf 15033983072) (lf 43433863536647) (lf 43433863536647)) (node (lf 106115288703145) (lf 783713202218582046) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114587295) (lf 9371954913417183887446) (lf 17114587295) (lf 17114587295)) (node (lf 136905775325369) (lf 891795194289242120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843393) (lf 95663149309998) (lf 1843393) (lf 1843393)) (node (lf 12819292335) (lf 9150485872852442087464) (lf 12819292335) (lf 12819292335)) (node (lf 6912794663) (lf 129752774836236) (lf 6912794663) (lf 6912794663)) (node (lf 3211535) (lf 11140382734) (lf 3211535) (lf 3211535))) (node (node (lf 101166412513444) (lf 136350717116456) (lf 101166412513444) (lf 101166412513444)) (node (lf 15638012101) (lf 8264952088618760306734) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091597) (lf 1062939682415673380) (lf 139104396091597) (lf 139104396091597)) (node (lf 3227975) (lf 1044925280483147812) (lf 3227975) (lf 3227975))) (node (node (lf 3691421747) (lf 13422461000) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 7896125297933001785398) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 1130537660042870852) (lf 68727597867093) (lf 68727597867093)) (node (lf 3449251) (lf 15839199340) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335443) (lf 131954482479139) (lf 1062977069904658536) (lf 1335443)) (node (lf 134702322573461) (lf 16912449614) (lf 134702322573461) (lf 134702322573461)) (node (lf 778267) (lf 1008911876090396736) (lf 778267) (lf 778267)) (node (lf 1135043461982748852) (lf 130856380489838) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966046916740) (lf 107212987547678) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 91269867290632) (lf 1876163) (lf 1876163)) (node (lf 14020088513050675347548) (lf 393224) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 1080976068271767619) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 8264925065921484406828) (lf 1630403) (lf 1630403)) (node (lf 108807751456828358694338600) (lf 127553751547918) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 59926403915789) (lf 109962840309806) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 963865983540903982) (lf 43435743043599) (lf 43435743043599)) (node (lf 61030076637231) (lf 1107976778201088038) (lf 61030076637231) (lf 61030076637231)) (node (lf 3424599) (lf 11140464678) (lf 3424599) (lf 3424599)))) (node (node (node (lf 107763146588293) (lf 12080930868) (lf 107763146588293) (lf 107763146588293)) (node (lf 65424633159703) (lf 139653010145376) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1008918473160114252) (lf 1663131) (lf 1663131)) (node (lf 140204444672231) (lf 16846225512) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171532423) (lf 1134999476013858856) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 9371954882630858309662) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 138004279394312) (lf 7047258149) (lf 7047258149)) (node (lf 140204310388959) (lf 134154915053576) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88859811120685952352403462) (lf 92369580261406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 7527136367765052981292) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8855486620552901755048) (lf 882790749048438804) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391797) (lf 134150351650836) (lf 3391797) (lf 3391797))) (node (node (lf 61026184060943) (lf 117659824472116) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839151123) (lf 864790089736650804) (lf 5839151123) (lf 5839151123)) (node (lf 1144045712696983726) (lf 130852286480432) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3539297) (lf 1507376) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205152082650513412) (lf 1335374) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7010591510958326464662) (lf 9371702681051725103134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 1117015860944044110) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 91262015356936) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269899) (lf 1116987276527599660) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 7527055300772736909352) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 91269867290636) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 13153894412) (lf 3482023) (lf 3482023))) (node (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1135001672419541036) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 1130534358420930582) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440961) (lf 1062968269382451222) (lf 3440961) (lf 3440961))) (node (node (lf 35737416622121) (lf 139650191573046) (lf 35737416622121) (lf 35737416622121)) (node (lf 12617996332616565440534) (lf 8265105214304626065460) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913395) (lf 1507451) (lf 7986913395) (lf 7986913395)) (node (lf 3375473) (lf 1062957276547874884) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1543675923) (lf 16107724912) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120780468) (lf 9150368773764572102686) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 193520556818524) (lf 9372026976508780085344) (lf 193520556818524) (lf 193520556818524)) (node (lf 136904835801273) (lf 101166075904008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 417827) (lf 1144009971319816227) (lf 417827) (lf 417827)) (node (lf 17114325167) (lf 92364614516776) (lf 17114325167) (lf 17114325167)) (node (lf 15638257831) (lf 138005084798988) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 14497021966) (lf 3424537) (lf 3424537))) (node (node (lf 127555698237604) (lf 98967589650476) (lf 127555698237604) (lf 127555698237604)) (node (lf 5302231115) (lf 819750794927980590) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 91269867372582) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457353) (lf 12349374500) (lf 3457353) (lf 3457353))) (node (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 1135007169977630774) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329300533) (lf 118760544624710) (lf 68727329300533) (lf 68727329300533)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 14497120324) (lf 77978150488493595035746308)) (node (lf 64324987412517) (lf 117661435084876) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866687688) (lf 9371954895824997842998) (lf 123159866687688) (lf 123159866687688)) (node (lf 136905641320629) (lf 1130533262130511942) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (node (lf 499763) (lf 8264952079822667284510) (lf 499763) (lf 499763)) (node (lf 1843423) (lf 10402881550) (lf 1843423) (lf 1843423)) (node (lf 1121531562716496056) (lf 1098968476816801800) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1351717) (lf 1135006073083625524) (lf 1351717) (lf 1351717)) (node (lf 175926223028284) (lf 1080956277062533160) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 90170355646478) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 15838576654) (lf 3473695) (lf 3473695))) (node (node (lf 11745468587) (lf 11543363628) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 9371765740242601426990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8855504637150434525356) (lf 1130511269750145062) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490125) (lf 1044953871812460580) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 11274838056) (lf 1099008065946943596) (lf 1409359877)) (node (lf 103915996881045) (lf 16643981396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 9371954901322555981888) (lf 1810635) (lf 1810635)) (node (lf 69827109511271) (lf 1769595) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 2080563207) (lf 783718705078321192) (lf 2080563207) (lf 2080563207)) (node (lf 1564843) (lf 963857187447881758) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 16845832200) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703836) (lf 129754720993288) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6641602578041397330052) (lf 117653516222531) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 7527082324569524437036) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835915945) (lf 138005084798990) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457325) (lf 9932505108) (lf 3457325) (lf 3457325))) (node (node (lf 103365704237220) (lf 123156980039726) (lf 103365704237220) (lf 103365704237220)) (node (lf 12322848423038629232654) (lf 1135002771931168814) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507192090799) (lf 16845832240) (lf 132507192090799) (lf 132507192090799)) (node (lf 3440987) (lf 8560181054193896308774) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503480342) (lf 139654620758136) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389402717) (lf 8855401037858544992332) (lf 8389402717) (lf 8389402717)) (node (lf 136905775308983) (lf 16846258284) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963870386419851410) (lf 819749701120606252) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 9372080983420424912926) (lf 8389107757) (lf 8389107757)) (node (lf 7852564517) (lf 134150821412872) (lf 7852564517) (lf 7852564517)) (node (lf 9408965512754617893054) (lf 1099009158747635720) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774343) (lf 105563719991326) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217785703672605851654) (lf 7527172396562072010796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288176133265261412394) (lf 16845537300) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408183) (lf 747680004737122326) (lf 3408183) (lf 3408183))) (node (node (lf 91277957943849737030778894) (lf 139650057355316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 8265060178308352278580) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129722695729) (lf 2056240) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342691) (lf 127557845188656) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1206988890263601156) (lf 1597524) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 9076653868811560468630) (lf 7379472335485979164702) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604047) (lf 1117015860944044116) (lf 8523604047) (lf 8523604047)) (node (lf 1693419988264583272) (lf 81367081844744) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10551960982613777399822) (lf 810743601377476654) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7379517376979811090472) (lf 4228243487) (lf 4228243487)) (node (lf 7047274567) (lf 107762541953036) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 15838576652) (lf 3227913) (lf 3227913))) (node (node (lf 57727649128485) (lf 109962437656616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512069) (lf 9298167914032467279916) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 137999715532836) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178821) (lf 130851950936086) (lf 3178821) (lf 3178821))) (node (node (lf 62126769446957) (lf 117660629778496) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 9371954894725486215220) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880243) (lf 138003206406212) (lf 16577880243) (lf 16577880243)) (node (lf 3309941) (lf 13289062470) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1062968272603676742) (lf 1335429)) (node (lf 11363716799950764785700) (lf 138552156323916) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 778333) (lf 8265060184905422045248) (lf 778333) (lf 778333)) (node (lf 136905641205941) (lf 1130538759688732742) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5704425491) (lf 17047249022) (lf 5704425491) (lf 5704425491)) (node (lf 516147) (lf 7527091324072197799966) (lf 516147) (lf 516147)) (node (lf 1843417) (lf 16844423176) (lf 1843417) (lf 1843417)) (node (lf 1040507) (lf 891803990382395400) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 107215269249088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559225) (lf 8265105207707556298792) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642313) (lf 16844718094) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 828744804740546580) (lf 3195173) (lf 3195173))) (node (node (lf 15772016811) (lf 131952938975276) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 9371846805035894243374) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1044926383417786406) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 9003074047650059616292) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630618117) (lf 11543273516) (lf 16510550134) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 131955757547606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827019) (lf 8265060189303468556360) (lf 1827019) (lf 1827019)) (node (lf 69826975260759) (lf 1071984265065775208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238650327059) (lf 900812295390167080) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 1144001175227056158) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 108856348991496) (lf 1990851) (lf 1990851)) (node (lf 9335178535360133824700) (lf 118760543928328) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 1080981571400237142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108474212521) (lf 747682760227078164) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506479) (lf 972885281584218132) (lf 3506479) (lf 3506479))) (node (node (lf 129754989961380) (lf 139649654702126) (lf 129754989961380) (lf 129754989961380)) (node (lf 1843405) (lf 9371954891426951331886) (lf 1843405) (lf 1843405)) (node (lf 140203773485231) (lf 138001997414448) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 14496874534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (node (lf 135802505339063) (lf 6715371534432717832222) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 9372026965513663807564) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323383) (lf 15973179502) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 18790662164) (lf 918828892922937388) (lf 18790662164) (lf 18790662164)) (node (lf 12685058221) (lf 774711500119310376) (lf 12685058221) (lf 12685058221)) (node (lf 15638241477) (lf 2056200) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 90163174998028) (lf 3219847) (lf 3219847))) (node (node (lf 8486322024707362447522) (lf 10603888670) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575462789314) (lf 8265060173910305767468) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943787) (lf 101165137092630) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 91269531746326) (lf 3359035) (lf 3359035))) (node (node (lf 130853629149350) (lf 12214452278) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308438262509879316) (lf 1008905279020580916) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1657386792662138928) (lf 14497022107) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 3342697) (lf 15570108464) (lf 3342697) (lf 3342697)))) (node (node (node (lf 43432789794827) (lf 15033172003) (lf 43432789794827) (lf 43432789794827)) (node (lf 106115288719529) (lf 7084333437505344225310) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114603743) (lf 1144050653250650196) (lf 17114603743) (lf 17114603743)) (node (lf 136905775554745) (lf 1071938082556772360) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 999903581552459926) (lf 900815587818102830) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 7896107275837910876200) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 16846094348) (lf 7449927719) (lf 7449927719)) (node (lf 3195149) (lf 10066509838) (lf 3195149) (lf 3195149))) (node (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012103) (lf 9372026947921477763116) (lf 15638012103) (lf 15638012103)) (node (lf 130307900154029) (lf 1130512369127571492) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342661) (lf 91270471270436) (lf 3342661) (lf 3342661))) (node (node (lf 11216124835161333678120) (lf 138551351017536) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 135804116164807) (lf 9298059833138968330294) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159701) (lf 1130533261996294212) (lf 66528306159701) (lf 66528306159701)) (node (lf 3309943) (lf 1769656) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 127556637229126) (lf 1335431)) (node (lf 134702591025331) (lf 15033172046) (lf 134702591025331) (lf 134702591025331)) (node (lf 761883) (lf 9371864829330008408128) (lf 761883) (lf 761883)) (node (lf 1135043461982863540) (lf 127557845606504) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966046916740) (lf 783715955963707422) (lf 98966046916740) (lf 98966046916740)) (node (lf 417835) (lf 8855256897381701435422) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 137998641561608) (lf 1892581) (lf 1892581)) (node (lf 2056435) (lf 12348424200) (lf 2056435) (lf 2056435))) (node (node (lf 95119098552453) (lf 1144024267454660680) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 9372026945722454507560) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820872) (lf 108862053597198) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 972867689397911572) (lf 3162407) (lf 3162407))) (node (node (lf 26941055082509) (lf 98967723868206) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 8855355985369596788782) (lf 15906480331) (lf 15906480331)) (node (lf 69826572574767) (lf 1130534359494672422) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490133) (lf 118758396264486) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074183301) (lf 11677491246) (lf 135255768875116) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 9372062992111659581512) (lf 2056403) (lf 2056403)) (node (lf 140204444672243) (lf 1108013062084804712) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118208171532435) (lf 1008913530189774888) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 8265105202209998159902) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 14496784392) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902398014) (lf 127557845188616) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 1135039060579942512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 918844288368394372) (lf 8855256905078282829868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835670185) (lf 81372115238932) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244337) (lf 14496727060) (lf 3244337) (lf 3244337))) (node (node (lf 26941189316623) (lf 112162266251316) (lf 26941189316623) (lf 26941189316623)) (node (lf 1974497) (lf 9372080992216517935150) (lf 1974497) (lf 1974497)) (node (lf 1080995317913796782) (lf 138004279394352) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3473761) (lf 127555697705008) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 756691604454309918) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 1135024762163740750) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363702) (lf 16846340214) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 253979) (lf 963864889196724268) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 6715398561528040243240) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 137998641561612) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 393228) (lf 3326211) (lf 3326211))) (node (node (lf 1384489) (lf 136350046027806) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 9371864818334892130348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 1044920335768289302) (lf 68726792478765) (lf 68726792478765)) (node (lf 3350935) (lf 10066722838) (lf 3350935) (lf 3350935))) (node (node (lf 26941189365801) (lf 131953610063926) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426781003847) (lf 1008905279020630068) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194345) (lf 130854233006190) (lf 16175194345) (lf 16175194345)) (node (lf 3211631) (lf 16509747248) (lf 3211631) (lf 3211631)))) (node (node (node (lf 43433863667727) (lf 16107044899) (lf 43433863667727) (lf 43433863667727)) (node (lf 136902151184565) (lf 7895990176750040891422) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 9372026971011221946454) (lf 1843297) (lf 1843297)) (node (lf 136905641238745) (lf 1062931982679457800) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 15033958558) (lf 1080971124630487086) (lf 15033958558) (lf 15033958558)) (node (lf 12819292319) (lf 9298059825442386935848) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 130852286480396) (lf 16040927463) (lf 16040927463)) (node (lf 3244303) (lf 12348424206) (lf 3244303) (lf 3244303))) (node (node (lf 1044936279962468516) (lf 138549740404776) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 9371756733043346669614) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091565) (lf 1071946881670430756) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293511) (lf 11006246948) (lf 3293511) (lf 3293511))) (node (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 9371864823832450269238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727597867061) (lf 1130538759554515012) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473785) (lf 16376070260) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1071984269159415912) (lf 1597587)) (node (lf 134702859493557) (lf 17046683726) (lf 134702859493557) (lf 134702859493557)) (node (lf 614427) (lf 1135012667535818816) (lf 614427) (lf 614427)) (node (lf 2023543) (lf 138004682965102) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 1116982328389730334) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 918821190637289502) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 137999849668616) (lf 1876131) (lf 1876131)) (node (lf 14020088513050675347516) (lf 107764488110088) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 99517413499013) (lf 1080976073842098252) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8855220876281263800364) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487591464) (lf 129752774836238) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309863) (lf 882786895388868628) (lf 3309863) (lf 3309863))) (node (node (lf 90671650296583557193433100) (lf 112161863598126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197556239) (lf 1008901980485697582) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291535) (lf 1130538757541249062) (lf 69826438291535) (lf 69826438291535)) (node (lf 3490135) (lf 118759605190694) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1105927) (lf 12080144436) (lf 1105927) (lf 1105927)) (node (lf 11437260579116744491030) (lf 136355548954736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956932425629850) (lf 1135019264605536332) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204444672215) (lf 1071986464089030764) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782210711) (lf 1144006675268616232) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 9150666011339979096094) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 129752774836232) (lf 7852630117) (lf 7852630117)) (node (lf 1148555360443678942) (lf 1769480) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 100617059377319) (lf 94568603549726) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 864785691690139692) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 891797948303196180) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424565) (lf 738672805482364950) (lf 3424565) (lf 3424565))) (node (node (lf 25841409253391) (lf 123157382692916) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438002440724053245970) (lf 864790090139303988) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 138004682096688) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 118760409694256) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006739467) (lf 639043) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 6420241643651337650206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1144037459110920270) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 14495629320) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1302559) (lf 1135001675037114412) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 783718699374067752) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 10402267148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 129756868476940) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663433) (lf 95668786282536) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792429613) (lf 10403102742) (lf 68726792429613) (lf 68726792429613)) (node (lf 3473729) (lf 1098997066401480726) (lf 3473729) (lf 3473729))) (node (node (lf 62125695688745) (lf 109964048269376) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 9298122882434240004148) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896979) (lf 2056376) (lf 7986896979) (lf 7986896979)) (node (lf 3408241) (lf 13154844740) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134659219) (lf 16644333688) (lf 10134659219) (lf 10134659219)) (node (lf 1116994424628740264) (lf 9371729702649489375262) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 193520556818524) (lf 9298276029010826690656) (lf 193520556818524) (lf 193520556818524)) (node (lf 1121531563521933528) (lf 891802890870751240) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 1144009973803499566) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 1008898681950814248) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 138005219033100) (lf 16577847527) (lf 16577847527)) (node (lf 3490073) (lf 1507342) (lf 3490073) (lf 3490073))) (node (node (lf 1400875) (lf 100067101294636) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 819750795330633774) (lf 7181279307) (lf 7181279307)) (node (lf 130307497500845) (lf 137999849750566) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539273) (lf 107763145932836) (lf 3539273) (lf 3539273))) (node (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061472918) (lf 1144014369366589494) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329169461) (lf 138003206422598) (lf 68727329169461) (lf 68727329169461)) (node (lf 3219847) (lf 1044953873959944260) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 1106053) (lf 3473789) (lf 127556503011396) (lf 1106053)) (node (lf 33538661720085) (lf 123158993305676) (lf 33538661720085) (lf 33538661720085)) (node (lf 136354476007638) (lf 9372080996614564446262) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104664576181) (lf 1071965573368102982) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 8855247890182446678046) (lf 499755) (lf 499755)) (node (lf 15101305049) (lf 2056219) (lf 15101305049) (lf 15101305049)) (node (lf 1121530463204868280) (lf 11006148616) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 29140078370853) (lf 878307492667850806) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702576) (lf 1116985074618368040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15503777959) (lf 91269867290638) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 15972810766) (lf 3490079) (lf 3490079))) (node (node (lf 11611234443) (lf 11543412780) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 8265006131814288850990) (lf 1679437) (lf 1679437)) (node (lf 9298240007368015970476) (lf 891803996086911014) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359055) (lf 1062968270321975332) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 13087604776) (lf 15839461484) (lf 2483101701)) (node (lf 134702859460773) (lf 16912449620) (lf 134702859460773) (lf 134702859460773)) (node (lf 2056413) (lf 9150666030031676768320) (lf 2056413) (lf 2056413)) (node (lf 69827109511255) (lf 2056408) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3691241495) (lf 810740302842593320) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 1080950779504345118) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 107756703145992) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703804) (lf 1507336) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526040113757855906) (lf 136350381572180) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412128261) (lf 810742496161595436) (lf 46734412128261) (lf 46734412128261)) (node (lf 136905372803301) (lf 1269774) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 882806691967041556) (lf 3359023) (lf 3359023))) (node (node (lf 1062952877763674276) (lf 131953073193006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339945998) (lf 8855401021365870575662) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203907735783) (lf 107762541953072) (lf 140203907735783) (lf 140203907735783)) (node (lf 3473755) (lf 1044953871946678310) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617368583) (lf 13087719478) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 139654889193596) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 8855446073854818779212) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421719) (lf 1130537662861443182) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559221) (lf 6420241649148895789096) (lf 12953559221) (lf 12953559221)) (node (lf 6778560549) (lf 138005084798984) (lf 6778560549) (lf 6778560549)) (node (lf 3162371) (lf 15972810760) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 109961766567966) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 8265042159511796252716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 738675561106538518) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 828753600967917590) (lf 3424567) (lf 3424567))) (node (node (lf 131403384971431) (lf 105565330604086) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 9371864822732938641460) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 107764488822852) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3178857) (lf 129756868476976) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1207006482449645572) (lf 14362632278) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106115288719541) (lf 7527046288075924013086) (lf 106115288719541) (lf 106115288719541)) (node (lf 6375989279) (lf 1135030259721961556) (lf 6375989279) (lf 6375989279)) (node (lf 206716307161192) (lf 891794094777597960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 86441664369572064459407374) (lf 819750800632234030) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 819747496795750440) (lf 8523341871) (lf 8523341871)) (node (lf 7047274535) (lf 108862053597196) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 15972810764) (lf 3293449) (lf 3293449))) (node (node (lf 57727112224777) (lf 112161460944936) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 9371954890327439704108) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 101166076878884) (lf 132507057873069) (lf 132507057873069)) (node (lf 3195205) (lf 747687701318516772) (lf 3195205) (lf 3195205))) (node (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804250415303) (lf 9372080995515052818484) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3211639) (lf 127557845844072) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1071975471858434118) (lf 1597573)) (node (lf 11363716799950764785684) (lf 139651667968076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761939) (lf 8855355995265201438784) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 13288824902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3556941829) (lf 756694358199435294) (lf 3556941829) (lf 3556941829)) (node (lf 516139) (lf 819741998834958366) (lf 516139) (lf 516139)) (node (lf 843877) (lf 10401988616) (lf 843877) (lf 843877)) (node (lf 1007723) (lf 118758396182536) (lf 1007723) (lf 1007723))) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115624304824) (lf 8855446054063609479208) (lf 106115624304824) (lf 106115624304824)) (node (lf 66528037642281) (lf 12349300750) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 972859992816402452) (lf 3227941) (lf 3227941))) (node (node (lf 8633859947400709554314) (lf 136350985551916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153092) (lf 918829986730311726) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129856929871) (lf 1130531060959739942) (lf 62129856929871) (lf 62129856929871)) (node (lf 3342675) (lf 129753378816036) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483200005) (lf 13087637548) (lf 129757942218856) (lf 2483200005)) (node (lf 9002857885867424759956) (lf 136353804124246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056415) (lf 8855446071655795523656) (lf 2056415) (lf 2056415)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 900827139132686376) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056371) (lf 1008893184392724510) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 108862053597192) (lf 1990819) (lf 1990819)) (node (lf 2089087) (lf 1062958370958917640) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 1117024657037197347) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7527091331768779194412) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803273) (lf 1130494775867523092) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522863) (lf 1044953870738718740) (lf 3522863) (lf 3522863))) (node (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 1974477) (lf 9150666020136072118318) (lf 1974477) (lf 1974477)) (node (lf 140203773452463) (lf 14496784432) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375457) (lf 127554489745446) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 13087801408) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 7084306415907579953182) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 9372081008709192351820) (lf 16980386013) (lf 16980386013)) (node (lf 140204310192311) (lf 16846274670) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 18790662152) (lf 918841537910636588) (lf 18790662152) (lf 18790662152)) (node (lf 16980091061) (lf 774711500521963560) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 10401988620) (lf 15638241445) (lf 15638241445)) (node (lf 3227907) (lf 101166075904012) (lf 3227907) (lf 3227907))) (node (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 8855355984270085161004) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9224444023324234301610) (lf 882790749182656534) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391803) (lf 101165136478230) (lf 3391803) (lf 3391803))) (node (node (lf 130854635823274) (lf 12214501430) (lf 130854635823274) (lf 130854635823274)) (node (lf 12544308434414017740820) (lf 1080962874132250676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1657386792527921200) (lf 127555698122856) (lf 1657386792527921200) (lf 1657386792527921200)) (node (lf 3391851) (lf 15838576688) (lf 3391851) (lf 3391851)))) (node (node (node (lf 43433863536651) (lf 15033720928) (lf 43433863536651) (lf 43433863536651)) (node (lf 136902151184567) (lf 7379481342685233922078) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587351) (lf 1144052852273938516) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456473) (lf 747680004065902600) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1581215) (lf 900827139535339566) (lf 1581215) (lf 1581215)) (node (lf 12953575583) (lf 8265042157312772997160) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 127553751547916) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 11006148622) (lf 3244301) (lf 3244301))) (node (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 9372080991117006307372) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091621) (lf 118758262923300) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 101166076002340) (lf 3162439) (lf 3162439))) (node (node (lf 11216124835161333661736) (lf 139650862661696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 118211661586583) (lf 9371846809433940754486) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 1071964473856475204) (lf 68727329415221) (lf 68727329415221)) (node (lf 3342711) (lf 1062977067757174888) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 129755660517446) (lf 1597575)) (node (lf 99517816152213) (lf 16107044942) (lf 99517816152213) (lf 99517816152213)) (node (lf 778323) (lf 1008911876090347584) (lf 778323) (lf 778323)) (node (lf 1117027414004498612) (lf 138004280311912) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10000416900) (lf 878307491057238046) (lf 10000416900) (lf 10000416900)) (node (lf 94905178124558540946620442) (lf 9297978755151535980574) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 137998775795720) (lf 1925349) (lf 1925349)) (node (lf 2056427) (lf 14495907848) (lf 2056427) (lf 2056427))) (node (node (lf 125905692598437) (lf 112155421147171) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 7527055302971760164908) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 138001997414414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 8707601874500905631764) (lf 3211559) (lf 3211559))) (node (node (lf 59926672416805) (lf 100067235512366) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906480325) (lf 9150503890549486485550) (lf 15906480325) (lf 15906480325)) (node (lf 62129856700463) (lf 1098969578946330662) (lf 62129856700463) (lf 62129856700463)) (node (lf 3539285) (lf 1044926379994775590) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221666949) (lf 13087653934) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 1728667) (lf 9372081006510169096264) (lf 1728667) (lf 1728667)) (node (lf 136905775538391) (lf 1130538761970434152) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118209782145171) (lf 1080971124227833896) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 9371909846634584522782) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 16846094344) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544365527102) (lf 129756868476936) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811084653856798556166) (lf 1144046259834699888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 9297978762848117375020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 137998641790996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309873) (lf 9003074038853966594068) (lf 3309873) (lf 3309873))) (node (node (lf 61026184060967) (lf 12080234548) (lf 61026184060967) (lf 61026184060967)) (node (lf 131956429390024) (lf 819754093462863924) (lf 131956429390024) (lf 131956429390024)) (node (lf 1144046262788374702) (lf 129752774836272) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3490145) (lf 129754720993328) (lf 3490145) (lf 3490145)))) (node (node (node (lf 108862792450183) (lf 13690830915) (lf 108862792450183) (lf 108862792450183)) (node (lf 135801968418967) (lf 8264898036627138740254) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 1144031961552699470) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968232630) (lf 3221323784) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1302683) (lf 1080958479508570156) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 7084333443002902364200) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 85222217662476) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 129754720993292) (lf 3350935) (lf 3350935))) (node (node (lf 26940786663461) (lf 138549069316126) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 1008900880974069804) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1130531059885998102) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375425) (lf 118759605059606) (lf 3375425) (lf 3375425))) (node (node (lf 35737416622125) (lf 136351656640566) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 1080962874132299828) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 138004682702958) (lf 16175177961) (lf 16175177961)) (node (lf 3244399) (lf 891820490707484740) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9961448981879698046982) (lf 16107462768) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 136901614280873) (lf 8264925058224903012382) (lf 136901614280873) (lf 136901614280873)) (node (lf 193520556818524) (lf 9150666047623862812768) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905641238713) (lf 747687700647411720) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 1116988376039227438) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9371846801737359360040) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 138004682096652) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 14495907854) (lf 3375385) (lf 3375385))) (node (node (lf 127554691580068) (lf 139649252048936) (lf 127554691580068) (lf 127554691580068)) (node (lf 15638143177) (lf 7379517380278345973806) (lf 15638143177) (lf 15638143177)) (node (lf 132507057627309) (lf 11007123492) (lf 132507057627309) (lf 132507057627309)) (node (lf 3342663) (lf 1062950678135930916) (lf 3342663) (lf 3342663))) (node (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 8191327264458147414166) (lf 963870381587415094) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306044981) (lf 13154607172) (lf 66528306044981) (lf 66528306044981)) (node (lf 3506553) (lf 16510287990) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 1099005866923688040) (lf 7158066364012550996100)) (node (lf 101716973625493) (lf 14362001492) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 8265105220901695832128) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69827109511283) (lf 138005085618292) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12080816260) (lf 1144003926154002462) (lf 12080816260) (lf 12080816260)) (node (lf 1548443) (lf 7896125284738862252062) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 10402267144) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675216444) (lf 108863999754248) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 1135019269370642508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9371729710346070769708) (lf 1728707) (lf 1728707)) (node (lf 136905372803303) (lf 138004547862542) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 118757188304916) (lf 3326247) (lf 3326247))) (node (node (lf 90673421238059478307651620) (lf 11677581358) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232104501263) (lf 1080959575597367342) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826438094895) (lf 11141341222) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539287) (lf 1044936279760633894) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1006706695) (lf 13087703092) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578662) (lf 138554572243056) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 1144026463994495052) (lf 1810525) (lf 1810525)) (node (lf 140204444672183) (lf 1130534364192292972) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 118209782145159) (lf 783720904101576748) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 9372026940224896368670) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 138004547862536) (lf 7315693637) (lf 7315693637)) (node (lf 1148555360443678910) (lf 15570108424) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 96218610196615) (lf 95668115193886) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 864785692092792876) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 1044920335634071572) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506485) (lf 828752501456273430) (lf 3506485) (lf 3506485))) (node (node (lf 61026049777679) (lf 131953475846196) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 8265006135112823734324) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 138005084799024) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195235) (lf 13153894448) (lf 3195235) (lf 3195235)))) (node (node (node (lf 111062084173963) (lf 1597518) (lf 111062084173963) (lf 111062084173963)) (node (lf 9076653869361651925142) (lf 6641602572536254922782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 1117024657037197390) (lf 6376054863) (lf 6376054863)) (node (lf 2039929) (lf 129749619949576) (lf 2039929) (lf 2039929))) (node (node (lf 10551816850382935736334) (lf 1135014320024813612) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309039) (lf 8264925063722461151272) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 16844718092) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 1769484) (lf 3383707) (lf 3383707))) (node (node (lf 57727649128487) (lf 98967321215016) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 9150548925446248644652) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930162339885) (lf 16845553686) (lf 59930162339885) (lf 59930162339885)) (node (lf 3506497) (lf 14496743446) (lf 3506497) (lf 3506497))) (node (node (lf 62126769446959) (lf 112163071557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248573974) (lf 8855446060660679245876) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896691) (lf 891820488761327684) (lf 16577896691) (lf 16577896691)) (node (lf 3457393) (lf 118760544862278) (lf 3457393) (lf 3457393)))) (node (node (node (lf 12013707411) (lf 16643981379) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780456) (lf 7084360459103108497438) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 23623114846) (lf 9372063005305799114848) (lf 23623114846) (lf 23623114846)) (node (lf 1121531563521933496) (lf 118758261948424) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1368227) (lf 864790095440904244) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 1080956277062484008) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1269772) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 13153894414) (lf 3359007) (lf 3359007))) (node (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 7896026214343152943150) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 101166211096614) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375437) (lf 972886382169604132) (lf 3375437) (lf 3375437))) (node (node (lf 8929043885775664726162) (lf 139651399532616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 1135007169977679926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 1044943975603830854) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3375485) (lf 1062968272469459012) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p31947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1403cc07922ce1dca8cdc4970b69466627b8538a32f10cc21683f48e6314e4258818d0b4a073a0f6c13703da1c563988714a32b0a740e4519384a609fa8b2c5430ac50dbe27c831b06de45928c8c4a3094a007a8b9d1730ee9463e1f6843ca31b16c48c5c63509611fbe3aa87ee8ed71ff43df849282a303fc0a846d38da61daa8bdc4cd22f546262a38584a30f09440a85185862200a419651838a8e16d28c0c5d109ea16d28bdc31922f544d60c682b68ecf44d43b3517f81f213c411d8138a2f700dc8bd517d81f213cc09c50db89f6436a8bdc375067145e60da8136a2ef001c0098096a2eb426c3b851738f5a1c728b8c1b7026d0ff632a85ad09610fee1fd842b07f945be02a90aea2db177c26b84b0a0af0c6482b5099847642628b5c4ef07b20d1a131c7ad0dcd098613082a304c545a626586770a79426607c9098a2cf1fa437a516587d20d4a8b1c00b000e03028b0c00701854266273804b02710d362ef866d0cb108d618d834c846308d414d82309783015484c4b2387ce0d3230dc61b17820b14591461b857e0aec15e8b2c8193109c21082f70d81031606480130189185631f90d68b17186c24c86148b0f162c24b85868e4b1f84392515f89ca146a8aec17f0385456e26d812ca2b3177c309424d89ae184a124c24d04920ada8abc2f304b545563aa87cc821b03dc015819b0219196e2ef86168caf195c250865aa2a703fc0a9c50502a5454617690aa8ea7206414b87630ea5453e12088130e8f1fcc3a3514d8c4e30128a5c6550ca609641fb47e38ffa1f8a8a4c101030e007a896c0452259451e0d785b4a28b0054258514389e60d161898344a2830c4c0278346a27f010c0278eb0a27b07d415b513b853e0ac40d2513981fe14042584fa5808601147d25137a0a61b82386c05b0e1a44d63fe86e28e6b1fa439a51338a3244c609b912fa0a61f1a398c7fb0e6144b618983450edf016c3b787fb0dc144ae0c281c8a2530f2440287938fe61e4a3eec68b0fb9178e25886950bc610f2893c3750a6d449627a8538a2470a5c3ab880f0e99448607b90950221447e16c83028fe30b6418246d98db21fc288ec4450d350cae188832aa2371c2c88cc7fb0edd445e07b810c8d3b1a2c34e5115839216d2889c68b05861a72887c695221d4446377870ea21f178421e510d80fa025a885c37b08860e42884c47305fa1b0a883c69308de193c36051058d7e09440e8510381aa0b8405380e2a2030354172807501c9434616c90d0a1ff1a3431386b0a1fb0b142b086a0a1f711f418390f98f6e1ee43af46ab8d260bc423686c109fa0b2c22786ab0a8e027a87bc46d21e543d62208476a1e71a4c17886c2a1e30f74877c79b0e0543b622886aa813f1a4435486ab0bbe134425840998132002c04f46cd806e0cd2365c0050d9a1b2a875c54b07090d560298354a1d31a4c31a86c10856179a873c47d0d6e439682487aea1c71ecc37dc7f30df50d5618d83f30a060d52870c2fb0d89437e2668332a1bb133c0b6853aa1b703fc127816f02a114762e184e10a39436625d810ca1af0bdc35f50d583fa0ada869c1f504b9434615f8306a19f006406150cd80fa031a362c6930d890d3e18d834e8fcb0c6407e8039003d1b4e36987e4a197348c690843ca193430c3e450c789b600e419b50c58f5a1daa861c7fd0e190d3e1f4836b069d43061b6871389f242da03fc07f056d1b5e36b871280bf036c02f50bf86360d3a85bc31b06a142be18d90b68dff42bc37f50bd8b1a073a1d2c3a5102b1b6c382469b8d161a6a3c4c8150f1142ee2a385b0a1731a4c0a985010a0a1b1285bc50706a142d62828150a16703fc0a950b180fa0302857c80f0f5d42b62538612a15706140e750a986360d52853d09708f9429618d850706a9428e07f850702a542860c2909f8aea06aa3e8c7690ddf1fa43774787901e1e1a3a0c7e90fa11b7636e8740a13b1a44355509b8ffa1d9a84cc50702a11e6640787988db71b6c3c4472390061c8a84bc8010f611e763dc879c8f371b643cd50958ed61eb4388509388a20e62848c2c920e51afe34986bea11f1d9c3fe87c8a11b17d4161869ea117151c2c147db8fb6172a844c73d0fe62012843c4fd0b6142160c281ca8a8313dc29b453f8a7e12542a050838942129c2d85081892a125c2d8507f89fa1952406c5cd0fb7203440787da8fbf1b6c3ef507da0921ffa83dc68d08ca164c3585079850a090283bc2650556074a83ac10102060ada839c185035541063468593208141c634882d10afe1ab2837c50f0b9941b616b9058a0d7416c18250698226419e16681a48e77200c39d5065863a0c7c21e506387720f72830c1f520b9417e15f89fca0bb061416682b6a0b720043ac46df8dbe1e641ee505983e6090282bc4d70671415638590538ff61c522dcd03d061116de2db849f0b7141463ab83028f7b0c0c3b0c6dd0ec11cbe36e872e8d931b243de8492902b1f8440a472b8fc21caa393c80f0e4d1f762e586a10fba20064018800a09f1d5c826c80f0dfd412e40b87078f721c1a824c80f1019411e14d825ca08b0b340d3504389261f1c3fd87bca0830b7423286b7207f0c1c81ec80d101e1d5a81dc45908ba2aa2185c45908f90c261858283061140e606a845d05b6038a240c1df0b2e173223fc481081a11fa81bc2d70611) (ReplayFast.packedGroup 6 0x11b436051c78baa14ea3d0c21f01311b6e1e391c6826b1b6c3d040ad80ba04d403b80ad0d95468625091a0a45f136c9175221806a48828f6d1ed021d491e265816f0cee4492922c16d0255490e028824f02a1490601a84d9045204aa91fc367067148f625d9204a477136c01c833aa4731cd40f5523789ca0d7401384bb07c948d625384970c2d48ce25d84e10b8647ec9025231804600fc02d4bc182d62f021a9c3e906ce0d4a917c03906710f968aa805a87c30f941f0843ca45b01f4915c21f0129415e1b89056a45312e43c15227891a10123c1c32d0656111c1dc83930f061e828b8c4ed22e1489633d9223891a102a910c171099e487e10f812aa43b13b43e2521b80a61c4a90cc4c70655483e2768023241d485e1b9853aa42b0dfc2a7521383ea097a908c76d0dd2016a907c1bf00b6483689b8136a41719ec1bb853ea413141c0a7520787a6123420452058056065488b520389b204aa864c03306b2043c864915ea40310841fc51ff892a42da8fec4cf025147ee86187c90a3147e602381b509ce07b28fbc151029e04ac8308128a3eb0a940d551f389b604a28f8c4e702c204da8f7c2f504bd47b61008098a3d7180c25851e981ba03d28f3c65f080d4796175830ea3c711ec3a887b080f301248d181bb00f147860c684b0a3bf1f2428a51dd893e16028edd08f0a29476605186ca8fa312fc02e802d033201a43e8832aa3af03748eac47501e9474e27a84c90ba214e28e8c2f7056d473e841865ca39b113c35251cb89a616028e4c4ff21511f0e2a387c2a38f130c1964a5195da02a452851ad89721faa8d4c1b5026d45e627b866b23513de62fa8f78a2eb45d41a3517383ca41028b6c7c70a2945ae23980eca2cb0e0402f4d6d9ad635b421e507785e641da8a5c2ab04c944ce368871ca24f43dc25c80310f92426c1965105a09a038a87fc4e5068943f602381b509ce04da87bc4b90a3143668b9917ca08f411c18750b98d0e177c34248039006450a846c4d3066d203e295866f0cea179c25848038eee1c7c09b47fd846e03121a9c50706a50216832808487fb13f41fe47fb8a0a452a3f9c2f722091fae27391328a3b139c28e47e181fe42e23ecc03f23591f3e2e091648f8b010c8bc47c3863245b23e0c31322d51ee607b90d88f6f1a2c87e46ab8d5643da3d6c46121fd1eae266912681bf035406f40e581aa0392351c68b0d45044607b8110821703dc085410f81ee043a194c31106510cbe188832e81cf035407340e381aa038a070c0d501c104ee07c813a826b03e409a434786260d1a09bc0f9026d1ace34686b28d731a3435c46b58d1a1ad2358c68d0d611d8e345908c8d3f1a2c34f434986260d22350c68b0d411ade34686b68e971d8c3a547098ec61c223c6c7b90f191e563dc87b68f0b1ee43ca47558f721e1237ec7b90df91b563aa86d48dd31d5437446d18f5a1b423bac7ad0ee91e0e3f087828ef71f843bd473d8fe61cf22a2c8030a891d4640187508d9f200c367478190061e023c7c80f0f1d1d0e40787428e9f1f643a747a98fb21faa376c7fd0dd91b1e3fd86c68a8b1f3c2a244938f8a124a3d3c7c309251e963e08492883f1eac20f47a38f4a107a3d0c7a7083d1e3e3d0841e8f1b1ea420f47518f46107a1dec78f07791d3e3c683bc852f1d4414b46cf8e9e0a5a002c6cf00091b1e36380048da31b4400246d58daa00128e2c4a70b05470e27f8234a34701248d1517d809e45f28adc0fd22b50436260810ca287013c8a150eb863a43aa876c69121d9440623391008d9b0c64366434f80a60d3a86fc31921bd437627d90dc810f036404345e78d2a179a0c7c101031d1af634986bc8d831a4c36046c38d261b0a0a7c0ff029d053607f814c870b0c741c2412d81fa04b2095c0fd0255049e07e8126825303f4094414b81fe052a19ac31906690cee18c833a8a9f1a5c2a746a98d221aa2353c6910d4d1a9634886a486a70c6c1a941ff820607fa1e1c31f0785049607e812481db035c07646ad8d221ab219bc319066d0cce18c8332a16b014485a50db80a2436a883c2f7220d44263499108a147015485150c78632431a838c45120e1470615582a504b906b6129834c835306a414e81aca267057c89951bf89fe42da8dec5470b0141861799060a377020c063471f8eaa1c7a898c247056d14760af80f90a3a06dc898513381f206dc2e19132a25f44bc28c51b988de438285ac0ff04b242d28dbc0ff04a214140a6518781fe461a591c503164546d63d8879190061e428d9c50504a20d32042d10f087a02141e151b1810210f2196c311065904e607c813882a7014407f825902a52f0607f8bc0a2e303e48b851afa2ee42da5e0c24f178146b62739178a31f12e427085c30a31461e28291868dcf1f2c3d686e700b5429602a90a4a2ab1ba48aa85188fab455437443f187e2463a1b7c05306dd0d4618d83508f7f168424987d50ffa1efa1a8c35706a1439e22d90e68fd3466c29d460189860f1c30046f18ff61bc23ebc7e90fad45960cc84bf071a45928d5c71503d507b607c81ec8e9b203c3a68296a2f303e40ae9178a353177c32951a7874201e48d151a58992151c2e88584a34713ac1d08344a343129c2da519f81fe2f023f7c6310fde1c7a8cec2c903491dce32283fa8deb1dcc3f486f500ed0ce618c8338a2cf)) (q (ReplayFast.packedGroup 6 0xac40d5843b01b210a406d80d7119236dc66e88f91ac6066c46683990632007c07f84a5112235ec6e9815506d204346d5870b09e6013c829813711a201d46854dd381fe35ec252849d1142056c6d985d5242d23366b1819b01b2036c466838d1b4e0c6400f80ff093a35ec19b8373193e05dc0ac88a091f333746db829f056206ac06c80db01fa1f94469801f1b4e055418d838d097e00b46d588f906561db464f86e9248d23e61ad8c9e91e3336c6678cd9036a065c46048d381b2036c8fd48c991920a7c15881ab1ba6036406d88d3032e066466c80fd003e066406d80d9032e33643f2842908760e6466d82b1054e072466788f9036a158447848f999b60ac414f82a70852072466781b5213a23e28fdc12901fa126c00f48d3853e0ac40d58dd3119247ec214843b0732234a990c2db0609233606c80db119a233c00f48d38562036415380db01ae07244608893003e234444893211199224e06b88d3119e224c990c0751a220e3466751fb853e0ac40d580d901b60c64415801e993747ec0ab8163193547ee6b0815d1931232614f82b10356374c06c8431054e036c6798d912642007c07e849d094a12ac6b9819502ae22849918deb06d2380c468932511920cfc8fd88d50e2e430c91e8e290baa14dc2d8863d0d814c9607e837302ed0da685b836902ed4c8e14f82b10356364407e8d7302ae33cc0ca88a124a61c2c82991fb1c0643040bb51fb89e6013c8fd5321853e0ac40d58dd31b2233cc18c831b1bd6380c01684f3009e4c8c6b98195098e055c88b93210e154c8e6c8831b1c06013c27983191bd600b424d812902aa32f41ad805b0dc24c8682991fba35234726e9c0d901b603fc00f849b23f633cc9908d73025205ac6e95321a63e058c65e531f863237ac263802d0636380c65e835b263d491e022805aa3f710a421d831907320c6c46581970982233c9908ce519ce00cc9238cef0b8a13941ac816523f61ee2923c42908760c641cc8197119e4c8414f85d511b2155c46f86ad248e3382990c319071a37da98fc045249d232e24d831b06324c7c0cc88cf071a35a46ef812902da32a46f3835d0b8a232c1d988d8a63f3364094816b19c14c7667a8cf3096a0a7c15881ab19ba036415380db19b6072c0db88c1032e336407e87e5003e339418d8ce7009e0d643f548c181b2036c46088bf003d449e0cb8cd899f3036c06c87e519ca00d46458cd306be449c1e38cf909b233840b5931a81c302a4070531b8442049a98cc44520d61a8298bc2d7047a0c1498ac7470eb5152e34b854b08794c4e05a80bb003d4c4620583faa587110c961530f8ade1594258530d8c0e183c258530b88b649ac984d0e508f5308622b845b18414c1e25084950c2d49ae171926a8dff1bfc23f5305886610b41fc530381ca4c0637f847aa313174c8c452ff827a07321e6c3b9079904b626c812ca5fb0bec97dc63d03a311bc36041cd83a20a940e647b78886429c3db4261827a098297cc5ab0e794a368e081ca900f07943ed48058d6a49cc946473d85f61b0a392c5f5058a156434e8805100e1cf439292cea5ef14140a652f5888a1d8a043c3c1010d4bce165909ca5bb11a4174862f25b9070e0bf807503854afe95f8804a5e31654977c2e908d21ada976c50f0cd11fe63fc8668a5d711bc87952e98582041c10852e789aa04a2972c0750e5f070c39783a6a5c7112c35047538d1a18a40f987530d694b860c9820aa5bf198c93986b4a5bb02c496dc6b92096039a96cc74d0e42067a396c72d03854b5e142823ca5ab01440a552d389aa049a968c63f0d811d16367874504791cb6383872ca59f078c083819f052a0832966c5950d654b2e0f9820ca593049c26c84d50d5949ae22d926aa58f112c3db52c58a6205ea961c37b07254b0630586a88fb70b742c984650fb51fe636e87f8a57f1e4c1e652bd8ae2159c258529588c24a5295dc2dd0d694a5e2329296a5730b0c2fe869e8f3b1e741ee47f78f2a1fda94fc2d1253d4ade0c282fb039d4ad623382e9252d4ace27d8536a563165435b52af83ea08ba956c4d3067149b6234926ca4cf112433192670d3d4aae18192a9a0b61a82953c2d1254b113c35447558eaa0e3a951c37b071d08fe097823ea1130b0c844869ea5431d1c381529f889e4a1a94ec50102993e5e0ac8f96a537051c0e452998ec21fe294bc5930d6d4a5631386b4a5270694948c4d50255054e0a98178a51f044c116528d8bf2198a945c5e9045d4a261bd83a6a4bf126492f52878aea4272942c57703551f6e3ed86b6a50720541d351cf89fa473a940c50304691e263c483a2a4ff167c35b5089a112083a93ec8010ec549ee11992798556069a93bc4490be61a7a93ac561147d49ce36c8812a4e318bc35a526f81560902936c2e324d718a435a5269a10213d429d472f8e5e1e2a933c6d910091e763ce88168eab1d54404526589b2049a931c8050db219a2930c3850879423601b908ca4bf129c2c0525d806a049292dc0a10c3a097a92cc13d0391495e136826f0a7d2c7658e859f16d9495626781269e93049c0928495000e053a746caff00ea2b82739c5131d7d39be7a48e73009e01347374e739e923a340258e729e93010402180451e91494e2639204a4a313cc09b476f8ede0d1a927c70d24094936013870d2479492e020805aa493) (ReplayFast.packedGroup 6 0x459a662c6c10b6132f61cb9188996b32d428084fd1b3532d672485051b25328e0228346992713442ef8e4d1b3e2d3e2a3913896970c6418d8378968b4ab46d34b1d872e0cca47ac0d901ae0fa406148f1823a0692466c15502ce368c90f8d62901f134c1b88397066d1eae06c80db23211cde1d5853a8a67127c2c443758992175c1bb853686d317442a38537101e14ea190c3750cf614f2088cdc30222390a0f5c36b237d044608881eb196907be02e8068822307ac14f82b10356322c0cc843b08520444190838d0732260a088c36903de07ac6458199004214cc654803706e2324c0888c8f00ba1eaa088c4c1020a0664086811102aa326c0b282091946140465c916919891cc626586750a6d07ae67f81ef06d2008414f82b103561cc40f587371a36230602285c5096a05a41ae84e507c91cde0cc802100ba1ccc39b8de7007235c40b1810d0f571c3c37780648e6f0d6c3e847338b8a12d40b4835d09ca455491841eb80421cdc0cc8dff0b8a05a43d587170e6607ac0d788c1006e34f468a90fd1b0e032c28090b306a63542460c43b08520e646ef838d06be2d3c1d98b448f5712d421d80d9086210a421b80db2136430c0868d6d0fca377c1c6835f06551cde21d842909fe42dc1ab8365073223040cc87d10f56379c0d785c502d207ac91882630e6d23060cc8d111a360e342e283b3169d1eae01f87d11bce1eac0b481b523e244dc91847ab807e379c6c184b502d2053c92788c11ad11cc6398816309824814388826303de0da401090c10f56493c9188893808a34523d5ce0f06b6388c2ea84f51bb219ec3d58df68e63066414f82b1035610ec06c842901b61cc46bb87e502e20e644c1838d1b8d1cc63988d77033207bc1b4829f056206ac21d80d90852036c3f28035099e0e64449931b0d5a23340ae8d831a5a365c1c683c7169523365658ad30aae17545684893833235fc6e3815d11251cc6398816d16391cc60f784f506d20034007829f056206ac06c82a701b6053c0a888f10fca133c92a88cd094e169439890dd04d60d5c6878dc70fa30e343e848f19ace17549058d6e919b13d400780d9053e0ab406d87e5006a133c92a91390fae343c6e3822f071a18143e883570a791f5e1568437230e1f5a3e9c7d3218a0caa3ebd31b0bcd1c5686187328a6732a401c8c9883df0ac415381cf03dd0d4e1278dca83df0da414f82b1035614cc6db87d70b8207bc64c8353119a1c546b048cd8a6607bc1a98c99053e0ac40d583690fae17046db8021119a23c485988f5163b05bc6b348f988ba4c0a47ac021193205ec6b8824f1a8e010447a805b06be032c6b480371a5523d62e086e50e6a232c68248f189be141c27d8d6b1ae2011425a835d07c9233656381bb1a090d4e64c8155193605a40a784fb1ae107be29981ef02aa326c0b18165029e13ec65c41ef86a60a7c15881ab06d214cc3eb8db70b820434387873503de36dc14f82b10356233417f80d7076a03d2466c431054e285c3618b1c86a70a7c15881ab06d214cc3eb8db70042336464584c102c6445c3859053119a0d4c66d804322e10d4e2e08cd9098200840b1911721861f241a98cef02de33821a9c4e10a320d7c1ae8ce519ce33ac01b835319a6032c66b48cd853e0ac40d58dd3158d232e0dd81ea8faf36dc6ba8cc10fae058c4ad4893871a2b2a3ebc7d7006e33046a180d901ae032c6ea8e1b1ab21234060826d01e91f5e67a843b08520e643eb8dee8a670a7c15881ab0876036421480db0fca0e642998def112633d22d0c4fb029d14ce214843b01b603643f2839906d200d414f82b10356150c2e085a11196322c669853319b6053c26f84fb19de05a467c453382ba14ca465c19911960e3458b88d1162e10c4153814f0a0a1b145aa859f1691232e0cc85c11952232c6c1814f0a0e13ec6ef8de706ba05a456483b315a1232e0db815d158d16862e080db01b21f940aa85a10332224c65488cb1b061c560db84ed008607ac38a81369197036c06c87e5118305ac6e3489383321f5e1c689828b4305542e08543006a322c669853319b605b467784e119f114ce0db84ed008604dc38c87d70b4233ac66783a119ce032c1a78cd686d30a7c15881ab08760364153842901b60da446680fd020a1f9446988f9003e0e6418d8893118206644658cf519ca339c66d931d039617040db8cef11ea14cc645835b11dd230618d82b1054e33cc71e8deb1c0623040e58d91036e20da460c4eb005a05540b68cbd1c520d6c022805b0b861f5487b4893853e0ac40d588cd11f20da415388931c7a23c40e788c091e306ec68e4893853e0ac40d584290876036c06c88cd0fca0e6407e801f11f204141b482a71196072c44948cd86d20a7c15881ab01b20a9c06d88cd11e235cc0e580ff003e36dc4174d739b6e036406d88c1224e224c71e8d73036e364407f801f0946053c0aa931e9127230406c80db11a203fc00f83191125449e4608cf51ba706ec6674db79b6e449c67948f1919a0da414f82b1035610ec06c82a70852036c1cc8319003e03fc0e588d1118236dc4788cf29b6f06540cc8d7291a323440dd81b51b25234621d8431085210dc68381b7219523361b4829f056206ac21d80d9054e10a406d8db719ba36ec6b188cd03360e6418c801f01fe072c6bd88c1119306fc6854369853e))) (q (q (ReplayFast.packedGroup 6 0x23d60b8920a8ff71b9406b83ad01e91cd685685828dcb04442eb829f0852161c37286a88e6335d46b584eb22591c5638a8ce11b96371c6b38045098e493a38ac1631acd1b9608885d70992161424f8ccb03d6370c15882a7039e1b940aa815d029e14e433b8d7e8dcb0ac40f582a7039e04442eb84c90b0a127c6e1829f0dca053c29c88d10cee2b1c570830f03ca2b5a372c71506da0ddc0f582a7086204442eb86c301b603642648585095212ac00f849f094e10dc29a86e50caa45e43fd83f704a605cc08c86168dcb07ac153871506da0ddc1ab81110bae036c06c84c90b0a12a4255801f1996370c14f80d7076207a418780f483d310dc21883f50042036406b816f02e2234407a80c305fe39bc02d86e50e6a07a467581951aea34149078d608e2b04442eb858701b603642648585095212ac00f8021093e232c29d85370e620554335860b11ea1c5404c803a91eb04444658ccb03d6370c47a8e491b26348427888d291eb367c2768d2711a700fc3e2871d04c6430445a805a919713241cb837306651dbe88880688e2b0a7c15684fb02da14e492a88d302a2182c01a826b045d07ae08885470ba61c543b781ea916b37ec1ad8de28faf009c0118cd88edf13248c4858309ea0a7c21882a7085216c41d585370d5219ac360435382c6494a0f5c1110e2a32f409a8dc319de32e46f380230fae07ac6b892530e22098c1a992311a350d4e1ab835b237e37fa0f5ccb90fae0d4c0f584df09fe14047d28d8d00b6232c37041eb8a8e174c26a858323121f5c45a88f503d600fc68d41eb89aa46241c385470ba61f5c65e8de708620a9c02d86e30dc2426c88c832b091e130c7188e1503d637fc65183d30b6216d4360813d0bbe1dbc32c48f59b1a0eac02191bf00b637fc37084f31197414c3e28d1a916b03f414f842911a6049c007930d0d511f5e2a3815502ba058c6c68d711b9e03fc28084d511a61f5c00784b08e2b04d438a8e389127174c8c1476f8ce6373a39bc4f50b611c560888715086213d42e98547054e331238ac4f50222174c14f82b1034a135438a853902da174c2a384f505620a9c88a471589ea04442a385d3053e0ac40d284d506a6036c06c80fd085219ac35485810e2a007c3b790690e6d1dbe095853510a91c5627a80fd001e46321c5c6350b610d4e06d80d90fca0d5c8df8ccb1bee0d6c707413582220ac406c829f01b604d41a9838b0fca069465e438b86ae46fc38a835f06ba0e2a38accaf06b232a21a9c13506ae370c08883530ede0d7c1ae871519d633946738397211a34aa38ac71508be37ba38ac16908be170c6b48d11032a48f438a88ca8fab117c6ef476f86a6370c6458cc11932170c0ca8165247a1c3c39a88cb191d117e2698b1c86a704d466580db01b21f941af8df6826b370c06c80db199605a43ea87e50ede008c09a845f06a61394022805b0dc2098c88c87cb1946224c1e987cd1bde12e428d848d23cd1f368c791a31a21117e09a8ccb1b861f543b780db01b21f940b48cf911261f34374845e9127386c8c78de288bf008c918805b1a32010447a8d0286a7008c06d80d90fca05a406b8e071bbe463c3e5826300b6010c0208d871aa20d4c06041358faa04d408888930a8e135407e8431054e117c6fd831b09fe12c485485b10c8e1b0222fc1eb1c1d0e2e6f181eb1bbd04d63ea80db01b21f946fb8ccb1b861f543b7816900461394896804500b61b8488c8ca308be098c3e590530dc6426c088858d09aa224c25c832d0656146c22383b9070e0e2c09a87d91c46151c2c08d9f0a0216c42c2865f0b1a0ac4069829f08620a9c21486a919121b042ef878f091a324c30b87af20d211dc45a413581a60e9c64281348edf036c06c87e51b8605a4088855119d633940148cff19ea07ac66b8ce709ca01143b74cff9b86170c67f4cd7805207ac6968ce68fab370c665816902221544158829f034a1f542e18cd719d6336467a802703d6339c272804500b61b8488c8ca31a5a34f66728cbd89a632f2696c04509ca320c0b480d3225a016c22f86e32136333c1cd922899af370c3ea85c3199605a466b8d3d008a49346bb4cd79b8605a421d8431085210dc69681eb1aea493401f90ca8fab224c6e18ccb02d2142c08887d50046335c69e8d911a5b34b46b74d9186d62bc46b9d0af02ed335e27280451a1e016c6b782630f96146487b84b31ad20dc458e47d59b8605a46758cd90976009c68e8dc302d207ac67a84e10a321f5466b4d3d82d210ec2188429086e35b4926803f1a2934b60b4924d007e346266bc05b0082335a67fc16919fe0c6c06c80db01fa007c01a8d2b99a6032c66bc8f519ad33fe06c80db19ce347427280450fca339401486e721ed224e6658cff0222174c2de8dc302d210ec2188429086e224c68e8d2b1ada48cc7034d2b8b7a05a46878d769a3b33646738d0f808a48da449c1110ba6370c0b480d901b61f944498ce519ea339c014918f008a1b9a449c0db01b21f942de81691a1e37bc70384e51125343e06d80d90fca16f40b484e11126377c03c8d109127008c87b87cb04c648c4449805a99ff04442e985bd1b86332c0b480d901b633fc6758e1b09c248cc6b787e51bc643dc3e582632462346267fc1110ba633e66e1836b05620a9c85b8507039623444cd407980ba0e8403c4cf38092) (ReplayFast.packedGroup 6 0x38b2477d13b022200f406b8cb9249a06546478d1a91a734148d18d748e631f5c5668add0e6206540ec8cb89193335c6d58d0b1b6636ec27083a122591c460f587d72276044401e81351c86151c2e98cbd0e22335c6d98da700b612e4371909b065616d41c3849523111c460f58e430ba604d44ae913b01ae1c4465c8ad114b206547468d048e2307644ad41eb822201540f58177054e0ac40e4803d000e04d4721814d11a61c446c68d611af6336c4648d8291a70d949564711822200f43888dbb1c5a35d467a8def11930d7c92647118fae44ec088803d0fb21c74131805b1a7e06fc56388c90e220d7c47748c99b660d7c6d347d989da45c4464813683d70a9c08882b100aa0724029803d000e04d472181eb02f2053446687d91b76369c6bd8d0b1b6633741af920e8fb304d446987d91a42346c68391ad1a211f6664286e104c6414c3e58cff0fb248747164cff9b1a364c8c78d82919b0d9446648d39c860d5c4668cff06be353c46980cb1a7534fe68d835f1a2133fe6aa88d3019634fa642c05b246232120f5ccff1b6633740888d0b00aa35ec01e81351c86358c90781eb1b75358e1ab835f119a369a67fc111054e0ac402a81c9026a07ac468895c998b429c35048cd872e431a0f5c2a702220ac402a81c91c8605362a384ff0ba616d209ace4302aa04d46658cff09aa0444003814d0256087c6628051119a05a40f58d3e919b04d46658cc5022201444664cff99fe36cc0b38d6299ff05a40b18d70919b04d46a58db302ce358c26a8111000e23340658d32829b373c0b48da2826b05540a6813509ee13242eb85390cde37320a6c13502aa13242eb8d72826b05340aa8ccb022201440298d7f026a016467f8111007a34740ae8cdd1a1606fc02e91a71b55347658e8d7a829b332c0a684fb1a3905366c881550222001c8fe84c90256005c66580fd055a10dc6cb81350442179c25885670a7209ac68e82b1054e073c0a64d9782aa13246c88111000e04ac00b8ccb01fa0ac415382ad086e097c6cb8d7f029a073c2a384b10c0a179a6bfcd7f02ba368a6cbc1550992175c29c4d91999635dc0b18dc2993f0ac415381cf236d326e64d8d7b1ac6056464f46d38c9e0992300c6d30c0133ce1d08cf29ae719c48cc4d6f89fa16d26b4c5d724151e0e022802900b644b437186e1073e0e6c84d91190f06328a3fdc4d70ff5359e82a91169a87036406d80ff00aa007a386c4c700661c3488b4d2d82b2016a695c46901c9349e25a81610a3134766e1815d1b3d33fe6dd815d1b2533e6827830499af36cc1ae8daa998b33146bd81691b1933160ae81611b653306234926d2096440a65ccd1d19dd32be24680f49953008c4604135802a005c27a8134993306dc8d5917086d3132400a8017055a10dc27a836899270e5c0d54c8f949201d45664c8b899214ea644c63d07e9321606c80250fae48ac6694ad78952126c1d983ab0b092b265648323159d23d691c870e91df33bc0ca8d708e231c4467247e5887610c4214843719ce06546b647ab8a8e4602388c1951ad1000e001806486a335d46ea92211a8507ae0658d5483d3180c2f3413589920ab421b854723a612c433b86710bcd044609a8dc303d607a46778e2d197204443f287111b1a057402191710e2e1c7486182631a360d443d58037006a379c1a98d708e230c6c06c80db01fe141c00f8037006a379c6b8816324a61c441318d1b06a30d4491847e5822204d40f48cb91b8633bc0f58e2d0562036414f82a701b623bc0e78d1b037623d456b87e5034a35c40ca8d73158d2b5e6e1813503d232e408882b103d60a9c47781cf11ea33bc68d8e2d1a7e379c56b90af1b192b5e188805d007e008c07c91710e2e3854365834f00f6355247ac15502ba48246c648ef86d63852088c13503d204446ff48d381b200d49154111826a07a465c81eb1c5a33bc6e181111bce0d6c46941118222134c1cb87fb1c29234e03c8d1a8ff70dc419941e999960a7c15881e9034a04442eb84c903d6370c15381cf11de234c1bb87fb21ba14ec46884f915b2057458e48d391de370c15881eb054e073c06d80d9053e07a40d287e50dca04442eb843b086210a421b88f509be13ec27c84f711a22c7456b86c502ba234c5718ae115ba164c86548f591de370c15881eb054e073c14f81e9034a04442eb84c911ea2b5c0a788d1163a05744ae4b1d99b6364c6c380791a0d2b5e0f58dc305620a9c0e780db01b20a7c0f481a501fa04540b6801f11a220da47ac0fd01b2036c18d836d11e923be06d80d9053e0ac40f481a50fca03f408885d709920d5c47788b5063613e447ac01f022a14ea477c29f056207a40d281110bae0d5c06d80d90fca132447a87fb0a7613e4465cdcb06b6371a3fdc1110bae0a7c15881e9034a07ac6e190dd11a20a9c0e780fd01b2036c08a8837003d1b96011802919c907a60f582b1054e073c3fd86e503d6044466583ab0bae370c46588ef11a207a2477c15502ba326c29f925504ea35fa465c29f054e13ec0a7816f061d07a608888cb19961b940f583ab075a430456b85d703d22c7433d88ef06ea00ec3d54b1d853e0a9c18748ef8bae035c33d925706ea102485884f7262107a608884c91b86036406d88b511de23ac56c801f02e609e42a081e895af2b5c45a899a95af175c14f82a7061e)) (q (ReplayFast.packedGroup 6 0x4322641c15f23f12d1617392b09647115c831413f896e04fa06dc4c501b5038623180e0864313341904b1d859a4a3a3a7c04723511a3e18b874e877b0c5c1de45458d1e151235ac4690d69200e171880288770b3c21d4acd80664862563c04f24a123be26c931a91db112495c46db80621b6a474c03720ad234e01b923e91a3057c87e48cb86362c8a3e0c04d0f81232601c91f2916b00e48ad48a9a56a439418548a3888611f235ac2e90d69224e09e91569007118493847fd88da0bdc36047e588b611ea3ecc0a720711f5e2d591088fab33b4675843c8d6743c4071441ba0921adc359841b04721d323e6c4630152038a3e2c68d21ce1f0e2c691508e2b11ec87286b48dcb0bcc92c449188e60bf4360441f86f6111c20f448fa1f211f221dc60b0d4d0e7e15f9276871715fc876437385f616ac35f436d87aa1d421b4c63b23150d4617e847322121b042d3918a868b0bf48b5424589a22d3a121c245051a090a0f5c04323e105362a3814589fe16c209fc4e30cc2146a06dc209021d034e8978136815f013c057405780ae332a056c4f3009e414c8a3813680f700cc263911680af390c02b85d71c86034c03d813f00ae051406d84fb06ae132414f82a70a7605bc05640db9c86015c03d835701b607ac08840db9c86034c03d813f00ae036c0a2c3451169036e03d813f1c86015c0698345028a053409a83510bae37dc1ad8d87008645c438b86ed06ae0dcc1c38d1501b6339c0f7853f0fca05c4465414d9c0e0d6c6f7880f1c3504fe02b807b0222014c72184c909f20d5c2eb8537086210dc06d8dcd0ce20fe411a40db853e0a9c33d80ad861e035c657407b828a034c7218057026a0ac406c82a701b60d4403d831b1a860db40e4814d11a223ac00f803d00a60a9c15881c911a223a4476805b0dc61b8482986f1015a1f646cf40ad887610c4214843719ea364c86580ad1ab101ee218807b085210ec21b8e4300ae034c1a28ddf19ce05141a88135022200f402d86e321860d4c6b686e10de2414c18882b1054e345409f805d1c0e073c3ec81bb1b0e01dc0b68051114647646a8407b80ae01ec01180250fae334c9108ce086a30d1437242ad802e451203dce4300ae034c03d813f89ea151c2e882b1054e44540888015099213d400b8547096217441568437027e474c1a885e70c0a180c922913b0b050d4600a84c909ea005c2a384b10ba20e2a09fc4f50ba2151c09f811080f70e7c022813500b61b8482986e302220c4c0a28057087610c4214843706d2014438a848f092213ac67a90cb1ab2493c02e86cb00f60d4238ad12d0e2a0ddc70d471587420ddc68c439f9c86015c08881eb008a04d402d86e120a6051406984c90bae0d141b484fb21ba0cf429d816f0e290da619e8d1d11a249420f5c015002e13242a385d109ea12c429b85b108620a9c31a86c0828b015c0a283771b5d0516721805701a60d146d38029028a36ac0f58045026a044402d86e11b5e44641b48dbb2346342a1b9c5d7091a0eda1a2c373255907ae1ab835b1689051608880531a96034c06c80cb012e34ca069c007022102be279880280af07ac7078e43015e07ac088803d000e04d471c835d09ca015c069802300b644b437186e104c6426c88c87cb068a342c68c81451a42203c3e6414580a2340c2c68144868b044402883a11aba051601e812f1c86135400a8017053e10a43e08cb5068a0e7c70d8de31c42151c2e9839702890e7e0038e43101e37da1a2c12f196a139472184d5000e005c09a82ad086e12e487b832b0b7a0e1c6ec816b025608841a285e7169e39221a2c015002e0a7c2148c9f0a8e0512069c4e506ba04d472180d31906333c3e186e30dc2426c88c8345068e0e6c1cf8ceb101e1b949148ce48f87321467040578222001c72180570dca008c4078cea80af044402b84e506ba00f409a80d700b61b848299119068e0f4c3e187c51a0d1f0e1ae84e5022200f409a805b0dc244641a383d320a60a9c15881c900ae035c3e18d7b0f8b1ff48be47c3826a0d747218431054e43f458e85470ba616dc6b786c08f070e1c398c4b906551c4627987c4827f04fc2da4145813e1602057c1eb022200f409a8e4305620a9c06b913b0fae1cc402d86e30dc2430c88c8711062605140d781c9028e073c028813f0f0636cc6b88cef1a36355407b924f032a0174365848f149202bc1a347838626044401e81350fae016c37086f1223244ec27283470f06341466c8d4700ba01dc05780b111521b1a3c1c111007a04d402d86e1223213941a383130de21b8c07b87831a1633746a5805d0d9602bc03b4783897604d42728e4301a649346418ccf0f0634f2388cdff1b561f943dc8d6a828b04443888177028a00f409a87d71c8607ac398805b0dc244643e187d511a6343c464924d0b8633d23eac8931c851f0e0888177028a014401e81350fae390c0f5873100b61b8488c86e3218600546d98d7119de346c6aa9253249e01e43e08de7098a38b471a87c31c611cc6088800711de0d5c6ff835f0fa91c463eb913b03d6044400381351c86035c38888c90e6223bc3f28d15191e2b1a477c35d06b638544078de68e6304d40f587d70e22232421d84312276044401e8429086e016c37091190e62257447788d31ad923be088803d0fae016c37190c3119223bc2cb81d90f72) (q (ReplayFast.packedGroup 6 0x16c48ec52e3a0923632844c5fd0892024c84452d188c2119462852cd85764a3a35cc4610d714ae60498a20a5630b0c66d52ad81fa03fc0ba524f84de0c3a69ac29503e2493a62ccc591a6a2eb262ccc5917562e762c98b9c98b3165462c473f81561cfa947c2dd060908fe314823ea2670c4c899528d85ae0b74602526f8152033283bc45124dd1d4e050861d0b1a41da11fc2e303e6035423486b50ea6204c0be8747047e072293fc55125e549e6176927184f20c3a937c57924db18243524e0f85ee383a8f5c45121da1aa42b4857923d5499e175826d061d498e2fc820e9f4b13e42584d359f4a31ea106c5e9041934c66988d350d9d44de17a9136a4b304f483b5133809e44cc563525785e604f413692570e0e205c35a92ef0c3a1634946525784da0ba423480e30142494692886e4a08f0bac31f9046a4a70b848a7c743229d49461558892a49f097409781c0a29f0724097823c8e7f0b8c317914f10051bf637e873e8e6b134439a425584aa0722926d0491b2e0aac6c6420d820a0832923c4cf035149168369315060133761708cdca47f1ffc3b1523da5ee4a74362523985c64a5a91bc0b108c6090495080e2a467041c7bd522b85da0c3a878cc7121e23012638cc7118fe18ac6394c718c5218bc638522985ba4a5a677c5ad19dd488628085b0a2d744348b5521d859e003c9869219845e00d411652178cae3fda907c46905d2038a695c2e91a5547ee28791fb24ed4826182904f1c5947ee2f99262988f158462351f98fbe1c128f9c17d03a547c605580a7156947be2c681cca3cf129c24f8658a3c313442c1481990321ada8ecc10101fe072a769cfb71ede066c76951d3a54208f28b5c22b22d604a28dcc4d50b0546de0a081cc8d7318bc35c51358d2e44d28d6c0b90166007a8d5d1a7235301440e44d198d2a34628d3c1cf039214040a8519b859e4b026e3c45121da15a46e345eb8bd61b228ccc62b24dd0c1e15e8306a3231c0c8c6c6fb0199462e2f48089079938d617a8e349b7717a46dd51818ffe1a826cbc46905d241348248d96a2db0bdc968516b8456136411740eb81d60212670c1f519c11cb60bf872ca2cf08b426a8d3ea2b70b1493b5155902e1ae28a3c381056d451640b87070f99106e17387270835432605e90c896af0b9c5ab513b88e203b289bc471017a03b25abcdaf16ad1cb62cb872ca25f0bc41874f9788e641927b9c62b1ecf0ee4359c4630d653a662ed86009cf339e47b98f971d3139e673c816102ce3d9a896c2ab216708640d34dc78d221244884847309fa371a6f7c2df1bdd3a2674d8f9b02b23dd2109c2cd042642ca73cce7902b63a22893c4a3095216c2892c2cd0c1e15ec3534d9f8c3a02846cf51158aea17627cfc16902ba3e7a888c3bf0c6e18146a14d9b85d211a46cd92eea1fb3afc0b28e86a1e3300c3138c00a1cf3a4c74d815f1d7d43260fa825aa18b18740e850c19d3642f679280cb1ea942ce0d082b6a163057456f50af8c2208b2290c521096142b60988fa0a11b14e489284f70d7d372e2c68dcaa0af0f0c21e505588c60ba440180b11b3540e6173929498b3167c62c4fa58b2e317210bc217056d3a360fa863f04b939be94e92f70d7d39367e48fc50b7e3f1a37bc7430ded349e17d8d269c9318fc2484e3d88c22d1271cc2f920b9333e2b88cce9c6b191405e825e9c63029c1204e2d88d2440a714c6c922d937ae0fa8d7f20c21a546f54e2185ae0c1270dc0ab0c5e090a6a8c47305fa354270ac2bf0d3d383e32786c49c0f04bc0e64e038c3a1ad26ffc465142937ee15e898a9bef15d421d4def8c524b326f5c1f520c20bcc34b8cd89bcf18742c686b89bc70b3493c822a9bbf044c0d44d278b5e16b46934dd58c7e03243544dd38c1a046c1184dcf8aee06a21a8d1090b460d426e6c50d0cd1372e30e86c49b8f419404f4dbb820a08b26dbc2fb0b5e072c2828cf49b6715cc8764daf88ca49fa6d5c13d04b9206667388189b4f45bc1fd4da3a33e0fea6cfc6b51b37412c0714d978d6a496c0714d93830a364617d85ab039d363685e92ee9b0f0a8c1154d838d2e062415b4d7f859a047c306822c8837106c0e04d7b8ab205fc0cf4d758a62044c0ba41f781b207dc82e4d7387d6101a6b8c5f324cd35b64d2813112dd053e028814e9ad717a43314d6385b633e43e64d618a8e069a6acc53523f9355624a919a9aa31f8402880ec9a9f02ac7ac4d4b85560a741588d209a8f0aac14e822c952730040548a929a8707e42f346018c021b6a69fc22d045e00d40944b4d8ab22d3269ec1f90c0a43a269dc44b140d34ce31e91b89a4f0b3482e907503f212c2396d10105ca1cb2675c64d19d50e061bf8381031d348683a91e1056d2e0616c8b809a3b028409782429a37044c0bb4b8185ae2e0268cc1f9056d345624c84950cb133fe1668cfe9a23047c0d44d0f99f2440a685d04f0601341e00c80c69a0b04c47cd4d03823a06a267fc1a704260ada67ac47305fa1b12677c5af096133ae32484b099cf1d841824ce58b5a4852670c2f5056d3376058846301c5336e2ab92e299b312c431c814904b9190e0fa8b1c8c7318e432184b099af07d48f74cd3822605ea667c2cd023e332e0c281a68b4b16942d484b09973058c9274cb58d1a439a657c4e71a4d327e15f9318991f01248d34c85898e) (ReplayFast.packedGroup 6 0x6bc34985090b6e16f42e98caf1c894f9e3bb86e927594f9601493aca7c71a5c15982a90d2613fc0e485baa7c3203c0d553df9bba05c471d53dd8b8232629edc6950d26194c32a83d3046e43629ecc6271ca9436686c87d29f4b1a5c34a831b1f494f5e34b8439056a10bc2138df51bc20c6c2f153d589f205e29e9cdfd1bca387427f93c8a7a30f9c32e53cf896a16fc28b53cd9c26309e6fc835b19992da69e68b69175e075c61353cd8b86393a9e5c5e90aa21a6a9e4c6970d2a03f418c84db0961360634b86931b023724273918f21ee375c2de8144a78f38fc8c78dec815f06dc05753c5897212dc6f953c382be013c06953c1832e445a243c01107090f8624383e0a77f09d491553bd8aae3bda1a4c04d07b20d22335c66b22b1034e27380d2a7770b6c15d81f306024d3c3ab515588d20b9c880859f0e0e455212ac2ab04a94ee63f293b7a1f2388234fc2dd088a1a7a9dac59519691cb603a872ca7670b142ac8ef69a4f1a4c693530388ba111498152c1859e113c96053b1814e46448815121898e448282ec2cd20ba360c2da53afa75e404a38cc74f03de1bbc38c53af9d7a0d6c802514180464502696c0271a594eb6021914182ba016a3e9c4f322811f3e1c6802d0fa61f3a84ac03321294eae8b781c8a057401481583c71e694ea622d93092575439622e847d21ca1ad29d3cea51f6e058c7bb5121a2420cba338c66f0ce23fb284ad095065d2b4e2ad8ad2a6ff0b1c9bf830ea74b0b2c35353a3814e0b8493d473f83e61cfa9d0c1e5060d4e7e22d82bf273b0b74673c3c908f91a7e15f87e50793339c3dd43898be6112c34583b908ae43d43d787b10f2220041e4869f0d360a241c4878ea5530afc0f2855925520c1a9cdc5cb27331f7c3da5397a7260c129cac2cb1b654e4e9b0875ea7230bec35f538f89f208d29c6d0e508fd48562b49214a7170aec182538980ea4a0a9c3c45708f54afe47685fd257d4e161738714a70704940938007092a0542746c26b1d1935d613b8d74a67f0b4499f52cf88b64b42672c18d19c934ee2228d3a9b5f0b9c6d740db805e036a7d5c2b100ae154414f81aa8f8b0ba43e24f0185824b3a77bc4451989201616e88049de30b7416c82d7170929b65368ef11e0206dc77b4a6d9f5629b47ca511d858a1a7a7fcc45b08ba296a7f0d2c712fd2ade22d845d08ae2ada7ecc2db0f993a7e28384b09d3b3a741ac8e9e9d6b3f641ad8fe0823f183408f44dda23a0cd208fc11f09b93aa66768ea91ff23ad29c0c2cf0d594dfe151829904594df622d82dd21f54dee23f9379a1f20c22040c081012d402e07e93789ffb0b7465a4ca5994a369274ac059019d338606b8ce0994b32940b48dd09d173a2c74a41ed836e07b2676cced1ffa0d6c80553798202069a7fcc3591d5933b61ae835f1ff12cfe22184411721162626a858896732ce41918b3e995337f46768cb71c3232a470b44ed8996133c11641ed89da07b260ec445088230729bbd04f060d4dd615e898e8f0b1e143af537388861104501511d807244729b8c62913a144b6166912c9233110c22089189f3f0b3c98686ac8e2b116c38a4e8b9f3e4dc40af8e8aa6e33e7c751536f85ca49ea9b5c0fd26d514ce24a8532a6db11142208a26a6d703fc0b94a4f89a60cca525ca4b149d4da615f8304a6cf0af415f8990a4f7117498080e2a3a31a4c0fa91d0a23b0b3401b927a9d2b3e4c74a81611f6942be2f9911ca0d711142218c12a0b741348814fc9a0b60c227d5c1bb036a3eaa536c1bf1f91298e07e8103095e12748574a4f949e29b40ea8a6298870e7c15f906a94bb111422184411885292e52e8a4b03ae292252ec1db03c229729b2c45d05b64c0a7a8cf5126c73a5c0658f1ea6c31e5423f4d078022341a9afc4ad094619626c6d049030a0bcc6c6534f85ca03549a74dc785fa371a9aeccdd17b54d6e17287cca6af07549ab425781ae095c076535989a216129abc17f03814d5602883f6a4ff041c0f18f12826b10a493f8134a6a7041c0f18f74a6a302a48c887cca69f41343a1874d01be06f411e534da0fa1a829a5c1f31c61091e15b824703914d2626484d10cfd2a4e8f88a92a64f0b8499353478992422a99bc4d90c25319e99b8c6717c54cde2fa9336a68b09c409e91c10dc94d0e26c861884af095c15b4dd384ee374a9a0c2fd1c924bec063533d84a609ea12bc2572679491616b9244a67f15ec30486a69b8f035c34990751b8d4cf604185e503fd48de1709236a67703544a85273a0b6447a71ece3d0c4e143c9398666a4a7029c929533982c23e6a35cc2e30d714936179924ca66f17cc5ea5335a4ca4b4c35353338596493e175924e9b3f15646cf5331837e3e6a107c2bb041d4cbe15f86a0a65b06c411e45e38a06178a995c09307994ca67168629264f1c0c3a38c78a28b0b841748c049c6305fc16086ce9b3f17d434e4c7983e638c2351c2c30d45312617491452529311e179813d05d211a44498d9f04b92d86400869d040b1c8c3678205033d2d365a68c4916ca156c63c4b4d96c2155c5a64b61988e2d821c5c2d107154c96710931504854c8e16886030d514c7e16882b68a4314a4290531d89aa1602633c5f918cd4c6e1789270a4130ba49045319827a0bcc8955317827a0bcc842481985ba2062988c1f3262d476617c84a50956))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac71d85450b4104ae01c80fd0d2a1a5c258800f02560ab403c8563199a096c03c8543040200e42d0821f0c02170c69b8da91d3236fa300c8b71266058413581511b41168601c8079194a22dc2e18da48ac7150c01c800f0256080412d86970d2237a471985db0c02350410f85631c56160465283ab115d158e01c85a1194a22da281c07909aa140c2b185bf0b4317046da456380f238ac2e18db88a0701e426c854309aa12cc277825b0a0638ac28a87c72232468c68f450380f2136428185439c761984729450389b212cc03c825b1c76150c27783130a2a1f1c88c91a310ea1b242ed8d24837f13bc30e8079067a0c4c12d8039085e10d470b8de507ea12e40df84d509b2386470f85bf0a86176c33085150f921f1c3b5911901f224bc3e08d8b0d06490c6a941bf8972096c34b84390d2a10bc21386910d2610d407e84b1037e38642c087d51b620e1c01685c3065624dc496909b0c4e477a0dfc5bf0a86206c49b892d0c4e18b4714407980f20ddc71340798072133c2b182a90566073c12d807919be33dc66881bb07422e2203cc039099e158c15482b3039e333412d869708721a54150842f084e10d407e81bf035647f400780070962168426f80791b7a432c6f887d11c7d06fe0118039099e158c15482b3039e096c34b8439085e109c34884350bae1c7428191b921ba0e1c26f819100f236f46ca90cb02ba1c6203cc0791afa343402e81bf19e501e603c8d0902ba1fae0db8ad88e3b1a5c34885d70b01158e27a91c684b7096c1ab922f2799140e2eb853a89cf03e489943658cbe19846e483651be50abe2a185bf0ac5096e12d8357245e37e212dc71d06be03f412d85ed193a1a5434b831b096213fc217842708720ad42f18cc9196e00e415482af069e325c132823b1986327415982a9039632840af87ea808f170c0af80471931096e38e835f06ae136426a84b906220aa415791ff007a014c02a8c97193a32dc65f8cc71922139c9f18cc30a8606fc4688cc9029a096c28148d181f2176c11d8493119b1c7c09d471d901e1c7465d480f81fa133c7d2471d86ae00e415982a91c2e37440a68e37069e355c38e919f1b1e08ec9f18e2f1b6a072c0ae87eb836e2b5238ec14d05520abc8b782648a071a54349850327a117b634b869506363a7a2a9c6970d2216041c38c8d005a1cc2000c55300021daa01cc03902d63772284c6950d26141432940398072368225bc035245901f61af8d8b0a8a36640a68d9d027e1f243e5909b04c601f20a6c6950d2619cc0a6407d80521b6c6978035043e026c03e924b1a910dc61ac86da86cb1a543488c34807300e4666414d8a060f9c32940399bba348c9ef837120a61f1c01c835d02aa05346e2871d04c6010c8a093c506ca04fc67d4365a7be0dc482987c702aa00e41ae84e70a3216f48af865f008637143f5871d04c645041b28cfd09fa33da1b2c6970d2616c49ed8e4a829b37146ee93df06e21c7413190530f8e00e41ae8d170eea1f4c1e9804322824fac21c842f084e10d40a6836518561f521b2c65f27920cf49ef8ddd02e21a4c13481131952195c3308509197a40d20a6d3df1bba05548af84b71c3e32a4615403986e2414c3e393df02aa00e41b28db109ce1a4c6f2835f21ee463c9f585bd1c3a37f40a68e1886fb12e41af918486cb17b4917837d06ca36b22f6c8cd1bf90df6917835706ca4fac702403986e2414c3e393df09ce37740b8815501fa15141be83190072136c9e485ed18562344407827704e624c468985c50a2e2da49f184fd1c1619847064b698b8a0acc15481cb0bb22da40db89a69a271a5c1598439056a10bc15484271c8238149f185e3039638fc2ec90350b8606dc3308bae86fb37742a2837120a61f1c38e826300864f7c273837d06ae0dac6d6914119d10df69e281551bf20d7c28d865f24450dc602193df1bba05c40aa837106ae0d7c1ae837d0a8a37d408c811b04ee044c1398dc11b5237848b88d129b8317b48638319008607ac0d7869301fa203c498917116d20ebc2db4b698d2e10e415a842f084e391c70485d90bc62da43308e4a9263139c07c869708720ad421784271b5a36fc6dc85e327c637046de85d90bb619842df93cf0a8624c48214df59bea30ac6d44df5a2e230ac6f08d13a7c637c2615c8b511a300e415982a127c117b625a84b71c82233470545458d2a1a441108679266d0df66d8917127a50dc66ee8d231bba4f7c1b88dc506fa1f2c13193e527be0dc46e288d11a250df69e28155008645c42738139046e07ac0d793eb0a32146c2de865f0a8a04fc2f68029062207ac0ef81b102aa010c8b884e7027203e49d686e304c6426c398837d230917b634a86931bea41fc6f845458d2616dc723437d8d221a4c2fc85f30bda1e9c1be8545102237bc615827317cd348e34a869104424d0a1b8c3711b89345e26d86950d22088430c4ca9844233ea61ac221266d0dc60aa804322e24f7c46893c91a4613fc68b93c902aa4f7c27388d1008645c49f487c70f96098c8a08d2309fa13fc88c813903d606bc6ee817105660a8434987d30b6e174c654837119fa06ac315862f116a09dc61a53e982aa010c8b893c900724f7c6ee817127d64fa427e8e3f101e38729f4d3eb008645c49e493ed09fe4fa29f6d3c90a12233471f53eb8b8a32ba9f4d3c903d6) (ReplayFast.packedGroup 6 0xc6c00e8017063e031c42383f50656187444682e30e290fe687180cc86fb389c711831d063e122c242843c86e30b2498d4365858e4efa196c1df21a10cae18d831f19110ca60ee906e855b1a4c236906484b719dc309424b849644c210fc5470a92073a0f7c495093e16120f5c09312d504ee25d851881f3017464740d3858a156422286a080fb06649ee4079898a065447a920480ab01545888c770a2230c202ac055161e143457740558a1e144c6174039a13a113c07a402d80660cb2000c0390002232491d82b30542324a001c04302ba4f72000c0011c26000c4078e3a800737e466680011c2600b400184b500f2393c34b869309fe16ec2d881af0b7a0154156825b00fa010c0694079805a389c1b5812b1bad00b66e2802d09c2000c2df84b504b601e465581690a321f1c82980f91b0a01546e440f9836e07aa02ac039085e10d4283919f00aa2f0412890b721520dac1fc4079800612d412d87cf00f2323412d84b50f9e15440b4918f0f92426c12d803905660a840d588ef19f61b6c66a821f24b901e6001825b096a1f3c671402d800612d4000825b1bc21f3c6744003800201e46f08e05196233a4016813b1c0236b412d86970d2605a4001918f1c12174c07c81ef070e36243988767275907be2e99220800733a4016825b0f921f2c84d86ed04c60ca402d8191000504ee6d684d504b61c742eb8cb1027636241d590dc82771a5c349815d00864eb4370905322e21cdc704407984b61a5c34a80fd0636203c03c8de91c56135467885ed096236d40168d8f09be13fc71781b719760574021920d275901e618d86970d2a03f403c84ff09621354722412ba2de4f8a03cc0fd025616842f684d500f104ae0f7813b1b8a1a5c348832b1c7e46e41d7812a8657096c8c787c921360ca412d80391c320dac4b2432984b600e4973812b00421e0a0f7c00104b603f46f68df11b5213542f693d71b0a0d9428e8043195504ee18d825b0d2e10e415a842f084e03f409d8dc5278e463c26a85ed0bc636047258d23027e391a09dcdc50f8e414c18d869708720ad4217842701fa04ec71f84d50bda178c6ca8e4b2132356c1a78e1c82771f2484d84b904b600e42e1813b15e20dac70c84d501f2154c1c38029065504ee3e3905302760c6c1598695054203f428392bd035504ee6d081b703d63332095c6970d22162207cc6970d224c7203cccbf02d236e2000cddd1c4e151472980011caa389c03c825b007219cc095824f03de363c07c8d410a0612549ed8329197503e66f484c3049e363c02784f301f20c4c3488693078e1b6c3b2905322320df43e9914309fa0f4c7178657046e04ec2cf859b18da17ac63741ef8ce6093c0f78da0849f1a54349850504a219520f7c5bd025e15149e284e50ce6096c349824f0a2a1f4c1e98657046e158c8be815f1a6e36a41b8909b0f9207ba095ce270ce601e412d86970d2a1a4c127812b09ca17fc329865507a60fac11b82510c02013c25b87d30b661ddc0d788cc8c0336146978d490db601348ba45ff8a0a368427e85051c4e151412d80790ce6093c0958693096e08dc32b83d30a2a1f4a25bce270a8a158c027825b096e43fc28ac5150ee1158e28a8716896f013c7138545278a139412d813b096e07bc3e48515a136158a25bc5971c9d04ae3498de91a821b6c1e3876520a644641be84df0a0a13f46c78e2f009e1f4c8a183d30256195a1bec6950d26194c32a83d304a21f4c6c7424f8ce601e412d80390a06087c24a827d04a2093c65d8d8f27b60ca60ae8db4849f33346d0816127b507be2d08518825708dc09d859f0b2e31aa000c079067a00041bc8ddd025616f4277807904b615146fc81ef1976331c25c86610a2a1f243e3909b22320dc43e08c95096e325a0f7cddd0f4204ac6ee8df900f238ec01480450a8a13bc12d84b9049e1f243e5909b04c6016c12d816903de1b6c6df41ef82d234da000cddd025616f4277807904b607bc2a280011bd20d949e285150f8e44641948caa80031514277825b0c0218b425c8001096e0df4663824f0f8e44642ff424f8b7a096c28a851902d2093a2ffc4ef06510df625c85bd09de19841e385150f8e446464a832999460f4c91340018c5a12e42de860100721514277831304b600042818329198e325433091db0db50ca63419184800312e412d8039092a13549218001198e39046cc9185211e32ba000c4b90bb6198428a87c921361f8c1be832d065217fc0008cbe8c5b01e4300854509de096c7198cbb0c5a1a0e3b2911919460f4c1da84048c5b096c36d84b71a811806217861d086a0cf41ff9226849f19846df41ef8c3a01e419e825b007210bc21a8e1707ea32dc1278d5307b207bc576424f9bca04ac2de80791c2e377465b825b007207bc217833d0c3a10d41fa84ef0d2643dc57b8aed0f8e18bc829917d15ca093c6c541ef82d236c2095c12b00f2096c34b86931c76393c6fc84b903de39146e285c50b6e16c40d78501278636822d0cccd055b05846d041ef8972096c34b869109aa16048dc8d01070e0644016832b0ed206fe37781ef1a5104ae0df812b0b863712095c12b092a06fc71382ad09de01e412d80390a864f1428a87c91bba426c28185639ca637e41b88d448a0700d490f42ad8a8a37720dfc0791c7504ae03c86970d2a03f40df85030962)) (q (ReplayFast.packedGroup 6 0x208642f859310f5203e17b86c28b43164c814449b901e126c0798873088a110c42c85a1110d203e079887301de203c077882101e621cc23e87af209a126c0079151123920de23990f28f9f0bac3e7482f84ce434a413c45b168914f617393b48a730bc456c44bf9df24cc47e844ad85da4212251c53102f1126e0798873095a1cdc29c83b3075e2464251849b105e217c44d888d10b211e43d787b1209a2004077882122064404423883724ae209c02c92c7110e4ccc440853d1ce512b60798873001e23d443580c30ed220bc42a847f07562b5c3d884ad100212fc44382cb213a1084879486b81de03cc43988f5111a208422d847d0f5e412443d92b510bd1f3e13392128f8f0ba43e646bf84f24b12358c445223918b616592708b8f0bc435f4589911a36bc41b453988b6162225fc6a1058a20ba213c4bf0f9d069e15981a686db3da47b7815d1cf5003e0078873063b12341be400f801e109c2c68919063a3ff41b6431d884e2464007858d06390db62138919001e116c2c68cb508fa0ba429c836d226e225a2cdcd0b1fb1003e00787371119162622c89228a730b74171890686db1a342c687af0f6241243c386b70d620a4416e890b121e24341bd836d07451456163862c863b0c7465a44a988b61ac2229c2e31969109e1d7800e87333aac2298eb2863b0ba42cd429fa69a4bba056c34d0d81003e254800f224e14e40568399089e171c14f909c815b162425480ad001e1634439882f08fe1eec3b087b11002109c3e3831d0632213c84985148f8f213c43d882111be198616d93a08b633fd47f886611fed1626056800f224e1634078887308fe1ec440087c70b1211444438427884e21ea2c4c84f105e145643d84ad0a0707942a944a9801e12a424d85830aa2449c281887300ae171a281d127001e140c3e380ad23a9114e1ac8ebe815b114c0798873224e030c007853910e602b4283c3ab0815114e89380f310e6030c00786930a72108420585070756114a283d12701e621cc061800f0a060bc421086c10c3a23d407793a50bd2203c23c87b30db2198c44045038952126c56a8584895b21ec2ad885887331a4c23684890952126c2c1831d063241941cc84ad1c85114e254849b0b06114c28a84ad8a0624d446f855b123d02b6254849b0b0a4bcc2c4401d815a1c2c03d400fa24e16c443980c30a7212a4251800f05fa16d40c28345039212441f5825926bd003e43d85b10a0e12a4251886b0b6a21cc1d5880f123211e43d888011266449c34984a9094616d417d82d1030a0adc24d8017001e072400e91f7034900760c2801d095a1b9483481fe926712a424d8581212224cc427486b8b62449c43980c3081614e22e3c44f055916c624685388aa74e6c23f41a78002069a29cc4a9094616c429c837d10e612d400b86930aa6171c088885520ca0eac237886b110d171e1be88730aa614e425a843f109e215442f845908fa1ec440083ab126621ea2a9c37d10e612d42c6887b10aa217c1d58b4b12322164285830b0f6a1f7c2e385510ab620bc16885528a7312d429c83ab10a9154e25484a30aa514e629c849b0952160443d888710b2155c813453981de449c165837d10e6030c48c837d10e612d4251849b10aa20845a585392746499c4234ad985960c3a56ac4510b0524de9a083448187030c17e8473003a005c9a080ec9267221c42c82bf19b524c615f90fa90cb0aec710483f888a4e8a061d1d505e224b4178801d002e4bec0618921101e2084423883f0fc62192497c2f1125b0b1c3ea492185e218fc137825f0536493a435c87b109e21ac42c82bf08ae4ef248ec85f220220da47ac44110c923be337849091c70ecc20248d985fe03d2468d3011fb1233e054927a8ed30d5c3b448cd88f60f2615f83c88f8f035c3e348b790aa11d43b4473788ea0ecc39b876910a91cde1d98475113612d439b8404915f0bf497d489b8766215243acd730689206e93e87b0901f116422e889a8fc7024c9d847d584ea0c3a25cc26709711f466c3830e8f8f1a4c7cb47c185a215d435347a185a24a1a3c1c05901a11da620584b48e6f4bec17e87368ecf034437d875b060917ae2f58eb51d451cde18d801d002e0c7c883846f0c7a03041ff47319fb202a48c8471d8c3a484a38cc57525e51b2694c86688d070aec6b1462d84ce4792300c2bf1ac517fe09482308bdb182c117c2cf045d17ae74e835d06be3f5a2f1c1f30c5648da2d0c31d063215fc849459b81de20822c4c859110e20bc26192c68ac70afc7104553a0e616d22a2c2e71969147617b8e8c8a33427435282cf0c2d145672190648a23248496388e28a0f005c08845038a0624742b088d88a07155c2ac88ce89df05940ab8fa687ef11ac1fb44e185da44aa262c4c1278101ee0cb807a89874d84404434989de0d2225cc2c7225d12de0199120896b0c6418d93ae8657211c00e8017018e030407492fb111a0b8c22d80a1087e0cac20184b5196a11ec4328855110e16343d787b10f66114482487810df6216442f8e9506460dec91c8827071e21ec2a885310bb112d6423801d002e031c06080e925f62234171845b014210fc0078403196a11ec886886510aa16343d787b10f66412440086fb10be23b474a8daf107e209c41b82772156073c41782ab053a4a2c88e442781a620ba195c43f0842) (ReplayFast.packedGroup 6 0x61485584b5839241cc25a81a48dcf11bc35e46cda322038a356c2cf0d511aae82691008cf711b422786c10c221b0a329d3892201068e0548f6682731e4c3814043804e05640218d67027106860d081a3056d13de27b85e5029913ce27993e7194518e6354842108521b0483a83688c4706640344375893e09ac0fa84a1092a0dd2310c2d126464cfc84e856b0299184627e909d0a8e027a2d2c63f0ff9162e1dc845707b5150e32c91d10ca5148626b86ac801f003c7cf451b801e46b228bc00f23d514260078cee89d7003c69344bb801e3482258c00f1a950d460078350886b003c6f5442f801e33aa1b4c00f06d10ff60078b4e848b003c1224375801e33621a7c00f0b490c8600786388607003c98942af801e4c3a154c00f2619098e00783fc849f003c8a4424d801e44e20dfc00f0d55027e007809e829b003c258401f801e007a09fc2c70fa104ee237863d0d7904de222845b198904360eb831a8217112495f40f78ffe444a057c7611c4101f60218d2c809b448c1814045911e22540ea8890805f00046be8d6502b23282016c02d005e2e9c2c98ba8805f167c2cb8c74805b315c5cd859518a500763b48e271bba00bc70980451c7600740b78da109e600b200ec0451c7637740178e13003a309c19084fb1b42013c19084f51c9e35a46e28e4500fa3402016c02f1c26013c00e80451c7637740008d790d2633346138dc5004e13348bd8d451a020654016870b20a604dc8b881af1c9e17542db402d800235e434a869101b6042c729820104b500760228e3b1bba1a4c02683d3021a00746d0816f0a122bdc9ec8af2803b003c6ee802f1c26011471d804d021a1a5c34a8693015e393c27a802d1b8a007425880f71229043633d8e2681ef0f4c34a86930ca64f64489401d89ea00046bc8697099a13242948df9003a3912016c00f008a38ec0578e4f09ea01341e9802f1c2637740008d790d2e1a543488693115a2bd457b91690962394c25984cd1bf200b438b917d046e18bc32e8e54815f02bc2c6812f05660aa46e281cb0fd502be007858d025e011471d802f1c261a5c159869505521a4c6e281cb036e02bc4758b8d0b2614845c5404d808a38ec0178e131bba043407b8e4f09d601343bb871f0276368402791711b8904ee2178435027501363e983471b42013486d8d5e81ef003c08680451c7600bc7098ddd000235e434b8695085e1a4421a84f501ee22b457a91690962394c25984cd1bf200b43b887d31b4204ee86d83ff0ce2093a016c0332136430c01685fd021d03de00080f71af104360228e3b005e384c6ee80011af22bb407bc16f1b4233346e287d3004e4f9a022ce27199a37740228673049e3684086802f1c2613940008d79004e0d749ed849509fa393c07b9207194503de0008d790d2e1a443b8877521861f2c3dc813b032216f42df85831c8901160178e13199a0d740008d79004e395408684e50976142c18980f70d221a4c09f8da1008a457c32f8543037e08dc0a6917d21b2391438b871f0c4e18848618493186e15543dc41bf805e384c1ae80011af2009c27284bb0d2606fc131862b049a328c88d911684c743643138bee849b064428585430cbe0d740008d79004e139425d831301ee1a44315862319461dc43ba90c30ed61f2c08785550276080472285bd0e6906fe3488693186e18a45f6414d8d2a1a442688610827f00bc7098dc5001e0d7427280011af212ec2858695008a457c09d85430b86171472782451c8901161ae80011af2011401386e6821b00046bc81651b8900be3b48e27027e00bc71d836f22f6357c6a280cb199900be6ee8e27027e00046bc84bb021a351401790c30f921c3c3a0814d1caa04ac727824d037e3402126c4e3000235e425d850b0d2e1a443fd85430a2e4f3c2de91cb1c8906fe0008d7909760e1c1cb8e4503360aba086c0011af204fc71388d309a61b3472283871a0200ac0cd810d037e1c3a017c0011af200bc34a8691021e036c1008e530cf2093209fce27029a39546ee8df9104233341ba8e3b027e0d3c6af413f827e00046bc8033249504fe27180011af2131c01986910dc6098c86187cb021e04fc28d82011ca6197c2c54375800235e427c836f0cf6357c1ba8dc5008239140cb870c904337e44108e3b06be3332410ce27244a37720a6cddd029a389a3b4cdc5000235e40b18ccc8e6f3eac83046bb8d76194a2c4c2ab053a08aa288c1eb12bd12d600784d5169d126e00591608913262c2ad8a3489070784184432b9b5e412c880431f8c4e4aea18ec61d16450c6e16e845b088a24c2061c2f92155005e22288cc801f217c06183b310aa003c34880170222030c1d9831d096a101424d876901ea11c48329137075e21cc22c891908f221643d790490e6e0c6c18f888d2576187419583fe801f221c18e887301861cdc22c83af123211e43d8885910021ebc82482bf0d4215442418589001e41cc14c90aa890721cc39b891908b211e43d88801057e1eec3b0928f0a210df616e936886330b9c156c59f1969030e007882101860df42448483055a0a9c36140c390e62084061849b001e0c6c18c80f519ea187423f87b30db222dc43a83790a16199c4404821863a126c410884e90f70be40e7486b857a0c12410c87311ea208242cc49b109d208644682dd104232d2423c46d0d79))) (q (q (ReplayFast.packedGroup 6 0x2256441886f088a0c24415c75f0f2a229a309c613105521d622e87ca8d63425c9c3461383c205644114207840e0a34844449d88ba440a0cdc4451c2905660ac887510f905660ac85e926d600bc24e84af0cbe066c30982690d62212c2f4936705b60c143ab8759209a200441588431106440c206911c8d63212c9b3881d01e220ac4218e210eb2200444186b110dd21463158662809b035c02646d3814e3dca0cdc8950da61a4432f815926d600bc0cd8269043a00e42a8805720ea006c00a80c110a20bec40e882b108620cc05381d71ea922068f792ee90b723144488cc111c1214640e884319822222369c02f1096035c32f815926d600bc369804d05fa11cc10e86c104f6094c07647d59d7a3d7c0658f348da722344284193857a20aa0acc159032603c4437419383261b4c167810301fa1f5411946d3912a056444686d290a320ac419888903ae0c243ab90491b5e216a369c88108fe1eec3b0830505b220ca169c2f501fe040c05e86d28327056406b887526d600bc428827b05a60bd40c9907490a30564446889526d609a44289367060a1d7c3ca8883088a229e23d845910b522967928fd304123dd244fc5ab0395056640e887502b221f244ec45d1137111423d4159912a056416d800d0036040c07e809704660b3c44bc8611886220a0acc895110203fc07e93210eb61b640bb850b0cd2056441d4895805e212a447c61d0ccd21d601788751095223607f810105f2072243ac87526d609dc0d8802f01e9220615d82bd118521d6415936b111a09dc0d8827101fe03f443a888110dd223600a801b126d220615e91d91de20c143ab9049106621dc413888890eb14c40bb441b8d1a05fc2ca841a8d133c3c7ae82091e81096e2a88c9e836f198c94c8308809b1a4c17e9074808b117416293bc805f00bc175825b008a0a6413a804d0d110116344825b005e0bb417582f105de129400a801b095e195402288e1113e23f40db80c101fe22041398895117906de0ea88bd04e64daa022c4af005e0bc417584a50caa1a2412d82ed05de0b5407f8015003621d413980c1111a0114234888f114a22e431480a71e9606d40db92da911f03fc07e888f0c52029c7a181571e95223e46d81d511ed223607f888d111e18a444e88f7112b04c40538f44911f03fc7cc8f530262029c44a488d911e22e431480a71ea522067dc8f4f04763e4a43ac25b01fa00bc14c810310e91a2612d802f05d60a6408180fd118a1a24455827310eb08ac3eac00d0036025a344c2eb05da239c0ea80ff01fa3a221b6c59f00ea4b72186c58d097e06ec0db8ef284b700bc17682eb05e20bbc16a882b111220ec40e8843106607cc06a868d1c621c0471641598bf22182017c15904b600bc0c9c49d095e1a4430988811ca500be0ac830d04f2064c01788a08327056412d81b1061a09e4137802f0d121a4434980fd114e22ec45e88b311560b0c22281f305c6321c6bc8dc50326065c3a69180861b0564150830e84b7056415087d502b20a84348825b04e6298a12dc15905421a44531815904b60564017c0ff01fa00bc6d081571af100be07f802e84b7099c45c88ab095e1a4c2528655117a18a472a41598202005408181590596044415b419b893a12bc30b415990ea096c186936b058e0564450888d118505669b5882302b203fc07e819b06d9056607f80fd02b2065c1b6415981fe03f47688e5702b23b322a7ce8702ba3db212dc875093a03fc08084af020603f415b830f1936225c411817704e6096c07e8dc31aee39440cb854e912f09e44114881910224e448285f91255220644089010be6240a43ac05710ea41d20afcf6b02be3e12443cf771f6e065476b4875858e21d4443888d861a03fc07e836d020e20aa443c0fd01fe230c74480ff020207540e488e4910317d42fe892690eb03fc07e8823061a05ca439c8830ab220aa428c2d705b2239a405c62f20b11cc616d82dd113d0cee16e8207901623b20d8c1b1040e21820d8c861093a12bc0d886190036003404a883b110617f479d41b18362100443080f301e2081c433884b0e622072103c093107506c600d800d012a20ec43084a5093a003400a80931e5206c41d683b10cee0cec42890b719da39a20d8c44f0956127435292a7076a0eb42c2404d90be20ec00d800d10be02546ec804d109606c46ee9074836307cc07f8015003603f416a82ef05da0bc4060881d1066222406a80a71c5a1a347868f471e7e1c0410386cf03623d3a026c01b001a217c04a8dd901fe040400a81031bba0adc026888905fa0bec060881d1066029c7a38d4d02624eec41181df255a14c443b404d8576482440e82d7057607cc07f82f905fa20cc444868d10c2024c69c8f1b1dd206f40da804c9017202c3b0938a90bf003400d810301fa025c11548598eae10348824855891e0c222a7c8db118617d446e442d88ba11a42338c5c884b159421286c3084210b484e829d0a9d109614c82a5213a10942a7484f885e435a410c64b0dcd1fee2d586c48fd704f486947d39f561f4a1fec1cf07fa07223e9c2c7030a0bb468c84b522a11f460fa87370d2a00040d3824504591f2e67c80e28f93063490a47b98c7616bc9c84793a09e44023bac1d7223d1da630886c08e83115c87a47358c96191c0a6471f857e4aaa387c58d0b8d12d60c284b48e1b) (ReplayFast.packedGroup 6 0x10343468315062e202423480d50f1e1dfc20b881125de1da43ab83088a2f118c32a90ef1fb11036445880906260c5420681df03ce079441a8825105a0bec0c2885d08ce42ac372858d108a0e8c40a9102881b20241c3844b05b6145c20688848a2f11b41d8885306220c4c227851706c2143443f919b22da100441e884510de21a228bc2db0ef21df482687610f9a21a488390371089039603a80e48897112c42b873107620c443aa851711091d5606a83b106220c5c189831510a6218c44584470d1a1e343c788170ef21dfc977838f0b7e0d8228bc51720090d3e17d834e8897112c15f8311062a215c66d85570ea92026078881e8f1702ac44a4789850a46621d2c1f51c690396189831508ce0e94072476986220c542e0838e8e6b48a42c987888e63119c42e444b8896215a33dc311062e17cc2249129073d196e17b834e8cab0c5c18980a907b50f46163913c879f0f3c20783d08c430b3c3058dd489df033492d8662808708ec021415f89de057a308c5e91002066a2fdc1e7061116ce2d9900706b640522d9c35f06ba3fea2a7d04d209221d2117c1f5045d105e18a83170ea1042e476810b1012105c3ca90f48a83319c5f08c650bfa31f228dc5d70a81145e227845f0a2e49b41994517889e117c84e86a505320b3c26b865b2491003617882cb08a20032284c75f0f2a116c44d440d8aae2312006c00d081912be0068768895700343c544a5801a216a21ac00d10c110be006884e86eb003439a4369801a18421a8c00d0c410d3e006867a864300341ba400f801a003a181c00d0a350abe0068516855300342844263801a0d420dfc00d0869064e006842e82b300341b4414d801a0d3a081c00d06410406006830281ff003415740fd801a0aa2074c00d04c5027e00681be809b003404f404b801a053200fc00d003d006e025917e801b003407f80fd1d12003407f801b02ae00be0b18e928037003407f80fd0a9d00560ae8e86801b00bc00687310326208c0ac84ab094a0404257810301ea035c4468015103a0b4443b804d05ea03a42d98655107500360c98fbb104604040ac9069005e03f40d282d10bf6003400d809501fe05dc0c980fd0cee2292398c0fd0202208c0ac873101e600520c9c82302b206440c9402f820203f48ce802e91b71e4c86847dd8ab21f72143c59700ea0a1c9b248d7a206413c81b47dd888a1f72437c2bb10dd235615384310d85130602e84c10edd234e02e876e919b0b5c95448c79fe23e840ad8f7a918b112c38f48c3888a429c47648bf859a474245ec117199507ee94e92f70d79021e0fd808691771a0433886869173132c26486a4916f088490148598016001c06347d1858a07947e486a08e1b0b6c9d0885925511a5e179818503921c3434b8fab056e42ac3e888b30dca25d4164896312be081c4b5469785e61a5434990ab0d2e06140e4824d034e15c4840470d85e60a6c0fe870c91670b4434882f3030a3eac86a870c8fa30b343e848ad9e52032c75048ab8afe41c492081a8834300040d046d385c21b4a18fc45b063d229e06b8e3884ab0a8c12a472d83b21cb243ec1d910f913de08184f6914317449a3482f859248aa3fdc2fb0ff519ae175882e8567132c33542a1854a0aca0d3c2a1034d08161608204848f0bcc123489f851a34d226eca4f09b9225e1608d9e912b0aec922489185764c42444c2e12651220e006921c84270004109487d858a35ea21ac26b086900ae0158cb890e70b8463c44b184de411a159c2b30961218623790e10f921cd242dc46f0e6a1b023c5c46f0ed30b2c178840c8e5f07f42f3440d8ed243ca1d3c2f125f50a1e16c840d08220e9c397878b050e1ef2355c6ab0f5d212e168857f0355207616888608327064c08080fd233a2072419c30d1e0e06d47d8481d8326207480582d1002b0054425481d903a064c425885b10e620ca43bc691263d216e2ba8014903b20740c980ff09c2212a40ec193020203f400a873185a206922f7c2fb056d064e01788c702b222840f381db11ae22fc446802f118e17bc39888e1112203fc080819311b6216c17981c8832721dc46a846901fe040c0c992090f9623140508645103921de0c98d6290eb34ac0dd92ee8edf00ac3b7911690e7077c43b486f85b6342c66e486783be16e497848618aea402a421c26b045917be07f81010bdd20ee07f8f9b1eaa3f5425f823b11cd20ae1e19260903b0bcc13247eb8b2a366a2fdc01511fd17be17d889e892717ec2f784928c270bd486442d3846619e411541b184d21faa00ac1b111120b7400a41b18362219c30982d310860b5c00ac015112e21f2309c01510fa207416d88968363220c15f81b11ac620720d8c0f111060afc43784450362219c6b19387103a1eec3b0830505b2223441941b1910621bc34f8889057e03fc08181b110860b4c17b864f103a099416d80a110e906c6441886f088a20ac2b14015910606c443b83b510de005444482dd088a0afc08080fd0fca0c6c09b87bb0c2615443b09045271620ea00ac0150036217c40e82fd09224d0472492fb1086219c0558f590ce63d7a42fc2ff23d1096e15f93208363220c12d81b110be0c243ac8801112a21cc997844910c1225608080fd20cd217e0f3861310460b3413b885e84b7220c07e886f112a077c3098833111a207416d825b0351)) (q (ReplayFast.packedGroup 6 0x17b490c910c94c7458c88644dd91d610ea26bc33309ae137249cc2dd05b22e8a007c451001d24de84b830a926b0aa421a493388de45b248ac44113c50efe1688423077e1aa448a909c9263133c29b492b8b3e2782494d0131d7a0d748104927857620ea492c189035517be34981850bdd248e27884c70085247e0d481ab02d6452a2b3c2fd0ace15c4252491d83b60c220ffc1ff094205421d2c26b0749246e21192008afb09a4909426583ea09922b6c57d0ada012a2d9c2330cda08aa10bc67d04461a12000c001042d0e0e02f930507061e12085c09302150e662d98398923300641e09260922b15ec30b4913826208f2488c44508b2165c23b939920dd243e2d58d32805f00bc7b6490d83260dca04dc013000e026a485cd970f5d24260658f2a920f17e4334463ba09a0aec82840838106072231ac2d121410d860498360884b16ac21292f908420dcc31d8635120603fc9364905a67e0562481c1592721240615d89ba91fb4cfc88488fd092123fe99f835126460aa431d939091fb18d415448f78126033247ac59722b923ce2218a0491d715ec2b5804a91cf101c7e5464384e2182c321420f8bf2024c10748e5a10607fa43fc87f1345238624c91c491bf28b406989888a87150c155905c9163117445848dd8da21e9a462ca2f26e228ca458c459154922961668542913314c433f470d814e1c32232c4651031223634a90d491171b5407248858f521e9243fca331b5e284a249c193092103960728492800b039400246d581ca1b52363c0e50d8d1e9e07287a68ed703943b547a581ca1e92368c0e50da11b2e07286ca90f3061c18148758592493a351d10317ed17f622485fd0d4521c688189d090d3123475e47dd891a40120fbccd31a3609a46a840c783ee418406347bf858a1f722a1cd190a85155616193bc897b039416287af0f62412440092ef0d6a447435085db09d212f42aa87be90c7119c628481b888a206c44e45cf8a1e173a3fcc50f0ff24ba2430d0491c05217693b907d24d5216e38087030d9e1d1c996481588ce205242bc13103b63e4a40ac59700ea440440a928890a7116c1bd910100ea167c941484fa64e440a426c2dd03be40fc5a2483583be4dea041c0831069211616e82bd1b5e075c81f45098a120cb241ed277212e43d241dc1df05b243ea41ac051018d20b627e8691230635bc82e843b03ea479a412c59f1ff9208e2c98ffc850f077c143482185ca01d4981481f85b6075c9bb9100903b182c9bf480983ea09a46234105820a08423fac50d09011f4632787ce8f470b441c58333149e135c353478d83260322397c56f27490d561aa834483fb19fc293872f009507a631f916d085607a406486150b4e168c07f926d009507a60fe81e88bcf1a448cd843b059e182c21184210ade159431c81590546179c35e85a701fd1e16320863700951dfe0f791828efb0b2c35446c585ee19243624779877e350a3aac5a30849070e2cb82e503851cd6238810101d91ac60c4818724c119561ba84a50dce0bec27f85b4895f15643e84417a1f2158a1e7d38d25690d8615d85f9079e0c1218bc5a710410c5622c87b686274b1c0eb92728623169c09d40e586c221c439a836110e2039422d868d062e0c54189831101de2132189c36110e2039422d84168623195440f40e5862221a41b08871062e0c4c18a888b08de1ac440f80d508ba039442682f1095e1b048f18e1107ce3892257c36110e210fc22284af1109039644586b1103e0c44434846f01ca21e497c883510ba0d84438807526ca1cd6220886281cb222c358881f06c221c422e8313062a2174072847f106a1ebc3dd82fb0f0e1d841d186610b1a42ac41646b1862221a41b0887108fe21743d7878705fa11bc1b0887106260c5422c83a30b1a1b0a33dc49107d60fcc809465581aa478a188c31110c5105e18b831508f6105c3d7828b05121e3a2b9c4450d621d8a20bc317062a339c148829323c50f6e0f28308879711cc00643678cf21aa2188c31106c221c2188c41708c20c44220857306ce0f2c6534367882e15cc220846107a60d841b38405079632ca1b3c4170ae61104230831306ce0f2e23d8311062e0c4c3d787b10f321e441ed80cb07950d9e6568367196508be135822e8ae71104230868d062e0c548f14417882e0d8418b831310e2222c40f84570e821ebc3cc83db089b02841a2444b8262090a206c0930819105e1b08317062a035423180a90caa1e7c3cd870901c60a4c3d1844110e1039617280e486c30d84079884c879f1e141e7440d8bf20f3a1b0c75501e2207c42e840d08960c4c18a8467082e21e439a850d06c2222c3bc877b0f0e1fd41d186670b1a1df220bc417089a0c44431867b1b6615cc16786a5107a17a404983cf27621e5c4228761220e4b34445467b8896218c33d888486c30c44189850d06c11df630e8846881b103442b47318afe377a225c87f01e21cc420683ad076a112c48d473188021cc23b4c01d08791cd62328313062a1cd2225c40d089622623aac3b110a5103620683b510f11cc620b881e8a2f0ccc52784d70d49105e28b8868881b103420b84470eaa20241d883110626244428b8925080224a4660850d12120d843bc877d209a41243b0920f25de1ad497885fb0142163430e873111e51d561c3844b10111cc692c88b0882f) (q (ReplayFast.packedGroup 6 0x43cc27e83a705961a441d981d12306125c2a693a50c2e0adc10c821b042a04fa647c8eb1ad64e92412c0ef02351a7e506869f141d18de168863683ff001c0ff422588862092000c2250001207613a881c991b11649d943d185d60f42644c2bd22e5146e264851a90170b8c40546bb89fa1aea56ac2bb15a906c617981b086430bcc19047cb85b61f2a405c0ab1015234623188d0990f0af46734bf985ae27525f8c44117212e5e3aa8b9697830b6c6734b99954e4e8c5fc4b97859e2e3c07e84230d4e15bc07f83751a852e5615f8a0c97230aec6734b8f859e03f43544b798aae4cba5b8c2bb10312c664bb89930c86276a277c5890bd202242774ad7a202256246ec40d064f0c9c19288dc89c70b042fc8093081a198c334821101a24ba401983250646138c1f24885a20e2fc23f8c7bb0ec21fc2319c8850c65159e892837486fb09a408990d302862f0208dc11b23a90c1e4f689ef08b625fc3db89de82370df4183811b0ace2e6456b8b8f08b211f43d887bb10021d842b18b7917220e7c0858b97074a2dc22b3c37d060e046c2b384591401159e52e82d908fa1eec3b0936914190df608d830706f912964d592c712f10df62528567133e110c22c847d0f761d844d5837d1359159e16c8b9505b2110c4128b19148d12962528c6b133e110c22c847d0f761d8489b856698d74d9c632c2d9272d1296252899f05b22e5650d8b19857e4e5a2bec57d147e2b6e2b189d48afb077c196903713b11296221845908fa44dc3dd8761094a159e4d58563132d1296221845908fa1eec3b082d927164dec48e81df060a0afc4e18975147e159c6ef4307894a046c183899d1402283c2cf93731ff90c1e252811b0afa110c183899f08b211f43dd876112f226b449cc2bd251d0c1e2218307130a287415e81d726f90c1e16c844308b2209423e87bb0ec2264c0eb83068afb110c252811b15b624e44cf8b17143a116c9d4847d0c3a1eec3b0938b136e37dc50c937b2616076c4e6896905ea02f42be4b17942e14f450e4adb8886129408d845908fa1eec3b08adb162e2c646fb89ad259a265258cc9a9135a4c2c89b8996962f15d4221845908fa1eec3b0882505b24e2c4e2937b03b6377c4bb4adb8886116423e87af20922b6c4d3922913592b6e221882526f6077c52044a595b60bf4457811b08ea2e5458b8755220e12942b78c6d04f6314c7f64b17962e2c646438b9e972b2b6c08d8c65133e2c5e9bd81df142d2b6e63582fd115e046c6448b170eaa441c88484a51aa215bc636827b1f4217547dd8efd186a05e40da8ada962f31e458b8c8717293226632899d26f6077c5044c7d8922191c325910905fa22bc06b82d118ca23ac35381d10a9a48d48598d8298d7110c22c847d226e1eec3b0811b18d631f44cb8979057a3882643c1e526f531f608d8c6b0886116423e87af0f0e44dc6a887bb0ec20bf44578c7d0eaa4424252858d0ade31b45fb827b061206d47d04c7d823631e69bd8c7583be075c4c64c6b8886116423e91370f761d8408d8c7518d631de4cb8865132931ae63282fd26f6269c0f38c6b12b931d608d8459088611f43dd876105b24e2c632937b18ea077c4df4c7598ca0bf49bd81df03b625c4635cddf20d215242bd84a498cb0bf43aa8c650f8213642524c478b2e311a633c9e913da4ecc4bf411b93c2277c08d899896df11e43d888011fc227b208dc459023641ac5b7847d0f5e41246d789ee96df046c8358459220e442423e8d510b1a1ebc3c38c6b17ed046e4ef811b13310c665b789ee8237046c22189e1063227ba08dcc6702362782636c2cf0c1e1a9a08dc2fd0eaa1294248861d0886116423c87af0f661d0c37d83450142441c4e382df048641640668241026226c404481f112c60b3c307811b046531ae248834507d63eb40da8fca98cf27844f4844308b211f43da87df0b2e311c633897e988f156c6234c6785a21244884864b169d1dd615e877498cb159c0d44313857e0c4a62bd3091b5d314e1d9840a988f07642e54b6f938e4c2c4f54b6d96da155c5b74c37a22218340254c359f763e840ae8ea6986311bc88381fa985f059c7ba4213842608843534c2b81421f425e0cbc10b69249602588eb1249010e278804297db05a40ae8fae8d2b05a40b18f8a849706140a48695049524262d18bec906724247ac44bf906612fa613c5130ccd2fde22c928897df069c1648cff061d2fb617884a4978306246b041d18b6e35bc0e84ba9a60e1a9a0ffc00b022a07fa5c6c61d0b1a12a25bdcb7b17412e2e2649246969f460c5a74b8988de383a5bdcba326162dea5b4c1130b1241a25a5cb4b1351017e0c3805e969f24942da4b4b93561d8c4ca4931a2de24c2043c0b7010d24c69ea87e182f224c40b9466d822e05da0afc46f0fc2428c9aa415b82be3dc47ca815b1f8918de31b866c8d2b1a542b681a68cdb190433688eb0d4d2d1690d83f496470614164929321212bde24a91dc95eb133c29d458185da0614164909115ca087c2c0407f81b201fa579c11315e3351c8344aefa146454c1fd4aed861a32d2472cfcb1d7a05747d6424d85da0b248a884e111ca420c8409135049923961768185234e454400988e495cb06ac26a81a495b322342b64ad7888a110c5cc4ad5858627b236ec09308f2082c36e87ba8d571aac1854aa58c16) (ReplayFast.packedGroup 6 0x61417692e30fa62712545c06b15162aa45224ac3928226fc22e91030aae26bc02b824695574b8c91f4aa988b61edc4c74a8ba0760bb445181850f5e291497189548f7f165c0ec87be862b285c18a898c94fb0b7c098935694e707640bf82e506f6165c9724a6f820e4b62484ca47143a0c544c945918f5e41342c8472f8ab649d2325c5611901057e23782f10d82192c255842321e6441c1d382cb121244bc5cb872f04fa1364265815e8acf11bc17886c10c96191c25584290ace23ac0c48bee89bb466c210842304ea444430582cb09ba24b432082a30cfe2a9427c83fe82bf0ecc0bb840b02bd0d26237834921e529ae4da87e3139518de4be893d130e1f8c4bd43f58c16444421d8275037603fc29886410cfd06e61658575076647d43e086030e321084211933f05960c3c84f86370cf206241fa81b909fe012a532c1d522b92926173868d269524460838f12910b130c069463388b20b1441e411b83ba2442035c06b133a046c03588850ee203bc3194771887e1dc4507463380d618cc442c06b023603bc500832b12911dc62558a5c8c67252422e82e511f211f403a87af187e41348818884868f27343e789b6827f263c985897c80d701ac1a38633023501ae08d813f074e0d1c03580ef0ee1230622c845b15591dc622189590a7a0b9c65a859f154d04fe1a3806b027e046c077847f0f6220044ab89530aae2554857894c8c8b255c10c8cdb12a5153e0fa8d9713590d1e1a3844308ba11f43d7904d0a9e11742c8d103132d153e08d813f00d60d1c28a8644868f01ac1a3910708ba110c23e87af209a44042c8406b876601aa1a4c771121101ae08d813f00d60d242a7464588ba269c4d585551329153e2a7863381de24fa2a7c3a70886117423e87af0f624134400854f176a4b1c8818b1f10ea2e122a7c44308ba11f43d784e5209a38b44cb44e585d609bc927829b1b2d0d2608d806b06920e9c31980ef12b10d2608d806b06920e9c2728275118211fc3d7854f1f751396221847f0f5e4134880811b00d60e9c50e936f014211fc3d7854f013243021a4c06b0236191409f80ef04de0bac23f87b11002110c43a830f0536097c050936f0eed01ae08d806b069203bc537893e869301ac23f87b30db21ec4400811b09ca04fc1a38a7306920b1c077895908de0bc4879912f0d822424139861d14f629249638956949329245328c2714d529ee2b88d1086930d1c539847f0f6220041a4846f21e624243b880ef0eef255c963893c8ee30b242b8912f04fa045c0d4434988fe1ec44008a7c80d711fc3d88801023604fc2218515169603bc28a910708fe1ec440087af2092110c0358a7b1b5e1dda035d10708fe1ebc8269101143a0b9422188f900d611fc3d7904d22024dbc3d88801270a2bb42a78a1b22de3a6c76a92c71f86008c1a487710dda019253dca7b158529f62218a4501de29ee4ab8763151529ce23f87af2092110c6d780ef151e4c2c5544a6f8886168247dc7b110022d2a460c443104b4e8c4ed434788860d1a3bbca8115561d8c554463381de11fc3d790490c651ba69638a1925ea2c9a319cdaf129516869d189968b23110c58b458f82f60e3e863839886d714040a7434788fe1ebc8269101049f4e8c4e64219858625020f6c443169506ee165860b087637dc49682750546459a0dcc719222a108c2108b45123504fe0dc811b0b22086409f847f0f5e413407781bb06d60b2c92780ef08fe1ebc824904d1b5e252c71689cc837726b4165924f01de11fc3d887810f5e41248268443133e0d1c2c7837b0b1a06ec2a8838f049e0c8c7168b7683770b2c92780ef08764e942ec8099037619d479a41bb8b1e024c4ca41b983da164410c813f08ea102c23f87af0f0e110c7e58f031dbe3af40dc81bb004640a465a85d30baa2874813902108b20dec46083a283db046c2c88219027e26b407785bd05fe11fc3d79049088611d42058f03068e3af401f81ed22de404c1d0899e83db3f2c47281ed1f59093e537832314e5048647581ab0352062412781210095164610c84e588ea0eda1b5cad71439086e7e581bb1e05086609f811b0436100c41283b306d64ccc221845b08fa1ebc824904d09ca08644cf458f94e638b45be42198b6e168410c44e588b611f43d790491b5e14f45cc436b935a110c50e85b708b211f43d7904d0b22165c814421b827e046c1d9821a868f32d497782e7127d086e16580ef14f6110c1e9847f0f5e41342db83470436164450b859f134d086e23f87b30db2086c11b92670a2a0dac2c9853d133d0dae5bd858e868f0d5c8148fd11e0e3b9c763836b06ee00fc80c903109ca0d1c0b487770dd248c22c8cbfd1761163e5d188fb15c62dd42c785910a1e199c33485f70bb618ca53dc443207611f43d7904d20922e8453e8c6114f64bbc5d94c61888614f4561881518c5317e29e8958975f285c4d3859f14812e8655e8c5f22022eba53eca7d14e22e844548bb294fb14f42cb8c6294e329c42c98a7c97fb2afc8808c6096f7165c50e421b96f614f410d4219973208648808daf157d2dee5bd8593170a4e8c53e421b8b2e2ab49d18bfc843329e49d18b82827f046c88382f10956108c1d3846f08ea04fc205815f21e611d4205811b05fe3eb41db85d50b7a3f2c8108c831e0504fe08d846f05e21b0432384ab0852)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4640bd4319a6162582183c0930bf24ba209fc45908b63062090c06b008a04fc18c8121226e1f0c17c913b014244dc221845b05ba3ff423e858d0f5e1eec3a18761060e27549d0897c860f381c183412185f2110c0c290ab0392163405a8ffd082d02d6280913b016a02ec0904417a26e061417c913b0176469c83481c9025e028420b4319808a03bc4f78045027e03bc89b844308b611f43d79049138e27a491c89e082430b448418120827f04fc0358045226e03bc17c913b014202ec18c87ed0f87264c15e87c28fdb0284221845b05ba3ff423e858d0f5e1eec0e687430ec204bc183886b12f90c1e16e823d050a4a3a09fc06b008a44dc07782f92276028405d813f06320c1c4f780ef226e110c22d847d0f621e044e384530b1a21ec1d9829d12fe27744f1832313c21b4622192a3221615440cc85d90d4e19d47e5431985f2110c0c28635215607248d3858d025e41a418c8ffd082f276c4488a1d17ce116420b88a28633110c4f78453138d04fe022806b226e1b4431a8319088604fc15e87c3057a110c3c1413f827e264a368c04500d60be489d80bb226e1b4418c478388b64e72368c6d126ce1e0c3e1d3970f4f0b5c4ed478385ba4e5a368c0ef05f2061485591a70b5241a413d8fbb1dfa3b641d985d50ba642dc7538ff11fe61ccc7f24319808a03bc89b8443063118de139922a84c316a48db4255827a098412a825c8c3f4124826920f110202846d145cf8d8e1b822afc13d22961b92271c09309c602940664045808a4752279c2bd12f511de4be92c713b10ef617d846f0e7a1b0432385af030a0b4447581aa864b48e452642058ab613a2043c45d0fc5011604383a7008a01ac102832512b20c94176845b12ae18b44968099129a228c49d894101261ecc79a86fb08061e0c4a34325874e110c192845d05da2bb415583bd2666228c22e8443016e22a412743bd88ba228c3d7904d0f86440c4ec4205810e01140358205064f0d94176895712820b2c31a862d127a02644a6893b266a024c0838f18840b021c1d3804508860814192ca4726662092102c08700d60d941d3804505da110c2aa820505964ccc3169335049e0a5e174845d0886228c47c8cb50f5e16341d0904d039a440c8cf863712c226bc0838f82840b110c1a3845d09ca221205bc7af209a440c4ea4087808a01ac1768087016e254c4aa8957017e256423785390d82253430e847f0f661b6433386630a1e17e449d8273128102fe221845b261611dc4a187af0f6a41243ef88b3127a156c274893b027a09b437281cd171a470205bc087008a01ac176844308ba081414b80b7068e0ef49d1882508f625f44ea846f0a721ed43d9855b0d82273c3ef86d90c3a198c27485f912c209cc4d740b788ba0c948838993148229142ad88a30f6a1ecc3ef86fb0db213a44bb813d04da1b94155818b031a470427991570ca2271405f80b7064d13ce1e982ab2382455c30e80a107e60fac33380cd019e3f7c7ce8fb30a1a023c27944e983c6173a192d107148d0a5e22e844300d60a5c1a383bd104a11ec3fb8324877b110c9d189d6868f4e8c4ec429791661602102c45d010e01ac176844315da0a5c3d787b10f66413437d86d9220608144ea88a91399081682486b50c3a413490780a501421e4439d818502fa0ba434680d50886495c3e78347077a22a427489b70ab6110c45482e90d1a03544b4873b0e460812274c443115226121dec185131a26fc2718a22868f1cec3918a3d131e27044b9855b040b078c1028f00864f220c00f432585da11bc87986c10b5e18743238c8e852f1174451408780d62b5c0228443010e25644aa895726160b2c4a185151166499c4a0893d12764cd40a3c1070766051c4a3408780d62b5c0228443010e291c16588250a2a22cc93389c5132625dc99a8107076627fc0a3c0591d0d021e22e88a300d62c7c22e85bd05da11d43d787b10f66413482492e30e761e4437d86d92206483c44086b5053a0284052861d010e25f4915814704e6467c62983fa828f275c4d784e3139d021e03582ed0f5e4b8c8248881031605f458f924d04ce051c3d7904d241e028c05280a120921ad49778d2b08ba440c3d986d90df61ec43c087950b7a110c1e98099010e007c01082970c3a13a422189c112f620e41a389b90c3e01b42cc83270da24a8c2af87a6852f13a43c8873b05d21a3406a8b4506f601b42cc87510bba20a4160829701f61b4436a87ed0f4e0ef43188325081920a64c7882911ba261a5a2ca19130a138c5084b1f88ba0bb40c28ac295db1174561d2e311091f0e1378d96808b011403583a70aaa1f0c4ac893d1517116c3db47c3874e117445187af0f6241344009103258e25f427289928aab110c43a855512b2250c3e184528aab0bb40c2887508ba1554442c7af1145155682692e32206276a022c06b15da2a2c02285551586254c442893c9587110c44e93a30f622004963910712f9155616481850fa611fc3d8880125ea1ebc826869305da2b0c18740458aaa28f44aa8045131d15563498443030a40ec23e87af209a28f44aa85570aaa440c02b89c107a2275a58bc51512852bb60358a8b15af11bc97c4a8b80d62a2c56b86990886242422d930b08f61ebc3d88801258e4bd449e897d12f6099c9264ad788fe1ebc3d8880125ea2aa43e989409553) (ReplayFast.packedGroup 6 0x4b342aac45b0a271d7c3ca88a289c702fc22187e50f761d8496689c308864e7a251c271027a128a117c60b045d12b6317879c891f05242564219835606a41558187022a0c0c12f40e996fe440c53a40bf81d202fc10c89ee85ab09ac3058d7f2432040c18192128433110c01580ef156e28cc23d87af0f6a1e643ef8a4112b2233c05480a3104a0b5414189ad277a291c99988b3148a264c2ad84e912ee09b412a861d20c628a205fc0e9005602fc4f2844308b611ec3d7878720921ec44f4848f13c102fe22d844301de138c23d87af20921674221845b08f61ec440084db12a614f449f8219127a1edc4ab80bf2666255210cc7d3116608644ab44e381de116c2218a2d129e228c29e90e50f5e1ec44d1861d209a412440082ed0f8a483c881888125c6262446f80a113a204f414e8a310f9e25b44dd933526a512a68d480c6891f1a341bd859320f64a5c1d183d505221d4210cc21919b50c9e315844a852f4b1c5af92f5165103a6221802b01d2138c14b8c2113de27942cc847b0f5e1ec43c08801091e25fc96389ed13c2123c4bf878720921a34221837b0952163419344a990f60ecc14e89dd0da20c8c4f1448f8f0e412417c868d088642ac4f0858d06f60c9e35b84a907460a441ea878e852f00ac07784430aaa2adc14b847b0f5e1ec48248801091e1a6499983270b3a2092247c55d12110a5e2aa836505da253c519848f14260b2c999862d266a0a5a271c0e9088600ac2718c2113de27944f5847b0c4e4c2c3d787b3138e412436c87ad0b1a4bfc4b186670a2619ee1d989dc89c703bc2714045943201144c744e38b7a110c33d8a3312b229149c388250f621ecc39d87910df61b6434789930a2a27142718a288d1f4e1c3d7882511662aa42b98a468cf72adc221867b0d1e136c23d8955127a1ec4985880112864b1c4ab82cb0a2a499c99a81479282051c49d468f956e16f4221894f145e262466089d108f61ec43d985150e761e4437d86d91376138c50f467b85da110c0c2867b09b6255498589430fa622cc4a0857312ad19ee561894e822f34640a640e9888600ac074811701de27bc4cc85dd85ce24ac65a44bd93b21edc4be448f946228cc5458988822f110c55b8599097a045c999847b0f5e4124247859d89b6200c4a1459993de279426d8944822f2adc22184bd08f61ebc3d890491002045c2aec4431006136c4ab8943258e21d449e44db85d2233a25ec94f1466268c4298a12856b413435140e9888600ac25e82b501de27bc07489e4856b12f415a8ab708f61ebc82484db189240e449f44db956e11ec3d7904910fd12f626d8452891f20944ac4453935228bc051895481d303a44cc439d81de27ba183c3b308110ad65198117935a028c4ac40e98c4e4e12051c2e5119d02560df82b50e6d01ae16d8d0e805703a4015830700d622bc507406b805601ac1ce8307226e028c17c913b014202ec04a83f3022e1d7c3ca845b21ea280a04ac9cb030a07248d3812f20d222444da407f8d220bcc0c282d10e6e01fc04a40a38056028c4ef439d81d201ac01580a326e6243c1ce8635060e44dc4ef83f3141e4ee44e5439d80d603a4487802b01460c1c507913726e6116c4ef8a0d1396123c2b140e98056028c1ce8307226e03a44ef83f32726045a1f9c2bd1305045e7108121165d03a6035802b01460e74183811701d20be489b86af07e6114a08bc30700d644dc1ce802b014612f40748117172a19ec2ae4121860a0484184455d96922d4c597845909cb0b5c00b411798262cec6078c8d181103a617c913b0176028489b8191030a42ac0e491a7025e0554834827b1db23bf402e84e50922191c07484b3022e1dbc7bd44e5982a2fd44488bc6897b297418391370056028c357869f18224c2c5f4439d80d600ac1ce83070fae283a1cec02b01460e74183913708a7277c50589cb13060af4935903d251d0e76035863514ba01ac0c280a300560c1c43d91370b1a3ff42298be8860f4754051c0ef014600ac4a4802b08ba1dc423e87af209a440c4e59107141d028e051802b129211fc3d7904914024ad450440fb94d6280a051c0a300d600ac9b98ad701de283c22d847d0f5e41344a484e511b9028e9b9806b005603bc56b8a0f08b611f43d7904d138200ac0358ad701de283c22d847d0f621cec05182cb245620e428a826d1306282c4da8967060e280a051c0ef08b6297423f87af209a270422d847f0f6220043d79049209a0bb452e80ef10721a342de81af07a608dc43584bd1292035417492e3241e34ac97786b502fa028c2ce8599073a1d4450685dd058a1a843a6855d01f61dac3d287e70d1e49dc318483985da061431a8a5d08fe1ebc971883911092176162885c897b30f454e89171692111425e889c9383221446ed10313952216551930b151921ae3d888010f5e2d4c5338b5125ea49341338b24907336344a443f3a1560b4484184b487d30fcc1f4867c90534de418547f78ab630a23f6c7ed139a11643db89d88fdb2cdc5988b3508b24ef233dd37b272e04860f28bf8808b11643db8a42805700ac02288af024100ae090804500d61fb401544db81de27aa015c345226e11d424891090c8e03a41f583f3096619ec7818049076e3b7c75e8fcb06ae00ac7c484cf09b60de23f6c121008a1f5c03547c3858207cc0499262882f)) (q (ReplayFast.packedGroup 6 0x4a422c0c69301523d7c95b85ad080e4cfc33c86388aab01fc0778d930886115c1e688cf27460a0c4ea93bd13b10c3601580ef1162068645187af209a190a074c005088600ac03f80e908ae11ec3d986d90df61ebc3a182c905e211d418685550a7203bc062838912a624fc4a180ab05be3d547af81a1019a07741b88510834303144a180ab1aba09f44aa88510c5646642f4824303e210241bb86a7025e06840bb4555805601fc074830d069a03bc1e6c44308ae11ec3d888010c890d362218388861b110c16482f1225e03bc1c4894b061a255c38c87c1084243cc36085a706990c36077844308ae11ec1c4893f06f61ebc3c382f1079a25541b883b31cde0c341d1833f128d0f362b989408713028c2d040e981de22c445187af209a03a4124ca132202253a002c07f0d2611d400281f504921f4c45380f484930924002802b13ca110c22b847b03ea0b3403f82f7079a0e24310855501ae11cc6c18329133227a44f5823712c50ca60fa82f704d20ca21c4c3cd0886115c23d87b1100207d4166855508a627a44f689e30aae0e2434d89eb0bd2210a2aac44300c90f361e68755224a1e343d043cd8886115c23d87b10f2207d416691d50aaa114c116822b0bd202241e689e28aab09ac4f689eb0712278a229c693059a33840c3811d06060d12194cb1d01fa19340a190d284931454002c00500fe00ac12489e50886115c23d87b1100206144598d9109050926002807f1166061416485810d2616ac897939111aa0922002c07f00560014194800508e645b42294483936227a495889ec88a7001407789b107af110c22b847b0f621e444f5839113c50eee2e7805a872317e4995432981de2792002c44307ae019443a800480cb25140518998800b0014221845708f61ec44aa82c9100224fc032864512a614e4933893b03ba143c7e5920b1f990196164844308ae11ec3d986d900ca255c38c85750f8203245d485df065101962b983891505001622184530886115c23d87b30df649bc05182c90322120c4d39267133e110c051883108ae11ec3d986fb0152033c3d7904d01c200fc9378025119e0a4c06a86d90f621e041bd806d23c60eec00286c70dde1d94012895d00ca143c02c839109df1b6c3344483859211d4897926709061c643e084070a2203248d988e48907110c22b88fb08f50f5e1a083439162228a1a0c7af209a253c4d1910114250ca630e8c8e846f1ecc36c87b50fbe143c19481a79b96199a05fc1f504d2044c115918b163901fe03f80bf088600ac0d382371466276c4c9845705ae321a11bc02b017e01fc0d384431466115c23d87af0f621eec82688010ec23f644ac8993258e1dd452389ad046e0c2434882cf19c2062c0fa80d705ea44d40f081e512ee2904134826124a2220c18142378886069c519845708f61eec3b089930eea26b43d787b30db21bec3c389c52716120c1848291052625dc0f2813d148207342518a1d0b1a29141bd83a323c60f541a1833f06820f5c3318667019e03342fb808f07c9086e22b8224834f110c0d3821b1466115c23d87af0f7641343a187611fb208dc4ac89ad13b6061417c82d701560724710812f25ad08de22b847b0f761d843d7874305b22474112828513b625dc0559037047a46640ef812f148a35d452042258fe211ea10dca3308ae1e9c10d41a7888608940fa8a3308ae11ec3d7904d1fb208dc0d3869112b2229c4d641a78886115c23d87af209a3f6411b87b1100207d44ac89ad148e229c15f86a10aa2069a11bc47b0f761d843d986d90df607d41668237032224742aa869112b225dc58c82f519c2044c1348b1d09de29122aac2d9002e291a16ac1f505ea035c43b8187059a360c16a4225844a26b445989c5148e081c514422588860b645198457043711ec3dd87612716271203fc0bf044a01fc10d802b08861f943dd8761275218bc2aa893912f9155622187e50f761d8449c81f508864ea430e84750b320b3c2aa84432752189c4c7459988861f943dd876126ce4a3a2aac26b0c16486411686810cfe3564202422580fe02fc01582250ebe1e5422d8598844b24e44c4407f843602fc015822500fe155422193a90c5e1f943d7904905ba32d42c6868f132e061443d859c8d1f110c9d486270c5e1f9434787af2092209c4ea468f9bee275a2aac4430aaa116c2218a2d11463ff429e87af0b1a268c82680c30c8721c44a745559bee23149d4407f844a086c05f802b0aaa1a3c22185550fca1eec3b087af20924ea431381f50d220b3434f86a3104e1adc305864304d608bc90c807f12b91ade3488475080e388c83089a88d47110c9d48627147a190c4b8469f923a17ec39b89a68d1f15d46fb84430fca1eec3b093a90c4e377c3478973123a26a22aac4430d3e155422182dd0fca32d43d7858d20921a8c35b896d262e268a35bc5fb14591a8e4138a2c8d3f15d43f287bb0ec21a3c6ef896d123a268a347c6910e6d157615f93bd15b5144e43c8cd6844b02fc01584430a26136c22187e50f761d8416e8cb50b1a089416e8305057e26ac0618956844b110c112939f1435144e22d85130ab9166687a8a1e8abb0b74271c305057e28c210dc0bf0056138c2ae821b088626fc279c823136d086e22182dd196a11d410d84430fca1eec3b082dd09e60c1210dc6350766101410d89948abb) (ReplayFast.packedGroup 6 0xd320aec2cd0886115c23d87bb0ec2057417e89ab123a15f44ba863f06fa33d20a3c44308ae11ec3dd8761147e07dc2fd8147263225d20a3c9ab124e270a08fc44308ae11ec3d7904d1fb21eec3b087b110020afc9de819b0bd2051c08f8952828f115c15f93bd137e230c511411f8aba035c45f826b08a6351a063c14f005601fc002806d0886115c23d80c7025a035c17e9109092213f40a38185114a12443dd8761147e07dc2fd834504a61a5a063c06d0886115c23d87bb0ec21ec44008693057e158c9de812d01ae0bf4884849109fa031c0d08185114a110c22b847b0f620afc9de811e834335bc0f68b8303120b34670414f888600ac03f800500da115c23d814f0342057472481f714f6098a0fbc7bb0ec2276443289c28343110c22b800508f601fc0b182631c92364c53d87bb0ec2158c4cb89af05b24e2a0b1c12d00090576221845708f61ebc8268fd912ad053e0a38d9300fd051e015807f000a01b40a389ab0886115c16c8a1b06f6339c145828923c60ee45134147888600ac03f800500da115c23d87b11002031c4d4839f1341031e22180c6825b0bfc8ea40c788ae11ec16c83c880e3116441d406d8d2601b406b82fd092218740388185068a07240508051025e096406389d112024c92038c44300e2116462a8b9b057e3192038c47d0f761d8427182d9134501b64588a31057e0d0c9de8a2d1b260d02031cd07068901166b785b50a0219aa002c00500fe00ac0228063025a2794221845708f61ed43ef87af0f321e1c036897f00e227a40a389c70156124418e89e2828f156c16782fd01ae1a4c0fa8e4919c227ac274896304d2053c0a38999031644d40d883030c9a220a0a7c8931332051e62389e080db110c036412da3aa018e077807f008a0014015806305e211d405b8147025a3d7c0558b16828f11d405482f1016e3d7c096c92d080d02de16380c5093607d4133926722d5018e022802b0886253c9d1851513a101863d8880113124b1c5184045800a01fc015804501de27944d8897f0886115c23d87af0f0e1e6403889e90ab61ecc37d87b50fbe1ec43c0874313c2311c961806100c60d1405083d71c92271c24891090c3a163406680cf07be090c2e5808b02ba139a038c457221227842c6837b07460cfc33d404588ea011407a406d88ae2dba022c00500fe00ac0968045028e0b2c221845708f61ecc37d87b50fbe06840369333018a01c493c82490886115c23d80a9274602dc7aa897d03c62582038c591127d01b60a3844308ae11ec3d8873b0a72058c062827d029e0554036893d128625044aa87c3129901b622b847b0f661bec3d7904d08ea02a49d180e124de033c7af8841135e01c403680250812022c1ab83ba82c7051c22b844308f60b2c3da87df0f661bec933933502c624f44a98955040a24ea0b1c475015249bc067840711ce14440b18f888343110c051893d12a6311c4a54045805601fc096814708ae110c1e688cf050611ec3d78293274603543c3804503420dec3c787ed0c7e09bc30a858d07460f547fb41a1942e4ef450d4045805601fc096814708860f3446782830b0e115c23d87b50fbe1ec40fb8045023e4ef44c8872f09d225d41368ff282d726ec0498a1e828f051c16588b1034228b49339335131226ec9a9896c828f253c22e88a30f62200446f8a30825b110c0b5845708f61ecc37d812d028e03140fe82499286250405588f7129907f623a80a907123d7c2128306829f093c4a541478a720b2c9339335028e09240a74147828e24f20a7c44308ae11ec3d986fb0152028c067895d00b20ecc4cd412d8886115c23d87b1100204b40a741f7888611ec3d88801029f1ddc9d184bc825b07dc8b6826f096218fc30a8921085614041b985a30936053c0fe812d0d7d07de221845708f61ec440087af0f3241340fb85ab06e6187414b8777015203841ef83a1039a09647b242978dd2286a0fbc44308ae11ec3d888010eee028c5a5416b9162068445881f70a72228c0b589a3049316ac3f941f79162110c0fb863f06e6268c0b5847a83ef228c3d88801052e28c20b5c7af209a092208fc801147e26fc97a8a3c80cb0b7c4894005800a01940b5807f0056475408f834505fa035c34981f7030a12a20fbcd5103ee0d36089827702e50c3616686930c1610ec99f856b0c7107de6a8844313ca115c23d87b30df611344b180cf03ee3a2c4778fb302ba3e720fbc4910ce6239208fc07f23aa0bf406b86930056047c0d6c18509520d1208fd1d500fe00ac08f84912212479c6b7411f80fe475401581ad04c6149c2b8811f0766135a0d6c44313ca115c23d87b30df60b343eb8d51138e02ac1868113068a05cc0668089092244240fb91e71a2a13f427b81ad04650c3613f8c3512c507fe3e087550922442427e80fc82d703bc3e9802b018a110c186845708f61ecc37d807f05e20b341a6894301563d541878273019e39bc49d815d1e9903a63e087190eaa03f421085a721e50196002807f005603a422189e500ca115c0c282fb08f61ec440089c72746251406b80c30b560d140e4848300a246ec43b40658886279422b806508f61ebc3a18799138e02ac248861d20c62ef482c82df133103a600280e9061a0614164807f05e200ac23a80ef018a155429c8581128602ac6ae85ef2122069427081ff02d6))) (q (q (ReplayFast.packedGroup 6 0x442424885a7051719240c980ff18d90a2634982cf19c220dc13384910a9a19340c980fd18da13546a3425383fa0094724825284fb4dec0f381e503be259c4c193191339094e002802b08ea101c04c8f35136a024c501402588ea0094117c51501e900960a781fd000a00ac502894926e626d434189df004a282416580a3133a22cc9338983266a4d4c4b34025804a26749b980a2840b169c217414f83fa1a4c002802b14ba081450293870f5e1ec43dd904d10021d8450689df1fb2252406b822f029e2824069832d130641844ce414f800a07f40158205140a277c52e93870f5e41347ec8949141a115c00b82d9029e2672117ca0d136a081c501421b8c7e33d428e850103ea035c17b869320b90816077802b000a28141028267058e29744a4922b01462672102ca5d005600140fe8a05270e1ec44008949014626741028005141a086c0698a0b10ea260a102ca09043616ac30a8a0a83fb07f40028a0e83fb08940fe8205000a00ac12989cb045b116c171862f045a103c38a420584fa0a240fe8205044a001411782f505160b3c0fa826b13be4dcc552871d27510a2e22d800513be28244da82bb1032164c500422f88b60a2c1178089129202a417486cc851725244ef868313690a260fe8225000a28249b993870f5e41245058627063e41ec604427d83fa0894002802b04a7311460588f3104630e20fec0ef03f9081652e802b000a089450293870f62081450688011412094c4ef420581de0812129c2dd06364cbc2e08cb484930b8431586b2845b200c05584ac844b4dcc1128005005608b45028a0f270e0b749d487bb0c4e18bc3b08a0b13964e2c4da8df700d908b65ca8a05141e115c9ce4225800a07f407789de843728342b989b483fb07dc002937303f908160fb800514ba07f69c387af209a25243e38a0e83ef00ac0028a0483db02ac83141bb85760c020d0c2bb0f79051e3aa87a10f824cfc4828421028d063e24885750f8207fc063c5df018e185a031d1090b461f5c24882fd01ae1a4c2ef85e50f820adc031818e82c70b24897415d83e60192096c53905961d5497c842506e6108413e82610099040e3aa85ab25f22434210856f1172176203fc7550e3215d43e080c9018e064a012c2cb25f21084012406d859e182c21d826b03ea15bc2b2916702062262030c6f711ed016e3058275037614c4471868680030b3406b82f504d607d49579219045a360c6bf80010206144a012c755121a15bc84e400580fe00940368005088600ac02d82bd02c63924884858d00c2115c23d87bb0ec21dd471081a113aa156c28140619426274422c93b71145016e221898908ae228c46887af0f7624f43a187611c9212444be861d05ae02ac83c8e20804b0184036800500fe00ac0ae812d0886115c23d87bb0ec200941ed844308ae11ec3d887910f761d840128775057a388402d8a1719ce0dec14882930ea20ee4511405b8eaa1f5c88484911352265c2d38649032603fc636820513290096221845708f61ebc8268fd90f761d843d986d90df61ec43c08787127a26144c7837b26f607b44bc87d7131a17ec1a280a1019a033c012858d0b86223c67a4025804a0dec22b8bf70746012419f805b0dc61b8484d86f100ee0174961910b0b8a13ba0f6c45708f61ec4112828b05121d441dc898682bb110c4c48a13057a1164673815d26f60b6416b81e5134627440a78a2c83431f5c724899682bb253c22e8bc080c301b4002936700fe110c015816300c2115c23d87b10f7620043b08e2102ba0c24252847703422de40f289908343053c18a8a3e829f11cc2d587fb029e0d120aed3670886086a030ca1308b20184451414f839a4bfc85a406d805601fc00282ff00da053c221847502ba115c23d87bb0ec206840f680f505fa392447e830d18ed07b6221845708f61ebc8268fd90f761d843d8879105a20b6448e938b03da077c81b81f705fa392418689ae83ef25344a08943017e24ea0f6d04d1fb2254c17e830d137d0686221802b00fe0014036815d08ae11ec3dd87610f5e1d0c17f814f034207b42fd816301ae0bf412481ad135225740fb81fd132d07de16881f68493058c06b802b00fe001403682ff029e05740d082d1049206142f78253050b0bf4041834484a7035c168818505fa22346db88eb20e50926221845708f61ec43c88995135208161c889a083fb0b5c3c48e2083db00ac03f800500da0bfc0a7815d0342110c22b847b0f5e1d0c349812d01ae07b451e89a7114e41840f889d505ae46620f6c44308ae11ec3d88791147a26fc1c88a228343110c22b847b0f5e41347ec81a101ae0bf441a844308ae11ec3dd876105b24e2c4df844308ae11ec3dd8761123a0b643d7874305a228f44b89397050a46640fb89d4834320d44a9415d85fe053c0ae81a103da268c0d6c2fd01ae1a4c0d641f783ea360c19441ed9162268c45187af0f7641343b08a2d0bf6253c4b687d9263227420d0c835145905760ae82d905ae274445989a282bb24049cb414f88ea1d543d087c10842047c99f8905028f180c35e85a70095047e3e085750eaa0b4407a81ff09222ea42ef804b018f13640d4406d800a01fc3498443005601b422b847b0f5e1eec82687430ec23f640a780c7023e051c166815d030a255c4538ce103e228fc4ec85fb05ae02ac11e8975025e) (ReplayFast.packedGroup 6 0xb0439d92e10d9d09060628f5883d30ecc8b741c198d22aec63f8c050126029c3e186fd0199040e03381030596499c99a898b137a0704083933301324ae46298f1483830b2c933896e8207279c081898a83274ae44884103937a019c0818099257225bc0f08107075e3c4c45a92d324aa3c741d98f231d923c84732838d06be30b2081c10313cd054e1748192820737ec0a9813d020603d40e691370b1a4b3c40c4193a09a412490780a125fe379c1c4410382a6019c0818a3a82a7054c4f382dd1bf60c143ab904903262d5c58d4193934a211450a415380ce28ec0f4815301ea124499e834482a71d5407a8491032614a40a9834480cf28d403380ef068502467da92551edd019e4c5895101ea09641e682ed125a019c0489145038209046018e2d0e0e205c94b8c5a84b3024407a82cb00ce0f3417682590c5a4cd404c896f137a4ae493f4259947628dc120ccc113a5024607a8515012107060338a3a812303d403381c1137a28ec92b82cb0121070603380f503820b2c14b84510d52499c93282410b6e09641e481071f2109662ca8b9c83832eb43968c5c80cf262c4a8806706860bc40e0825908de4bec975800d0d8216343238a37052e0aa429c8c6d04e615444e98a1512de119c0f1850f0b9247e48814297852e0d3212cc34305e2019c12c892d146d09660e0865f0515070603385150685019e4c5825908a2019c0e08375177e2a145dc84ab0efa09045ed83a30bd20abc3818be10db221421bac0f512a2114400684550956274c51583cd109e18ac1578a368687019c4f342599316019c4a889bd0382279c50389d305e20a5c50a8467109e18742e386c10b5a108497993590ef907064de806713ce0b2c9338091a66a4d4c4b740898686303203ed08310f5019e51a898b1bf60f5c46c807d00ce37ec0448a0701220b3c6e34091855e274c51b89bd1c421d6439d81c080fb019c6fd807d17024e843ab81e51476269420d89d280fb01f446c8067170207946fd825906021d5c3ae875b0e4e1f7c37d845123362e040f2886d134a274c51b83df142a165c037807314fa0d1405087f51442023606680cf012202341dd425980fa114446c847301ae1a4412c88af0922442483b84fd02b2460c1bf86a5010a0d1212cc067170207946fd83010eb21cec4e989bd146e07063e18a2080fb022450340679bf623640448a0700ce01f41eb419d827a1b949a281cd031a421a03ec34505ea371c248829d04b20722033c8d900ce37ec89b837480cf23642398089140e37ec03383db059e1a44228847301ae47441c0843d068a02f405983c280cf39240f2886d134a26f451b82d902fe1dd43ab87590eb61c9c39186fb0db228541ef859700de01cc0e0834501420334067808f01161b2c36386e30dd6019c0ce82091b9a01f21fec10714ad0d36550834d172509061208a8487e70b3c84e437594764b441ba43df934a23d450a43dba3421b121ebca3b22e628521baca3b109a2692007c00f0ad215e449a83750c0e1de2007c45127023394007860f0b5e10d21eac46310c50f364d2872d14290f2656f872d15f90abe17d907707920abc14d83cd05521f2402543cd8c0643a21e4c49f0b5e240a1d1d35d17710e462b48579032509065b9872d1799022651a898b0ab607940448a3b0fb62852090c7570832416a044c1210722236445782fd0922442430e81e5057a1a441d1843b059e182c2a3863909aa187451589d301560b5c18087570eb61d0c37d8241019a07c404485b2874707944de8a2b0f16274a1c8ce490c4224cc4a881e506530b6c4de83911455048651a898b0652217c1d1895108e607942ad82bd0242274c3ab875d0e861f7c50a8c470b9626942c690e1068a187468e81cc874728d44c58a3703ca156c184875d0fbe285462385cb09d226942c692ff12dd0ca61948a3a873f0da436043918c761f321c4c2f30abd0df615d83078f260c1a0fcc2ab03f20ff218bca3b0fae2542145c95113a628dc51086d31455053e18b8b9681931d540a780c90c9a0a2a1a6c72d18750d0e5c38815182d0d06430861e865312244c5880714290c7e1689072852f26944c5829714290c7617d88ff08421cf436085ad12090c6e0ef89a4862b079c0ef8ade860f4c8418282d914ed0a5e2338a7285230a540e24289849208d213ec2fd2212124406b912509d631f4416424989fe07fe8b781cc83ef133c11941ed8c7a211a031c49100c619620d6c2950c3a1c3c0e2402584fa021c102802503fa00140fb8457035a466c248843f0c3a4e1c3d7879903d906b612481f708ae09f41298205010e07f4002802b1416277c16b8289035a260c1f981e503ae339c50487d7167d06b60ff81ad1412077c4ce42898c5602ac22b903710aa1d5c20786de84fb4754129c0ef010e07f49b98025000a00ac23a80c5139609f41298f5f125e101a13ed3a3153d08160fb8a5d040a00141248a0d270e1eec3b080050ac6277a124c005004a272a102c0ef040907b64e581ed1405021e01281fd000a00ac04380ef0922187450289b51396277c0558865262a41b207dc249081e4e8a043c02500560014043845701f62522043cbf3153e2f0c0438c4084a702ac0548a8c840b00940028a5d12924e8c4e5414f8eaa2e3c24a8204804b07f4002814f004a094c1448291141209f44ef42918eaa)) (q (ReplayFast.packedGroup 6 0x16e02d838b00b60b44033809701ae01fc0c2887b05f202b668c84b480ff025c07780bd00b6025c03380b51bee0b5405689d300fe26944b781311d363e6c96a90bc817b02b402d8067012e02d416a9177029637dc4e9807f134a34144b740b5815a016c04b806705a21a4405a8575031e1f043d0912d0842340c05e827f019247d406b887701da061c08040c98cae101c0738c011fd6453460140bd9a0633840c382f50842032205ac0ad012e02d413f80e913a602f40738fa108e2428c97b814b00a20ffc0038ea7010220ca074c06700b609f404b40b5815a019c02d9125012e035c16881f505ea360c24991370169039e32b8c71080e3faa064c30301d902f66b689d2815b016c0338113015a182c13b8af0815b016c03380ad00ce016c04b827d017a274c4d28a3713ce28d451d8def03be16e205ec11301ae0b4434881f505ea33841348d83163a03f40a18613238245e40ba40ad8aea377a04bc06700b603d43e9805b01ea02b403380bd0192207426e8275125a04740628a93054617b404b801302963d3c7a38eeb1ce206d485840c980ce02b407a80c900b602f44e98951146e10b488187030e8e029c51d86291ada090a064c05b017a4494168853905e2159c074806d1cde423410984070192056c52b8b1116061b4c58640c9880e056c57440bd85a209cc18782a520d102b6117806680ff01fc18a8bab03b62c3a03fcb8718460774575406d885210c41cf88d480cf01b4033805b01de01fc176862d26660c7431a896f026a093203fc05b00da01fc0568bb917c22a146608be5077a2f6c3698bd4815b02b403f80c8815b01fc036805b077a28dc4e989510bc628aa03fc05b116601b602d806700fe4ccc04c80ef00da051c0dc80c515263c4495c816b16e62ee45428bcd06da2f9203fc06700fe02f44de805b015a03bc064c0c9147502b638c842105a215d45d487c1069214e417880ac81930c5c4e9407f80b6019c16882eb00fe02f42ba87c11752499c18792350b761f0488a83b322d102f603380ef00d902d651b8a35134a28ec4b78e3d145501fe02d806701de01fc036ca07146a26944a888151429019e4f3805b00ce18d44de805b00ce02f418e806d13a64a340c280f510f60be40e4812f016a0be415d8a35060a22443ab80ab04b2412491c8c50817b019c036827b017a274c07a805b030a21ec17c908320fe07247fb80b518e102f6033806d13a626f403382fb00b6061407a834503920284044c12f112101b6459805a80cf279c4de805b05a2019c03685750d4e0ecc04c92b90f4602f2036c06700b647a44a8806d147626940448a3480db0b4434882fd08e61244482818904ad019e033827b01324ae47954067937a016c033806d07661e8c04c87c1257202f65038a2113ee0c8c79686791e4d01b64f380bd137a269416e806d271502f60338a3b023e016a033c9e700ce28d44d289bd0113077c15d90411429019e0448067017a30947248a9a817b016c1688a3b1c9224cc6ea8aaf15722a845428a77156a17a422381df05b24cac0d0879680cf022402d82d100ce30945c38bbf181a24cc6ea82e51836307c1ea8c170bd2111c0548075265604e40734067817a24cc03340bd975a31ec62e8815189502264f38a37134a26f416c8089271628ec02d8a350eba1f7c50a84810a1e25bc2cb81df0b9615444a882d105ee032405e864f123e0862044c15f0112308a0afc161134a057c06e82bb060e28520b0c0dd18762f141be8b9282bf2f7c40a8bcc819326f42038099257228d44d281df1e3d019e194831b1469016e03383af00b501b63ab90491b5e2852030d39501e9016e4c5806100ce032403683f500b501b650380c900da279c15e806701920184510815f05c6466c2108423087615bc2b2860b02c228ac888878501fe147c33f867d04ee100c4b789f703c2016419183010eba1d6c3bd86fb019e02841ff833d06c50586230862f0156418c3cf879b0ec21d2c40987751c361ae409689a480db019c030806d13a5057e03380c900c2179c51d40c9946e018406480ef02be4cec1678951140e288428a89d30c52029c17484690d1a483c36687030e121bec3a386d9019e090c0c9922b04e628544b7841f02c20f143324193934a455450a415f80c2019c0af814f1475057e03080c90a2a03bc14540c982be279a031c0c900c5057e51b815f03820b7415e819282bf07040af80f48383018407a80670382018c51d4259814202ac89d8c7280c70b3c884814f0b4e018a0e0c06100ce032451d4193860a1d5c82489d30c5237fc95d415fa26e28dc16e82bd060a1d5c8249295145504b62c68e068207092485b4061931626f4033810300c203bc14b812d02be026451d81c105c61a3495c81f326760b2c4a889a5014e483c93c8701266a25bc12c819282bf0264165842505e24c6c1d38e6f23e203144de92b91ada3c2a096c29700ce018408180ef025a057c4de831792a2222451b41c1a67629243808e2d12a1057e0e08be4825b03bc096815f05150a5e08189d280c3262c4de89e700ce040c07a89d303e60b5c95c809901ba0b045108297134a0ebc17c8317140e1a342238061145644ec0508343069a1cec3c08259041610740cb819507250d3637c80cc86870b5c180918d0eb5018640580ab00c10a5e160817f03ae1dd4698875884b3) (q (ReplayFast.packedGroup 6 0x1bc0c9811b02b6062412c424f85ca11741398445049d09ce50d832b148d096611b8258831300ac9ca83a7037230c41d482e508ea4db4205818882b7056c0374243a6da0d1a0adc24302b50966172845d049f23e423d80750f5e093c17581f504ce365c50e415b84b201d422e823708f61ebc824815b14390966172823711f1090e121825900ea1114172927b01421f44127425984860b949814243805611bc00682e526da23e403a927b274602843e88bfa831307040c488f8843308642cf8597157d08661218aac836b08644a9411b832601bc000811b0056044c1d38959042615142cf894a8237064c0378001036a046a12bc2c5107a25320dcc2c70371046e4a9825704b2084c4aa893d12ae252c08d830b12761ec41398ddf10024f2c579425984ae254c4ab87bf1295095e015845109560936460894b12b225342208c56848716545534239957a20f455841c58472071211bc44114520cac508422f854a0a64942413ba22218f4188813b0b4630dc02585270cf90896220894c843711145184219927a034c4ab4213888a110455942058882288a0d0c6ff2201061e22089a081c30ee4054844108ba035423c927b0f5e1ec4149904d0f321d440c380e0816f4e54012406f932a0004037819304a6044c497893f1356111422e847b016e1ebc13a82eb0a9d02de49f89ab107e265a037c001032626a449f806f016e0bac0fa826708ba26844d6890b21e902de4cb8cc1135901be129893f08ea02dc22e81a1274626ac4cb806f0506233c93d8c2b134502de1638451071612ac87680b7080e3d7c05480a716fe0e443e741b984e644ba07dc0a901f5068622284411749064e00091d4823f25e40f289a680df047c4d4400181de01bc000899880df03bc0378001136105d680290211f123214809415f86aa472467a408d930a4ecc50d4087810e27a2037c15f000201ba043c9ed12fe278c4f280d3212e1d02037c06f028e06e2037c025032601bc0ba847307b603bc89b81f505fa1a4c06b8205059e114404381a1068901ce2cb81d90aa501be0c9821301de245423982fd13d227844bf884913d6278c4e385970616076416f82370f5e1ed43d987270fbe1bec47a85cd00de01cc286834501420232109c19302eb05d407789ed13c225fc4f5863313c5081610289ec832703bc0c989ed01de051c102c9e913c21efc4bf41fd815618ac1ee41db815618ac36f87ae838311d42058fca808b01142a683d0830f0e6c2c5415b9b5e056a0afc00101de27bc4f184410bb9056e4138a1682030b9c41392951479021e21c914680c70bbc4964001800226540318001106a26fa031c001075e021a000c00100c60094080815b02ea269c4d0844102be268c22b885503ca079c4bc873112b9057e17f9137030e265c4cf897905ae1164643415b820226b44d084410f060af40ad8978820326ac15f81011346115c08fc83d134104064d582bf088a44dc4cb82d719ce11644cf4063804a00044d4815f1346115c03183af134e047c4d581011136265c3d8821b1002034c4bc406382be268c22b89ad05ba018a0afc8af074a26b422d899705ae018e089801713550006000802502be018c0e0857f1bbe4dec0ef81db12e107060318c78834302cc82b415f8342018c248861d05b206e463a936702be4db46b8871f130e156451141b9859a06ce248910909fa2d3a031c1a10cbe018c10282d90342197c03181b50372116423982fd05fe005c0d985771b9e377c229827f247a25d442b89d88367116416c9367036506e65098a1b08ae005a0dac3af005506ce9b68ce6834307f40d0838b021a0b640d9899314520af42208ce6836706cc2208987108a28420d9c2d919ce32d415e859f130906860d082d9021a005c41a8a3e83430ebc1124189836a3eb2086c45b08b22872000c10d0001047e16782fd0c160c340c4410d804a04340d0811f05fe15fc6ef8139030e28bc4b9938721f224720c3c57f1bbe22ac08f82fd226e09fc2bf8de3023a212c0c38734834304340c9937502ea0b6463a8a1908b204e487d419382ea0b3c30581898d4e44246e3877e82eb179c031410d840a31ac166810d05fa1a4c06b81752212124427e85430922442427e82ff226e191c6a8856d1bbe09fc4eb90ad12e505d60c48174831f4e1c1858a1283130b640c493930659062600b8459142d05d610d8a3f13b2077c81b875f0f2a05869b6830b1435057e9b6936705b2057c87d84591435057e0eb81df16d504361d7820480030434000415b88a215fc1f9410d821a052e1c58024828f0ebc012410d821a00940898a44821b04344c78845143104360898024800304340a38a47148a11140a58a33270e04043d8800113b5052e5238445074a276c2b1875f0f2a0c2c50e4147804a051c284844505b20ebc1568a16828f116c50d8daf102e1e5487a8a26821b0b649b3810d1322264c4c284450559043616c81d7021a291c50e844508b243ea086c845021a286a0a1c445138504e62208a24826b11149548b26823f0bf418640018c220002089c4512335040622b84e481bf0354053885b01be06d40d9874481d34d2484540e785b6166a064c2b322b213442ec40bda5a649542ec409181223dbc2858f491d1502d6161868b16c102c60f9813119ba02c48e94097806e0cda03fc3fd14d1019e8d08d550c31) (ReplayFast.packedGroup 6 0x2cc1f48641235642d41508123066201f40ba403780ee11d4015803701d9021e043869521f9021e7e68c2f1d3500de100804500ba008413b811305f206bc89d80b307d2100c05091ab05560a740c680872486140423f84950f66160c37d80b9119200da05cc39912ca033c05c8169205e401c81884271dc102e67e18ef91daa03e47e8408783b601f68738bed26723f3203bc201008a0084015805d04ee044c17c80d70cf2087411082150cee44d48f09021204e3f2c7c481970b8a0594568405182d23af2015c201008a0174100804500a2008423a80870a6a149405f840500561a0432e807702da351c03e4077a1060732015c475004214d4202852b0402011408982f90c0a00ac03b816d02aa0e1c05c40bf804214ac2928201008a044c9b680ad22220a8443d858d08fe1eec3b080bf027e319a05fd3671ffa38844ed40b99f963e2478190271dbe0664260408780a208040228475015a0084089936d082e02cc05c867f0c3a05e4097808726ce4ea44ed8a3301564c9205cc60502f2050432e80ed0d0902ce17c80bf0e6901de0e681c909ea0a82028c201008a01740108201008a0be402880b3227603f405c807705560a7407540fd8402011417c802100a202cc89d84750d0e03b61d58404816702cc0768859221a03f2076c2f9017602fc39a91a705560a7490c40b38d0e19fc1f5806d10b202ca028c02100a219d47f640518402011417c805101da115489d80210bd203bc089936d08f61ec43dd88010ec2021c9b38e2103364a3c603405184020114010860d05f2045c02881510a02046442c90cd025216240e741198402011408b805102a2140417c8119053a073a08cc0210226045c85a86850806467c1008045004203bc17c91ab055611fc3dd876102360e6408c411b919223a4169411993fa27242b189dc822f00840898e8b03b501de0e9807702a2001c8bb80fda3fa08c2075c4ed1a7d02e693491cf06ee1a02059d10d0bfd020e08d8afa80ef148c93484fb03a500de01b823280d304a4119404985f2035c0c28ccf059a045c061402381660122010c025075e080402280fd00420f4c011834500ee012432b83d308ea101c11c404984d24942011c201008a0be401083d301fa11d40598083080e01a40af80251e06404c02491090b5a389c45380dd035e0e1c05c82cf004502e61c38f032026012488485ad1c4e229c06e81af1b8e008a059c13d0dca02e413480b30316046400f406980420f4c23a84071c4e080402282f90106229c012802107a611d42038201008a03ac03440fd81fa0d1424880ef2326080402291090b5a00841e9822f0b5e1a4c45382f9216a072414e916b1106064c01242399ebe404c1ec902c81fb009407e802107a60804022819380ba01a623a840700d103f601083d30402011423a8407004a03ae167869107a60be422890ed0d5215a403b860701fa404c1ca80eb01da3d7c1ec902d0d76064a075c0d701d508be15581f50509087e726821f0b82170c80d421fa046171480e4119823205ca0edc97512e225a4646895a81070aac041403fa6da00fa08dcb09160a323456740ad858e18da01fc977063225ca010c025075e009408d80210402011402e803f00d101de17c90a5039a0724841908109fe0a82034c2f901ba06bc1d58289202601a47818edf1f963af424b849f043e14dc81387332041017617c80d7030a0b3405680c2807f046c0108475080d00ae10f91e08043080402282f9005602fc39a80210436076c1c382f901ba06bc1d581c11e063b7c75e805d007e01dc01186f3043e1bb431190268437061416688f083b700ac23a850680d30e1c78190130092008e76f8fcb1d7a017401180770de61bb40348623032a409c8dc8f88823700941678201008a037423a845107e61aa42b4811b01f9064e28281cc82bf014c0af411b8756102c7818edf00ba3c0c26f81af07560e5c1248ebd275e404c01f86f5194502fe0c5916480db126424a865c808b046c0c9806f0002011403680bf014611042228025008a044c4978c6f20aa2ffa036c193000201bc08d804500da02fe163924e80db00940c9800100de046c022811304ea01b40ed80bf045e11149c387b110020f4c06284751a9e298454c911d270a17a430e821a83b72a5c1168ac4817f02fc1098c5e80db24bc022c02500da0b943e680a30e0e205c02281da8203068450d404588824db49ca8045020228a20edc06d07a6031405483d308ea101c7af40bf952a08b455f406d804a01b49ca82130a2a07f2036c24d058e115c0368445270e1ec43d9879110021b640ed8239127a254c4a68955017e17cc976893a847311140fed3870f5e1e641e98475080e03140fe8a9101563d7a0fec457077225540fe894283b7034c162823880db00940ed8957008b0bc434982c708a201b497980450722171a0edc3d308ea101c0128457018a093c1098ac115662a5c9c383b903b5093e228838b25e63d7c2a880ab152a29840398a8e843719fc340852f0809052e3ab85fa8237046c000806f0326052c10d80b7049e253a117c22f1259086e05b84b90436253c172845d08f623e43d780750569052e0378001023609cc0a5894f04361aac5094005870e0012139c00100de046c12cc94f145a26243968a128313256449e895712aa253442e894282b729041958a168237))))) (q (q (q (ReplayFast.packedGroup 6 0x61415b81f113b2255c23f92530f5d017617880830b5e123a006c02501de003c02e800d08de028c4a089b7137603844dc40a380ba0094228877d0bd20b2c8768551001a11bc07780a3017226244a7847f0f5e1ec482687230e76127478089d124ce25b205cc02500e60abc05184510efa14e4069844108fe1ecc36c80b881a7009403982af014611443be85e90a724e1c3d887b30f221b6499580b9944a17a442892ed12d609b44e740a3804a00342378073055e051c5168a3d0282288a02ec00f00ba0e9c051814301a602e407dc0fb02024e1a07dc00f165232345e540d3814603bc007805d074e2a245e88bdd01c22f62051c05d074e028c07d84450216063c3d8880101a6261a07dc3a7034e28c2051c147147e042c511405d80ba003c05180fb08fe04063d8880101a625ea07dc00f0173051c4df40a382be0176077814700ba074c0e7903b01f5017602e846f00e603bc0a382f1147e26444ab8a4308fe1ebc3da87b3209a1f7c36c849d13b2193c05c81db04da095202ec0ef00ba02361068a3080bb03bc02e814708fe028c3d8808d100206d40708a2701f7073c9d9898e819f033c52f40b98a1e02e2051ca3f0ae628f2041c185059242447d58ad880e7051c08082cb010600040378025008a0e2c876855100e606844db4073950e2a040398a5e8107040404183cb0049020e1298101059643b42bc856908a21df4006846f071608040a382f10382028c30181590c5a026423f85c7266a1ebc3d58245209a020c78c8f8903d60d9c46340a38202094c228877d0bd20b2c87685790ad215441c58149014624fc4a580731279028e05189a912f203ec23f89970f62499c391873b1e022572051c0d501460b940d084130f9a26143809351058207640bf87231c62080c0cf414982020b2c0a389a712a628f44c68a1705ca03ec880807513aa1c14933842f0e5625c42c68a6482030114080800100de25044e18821136d04060a4810103f20e9c4d180ef074e253c4108a1283f303bc08081f903f90836517881b129d07f650c881b129507e622281cf13521aac4aa41d392a6206c51e414981de04042229387028e040422281d302921ec440080d303f224fc4bc93a310ea265a0fcc7b110021ebc3a18147014606d41b888751276250c055815c83a7269c051895282930524080c9ab01de04044ab41cf89864bd20a4c4450ae605220e0c259134506fe2c6889e834f03bc50d895701c2289a0cdc045133227ac4f789b1004a0e2c4bf89e10e5a25147248491138e18744f180ab05be23dc37b905881630b94058408381064d6c49e81071275064e04989e2831b25fc4d8810712c5062e0128147000211fc0c4c2bb0f621eec39d876127160c2414682d900ee26ac2bf81a9041a41c20bcc57f063d05d685f81678a7e3aa20afc00f138505264aa80a31351050622b90f5088217e48da932a827f11045144129871e06a208cc219023229e2091c9e913c21aac2cb8411023f119c32940eb84e203aa022c2010089046e22086dc81b3036448c4119843229c208bcfff1e620f1c81241138ac21fda07ec35f02ce0f9207cc2c1020e4b2a076c559189d03ae17d863f1b55033e5438a81191a2a2205fc815167902e60f181a70b99027604e80d9236102ce0f28828815b0b5c5db408392f2041c4ae407798ea047a036cb6d16a901a619c93ae80a31114521402185f60b340108fab0bdd0086166818503562b940fc400f88ea08040228021001e1f4c07a400f801e009201fccb50e2a1d4c93d403782920992015c2dd002d003e0158051007e003c100804508ba111423d87b110021ebc1b280370972099c9268a451326456c5144037a72a1174222847b0f6220049d189cf006e17cc4eb4051807e003c9ca8201008a0d94010805109722554010895908b6095c49e4051888a003c100804506ca00840c48ad703fa253a01fc03f001e4e5402884b90485014601f800f272a0804022805104ce11749b6847b0f5e49345234051807e003c9ca8242807f003c9ca802112ad003e010847501ea08040228365001d00ae01091d4801f00941008045004211d400780f505e60b1c133830e801f11d401080f5004208040228475015a003c20380c511ce3d7c1d5853f05124084809805114a20d7475e400f84020114015800f015a11d41d5840b038214fc0ed8051204100ae1008045015a11d41d5840b038214fc8108201008a02b40158051007d00ae100804505da0b1c18780ad004211443548221005605947c4405d88ae22c201bd36d04864e8c88e897c80573fe401b90f50f5e4124015834112ed00de5738b071616330452a402b94a6296c1928a58804300941d7802080470a840e74021804612441008045068a0be40108d3d22120aa472488af10b244346e990b502260174338860d045e46ac14e916b046619cc464807d2056020a011c201008a00ac011802108ea0804022802b064209ac1d280370756101429d860d117500de01081130402011406b802b037e0e9423a82f903b60c840fa826b1bba0eac20288bb2172183425d8227010d00ae0158021006e01dc100804504ee0eac934887b039a0aac14e84fb21ba05448bb8232806f01dc1008045004200ac02e8277006e19f4059806d239e21ec0e682ab053a461c003917700d102ce33e82770cbe0be410091112276) (ReplayFast.packedGroup 6 0x4012817901450036006845b008a00fc012800100a2005c077895704260b0c09b847b0aa21ec48488801075e06d200bc03f008a0034028845b00022b5401582e3045a017400b82f9227602840308c1d103204b44484061807e0034022805108b601c200bc957002e251202eca31002e2792015c45b13b200ac4e3405180a20174077822480bb01741718025272a32d407789530b26252a02ec0ef1285014622d868d0002014420a805d05c607cc116806100de0be489d80a1122a0aec966881911221d5c2c6812f23e61d32037c001004a05e449e8945129632241d7895280c30094000817913ca26245098c89075e28b202ec0510882273a028c02508b611ec3dd8761259a271c1718cb513c2164c1d789e8801b01140028959073a00340028a470586111401f805d13b50036022803f000a276c4ac810d073a00040128179000a264c16082d7001a339a022c03f008a01449b68025075e0182028c02508a200040bc8045007e475c17682cb272a01443168099266a0c3c35483670cee3e247e58f3520420594288405180a2330451e83cf143101869d1805193aa0f3c4e64045807e00144ed86ff093900fe0228073007e03bc0378956807f0004039804500c2116c041804501ba01840398051011a4db401f40518002116c028808384de49343d7936d08f5014626d8c4900a101ce022806108b64db4038c07308f50116000802502f201840419395266601c4077845b000208944a6893d12aa254c23d8093058217e43d887f90e76011449d4071810600049998025272a0b2c038809908a205e40309257259202b401f8441040a261c9a9896a807f0ba4012800108ea1c5493d803f0c3a02841d5840b1b4d02b64c4816b145a49fc4b6408380e2018422d91d5226e279416e8a1f17e22792038c06100e24ccc05680ef01062552056c4db189204e2038c147004a00040bc806108b6001423f87af0f7641243b092cd13c625fc4f089e902820b0494b89eb051a06740c6811a80c301c40028001004a05e44c98a2900c202b44f782cb272a4ccc5208a450bf21fe49338976815b00340028001004a05e44c983af148202cc50e4071800a28a40858a46808b0414022405d85ae0434673404584da04f40b94001815a0174022800100e2116c05792cd0ebe1e5487a89a0815f01744cc407180ba01c2039c7bb0ec24b3405c405d808a03bc02e80450002116c05790f513c601cc50840af8f5e1eec82487611b5e4b344f040ad81de0112030c0931451017602280ef001a0014022800113de0b640868b90808b018449f8061008a01744a0806f8216253202ec06f00c2011411282e708b625045c8853d128a01744a940738b3e2dc2037c061000a2562030c06100e601bc08589a080e701cc030818705d201bc22e89ab133e2e444548999016e269a039c06100e300144d6406180e20184022832b136e042c5084071808a0184222800500e2042c514407185ca0014038406180e60cac0568a1b004a11d403040ad80e6001411b853d02b501ce00282e5001a23e403a8a1c80e323e403a8bd280bb02dc4ab400d827e00160a3800f001a00144df400d818e01c4002800d0286017430d80d1019e01cc1858c8d0f7602bc5904073815a01ca067c071018e00140a1805d01a2033c89b80fa81a3001459680b317a1033e0a180cf13860b6c954897a80bb017400280c7028601c44e182bf136e0c2c3dd87610bf638844af9319135d031e00289bf00ba01c40128179000a028e9bd81e512f501c6002800d13610176002806f00ba01140008071106a2a1a039c13517a101c602e8045000a01bc0388bcf00ea4d942208bd680e3117414381df10aa11045e4405d800a01bc000800d008a29fc0d08bba800b00941d780c70216288c063810b088a017403883450142001401282af05fa028c15d80731422061422c830b1dee07243dd8551025e1d8483988910bf60a6c4e780eb12d5031e02e8071068a02840028025055e286c9b68a270616024c1fc407181460aec06384450216268451180711421031e06380a3004a06240b040c780ba028c34c818a81470094002800d018e0034051894513d202e4002865f001a1abc457819b13c9028e0068025000a028c4cc80c7855e02e64f6810b13c5028e006812280e74db4039810b144612bc4c34073947e286c05989908083077c46d4005804a001402083af1479010600281390082009403982010172028c4c780b3143102e6002813900820aec81d8bc112a90106002800d13d5001602e8073040200940518025075e001415d939708fe4dec14687b10e76083c4c381e51445001601283af001a27a40c9800508fe278c4bf87b10f6617e416087f90e761e4437d86d90422103406680d1120e04241af8acd00824842051c3af05a215fc8389073246a4c1c2da80c719e9020e0a0894c80e701cc041810b1449020e0e78073840200340398a3100ba1244883827b068a0fac7f6407380e6003456a8201028e1a0c51f89570922062c1a2939726f64cf416b81e503ce276434b899080e700344f6405da3aa0036039802501de0034010838b00ba028c041814312824e8c4d740a380ba061401082f106e22c8c00391a6810700340398185059206ac2a880ef0106111416186a1126e07f2041c07301de0094006838b00ba3eac16482f10d26)) (q (ReplayFast.packedGroup 6 0x42e0bf80ad05da050c053818103060a54147817d01a2041c160805b028e453c39c80f90416042c3a487070f9a38b409c83a701a5043623380ae8217022c04781f3014e21cc11e84f10266222a080c143026202b2076c2bf058a0402074c0c705760382011c2610a62444413b80230c1a19fc1f5868681ab0b8406a874d02fa494a064c73f028101560bd92b302e50056079806f01de04d400a80d3033a015430e86b5102202f640080e88107078c07540158106067402a85150c7e005441780ed002a20bc02a863f0106067402d85150b56032405e80b301d6031c05b81071ef1005602a825109c2020c28a8251002a02ca076c0b301da03aa041c26d05da0c3c14e86e480ab03cc02d8055028d00be227805a802b01f492a802f1d12055c00a405581e60154086837301a61454063826d01660bcc13780b7010603ac08382c301de04d405783af019e34ec2b0829f0b1a042a041c18501de0ebc0418134821b015413780b70a2a031c13680b305e603b407780eb026a06141648fab021a034c8958aab049634ea086c18505923eac02a8693048d015628a80f3018e03cc02a810d0b8e034a086c0f301de04d402d8147249a1ffc074c8ed017101be28a80c680ab1454179882f01e60c3c165829b04be05840c5825d027a02cc02a80e901d601bc91980c6805700ac76940839a762aaa037c8b525a649541d991bf02d217ac04180610ac201ba074c0f301de03a409281270936441c84040e98b0e05649d3405585e60c3c14d825d027a145441783af061e0a6c12e82cb01e603a49329255075619fc02a40e981d248cc07540e9825a04349d388e101d2228412285b1023504360868559137d064e0c9819f15a62be20cfc5590aae2b2a0c9ca0915a21584589418b85e64a6a0b4cfb71fde05a47524161838e470202ac1610816015480f410b839a02f47c88eef074207a47c140d7832626c2061c9fd13ba27cc19d89fe81470ccc5278520805f00bc7cd4089833e0224056819d01ae0b642ac80ef0112030c051818b0e3d035e07580c381de038406180c7059a067404480ad03be0afc2de80af208206cc06940c383420672044c0d701d602240cf819d0186163415f80af08ca034a06bc19f0112034c64480ae8113068c06b819f068a028417c814301d6061408581c90112031a0d1c19f033a035c0a1818b1199035e0ce819f01ae03ac0c584ae81af06740cf869301ae418406381a1840e02e20cfc0ef01c1067602d8146833704640cd8add0b2a2c020cdc0750b262b8a0cccae115fe167c58a414985621ac207ec235250213fc4234093937e024c51140a5812617e416d82bb08d24b3440286cd0eb21d6c1b087670c4a029439d86d90052084448384c701f904fe22786ac8147028c08081df0291042e1a282fd030a41a48d54071825a01c409f873f0215028e0ec81e50145063e13b8684831b03c401240eb829624f407880ea829703ac0a580f312fd052e4c38199131e063c4c6818d132611a40a5897b057620642c989848297063c4c6846901d64b049b3884d00d625e44be82f3101209ac0fa895b1b2e052a0c6c199131e063c4c680eb08da45b40c6897d13124bf44bc8077024225ec960899100822612090c0a7061204849dd419985b6067430e819f132606640cd8988833f03ac0cf897b0132024c2468f34833f0674314897d0c3a03ac16d8c431322113c16786a90bd2063c4c6886712f206c44ad850f0d9217ea0cec0eb05b6310c4c8844f0cbe068c4c4819f132611a4402819d25bd067e16d898f130e310c4c8910712fa029c0cd861d031e03ac0cf8077069e0ae44c284670f95067e075844f036e22540cec5e90d5a25ea0cdd10712fa03ac16d8c43132201140cd807711ae119c4c2419ba20e25f40a7897b130a119c3f1419981d6068c369861d0ffa25f20c7c3b501d50636075846d22da25f417084631fb241343ab825b13224b044bd884f0376187402280768317112405c40ed816e023439280c680db01b40c5855b01d9062e3258c4c8313260c2ac8a0c821326343978a08815702a40558a9481f704242f980fa8197032c79c4187892203bc457861d00b6051c05b80e1057e35c405c4179803e06a422f803a82d7034c19580ae806f0bcc32880368003000495c41658002316203fc00100fd016e000805a82c300042a04055800201520afc0011525056e000933a82b300045a6414d80024a320a4c0011635051e0008a38828700044e9414180022faa09fc00116b904e60008a2a826f000460f413580022542096c0011655048e0008bbe823700045f0410d80022f8a085c001166504260008b64820b0004534410180022d0207dc00116c503ae000898a81c300044f340d3800228ea068c00110d9033e0008a06818f00044de40b98002288205bc001146d02ce000896e815f000450a40ad80022692051c001170d02360008a3481070004619407380023092038c00116cd01be0008c2c80c300045a34023829a008a02ec4c9237901462278350808b0bec924403f853247d2015c887032e06647674025800227da00bcc4313e5003e6c68756801b000487840058ab2155c59d4001801e00941d7800d137e005c00680010286001427989c4800300340128001075e26fa000c00d0002005e4d880ef001a2504002800d138a0f3c4db4001801a) (ReplayFast.packedGroup 6 0xa8c200813b25fa07b496085a508de007c119822b0c1a19dc13b91bd03f6411473c81931f8d007e200813b03da18f47d9801984ee088433e83b109ea2bd2009c05b090a00bc16886a9005e016c1d882d1075a028c04180190026003c94f8691213a15442b5857b01e2015c00f807f013208a48bb92c100aa05d200fc085070a0044867401980b61234009805b0762003c1d6802f05a2028c84e856b0af6006402887850d0a13e49d74019805e0b4402d909d0af615ac7d586a907620eb4051846b0026003c94f8691003200448bb8385087a443c1df892516d20d2c0b3401980b60eb4017846b0d220b4484e856b0af63eac07883b10146004c007929f0322006421e83bf0092047410d8055034a14fc1528ea903a245bc0238f9c80330064498916f0e2646fc32a90b704923a2c7f4819903363bf200cc00f232e146c7544013805e0b443548013005e0b442bd909c8027016c242802f00b60ec416883ad0146004c041800f0d2205247d5843d213a15ac0788385034a00240088019044222dc0b88ea9217e42dc983838304e20302009c02f05a24274009843300b610ac017808300be0eb42f088eb0ad610dc03983b1001e4a7c34892c1006e19dc04c80411d52009406c83ef06963d440bc801f022a01c2009c05b005e020c2f088eb0af615ac34883ad0856178421b83b1001e117c30b8223044200ec009804906964eba009c00f00264eba041c48d00b501fe4568f56805b0464054802c80e703cc02d40718126035c0f38510808f3f9c7d98efb008e3fa2024c4330782017c00f402b867e003a006c0150019008e06383a702aa022401180150f72057c062802b02a2001c591815501124e0c0248071020e052a038c0831e7901260aa807f020a078c79e402b8112008c00a84e1026a0b0c0ad868b02860b840f980eb03c615640858a6e80470e9c0aa82f1011200340af80c51cde02b40ee81011e89003630a84b106d62482000c0f1011202341d780f10112023400083b3001d00060788089011a0be4015805b0002147c2d490ab0a661762000c0f10112023400682f9227602ec1ab8103226e00040a881cd01661754043400181e20224046800d05f244ec05d8357020600ac89b819d030e03bc298804901da03840a683050eb61bec050802300020332024c3572156174c094402b801a0be489d80bb01e2022404683b3001e040c0788089011a003489b82f9227602ec02485d50bae42ac0e684fb02a2436c0b6802b01d501261ab80f1081624a2006c0f1011202343eb80f1011202341d783b3051203bc024809f033a00342988d3b001e163c1cc8277218e03a4039814d060a1d6440086a10aa206a403892c7019d027e02480f1011202341d98289001e128c97f84090baa24a2024c0f1011202341d783b30512012404f80870165027e0078527080a0ccc9d74087801e0e648638086809303c4044808d009203bc078809f04fe0292006c00d0cae10248164073824604dc0648072814b003490b409f811202342d58491068a42d40e640959d52003a02cc323001d01062278691006e3aa424282350942127c00940378666293c02c40259e5e39a41af8f2c802742fc00880131055000600080c6802f0ed402d400f831a251c00b89fd004a003c4ff846d013e277401b804113f24a7c0a592f903ae266a01bc025006e27ec00789ff0b4a272400b89fd013e27740c68947258226cc090886f13364bf44fa4041802e27f4012809f13ba00dc4fd81e503be260418e899a801f06344a3801713fa009401b89fb258226cc17480410186277404a89c9024a27e443381e52716266c0078980812b005c4fe8025006e27ec96089b30186277415d818d2412251a020c025012a06344a382e9002e27f4012803713f64b044d982bb0376039c3ab89f5209a1004907809926c500de012811f006e27d40938c4913fd00de01280f3024e27fc0c68947006e27e402089dd06121d5c82492b513e100de0c68947024e27fc234801713fa00942de929f01d604b44e480c313ba0af43e580a113e602944d982cf027e181c01c80ff006e27c440f899a825b049c66089fe8083009404a812713fe33044e4812d13f2077c0f281e7133601044c0412d88d2005c4fe8025253e03ac15e81e103ae4c844b2899b02a61d5a093c025023e005c4fe8025013e277432f82db024e26cc15d938b0d061d5c4fa8743220e272413d81f3014e21cc6ed861d269e01144cd4127802e27f4012809f13ba0b3c32d834f13e627244cd86d313ea053c4fc81df11ae119c4f840c381e6009200bc025002e025607989dc80834c644b24017824e27fc02089c9004a03c434c905f128e11a409289f9109a266c00b89fb05ba0bfc4f980c3089226cc95480951301005e09389ff05ba005a093c025008227242d289fb01e2251c16d8016808301044fc8125876a009208fc0f1128d010634c905f031a251c020920913fd010608f8759100201044d988ed13e501060c6894700821c340a54041831a251c010899b008227c208fc18d128e2194196811f136600844cd411f8cc22602030c37b023d016630491cc809300541d980f5226e10247f68fcb0502012405980e103c23af402c80608237031c0a181350bc602da085c0f5026a050c053817f015a0a54147817d05da016c8a7810b028e1ce405b85f501f1))) (q (q (ReplayFast.packedGroup 6 0x51446580448043021445e401d804201842968059003a1324265805100e9007603483870a5a00742648e43099a125c24a8047271e42dc0089027070a0f82010c0210a5a0e1c2648529092e1254038806b1c860edc85b921b0022001c1c28089003a11ac72183e11236027476180cb1ec5022623583ed09161da203ac5570ab601d2038c4c9099601bc03080710ab6155c296805900eb2e2c5ad4071899a1324296804680df473402d4021899214b4034806b271e1234010406b80c22e2c2ad80ea8043008475b40698a5214b41c383b680cb211c0228d5480c73e040338e8480c314a4296805914450036079800c8047008c61e855b16b1015e80d900d00d23ada023cec3202e019c80440419d6e3ffc007901a804715642ab8b488043019c8064017821203ac2ad8188800b27b40028b430ab2044c5044015804202bc00080ad002a034c2cf800d01c2016c0a382bf08c90056044808d0002005407580171c92098c6a885270cda01f40594017816e00340708001015a0b6402d8147188602e200ac00d01c200540698021000202b442280ae802b016c0a38015028600340708017015a441c00081390c0204d200bc017026a003407081d700b6051c46d80ae802f016c0a3801502860034070847322da02dc00b87748043003407a4015833a003407082bd002a04d4086806a802f1d644008022802b00340708001015a0c4c04f80ce801b00340a1805b028e00540758017015a000409a8021016e029c02087ff00450106170904d021a038a011d15b0171008600b80ad00420d940634021804600840574023801a050c0f98201002e02b4000813505da016c0a3801500e203ac34580b7023604e411f80d315ae023406a87ff112d008600b80ad000204d4233800d028607cc00b80ad000204d4170815b05da016c0a3801500e203ac34580d1014e213c88180d50e021c0c38387390d9e1d1c40b817d0306060411e812f09e2072c010858d01664bbc13c80d300320902010c1f3020e03e4099820b01ca023c04586d4802f00340a18017018e07cc00a80eb05be016c0a3868b01de056c09a8e310e02018200bc017016e24b4077813502b60054075817f001a050c16f805b028e01c434582f101a638b438087050d9e1cac05780750b3e07148aa40178cbe03bc00b401581de00340a18015016e0b2402d8147026a330406982f1004602b40c28021018e07cc2fa805724a603da011c015002f04d40068064802b0b2400680ef026a029400a80630fa609d404680ad0fd644bc0694015801a03bc052813502b6016c0a3868b0286031c0f982c3002a02b416f801701a6008c0238e2d01661c0438182790d9e1d1c11e81bd1de9008e0a18135014a38b4950815c802f005405680c7001a050c1b8801901de02cc09c80b10269005602d8147002a034c6c98371011a008c0594015801a050c000813505c2029417680c703e638b43818747047a04bc895400d80b6003400a80ac801b01bc02080b301de051c00b808d058602a400680b723f602e2054c0ef02d604d2030d101015d015e2a881aa8083010407582c924cd010613680ef026a0b940a38017011a1a2c0ad82eb058a07640bf8057018e0b1c0fa8041209a1c9c6cb874d0f9a034c09c864f037e2e2202bc17f011a07640a38559026a0b940ad80b50e52015c05740418ab21c843ff887d1b761a7200bc015015a04d400b80b7015e0ebc054401785d624b4063887501d609bc0778015026a02b40578017008202ca00bc53122021c0440080170bb20ebc2c68061019d005e0638017028e15442fe80b88083041c0ea804080cb0b9406e80b70286029466080d305e202bc03a846722021c14381872b0e8e019405981b9018e046c42790c5027101960a181af0202112c0d680648153440438187470e0a1cac38088010656034c03a82e5035e037469d8763018e03d405484b9037204e40a180a501664bac03281010b1a0a42054c0dd015203d425c81b902860c9c05940a58286029c09a40a39f7e3f0c0338e9a81433af40508069204102862469012813f02241d7808c81233a5c0338fbc810b0a648ca408389f246ba03bc01315ed01ce00d823b0fdd018e164892d054a4a14079827502c6018c1b280d3015e02b42cf80cf026a02bc03080ac80e30b14075400f86be003a034c35d001d019e1ad800e80bf0d64007405d803203f202bc1d9038501562e8805c80a300bc9c04049a582016a023c2df01bd01060aa80908077004c2c24037899a025a00fca2d003300ec00f84010032026497d82a725fa07b4237863d09160ed48d08d5500ce19f427a804b0a9600dc1f787d48077007c97d829903da113c84e92a50c12004c1d69188806f007c200863d07f607b497e8d55115e16941d8916300d2003a00fc3a701c222bc09a82db00320674063938b017a1d6200cc8af00320e9c07a40198c7a100400c821702760ec40f684f525f60a64151801f09da14ec3408229115e4bf42d28a6322ee00965778172803f18f42008019042e0ec40f684f502764bf413b87e880330eb431e83a708024bf409d92fb05460a6415288af03da4b0400f8037007619f4342860d003246f48228a4b00ee00944f4403b876213d429d860d03ed00de31e840104ee063c1d890df001e01fc90d93ae804b26640ec80bf1675007e97d82a50532) (ReplayFast.packedGroup 6 0x12004c00d099201a40018b8b099e133400080631f1e40247728fcf032a009c0f38b39167500160008063006600140c9806d0046079c0144007892e1254019806b000e01943618299001200bc02640098066001c03288d500d61b0c152829915ca0044034800b0002018c2c380510011004624b849500c601a494090b7090e01da004c009003a3f2a005c4950ce2010a004d0df043d001e0308069006635540048063002243ac03282fb0d26001c8b791c303920ac41f8400980d246fc003c051000e00cc03480090032013a004c007006635540228671009d001e035869300c601a419a8009000e43ac08891bf0016018421e400b80d2018c19a800b093200cc1e1801307c60192009c06900c6437c023400180c600cc03480130002431c0d4805100c2437c19983350a2e125400390b7002e015a000c05100d200c4009800100c600cc03491c3025646fc038801100c243ac00a85b72342355402e80190082146400b8fab007e0fc43604015806600040318069237e0164029916f002600340d78085007241cc00b8041002a00640aa917700fe3d440b8867704ee024c79b8ecb00f23c5a009c00100c600cc034805b230642ec17d8045002646942c38cbd005e0da414e80512756013a009c06900c600cc000805b230642ec17d801300aa46f4269801f00a2013a00fd16f2255006627a804280030004031803300d2007c8638019007a45bc0e68177097e2b8200fc001001d00660348051008d003e0348051001d0006019800109f601440e68a6d134d00060198069008600040359109101e01cc33780190066031400f80ab1ebd00060198069000214ec266805100621c4c90d91770fa900060018001006601a4021806300a20164010802b005a01fc04180750ee602048bb8035004900b6031806924360ccc018402b8066014413b8099012600cc5d78f328043000c9c7807b04e219dc13b816f02e203144df802b006e2ebc010402b805a29b48078b9f00562e9a016c02d0d1101ee0188097066e126c03f400180f6000c03481ff0002018c02881cd02de04f40188097066e458c03f407b80d207fc019853b099a019e02880308043403c01090008077129c01d925e8043019c75c401d803a171481040158042005203bc08900290196032801480eb0fdc00a405d80ba0052022c045002901ce423801480e311ac00a406b88da0052034c3b10029018e1d6801480c3122c00a405f80b6322a007c00f0029016e03b81ee80b303c400a4051891a0052027c3790129011e0508014808714fc0018536801f3af43ee800f204100f6043916f00f900ce1da8014806340140358ebc805348a42c9880c804f2b24565402189ea14fc29d92690ce2019200ecfff2036017c806401b8b8240a2001c003099a1324296802722de006c7528fe300ce3f6a00dc003099a3f7400e84c9099e14b429483b703520e1c02d802722de1334265852b09660554034801b00b200a40108e7e8053065c07d909500f50076246852d004e45bc266801c804f000c294852d0a5612543f0402180ce3dfa00ec86900d61f7200dd0032022019c75d400380361324001816f00d23ea200dc1550a5a132c26484cf00c2009c0188003271e486c00e83d30966008400d90251ec23e34465903512460654771401b80620554259852d0996132426780270006486c00e938f07a6018401e8495216e0084014801b065e1d943b690530dae1d3c278903511963e1c06d810f1e62080404d401b8a5614b426480270006486c00d92231eb5006e01883c702aa12cc29684cb0992133c0138003243600749c783d300c2125485b8021099a006c01991771e2d006e3859053003640d44659177022d00ce01483d309660d4c08785f10bf200cc81a88cb1db900ce278807280433a0473a8ec11d6e00cc465903509e2176c00d823b0e2e1c6c84d90c30f520cbc08785f90c61000e0348ebd099e3e24030816f1f5a13242948197000640a46aa802101d500f6781852b0a5a009c023803d00c205bc1b784cf096612342048eef1de63bb41f3819700863c22023c4c91e0900f6018802700c205bc26784c90a5214b42958497092a055472d8e591cbe01ec3859053216e00f48b8806300a23972018c52900c20554018848d0992132c8e684cd075a2e2c00b8ffe8063133c26684c9096640247be8eff032e016c5c58edb02b20e1c46940278a5a132426684cf00c200c40278155008e3fec7558f7d004e131438590530e223bfa027c16f1f4500c6027848d0061013e02780318a5a00c4035c067202500c60188ead00d31234027c52d0a56102a018c16f0a5a14ac018804f24463a3a018c70b0062133c296852b09660554034803323d901a69118e7e809f0554030804f20a62b1c8b881af00c714a46aa8ec6806301840b784cf0992132c294852d02aa01ac018806900c63ac47488ec1098a44fc3859053158e45c40d78d551d8901ae7338e631cc239ac0278033098a1c2c8298ac722e206bc6aa8e6c80d301ac1e38061099e132473e8eaf0412065c034406b878e00c4030816f099e14a42598155003a0cbc3b2876d20a61b5c06d8e77009e2b1c8b881af1aaa3a0a034c01d096d01867e58529092e14ac296806100a23554465938f0dce12340b28fd080a305bc028840a80c3133429680a280b302447e04051839a)) (q (ReplayFast.packedGroup 2 0x1447e5801b204d0016034806300060ccc0074003800200cc003908100060014034800b001240ba005c0010066001c8408003000a01a400585c300123f3a005c0010066001c8408003000a01a4819800988be003a002c0050b7e17147e84005a06217047e64003800e142c26484cb1716000c0378009001a) (q (ReplayFast.packedGroup 1 0x2a000c00500d2018c00183330066000402d805f0086001c025854900a2002404c800b8062486c3ea4009809241a42c3400780c600cc01d40018002) (ReplayFast.packedGroup 0 0x1a4000800300c60ccc0029177237e019a002c069000a000c031833300a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31947 : (runProg 6 (evenMask 217) (s31947,get4 s31947 0) p31947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h64 h72 h76 h78 h80 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31947 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R Z7750 u44 44),(R u1 Z6 1)⟩,⟨Z1307,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1307,Z1307⟩,⟨Z2274,Z5693,Z2274,Z2274⟩,⟨Z2970,Z6580,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4180 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1465 u76 76),(R Z5239 u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5871,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R Z3101 u128 128),(R Z6801 u68 68),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5396 u103 103),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2614 113),(R (R (R Z6100 u64 64) u70 70) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R (R Z7154 u44 44) u71 71),Z3462,Z3462⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1906 109),Z5527,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2781,(R Z6408 u28 28),Z2781,Z2781⟩,⟨Z3672,Z7536,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u14 14) u78 78),(R (R (R Z7822 u44 44) u64 64) u128 128),Z35⟩,⟨Z1348,(R (R (R Z5173 u14 14) u78 78) u106 106),Z1348,Z1348⟩,⟨(R u109 Z2313 109),Z5742,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3002,(R Z6646 u44 44),Z3002,Z3002⟩⟩,⟨⟨Z512,Z4254,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5280,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R (R Z5984 u68 68) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z6832 u28 28) u44 44) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z928,Z4620,Z928,Z928⟩,⟨Z1712,Z5431,Z1712,Z1712⟩,⟨Z2661,(R Z6154 u71 71),Z2661,Z2661⟩,⟨Z3527,(R Z7232 u88 88),Z3527,Z3527⟩⟩,⟨⟨Z1128,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1128,Z1128⟩,⟨Z1996,(R Z5563 u103 103),Z1996,Z1996⟩,⟨Z2810,(R (R Z6448 u64 64) u128 128),Z2810,Z2810⟩,⟨Z3733,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4141 u14 14) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1383 u28 28),(R (R Z5189 u14 14) u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2330 45),(R Z5796 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3033,Z6680,Z3033,Z3033⟩⟩,⟨⟨(R Z559 u76 76),Z4316,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),Z5310,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),(R Z6014 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3260 u128 128),(R Z6875 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z969,(R (R Z5060 u14 14) u78 78),Z969,Z969⟩,⟨Z1782,Z5459,Z1782,Z1782⟩,⟨Z2680,Z6212,Z2680,Z2680⟩,⟨Z3570,(R Z7313 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z1170,(R (R Z5124 u14 14) u78 78),Z1170,Z1170⟩,⟨(R u109 Z2122 109),Z5606,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,(R Z6488 u88 88),Z2844,Z2844⟩,⟨Z3771,(R (R Z7653 u44 44) u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z257,(R (R (R Z4162 u14 14) u78 78) u106 106),Z257,Z257⟩,⟨Z1410,Z5210,Z1410,Z1410⟩,⟨(R u45 Z2394 45),(R Z5834 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R Z6750 u68 68),Z3054,Z3054⟩⟩,⟨⟨(R Z746 u16 16),Z4366,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1565 29),Z5336,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2576 49),(R (R Z6058 u28 28) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R (R (R Z7026 u64 64) u70 70) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z999,(R (R Z5076 u14 14) u78 78),Z999,Z999⟩,⟨(R (R Z1839 u40 40) u44 44),Z5499,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2754,Z6350,Z2754,Z2754⟩,⟨Z3619,Z7389,Z3619,Z3619⟩⟩,⟨⟨Z1212,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1212,Z1212⟩,⟨Z2217,Z5644,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6536,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3830,(R Z7699 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,(R (R Z7762 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1327,(R (R Z5161 u14 14) u78 78),Z1327,Z1327⟩,⟨(R Z2293 u76 76),(R Z5717 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2983,Z6588,Z2983,Z2983⟩⟩,⟨⟨Z459,(R (R Z4186 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1471 29),Z5245,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u80 Z2474 80),(R (R Z5951 u64 64) u128 128),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3105,(R (R Z6806 u68 68) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z900,(R Z4487 u106 106),Z900,Z900⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5401 u106 106),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2626,(R Z6120 u71 71),Z2626,Z2626⟩,⟨Z3467,(R (R (R Z7172 u64 64) u71 71) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,(R Z5543 u103 103),Z1930,Z1930⟩,⟨Z2785,Z6416,Z2785,Z2785⟩,⟨Z3684,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4129 u14 14) u78 78),(R (R (R Z7829 u44 44) u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1353,(R (R (R Z5177 u14 14) u78 78) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z5748,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3006,Z6654,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z519 12),Z4265,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R Z5289 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z5990 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3207 u128 128),(R (R Z6841 u44 44) u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z932,(R Z4663 u106 106),Z932,Z932⟩,⟨Z1733,Z5437,Z1733,Z1733⟩,⟨Z2667,(R (R (R Z6168 u64 64) u71 71) u128 128),Z2667,Z2667⟩,⟨Z3538,(R (R Z7241 u28 28) u44 44),Z3538,Z3538⟩⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z5112 u14 14) u78 78),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u104 Z2068 104),Z5576,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2820,(R Z6456 u88 88),Z2820,Z2820⟩,⟨Z3739,(R Z7613 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4145 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1390,Z5193,Z1390,Z1390⟩,⟨(R u45 Z2335 45),Z5809,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3038,Z6694,Z3038,Z3038⟩⟩,⟨⟨(R Z563 u76 76),Z4330,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),Z5317,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2549 113),(R Z6024 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3318,(R (R Z6905 u70 70) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z980,(R (R Z5064 u14 14) u78 78),Z980,Z980⟩,⟨Z1791,(R Z5473 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2714 113),Z6244,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3578,Z7323,Z3578,Z3578⟩⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z5128 u14 14) u78 78),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z2157 u44 44),(R (R Z5625 u103 103) u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2863 u40 40),(R Z6496 u28 28),(R Z2863 u40 40),(R Z2863 u40 40)⟩,⟨Z3794,(R (R Z7669 u44 44) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4167 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1441,Z5217,Z1441,Z1441⟩,⟨(R u45 Z2398 45),(R Z5846 u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z6757 u44 44) u68 68),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u80 Z756 80),Z4381,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1569 29),Z5358,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2586 49),(R Z6068 u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3359,(R (R Z7042 u28 28) u71 71),Z3359,Z3359⟩⟩,⟨⟨Z1008,(R (R (R Z5080 u14 14) u78 78) u103 103),Z1008,Z1008⟩,⟨Z1847,Z5503,Z1847,Z1847⟩,⟨Z2768,Z6362,Z2768,Z2768⟩,⟨Z3635,(R Z7490 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z1222 u8 8),(R (R Z5144 u14 14) u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨Z2946,Z6548,Z2946,Z2946⟩,⟨Z3854,(R (R Z7714 u28 28) u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7779 u44 44),(R u65 Z24 65)⟩,⟨(R Z1333 u28 28),(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2299 45),Z5722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2993 u106 106),(R (R Z6599 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z474 12),Z4194,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u29 Z1475 29),(R Z5251 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2498 49),(R (R Z5960 u68 68) u71 71),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6815 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,(R Z4563 u106 106),Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5409,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R Z6130 u71 71),Z2647,Z2647⟩,⟨Z3495,(R (R Z7187 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z1095,(R (R Z5100 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1946 u40 40),(R Z5552 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2793,Z6430,Z2793,Z2793⟩,⟨Z3708,(R (R Z7563 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4133 u14 14) u78 78),(R (R Z7839 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1357,(R (R Z5181 u14 14) u78 78),Z1357,Z1357⟩,⟨(R u109 Z2321 109),Z5780,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3023,Z6662,Z3023,Z3023⟩⟩,⟨⟨Z531,(R Z4287 u106 106),Z531,Z531⟩,⟨(R u93 Z1496 93),(R Z5294 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),(R Z5996 u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3232 u64 64),(R Z6853 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z941,Z4711,Z941,Z941⟩,⟨Z1757,(R Z5446 u103 103),Z1757,Z1757⟩,⟨Z2672,(R Z6185 u88 88),Z2672,Z2672⟩,⟨Z3545,(R Z7273 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z1149,(R (R Z5116 u14 14) u78 78),Z1149,Z1149⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5583,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨(R Z2834 u103 103),(R (R Z6468 u44 44) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3759,(R (R Z7629 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4150 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,Z5198,Z1395,Z1395⟩,⟨(R u109 Z2363 109),(R Z5823 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3045,(R (R Z6706 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4338 u103 103),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1535 93),Z5323,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2553 113),(R (R Z6032 u70 70) u71 71),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3325,(R (R Z6959 u70 70) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z986,(R (R Z5068 u14 14) u78 78),Z986,Z986⟩,⟨(R Z1814 u103 103),Z5478,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2734,Z6258,Z2734,Z2734⟩,⟨Z3595,(R (R Z7336 u44 44) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z5132 u14 14) u78 78),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z2162 u44 44),(R Z5630 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2867,(R Z6512 u28 28),Z2867,Z2867⟩,⟨Z3813,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z318,(R (R Z4171 u14 14) u78 78),Z318,Z318⟩,⟨Z1448,(R Z5227 u103 103),Z1448,Z1448⟩,⟨(R u109 Z2421 109),Z5854,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3087,(R (R Z6768 u28 28) u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4388,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1583 93),Z5378,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2590 49),(R Z6080 u70 70),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3382,(R (R Z7100 u44 44) u71 71),Z3382,Z3382⟩⟩,⟨⟨Z1030,(R (R Z5084 u14 14) u78 78),Z1030,Z1030⟩,⟨(R u104 Z1855 104),Z5512,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2773,Z6378,Z2773,Z2773⟩,⟨Z3644,(R (R Z7505 u44 44) u88 88),Z3644,Z3644⟩⟩,⟨⟨Z1254,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1254,Z1254⟩,⟨Z2232,(R Z5672 u103 103),Z2232,Z2232⟩,⟨Z2956,Z6556,Z2956,Z2956⟩,⟨Z3860,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R (R Z7793 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1342,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1342,Z1342⟩,⟨(R u45 Z2304 45),(R Z5731 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2997 u106 106),(R Z6636 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4219,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1484 93),Z5257,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z5974 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3158,(R (R Z6823 u68 68) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z923,(R Z4596 u106 106),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2651,(R (R Z6142 u44 44) u71 71),Z2651,Z2651⟩,⟨Z3501,(R (R Z7214 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z1111,(R (R Z5104 u14 14) u78 78),Z1111,Z1111⟩,⟨(R Z1975 u70 70),Z5557,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2801,Z6440,Z2801,Z2801⟩,⟨Z3716,(R Z7576 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4137 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,(R (R Z5185 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u109 Z2325 109),(R Z5790 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3029,(R (R Z6670 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z555,Z4302,Z555,Z555⟩,⟨Z1500,Z5303,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z6006 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3237,(R (R Z6865 u44 44) u68 68),Z3237,Z3237⟩⟩,⟨⟨Z960,Z4722,Z960,Z960⟩,⟨(R Z1762 u106 106),Z5454,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2676,(R Z6189 u28 28),Z2676,Z2676⟩,⟨Z3563,(R (R Z7286 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z1156,(R (R (R Z5120 u14 14) u78 78) u106 106),Z1156,Z1156⟩,⟨(R u45 Z2084 45),Z5593,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2838 u103 103),(R Z6476 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3763,(R (R Z7641 u28 28) u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4156 u14 14) u78 78),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1406,Z5204,Z1406,Z1406⟩,⟨(R u45 Z2384 45),(R Z5828 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3049,(R (R Z6734 u68 68) u71 71),Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4356,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),Z5330,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z6046 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3333,(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z992,(R (R Z5072 u14 14) u78 78),Z992,Z992⟩,⟨Z1821,(R Z5486 u103 103),Z1821,Z1821⟩,⟨Z2749,Z6278,Z2749,Z2749⟩,⟨Z3615,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1205,(R (R Z5136 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2209,(R Z5636 u106 106),Z2209,Z2209⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z6530 u28 28) u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z3823,(R Z7691 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4175 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1457,Z5231,Z1457,Z1457⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5864,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3094,(R (R Z6794 u68 68) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z5388,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R Z6090 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3433,(R (R (R (R Z7117 u64 64) u71 71) u88 88) u128 128),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R Z5088 u14 14) u78 78),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R Z1868 u68 68),Z5523,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2777,(R (R Z6400 u64 64) u128 128),Z2777,Z2777⟩,⟨Z3652,(R Z7519 u28 28),Z3652,Z3652⟩⟩,⟨⟨(R u93 Z1287 93),(R (R Z5153 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R Z5683 u103 103),Z2238,Z2238⟩,⟨Z2962,(R (R Z6568 u64 64) u128 128),Z2962,Z2962⟩,⟨Z3864,(R Z7734 u44 44),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3875,(R Z7751 u44 44),(R u1 Z8 1)⟩,⟨Z1315,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1315,Z1315⟩,⟨Z2276,Z5699,Z2276,Z2276⟩,⟨Z2973,Z6582,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4182 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1468 29),(R Z5240 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2468 80),(R Z5879 u70 70),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3102,(R Z6802 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5398 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z6106 u71 71),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,(R (R (R (R Z7157 u44 44) u64 64) u71 71) u128 128),Z3463,Z3463⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5093 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1917 109),Z5528,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2782,Z6410,Z2782,Z2782⟩,⟨Z3675,(R (R Z7538 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4126 u14 14) u78 78),(R Z7823 u44 44),(R u1 Z36 1)⟩,⟨Z1349,(R (R (R Z5174 u14 14) u78 78) u106 106),Z1349,Z1349⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3003,(R (R (R Z6650 u44 44) u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u12 Z513 12),Z4257,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),Z5282,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),(R (R Z5986 u28 28) u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3183,(R (R Z6833 u28 28) u68 68),Z3183,Z3183⟩⟩,⟨⟨Z929,(R Z4648 u103 103),Z929,Z929⟩,⟨Z1723,Z5432,Z1723,Z1723⟩,⟨Z2662,(R Z6156 u71 71),Z2662,Z2662⟩,⟨Z3528,(R Z7233 u88 88),Z3528,Z3528⟩⟩,⟨⟨Z1139,(R (R Z5109 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1998 u40 40),(R Z5565 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2815,(R (R Z6450 u28 28) u88 88),Z2815,Z2815⟩,⟨Z3735,(R (R Z7596 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4142 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1384 u28 28),(R (R Z5190 u14 14) u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2331 45),(R Z5800 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3034,(R (R Z6686 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R Z560 u76 76),Z4318,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1507 29),Z5311,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z6016 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z6877 u64 64) u68 68) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z971,(R (R Z5061 u14 14) u78 78),Z971,Z971⟩,⟨Z1783,Z5460,Z1783,Z1783⟩,⟨(R u49 Z2682 49),Z6218,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3572,Z7318,Z3572,Z3572⟩⟩,⟨⟨Z1172,(R (R Z5125 u14 14) u78 78),Z1172,Z1172⟩,⟨(R Z2133 u106 106),Z5619,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2847,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2847,Z2847⟩,⟨Z3773,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z266,(R (R (R Z4163 u14 14) u78 78) u106 106),Z266,Z266⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R u45 Z2395 45),(R Z5836 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6751 u68 68),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4368,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5339,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),(R (R Z6060 u28 28) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3352,(R Z7028 u70 70),Z3352,Z3352⟩⟩,⟨⟨Z1001,(R (R Z5077 u14 14) u78 78),Z1001,Z1001⟩,⟨(R (R Z1840 u40 40) u44 44),Z5500,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2757,(R Z6354 u88 88),Z2757,Z2757⟩,⟨Z3620,(R (R Z7391 u64 64) u128 128),Z3620,Z3620⟩⟩,⟨⟨Z1214,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1214,Z1214⟩,⟨Z2218,Z5645,Z2218,Z2218⟩,⟨(R u113 Z2933 113),(R Z6542 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3843,(R Z7700 u28 28),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,(R Z7776 u44 44),(R u65 Z21 65)⟩,⟨(R Z1328 u28 28),(R (R Z5162 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5719,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2985,Z6592,Z2985,Z2985⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4187 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1472 29),Z5246,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R (R Z5954 u68 68) u70 70),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6807 u28 28) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z904,Z4520,Z904,Z904⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5402 u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2628,(R (R Z6122 u71 71) u88 88),Z2628,Z2628⟩,⟨Z3488,Z7175,Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,Z5547,Z1931,Z1931⟩,⟨Z2786,(R Z6424 u44 44),Z2786,Z2786⟩,⟨Z3688,(R (R Z7556 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4130 u14 14) u78 78),(R (R (R Z7831 u44 44) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1354,(R (R Z5178 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u109 Z2318 109),Z5752,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3009,Z6656,Z3009,Z3009⟩⟩,⟨⟨(R u12 Z522 12),Z4266,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5290 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z5992 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3208 u128 128),(R (R (R Z6847 u64 64) u68 68) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z933,(R Z4666 u106 106),Z933,Z933⟩,⟨Z1735,Z5438,Z1735,Z1735⟩,⟨Z2669,Z6178,Z2669,Z2669⟩,⟨Z3540,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R (R Z5113 u14 14) u78 78),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5577,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2822,(R Z6458 u88 88),Z2822,Z2822⟩,⟨Z3741,(R Z7614 u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4146 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1391,Z5194,Z1391,Z1391⟩,⟨(R u45 Z2337 45),Z5810,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3042,Z6696,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z567 12),Z4332,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1530 93),Z5318,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z6026 u64 64) u68 68) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3319,(R Z6912 u70 70),Z3319,Z3319⟩⟩,⟨⟨Z983,(R (R (R Z5065 u14 14) u78 78) u103 103),Z983,Z983⟩,⟨Z1811,(R Z5474 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2719 113),(R Z6246 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3579,Z7330,Z3579,Z3579⟩⟩,⟨⟨(R Z1196 u88 88),(R (R Z5129 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u44 44),(R Z5626 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6498 u28 28),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,⟨Z3799,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z314,(R (R Z4168 u14 14) u78 78),Z314,Z314⟩,⟨Z1443,Z5219,Z1443,Z1443⟩,⟨(R u109 Z2409 109),(R Z5849 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3080,(R Z6759 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u80 Z757 80),Z4382,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1580 93),Z5368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2587 49),(R (R Z6074 u44 44) u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3372,(R (R Z7057 u28 28) u71 71),Z3372,Z3372⟩⟩,⟨⟨Z1017,(R (R (R Z5081 u14 14) u78 78) u106 106),Z1017,Z1017⟩,⟨(R u104 Z1849 104),Z5504,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2769,Z6366,Z2769,Z2769⟩,⟨Z3639,(R Z7494 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R Z1224 u8 8),(R (R Z5145 u14 14) u78 78),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2225,Z5658,Z2225,Z2225⟩,⟨Z2947,Z6550,Z2947,Z2947⟩,⟨Z3855,(R (R Z7716 u28 28) u44 44),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R (R (R Z7781 u44 44) u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1335,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1335,Z1335⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2994,(R (R Z6600 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z475 12),Z4196,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1476 29),Z5253,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),(R Z5962 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6817 u64 64) u68 68) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z920,Z4578,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5413,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2648,(R Z6132 u71 71),Z2648,Z2648⟩,⟨Z3496,(R Z7203 u88 88),Z3496,Z3496⟩⟩,⟨⟨Z1096,(R (R Z5101 u14 14) u78 78),Z1096,Z1096⟩,⟨(R Z1948 u40 40),Z5554,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2795,Z6434,Z2795,Z2795⟩,⟨Z3710,(R (R Z7567 u28 28) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4134 u14 14) u78 78),(R (R Z7845 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1358,(R (R Z5182 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z5781,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3025,Z6664,Z3025,Z3025⟩⟩,⟨⟨Z550,Z4294,Z550,Z550⟩,⟨(R u93 Z1497 93),(R Z5296 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,(R (R Z6001 u44 44) u68 68),Z2522,Z2522⟩,⟨(R Z3233 u64 64),(R (R (R Z6855 u64 64) u68 68) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z944,Z4712,Z944,Z944⟩,⟨(R Z1759 u106 106),Z5449,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2673,(R Z6186 u88 88),Z2673,Z2673⟩,⟨Z3546,(R Z7274 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z1151,(R (R Z5117 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5585,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2835,(R Z6470 u88 88),Z2835,Z2835⟩,⟨Z3760,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4151 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,(R Z5200 u103 103),Z1396,Z1396⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5824 u103 103),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3046,(R (R Z6708 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z618,(R Z4340 u103 103),Z618,Z618⟩,⟨(R Z1552 u78 78),Z5325,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2554 113),(R Z6034 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R (R (R Z6971 u28 28) u70 70) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z988,(R (R Z5069 u14 14) u78 78),Z988,Z988⟩,⟨Z1815,Z5479,Z1815,Z1815⟩,⟨Z2742,(R Z6268 u44 44),Z2742,Z2742⟩,⟨Z3596,(R Z7341 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z1200 u71 71),(R (R Z5133 u14 14) u78 78),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2189,(R Z5631 u103 103),Z2189,Z2189⟩,⟨(R u104 Z2869 104),(R Z6514 u28 28),(R u104 Z2869 104),(R u104 Z2869 104)⟩,⟨Z3816,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z319,(R (R Z4172 u14 14) u78 78),Z319,Z319⟩,⟨Z1450,(R Z5228 u106 106),Z1450,Z1450⟩,⟨(R u109 Z2424 109),Z5856,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3088,(R Z6770 u68 68),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4395 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1590 93),Z5379,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2591 49),(R Z6082 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3384,(R (R (R Z7106 u64 64) u71 71) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5085 u14 14) u78 78),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u104 Z1856 104),Z5516,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2774,Z6382,Z2774,Z2774⟩,⟨Z3645,(R Z7506 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u29 Z1255 29),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2235,Z5674,Z2235,Z2235⟩,⟨Z2958,Z6560,Z2958,Z2958⟩,⟨Z3861,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R Z7818 u44 44),(R u65 Z31 65)⟩,⟨Z1343,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1343,Z1343⟩,⟨(R u45 Z2305 45),(R Z5733 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2998 u106 106),(R Z6638 u44 44),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4224 u103 103),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z5978 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3179 u64 64),(R (R (R (R Z6828 u64 64) u68 68) u88 88) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4607,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5426,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2652,(R Z6146 u71 71),Z2652,Z2652⟩,⟨Z3503,(R Z7216 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z1114,(R (R Z5105 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1990,(R Z5560 u103 103),Z1990,Z1990⟩,⟨Z2803,Z6442,Z2803,Z2803⟩,⟨Z3719,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z4138 u14 14) u78 78),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1380,(R (R Z5186 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R Z5791 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3030,(R (R Z6672 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z556,Z4306,Z556,Z556⟩,⟨(R u29 Z1501 29),Z5306,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),(R Z6008 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3254,(R (R Z6866 u44 44) u68 68),Z3254,Z3254⟩⟩,⟨⟨Z962,(R (R Z5057 u14 14) u78 78),Z962,Z962⟩,⟨(R Z1763 u106 106),Z5455,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2677,Z6194,Z2677,Z2677⟩,⟨Z3564,(R (R Z7291 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1158,(R (R Z5121 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u45 Z2096 45),(R Z5600 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2839 u103 103),(R Z6478 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3764,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1407,Z5207,Z1407,Z1407⟩,⟨(R u45 Z2385 45),(R Z5829 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R (R Z6735 u68 68) u71 71),Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4358,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),Z5331,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z6050 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3335,(R (R (R Z7000 u64 64) u70 70) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z993,(R (R Z5073 u14 14) u78 78),Z993,Z993⟩,⟨Z1822,(R Z5492 u106 106),Z1822,Z1822⟩,⟨Z2750,Z6280,Z2750,Z2750⟩,⟨Z3616,(R Z7378 u44 44),Z3616,Z3616⟩⟩,⟨⟨Z1206,(R (R Z5137 u14 14) u78 78),Z1206,Z1206⟩,⟨(R Z2211 u44 44),Z5638,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u49 Z2895 49),(R (R (R Z6531 u28 28) u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3826,(R Z7692 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4176 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1462 u76 76),Z5232,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5865,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3098,(R (R Z6795 u28 28) u68 68),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4417,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5390 u103 103) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2605 113),(R Z6092 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,(R (R (R Z7121 u28 28) u44 44) u71 71),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R (R Z5089 u14 14) u78 78),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u45 Z1873 45),(R Z5524 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,(R Z6402 u88 88),Z2778,Z2778⟩,⟨Z3656,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3656,Z3656⟩⟩,⟨⟨(R u93 Z1292 93),(R (R Z5154 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2239,(R Z5685 u103 103),Z2239,Z2239⟩,⟨Z2964,(R Z6574 u44 44),Z2964,Z2964⟩,⟨Z3866,(R (R Z7740 u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R (R (R Z7753 u44 44) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1316,(R (R Z5159 u14 14) u78 78),Z1316,Z1316⟩,⟨(R (R Z2290 u76 76) u106 106),Z5701,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2976,Z6584,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4183 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1469 29),Z5242,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R Z5883 u71 71),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R Z3103 u128 128),(R Z6803 u68 68),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z883,Z4462,Z883,Z883⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5399 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6114 u71 71),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3464,(R (R (R Z7166 u64 64) u71 71) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5531,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2783,Z6412,Z2783,Z2783⟩,⟨Z3677,(R Z7546 u44 44),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4127 u14 14) u78 78),(R Z7824 u44 44),(R u1 Z37 1)⟩,⟨Z1350,(R (R (R Z5175 u14 14) u78 78) u106 106),Z1350,Z1350⟩,⟨(R u109 Z2315 109),Z5746,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3004,(R (R (R Z6651 u44 44) u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z517 12),Z4258,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),(R Z5286 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R (R Z5988 u28 28) u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3205 u128 128),(R (R Z6834 u28 28) u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z930,(R Z4651 u106 106),Z930,Z930⟩,⟨Z1729,Z5434,Z1729,Z1729⟩,⟨Z2663,(R Z6160 u71 71),Z2663,Z2663⟩,⟨Z3531,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z5110 u14 14) u78 78),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1999 u40 40),(R Z5570 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2817,(R (R Z6452 u28 28) u88 88),Z2817,Z2817⟩,⟨Z3737,Z7599,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4143 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1385 u28 28),(R (R Z5191 u14 14) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2332 45),Z5803,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3035,(R (R Z6688 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨(R Z561 u76 76),Z4322,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),Z5312,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2531 49),(R Z6018 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3263,(R Z6878 u68 68),Z3263,Z3263⟩⟩,⟨⟨Z972,(R (R Z5062 u14 14) u78 78),Z972,Z972⟩,⟨Z1788,Z5464,Z1788,Z1788⟩,⟨Z2705,(R (R Z6232 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3574,(R Z7320 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z1174,(R (R Z5126 u14 14) u78 78),Z1174,Z1174⟩,⟨Z2146,Z5620,Z2146,Z2146⟩,⟨Z2853,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2853,Z2853⟩,⟨Z3774,(R (R Z7667 u44 44) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4164 u14 14) u78 78) u106 106),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1412,Z5212,Z1412,Z1412⟩,⟨(R u45 Z2396 45),(R Z5844 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R Z6752 u68 68) u88 88),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R Z748 u16 16),Z4370,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5353,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2578 49),(R Z6062 u70 70),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3353,(R (R (R Z7030 u64 64) u70 70) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z1002,(R (R Z5078 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u104 Z1845 104),Z5501,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2762,(R Z6356 u88 88),Z2762,Z2762⟩,⟨Z3632,(R (R Z7394 u64 64) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z1216,(R (R Z5142 u14 14) u78 78),Z1216,Z1216⟩,⟨Z2220,Z5646,Z2220,Z2220⟩,⟨(R u113 Z2934 113),(R Z6544 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3848,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7777 u44 44),(R u65 Z22 65)⟩,⟨(R Z1329 u28 28),(R (R Z5163 u14 14) u78 78),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2297 45),Z5720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2987,Z6596,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4188 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1473 29),Z5249,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z5956 u68 68) u70 70),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6809 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z906,(R Z4524 u103 103),Z906,Z906⟩,⟨(R u80 Z1644 80),Z5403,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2645,(R (R Z6124 u71 71) u88 88),Z2645,Z2645⟩,⟨Z3489,(R Z7177 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5550,Z1943,Z1943⟩,⟨Z2787,Z6426,Z2787,Z2787⟩,⟨Z3703,Z7558,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4131 u14 14) u78 78),(R (R (R Z7832 u44 44) u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1355,(R (R Z5179 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u109 Z2319 109),Z5756,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3011,Z6658,Z3011,Z3011⟩⟩,⟨⟨Z524,Z4274,Z524,Z524⟩,⟨(R u93 Z1494 93),(R Z5291 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z5993 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3209,(R (R Z6849 u44 44) u68 68),Z3209,Z3209⟩⟩,⟨⟨Z934,Z4680,Z934,Z934⟩,⟨Z1736,Z5441,Z1736,Z1736⟩,⟨Z2670,Z6182,Z2670,Z2670⟩,⟨Z3542,(R Z7250 u44 44),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R Z5114 u14 14) u78 78),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u104 (R u72 Z2071 72) 104),Z5580,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2828,(R Z6460 u88 88),Z2828,Z2828⟩,⟨Z3756,(R (R (R Z7617 u44 44) u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4147 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1393,Z5196,Z1393,Z1393⟩,⟨(R u109 Z2357 109),Z5813,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3043,(R (R Z6698 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4334,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1531 93),(R Z5319 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z6028 u64 64) u68 68) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,(R (R Z6947 u70 70) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z984,(R (R (R Z5066 u14 14) u78 78) u106 106),Z984,Z984⟩,⟨(R Z1812 u103 103),Z5476,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2720 113),(R Z6251 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3589,(R (R Z7331 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R (R Z5130 u14 14) u78 78) u103 103),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R Z2159 u44 44),(R Z5627 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z6506 u28 28) u44 44),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,⟨Z3800,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z315,(R (R Z4169 u14 14) u78 78),Z315,Z315⟩,⟨Z1444,Z5224,Z1444,Z1444⟩,⟨(R u109 Z2411 109),(R Z5851 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3082,(R Z6760 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z776 u71 71),Z4383,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u93 Z1581 93),Z5376,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),(R (R Z6076 u44 44) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3373,(R (R (R Z7067 u64 64) u71 71) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z1019,(R (R Z5082 u14 14) u78 78),Z1019,Z1019⟩,⟨(R u104 Z1850 104),Z5505,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2770,Z6368,Z2770,Z2770⟩,⟨Z3641,(R (R Z7500 u64 64) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z1226 u8 8),(R (R Z5146 u14 14) u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2229,Z5670,Z2229,Z2229⟩,⟨Z2949,Z6552,Z2949,Z2949⟩,⟨Z3856,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R (R Z7786 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1337,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1337,Z1337⟩,⟨(R u45 Z2301 45),Z5724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2995 u106 106),(R Z6630 u44 44),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4198,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),Z5254,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R Z5964 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6818 u28 28) u68 68) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z921,Z4586,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5414,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2649,(R Z6134 u71 71),Z2649,Z2649⟩,⟨Z3498,(R Z7208 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z1107,(R (R Z5102 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u104 Z1953 104),Z5555,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2796,Z6436,Z2796,Z2796⟩,⟨Z3713,(R (R Z7571 u44 44) u88 88),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4135 u14 14) u78 78),(R (R Z7848 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1359,(R (R Z5183 u14 14) u78 78),Z1359,Z1359⟩,⟨(R u109 Z2323 109),Z5787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3026,Z6666,Z3026,Z3026⟩⟩,⟨⟨Z551,Z4296,Z551,Z551⟩,⟨(R u93 Z1498 93),Z5298,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),(R (R Z6002 u44 44) u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3234 u64 64),(R (R Z6863 u44 44) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z957,Z4716,Z957,Z957⟩,⟨(R Z1760 u106 106),Z5450,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2674,(R Z6187 u88 88),Z2674,Z2674⟩,⟨Z3547,(R (R (R Z7277 u44 44) u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z1154,(R (R Z5118 u14 14) u78 78),Z1154,Z1154⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5586,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨(R Z2836 u103 103),(R Z6472 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3761,(R (R Z7637 u28 28) u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4152 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R Z5201 u106 106),Z1400,Z1400⟩,⟨Z2382,(R Z5826 u103 103),Z2382,Z2382⟩,⟨Z3047,(R (R Z6712 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4346,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨(R u113 Z2555 113),(R Z6036 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,(R (R (R (R Z6981 u64 64) u70 70) u88 88) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z989,(R (R Z5070 u14 14) u78 78),Z989,Z989⟩,⟨(R Z1817 u103 103),Z5480,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2743,Z6270,Z2743,Z2743⟩,⟨Z3613,(R (R (R Z7342 u64 64) u88 88) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z1202,(R (R Z5134 u14 14) u78 78),Z1202,Z1202⟩,⟨Z2203,(R Z5633 u106 106),Z2203,Z2203⟩,⟨(R u104 Z2872 104),(R Z6518 u28 28),(R u104 Z2872 104),(R u104 Z2872 104)⟩,⟨Z3820,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z320,(R (R Z4173 u14 14) u78 78),Z320,Z320⟩,⟨Z1452,Z5229,Z1452,Z1452⟩,⟨Z2435,Z5859,Z2435,Z2435⟩,⟨Z3092,(R Z6774 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4408,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u93 Z1591 93),Z5380,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),(R Z6086 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3385,(R (R (R Z7107 u28 28) u71 71) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z1037 u88 88),(R (R Z5086 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1858,Z5520,Z1858,Z1858⟩,⟨Z2775,Z6386,Z2775,Z2775⟩,⟨Z3649,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3649,Z3649⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2236,Z5679,Z2236,Z2236⟩,⟨Z2959,Z6564,Z2959,Z2959⟩,⟨Z3862,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4122 u14 14) u78 78),(R Z7819 u44 44),(R u65 Z32 65)⟩,⟨Z1346,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1346,Z1346⟩,⟨(R u45 Z2310 45),(R Z5736 u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2999,(R Z6640 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4242,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1486 93),(R Z5277 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z5980 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3180 u64 64),(R (R Z6829 u28 28) u68 68),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z926,Z4608,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5427,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2653,(R Z6150 u71 71),Z2653,Z2653⟩,⟨Z3505,(R Z7228 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z1116,(R (R Z5106 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1993,(R Z5561 u103 103),Z1993,Z1993⟩,⟨Z2804,Z6444,Z2804,Z2804⟩,⟨Z3722,(R (R Z7581 u28 28) u44 44),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4139 u14 14) u78 78),Z88,Z88⟩,⟨(R Z1381 u28 28),(R (R Z5187 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2328 109),(R Z5794 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3031,Z6674,Z3031,Z3031⟩⟩,⟨⟨Z557,Z4310,Z557,Z557⟩,⟨(R u29 Z1502 29),Z5307,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z6010 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3258 u128 128),(R (R (R (R Z6868 u44 44) u64 64) u68 68) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z967,(R (R Z5058 u14 14) u78 78),Z967,Z967⟩,⟨Z1765,(R Z5456 u103 103),Z1765,Z1765⟩,⟨Z2678,Z6198,Z2678,Z2678⟩,⟨Z3566,(R Z7308 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1160,(R (R Z5122 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2107,(R Z5601 u106 106),Z2107,Z2107⟩,⟨Z2840,(R Z6480 u88 88),Z2840,Z2840⟩,⟨Z3765,(R (R Z7645 u44 44) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,Z5208,Z1408,Z1408⟩,⟨(R u45 Z2386 45),(R Z5831 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R (R (R Z6741 u44 44) u68 68) u71 71),Z3051,Z3051⟩⟩,⟨⟨Z724,Z4362,Z724,Z724⟩,⟨(R u29 Z1557 29),(R Z5332 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R (R Z6054 u70 70) u88 88),Z2574,Z2574⟩,⟨Z3339,(R (R Z7017 u44 44) u70 70),Z3339,Z3339⟩⟩,⟨⟨Z995,(R (R Z5074 u14 14) u78 78),Z995,Z995⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨Z2752,(R (R Z6290 u64 64) u128 128),Z2752,Z2752⟩,⟨Z3617,(R Z7380 u44 44),Z3617,Z3617⟩⟩,⟨⟨Z1208,(R (R Z5138 u14 14) u78 78),Z1208,Z1208⟩,⟨(R Z2212 u44 44),Z5641,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2907 49),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3827,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z4178 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1463 u76 76),Z5234,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5866,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3099 u128 128),(R Z6797 u68 68),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4418,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1595 93),(R Z5392 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R Z6096 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3437,(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),Z3437,Z3437⟩⟩,⟨⟨Z1042,(R (R Z5090 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u45 Z1879 45),(R Z5525 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2779,(R Z6404 u88 88),Z2779,Z2779⟩,⟨Z3660,(R (R Z7530 u64 64) u128 128),Z3660,Z3660⟩⟩,⟨⟨(R u93 Z1293 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2240,(R Z5686 u103 103),Z2240,Z2240⟩,⟨Z2965,(R Z6576 u44 44),Z2965,Z2965⟩,⟨Z3868,(R Z7748 u44 44),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R (R Z7758 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1324,(R (R Z5160 u14 14) u78 78),Z1324,Z1324⟩,⟨(R (R Z2291 u76 76) u106 106),Z5707,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2979,Z6586,Z2979,Z2979⟩⟩,⟨⟨Z455,(R (R Z4184 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1470 29),Z5243,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u104 Z2472 104),(R (R Z5950 u64 64) u128 128),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨(R Z3104 u128 128),(R (R (R Z6805 u64 64) u68 68) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5400 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6118 u71 71),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3465,(R (R (R Z7169 u64 64) u71 71) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨Z2784,Z6414,Z2784,Z2784⟩,⟨Z3680,(R Z7547 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4128 u14 14) u78 78),(R (R (R Z7826 u44 44) u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z1351,(R (R (R Z5176 u14 14) u78 78) u106 106),Z1351,Z1351⟩,⟨(R u109 Z2316 109),Z5747,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3005,(R (R (R Z6652 u44 44) u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z518 12),Z4262,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),(R Z5288 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z5989 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3206 u128 128),(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z931,(R Z4662 u106 106),Z931,Z931⟩,⟨Z1730,(R Z5435 u103 103),Z1730,Z1730⟩,⟨Z2665,(R (R (R Z6166 u64 64) u71 71) u128 128),Z2665,Z2665⟩,⟨Z3536,(R Z7238 u28 28),Z3536,Z3536⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5111 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2001 u40 40),Z5573,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2818,(R Z6454 u88 88),Z2818,Z2818⟩,⟨Z3738,(R Z7612 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4144 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R (R Z5192 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u45 Z2334 45),Z5807,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3037,Z6692,Z3037,Z3037⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),Z5313,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2532 49),(R Z6020 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3317,(R (R (R Z6880 u64 64) u68 68) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z979,(R (R Z5063 u14 14) u78 78),Z979,Z979⟩,⟨Z1789,Z5468,Z1789,Z1789⟩,⟨(R u113 Z2708 113),Z6238,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3575,(R Z7321 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z1187,(R (R Z5127 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2156,Z5624,Z2156,Z2156⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6494 u28 28),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,⟨Z3793,(R (R Z7668 u44 44) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4166 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1440,Z5213,Z1440,Z1440⟩,⟨(R u45 Z2397 45),(R Z5845 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6755 u68 68),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z750,Z4374,Z750,Z750⟩,⟨(R u29 Z1568 29),(R Z5356 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2579 49),(R Z6066 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3357,(R (R (R Z7033 u64 64) u70 70) u128 128),Z3357,Z3357⟩⟩,⟨⟨Z1005,(R (R Z5079 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1846,Z5502,Z1846,Z1846⟩,⟨Z2764,(R Z6358 u28 28),Z2764,Z2764⟩,⟨Z3633,(R Z7489 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z1219,(R (R Z5143 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2223,Z5652,Z2223,Z2223⟩,⟨Z2942,Z6546,Z2942,Z2942⟩,⟨Z3852,(R (R Z7712 u28 28) u44 44),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R Z7778 u44 44),(R u65 Z23 65)⟩,⟨(R Z1330 u28 28),(R (R Z5164 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2298 45),Z5721,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,(R (R Z6598 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z473 12),Z4190,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1474 29),(R Z5250 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R (R Z5958 u68 68) u71 71),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6811 u44 44) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨(R (R Z1654 u88 88) u128 128),Z5408,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2646,(R (R Z6126 u28 28) u71 71),Z2646,Z2646⟩,⟨Z3491,(R Z7181 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z1091,(R (R Z5099 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1945 u40 40),(R Z5551 u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2790,Z6428,Z2790,Z2790⟩,⟨Z3706,(R (R Z7560 u64 64) u128 128),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4132 u14 14) u78 78),(R (R Z7836 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1356,(R (R Z5180 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u109 Z2320 109),Z5779,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩,⟨⟨Z525,Z4276,Z525,Z525⟩,⟨(R u93 Z1495 93),(R Z5293 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),(R Z5994 u68 68),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3211,(R Z6851 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z936,Z4709,Z936,Z936⟩,⟨Z1737,Z5445,Z1737,Z1737⟩,⟨Z2671,Z6184,Z2671,Z2671⟩,⟨Z3543,(R Z7272 u44 44),Z3543,Z3543⟩⟩,⟨⟨Z1148,(R (R Z5115 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5581,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2831,(R (R Z6466 u44 44) u88 88),Z2831,Z2831⟩,⟨Z3758,(R (R Z7622 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4148 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,Z5197,Z1394,Z1394⟩,⟨(R u109 Z2358 109),Z5816,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3044,(R (R Z6700 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4336,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1533 93),(R Z5320 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R (R Z6030 u70 70) u71 71),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3321,(R (R Z6948 u28 28) u70 70),Z3321,Z3321⟩⟩,⟨⟨Z985,(R (R Z5067 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1813 u103 103),Z5477,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2731,Z6254,Z2731,Z2731⟩,⟨Z3591,(R (R Z7332 u28 28) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R (R (R Z5131 u14 14) u78 78) u106 106),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R Z2160 u44 44),(R Z5628 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z6510 u28 28),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,⟨Z3803,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z316,(R (R Z4170 u14 14) u78 78),Z316,Z316⟩,⟨Z1446,Z5225,Z1446,Z1446⟩,⟨(R u109 Z2420 109),(R Z5852 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3086,(R Z6766 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4384,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1582 93),Z5377,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),(R Z6078 u70 70),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3375,(R (R (R Z7094 u64 64) u71 71) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z1024,(R (R Z5083 u14 14) u78 78),Z1024,Z1024⟩,⟨Z1852,Z5508,Z1852,Z1852⟩,⟨Z2771,(R Z6374 u44 44),Z2771,Z2771⟩,⟨Z3642,(R (R Z7501 u28 28) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R Z1227 u8 8),(R (R Z5147 u14 14) u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2230,Z5671,Z2230,Z2230⟩,⟨Z2953,Z6554,Z2953,Z2953⟩,⟨Z3857,(R Z7718 u28 28),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R (R Z7790 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1341,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1341,Z1341⟩,⟨(R u45 Z2302 45),(R Z5727 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2996 u106 106),(R Z6632 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4212,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1483 29),Z5256,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),(R Z5968 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6822 u44 44) u68 68) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z922,(R Z4589 u103 103),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5422,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2650,(R Z6136 u71 71),Z2650,Z2650⟩,⟨Z3500,Z7210,Z3500,Z3500⟩⟩,⟨⟨Z1108,(R (R Z5103 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u104 Z1962 104),Z5556,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2797,Z6438,Z2797,Z2797⟩,⟨Z3715,(R Z7572 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4136 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,(R (R Z5184 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u109 Z2324 109),Z5788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3028,Z6668,Z3028,Z3028⟩⟩,⟨⟨Z554,Z4300,Z554,Z554⟩,⟨(R u93 Z1499 93),Z5302,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R Z6004 u44 44) u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3235 u64 64),(R (R Z6864 u44 44) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z959,Z4720,Z959,Z959⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨Z2675,(R Z6188 u88 88),Z2675,Z2675⟩,⟨Z3550,Z7284,Z3550,Z3550⟩⟩,⟨⟨Z1155,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1155,Z1155⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z5590 u103 103),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨(R Z2837 u103 103),(R Z6474 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3762,(R (R Z7638 u28 28) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4155 u14 14) u78 78),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1402,Z5203,Z1402,Z1402⟩,⟨(R u45 Z2383 45),(R Z5827 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3048,(R (R (R Z6719 u68 68) u70 70) u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4354,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),Z5329,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),(R Z6038 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R (R Z6987 u28 28) u70 70),Z3328,Z3328⟩⟩,⟨⟨Z990,(R (R Z5071 u14 14) u78 78),Z990,Z990⟩,⟨Z1818,(R Z5483 u103 103),Z1818,Z1818⟩,⟨Z2748,Z6272,Z2748,Z2748⟩,⟨Z3614,(R (R Z7346 u28 28) u44 44),Z3614,Z3614⟩⟩,⟨⟨Z1203,(R (R Z5135 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2204,(R Z5634 u106 106),Z2204,Z2204⟩,⟨(R u104 Z2878 104),(R Z6520 u28 28),(R u104 Z2878 104),(R u104 Z2878 104)⟩,⟨Z3821,(R Z7688 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4174 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1454,Z5230,Z1454,Z1454⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z5863,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3093,(R Z6793 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4410,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5381,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R Z6088 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3432,(R (R (R Z7111 u44 44) u71 71) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5087 u14 14) u78 78),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u104 Z1861 104),Z5522,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2776,(R (R Z6398 u64 64) u128 128),Z2776,Z2776⟩,⟨Z3651,(R Z7517 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u93 Z1286 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2237,(R Z5681 u103 103),Z2237,Z2237⟩,⟨Z2961,(R (R Z6566 u64 64) u128 128),Z2961,Z2961⟩,⟨Z3863,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4123 u14 14) u78 78),(R Z7820 u44 44),(R u65 Z34 65)⟩,⟨Z1347,(R (R (R Z5172 u14 14) u78 78) u106 106),Z1347,Z1347⟩,⟨(R u45 Z2312 45),Z5738,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3000,(R Z6644 u44 44),Z3000,Z3000⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4250,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1487 93),Z5279,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z5982 u68 68) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3181 u64 64),(R (R Z6830 u28 28) u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,Z4616,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5430,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2659,(R Z6152 u71 71),Z2659,Z2659⟩,⟨Z3506,(R (R Z7231 u44 44) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1117,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1117,Z1117⟩,⟨Z1995,(R Z5562 u103 103),Z1995,Z1995⟩,⟨Z2807,(R (R Z6446 u64 64) u128 128),Z2807,Z2807⟩,⟨Z3724,(R Z7582 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4140 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1382 u28 28),(R (R Z5188 u14 14) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2329,(R Z5795 u103 103),Z2329,Z2329⟩,⟨Z3032,Z6676,Z3032,Z3032⟩⟩,⟨⟨Z558,Z4314,Z558,Z558⟩,⟨(R u29 Z1504 29),Z5309,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),(R Z6012 u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3259 u128 128),(R (R (R Z6873 u64 64) u68 68) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z968,(R (R Z5059 u14 14) u78 78),Z968,Z968⟩,⟨Z1770,(R Z5457 u106 106),Z1770,Z1770⟩,⟨Z2679,Z6210,Z2679,Z2679⟩,⟨Z3569,(R Z7309 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z1167,(R (R Z5123 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5603,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z6484 u88 88),Z2841,Z2841⟩,⟨Z3767,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R (R Z4160 u14 14) u78 78) u103 103),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1409,Z5209,Z1409,Z1409⟩,⟨(R u45 Z2393 45),(R Z5832 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3052,(R (R Z6743 u68 68) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z745 u16 16),Z4364,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1564 29),Z5335,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R (R Z6056 u70 70) u88 88),Z2575,Z2575⟩,⟨Z3341,(R (R (R (R Z7021 u44 44) u64 64) u70 70) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z996,(R (R Z5075 u14 14) u78 78),Z996,Z996⟩,⟨Z1834,Z5496,Z1834,Z1834⟩,⟨Z2753,(R (R Z6292 u64 64) u128 128),Z2753,Z2753⟩,⟨Z3618,(R (R (R Z7382 u44 44) u64 64) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z1210,(R (R Z5139 u14 14) u78 78),Z1210,Z1210⟩,⟨(R Z2214 u44 44),Z5643,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2921 113),Z6534,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3829,(R (R Z7698 u28 28) u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z4179 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1464 u76 76),Z5236,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5867,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R Z3100 u128 128),(R (R Z6799 u44 44) u68 68),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5393 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R (R (R Z6098 u64 64) u70 70) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R (R (R Z7136 u64 64) u71 71) u128 128),Z3460,Z3460⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z5526,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z6406 u28 28),Z2780,Z2780⟩,⟨Z3671,(R Z7532 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z1304,(R (R Z5156 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2241,(R Z5691 u106 106),Z2241,Z2241⟩,⟨Z2967,Z6578,Z2967,Z2967⟩,⟨Z3873,(R Z7749 u44 44),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31947 ok31947)
