import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s30759 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3342673) (lf 7969732111551181389844) (lf 548871)) (node (lf 64325255864357) (lf 1144037463741677664) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 7895990184446622285868) (lf 14430134419) (lf 14430134419)) (node (lf 16175177901) (lf 1117024657037197390) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 92369916756008) (lf 8781532974780047196196) (lf 1543675923)) (node (lf 35737953542185) (lf 900818891990171700) (lf 35737953542185) (lf 35737953542185)) (node (lf 8120967257) (lf 864786791201767470) (lf 8120967257) (lf 8120967257)) (node (lf 16443662549) (lf 1044920335634071572) (lf 16443662549) (lf 16443662549))) (node (node (lf 999903581552459926) (lf 1008898686447255592) (lf 8560262136579375169606) (lf 999903581552459926)) (node (lf 12819292335) (lf 7379454321087469649950) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621446814) (lf 9150548929844295155764) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905775554745) (lf 91262015356936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416524453) (lf 1144019869408149568) (lf 12416524453) (lf 12416524453)) (node (lf 48933166948361) (lf 9150539910550412492830) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 8265096213702441074752) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 1071986461069115400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 8707745989688981749780) (lf 7158066364012550996100)) (node (lf 134702322458773) (lf 900806797362266142) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 7527136367765052981292) (lf 134704738771141) (lf 134704738771141)) (node (lf 110620845065368920025317422) (lf 9372062999808240975958) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 954862087049461892) (lf 10469621827) (lf 7969822193439333613606) (lf 954862087049461892)) (node (lf 1116998273120780468) (lf 1080963976596946998) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778333) (lf 1144009971320078382) (lf 778333) (lf 778333)) (node (lf 65428660084791) (lf 891802896575283236) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 8264925058224903012382) (lf 1614019) (lf 1614019)) (node (lf 942147) (lf 7527172402059630149686) (lf 942147) (lf 942147)) (node (lf 16376496348) (lf 738672804676943880) (lf 16376496348) (lf 16376496348))) (node (node (lf 59926403915789) (lf 1144024264971190339) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557845983428) (lf 783718699374067752) (lf 127557845983428) (lf 127557845983428)) (node (lf 66528037642281) (lf 7896125307828606435400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 882806686598234124) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3260777) (lf 7305739397988488773654) (lf 1105927)) (node (lf 101717107957927) (lf 963862689703706664) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 1116987273641574444) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856946281) (lf 118757658394632) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 139648446742595) (lf 8560172056890246201400) (lf 963870385950048390)) (node (lf 1564827) (lf 1080973872201597000) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 7527091336166825705524) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 101165472284728) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1368103) (lf 1080971125033140276) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7822239229252087496734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1597603) (lf 1144014369366589494) (lf 1597603) (lf 1597603)) (node (lf 8523751521) (lf 91264834125832) (lf 8523751521) (lf 8523751521))) (node (node (lf 91277957943849737030778894) (lf 123151745400899) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062970472097464516) (lf 7822284270745919422504) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 128108474212521) (lf 954875276826361932) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391803) (lf 828752495148040206) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4899282953) (lf 3162487) (lf 6789149506826970382372) (lf 4899282953)) (node (lf 9076653869361651925158) (lf 1116987276057837612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 810743595673223214) (lf 1777753) (lf 1777753)) (node (lf 16577896691) (lf 101165472088078) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056277933621256) (lf 963877533244899358) (lf 7969885260326791331908) (lf 1261056277933621256)) (node (lf 1548445) (lf 1008922875233304660) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 900818886755680308) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 130852286480464) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1384489) (lf 105564055650368) (lf 1384489) (lf 1384489)) (node (lf 1035945575395639430) (lf 7896107270340352737310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 9150485886046581620800) (lf 15638241445) (lf 15638241445)) (node (lf 3178761) (lf 1062957271447273480) (lf 3178761) (lf 3178761))) (node (node (lf 1581225) (lf 1008923975214694486) (lf 1581225) (lf 1581225)) (node (lf 53331750412361) (lf 954855485617061928) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726059) (lf 9371954907919625748556) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 1044936275599491086) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 7969741118750436147220) (lf 1204357)) (node (lf 93091568025196665124454420) (lf 1144046257687216240) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610181) (lf 7527082324569524437036) (lf 64327403610181) (lf 64327403610181)) (node (lf 8855504637150434525356) (lf 8855401042256591503444) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 95667981148206) (lf 1044925280483409956) (lf 12013723795)) (node (lf 4362543145) (lf 963869286773473332) (lf 4362543145) (lf 4362543145)) (node (lf 136903762043093) (lf 8855301942174068244526) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712114357) (lf 828744803063103510) (lf 16712114357) (lf 16712114357))) (node (node (lf 1581215) (lf 1116985077504344104) (lf 1071975465952673872) (lf 1581215)) (node (lf 17114325151) (lf 8855193846986918133790) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 9371954894725486215220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905641238745) (lf 127550328258568) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1044936279962468516) (lf 918844288233209928) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729796874249) (lf 9150548917749667250206) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 8265105220901695832128) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 90162369511436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 1044916484390387732) (lf 2483101701)) (node (lf 9002839869819446395028) (lf 963857192145567774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 8265006130714777223212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735783) (lf 9372063014101892137072) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691175955) (lf 117658684194902) (lf 7969876236634862157862) (lf 3691175955)) (node (lf 499763) (lf 918839887569453120) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 9371900848231422787630) (lf 1007711) (lf 1007711)) (node (lf 113039213253971786519593014) (lf 1071946881670430756) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 29140078338053) (lf 95668451000366) (lf 29140078338053) (lf 29140078338053)) (node (lf 1613893) (lf 7084360459103108497438) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 9150485880549023481910) (lf 1990885) (lf 1990885)) (node (lf 134156258083004) (lf 972859988789870600) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 15906218155) (lf 963882476215304259) (lf 15906218155) (lf 15906218155)) (node (lf 15772246155) (lf 7527082322370501181480) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820840) (lf 954873077803106376) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522863) (lf 1107986671322202124) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 8781478923887937257494) (lf 4764803079)) (node (lf 105015777091735) (lf 1144006674798854184) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 8265105209906579554348) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584211025) (lf 135250333057032) (lf 7584211025) (lf 7584211025))) (node (node (lf 3825393685) (lf 783715955963707422) (lf 891813886658396216) (lf 3825393685)) (node (lf 855787295240175770) (lf 963882480913006668) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 8855256909476329340980) (lf 6510321749) (lf 6510321749)) (node (lf 135805995245751) (lf 1071957876786708536) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811120682653817520134) (lf 963870386754863158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 7379562407478526738462) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 8855401025763917086774) (lf 7852597349) (lf 7852597349)) (node (lf 8121098305) (lf 1071947978161569800) (lf 8121098305) (lf 8121098305))) (node (node (lf 16040452263) (lf 136347495546947) (lf 16040452263) (lf 16040452263)) (node (lf 129757137707204) (lf 9150449844055423057960) (lf 129757137707204) (lf 129757137707204)) (node (lf 136904835670185) (lf 1144026463994495052) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408193) (lf 972867685371379726) (lf 3408193) (lf 3408193)))) (node (node (node (lf 111062084173963) (lf 3309943) (lf 8707610890496253411364) (lf 111062084173963)) (node (lf 9076653868811560468630) (lf 864786796436258862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 8855247898978539700270) (lf 5973401685) (lf 5973401685)) (node (lf 16577880243) (lf 127553751547918) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 1080953531370700830) (lf 972885277557784644) (lf 1269907)) (node (lf 4362592287) (lf 1008923974744932438) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 8265060178308352278580) (lf 6510338079) (lf 6510338079)) (node (lf 8121147449) (lf 1071984265065775208) (lf 8121147449) (lf 8121147449))) (node (node (lf 31338833174537) (lf 954870336271843392) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 8265060166213724373022) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 7896125303430559924288) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 1044943972181000200) (lf 3326217) (lf 3326217))) (node (node (lf 1466419) (lf 1080981565829988419) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1116985074618318888) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 963886874261880910) (lf 1941613) (lf 1941613)) (node (lf 3457353) (lf 130849266335758) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 828743700665794580) (lf 1204359)) (node (lf 134702322573461) (lf 1144050653250650179) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 8855247897879028072492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574799) (lf 9150593983432754987092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117108525670547) (lf 100066027659318) (lf 1107975676206120996) (lf 117108525670547)) (node (lf 106115288719541) (lf 1144013271868620852) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622493385) (lf 7822338317239982850094) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443547829) (lf 972862741730230294) (lf 16443547829) (lf 16443547829))) (node (node (lf 15101075613) (lf 864785697394393132) (lf 8781713147352444665944) (lf 15101075613)) (node (lf 1581247) (lf 7527046288075924013086) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 7527136373262611120182) (lf 843877) (lf 843877)) (node (lf 1121531563521933528) (lf 738671705165299720) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745468587) (lf 963880282359513160) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 9371954882630858309662) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8855446067257749012544) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 81369229328396) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3539297) (lf 8781623037976501747732) (lf 4630618117)) (node (lf 31339772796967) (lf 1144001177240715294) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 900814488709169196) (lf 1761367) (lf 1761367)) (node (lf 140203773452463) (lf 85222083428360) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838725143) (lf 123158389817440) (lf 8560262118987189125158) (lf 5838725143)) (node (lf 417835) (lf 1008911880117026880) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 9371909855430677545006) (lf 1827037) (lf 1827037)) (node (lf 113039213249465437307715638) (lf 91269867634726) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 99517413531813) (lf 864790088998453300) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8264952079822667284510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 8265060179407863906358) (lf 1990887) (lf 1990887)) (node (lf 140204243271902) (lf 882795691481792520) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1433647) (lf 1080976068271767619) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 9371756729744811786280) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 1144024264971239496) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473717) (lf 675621309442588686) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617434119) (lf 3309935) (lf 8781532967083465801750) (lf 2617434119)) (node (lf 135802102669463) (lf 864785696924631084) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 8855446056262632734764) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577312605488510992464) (lf 91269867290636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5973155863) (lf 864777994370547742) (lf 1044936275599687736) (lf 5973155863)) (node (lf 4094074925) (lf 1144026466008154188) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 864790089736650804) (lf 15101305037) (lf 15101305037)) (node (lf 135805189939383) (lf 107762542051396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 100617059360903) (lf 1008906378532118582) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 7896071241543333707806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 9150593966940080570422) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 972878680487821320) (lf 3162371) (lf 3162371))) (node (node (lf 1433773) (lf 963886874261880899) (lf 1433773) (lf 1433773)) (node (lf 43435743043599) (lf 8855337967672552390696) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 9150539935839179931724) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522881) (lf 891803990382395406) (lf 3522881) (lf 3522881)))) (node (node (node (lf 25840603750411) (lf 3219847) (lf 7969822192339821985828) (lf 25840603750411)) (node (lf 3825655861) (lf 954858788983832622) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 819750794927980590) (lf 5973401673) (lf 5973401673)) (node (lf 13724918087124272316500) (lf 738675560972320788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1302559) (lf 1144001175226966046) (lf 8560262135479863541828) (lf 1302559)) (node (lf 8523341879) (lf 1080987066341130336) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1008905279020580916) (lf 6375989279) (lf 6375989279)) (node (lf 8121131065) (lf 939622408) (lf 8121131065) (lf 8121131065))) (node (node (lf 57728185999397) (lf 1008911876090257472) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 954849988058923038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 9371864829330008408128) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 127550328799240) (lf 3326221) (lf 3326221))) (node (node (lf 16308936883) (lf 1080987066810892384) (lf 16308936883) (lf 16308936883)) (node (lf 12396716465226540220488) (lf 8265105207707556298792) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13429734148748914294828) (lf 1144030862041055310) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3490125) (lf 6789077440436839301140) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 9002839851673342902292) (lf 1335435)) (node (lf 101716973625493) (lf 783713207050420254) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 7896026213243641315372) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438324271) (lf 8855446079352376918102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283269) (lf 109961632350275) (lf 8707908128071660404772) (lf 117110136283269)) (node (lf 136901614297257) (lf 100066027749430) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008925627905638600) (lf 9371864819434403758126) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 66528440377431) (lf 1098963531296833558) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 319523) (lf 94568939372588) (lf 319523) (lf 319523)) (node (lf 565315) (lf 6641611579735509680158) (lf 565315) (lf 565315)) (node (lf 827427) (lf 8265006136212335362102) (lf 827427) (lf 827427)) (node (lf 1121530463204868280) (lf 891794094777597960) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 15772016811) (lf 1080973869248479299) (lf 15772016811) (lf 15772016811)) (node (lf 118760746303684) (lf 7084324435803647606824) (lf 118760746303684) (lf 118760746303684)) (node (lf 9076870068535266164902) (lf 9372026958916594040896) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227943) (lf 90165322481676) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3342691) (lf 738672807629848598) (lf 11074183301)) (node (lf 93694038668630720082395158) (lf 864783497901375528) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 8855355984270085161004) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144046262788374702) (lf 101165472088072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 118209782145159) (lf 136350381867128) (lf 8781713119864653971494) (lf 118209782145159)) (node (lf 1548459) (lf 109961632399432) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 9150666020136072118318) (lf 1827027) (lf 1827027)) (node (lf 140204444672231) (lf 1107976778201088038) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 8412526040113757855906) (lf 1008905283517022260) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377215173) (lf 7084369466302363254814) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 963870381587415094) (lf 1925315) (lf 1925315)) (node (lf 1148553160883421374) (lf 1044925280483049480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 61027123585039) (lf 1144026468625399884) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947140) (lf 8264961092519480180776) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 9150548940839411433544) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408183) (lf 82468740972558) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3195253) (lf 1044917583902015510) (lf 13355901063)) (node (lf 135802505322663) (lf 954857689472204844) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 9372026947921477763116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175177961) (lf 130852286480396) (lf 16175177961) (lf 16175177961))) (node (node (lf 5973155849) (lf 86866653634590) (lf 8707836081472738623544) (lf 5973155849)) (node (lf 12685058205) (lf 131951865233486) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 8855301945472603127860) (lf 14832803997) (lf 14832803997)) (node (lf 9372063017957162926262) (lf 108862053679174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8486322024707362447522) (lf 900827140743299136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575462789314) (lf 9371810767442782191646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 7527172407557188288576) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 891820483057057800) (lf 3326211) (lf 3326211))) (node (node (lf 1974447) (lf 1080980471888609364) (lf 1974447) (lf 1974447)) (node (lf 100949364644900102929465358) (lf 7896125290236420390952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 9150548943038434689100) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 1071947978161569806) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9961593097067773902854) (lf 3506559) (lf 9002839860469435924516) (lf 9961593097067773902854)) (node (lf 66524816023607) (lf 1116988375569465390) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510288981) (lf 9150404811357684154414) (lf 6510288981) (lf 6510288981)) (node (lf 13724918087123332661300) (lf 828743703551475732) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10551960982613777399822) (lf 864783498371137576) (lf 972886377069412422) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1144046257217454192) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8265096207105371308084) (lf 15101321375) (lf 15101321375)) (node (lf 8121032761) (lf 127550328242184) (lf 8121032761) (lf 8121032761))) (node (node (lf 128104447402149) (lf 1080971125838446656) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933703852101) (lf 1116979577060179998) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 1080969471202017344) (lf 7986864231) (lf 7986864231)) (node (lf 3424537) (lf 1062968266563715080) (lf 3424537) (lf 3424537))) (node (node (lf 8929043885775664726162) (lf 1117015860944044099) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 9371954888128416448552) (lf 5839167571) (lf 5839167571)) (node (lf 15906726061) (lf 1144031961552699470) (lf 15906726061) (lf 15906726061)) (node (lf 3178833) (lf 8559964871516177481748) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 8560027921910960783380) (lf 77978150488493595035746308)) (node (lf 64324987297813) (lf 1117024659922944112) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 8264925065921484406828) (lf 16309182611) (lf 16309182611)) (node (lf 15906676941) (lf 1144046255204073550) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 94568940011564) (lf 891802891542118436) (lf 10134659219)) (node (lf 4362543157) (lf 918833290499686452) (lf 4362543157) (lf 4362543157)) (node (lf 8120901705) (lf 7822284274044454305838) (lf 8120901705) (lf 8120901705)) (node (lf 16443662517) (lf 1071941933398343700) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302685) (lf 1008913530189774888) (lf 8707836089169320017990) (lf 1302685)) (node (lf 12819292319) (lf 7527028273677414498334) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 9371909858729212428340) (lf 1843297) (lf 1843297)) (node (lf 136905775456473) (lf 101158827966472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15637749925) (lf 1144019866924638272) (lf 15637749925) (lf 15637749925)) (node (lf 57729259970569) (lf 9371900839435329765406) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 8855392024062220468288) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 1099008059235991560) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1089541) (lf 3318163) (lf 891794095449096212) (lf 1089541)) (node (lf 6936804533563976614036) (lf 918821195871780894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 864785691690139692) (lf 119311307415701) (lf 119311307415701)) (node (lf 110621361574202983892762670) (lf 9150666047623862812768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 954862087519248516) (lf 13087506510) (lf 8560118003799113007142) (lf 954862087519248516)) (node (lf 1116994424628740264) (lf 1116992773615976502) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 761939) (lf 8265096203806836424750) (lf 761939) (lf 761939)) (node (lf 69826975162455) (lf 90170356006948) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1466531) (lf 864786796906020910) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8855220868584682405918) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 900819986267308086) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16376496316) (lf 747680004065902600) (lf 16376496316) (lf 16376496316))) (node (node (lf 11068316684945203691532) (lf 1144024269602144328) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5302231115) (lf 8264925063722461151272) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 8855355999663247949896) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 101160438923276) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 828744800177422358) (lf 1006706695)) (node (lf 101717107957911) (lf 1008898685977493544) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038389123694614) (lf 1144008871808450604) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584211053) (lf 127553751547912) (lf 7584211053) (lf 7584211053))) (node (node (lf 963870386419851398) (lf 139651064234110) (lf 8707746009480191049784) (lf 963870386419851398)) (node (lf 1466539) (lf 1117002669220626504) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 819754093462863924) (lf 1663131) (lf 1663131)) (node (lf 136905775308983) (lf 101163324801080) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 30239724216359) (lf 1144021519816441908) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 8264961087021922041886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 8855392018564662329398) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8523751489) (lf 972868784883023880) (lf 8523751489) (lf 8523751489))) (node (node (lf 11745452199) (lf 123158389325902) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 7896071247040891846696) (lf 120960038027460) (lf 120960038027460)) (node (lf 136905372803273) (lf 1008918473160114252) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522875) (lf 882795691481792526) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152082650513412) (lf 3211639) (lf 747687703466000420) (lf 9740205152082650513412)) (node (lf 9076653869361651925142) (lf 1144008873822109740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 7822230230848925761582) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 107762541953038) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 1008895937332641822) (lf 8560181070686570725444) (lf 253979)) (node (lf 1564735) (lf 1080980469271363668) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8265042163909842763828) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393817) (lf 135250333057104) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 31338833174565) (lf 105558351306816) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 918821190637289502) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9371846814931498893376) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1071964470836232200) (lf 3211529) (lf 3211529))) (node (node (lf 1974441) (lf 1008923970718318659) (lf 1974441) (lf 1974441)) (node (lf 62127843434569) (lf 963862685006020648) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943819) (lf 9150666036628746534988) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 1071964470836232206) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 8560036929110215540756) (lf 1335429)) (node (lf 93091568025198314593222676) (lf 1144046255204073539) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 810742496161595436) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 9150548947436481200212) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 98966986522676) (lf 1062939679261327396) (lf 1220629)) (node (lf 66524816023593) (lf 1008905283047260212) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709622509769) (lf 9150449847353957941294) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641205941) (lf 882790749182656534) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843359) (lf 1116999921246863400) (lf 1062977062656868432) (lf 1843359)) (node (lf 9371810785588483047582) (lf 9150341752166807830558) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321433) (lf 9150666023434607001652) (lf 15101321433) (lf 15101321433)) (node (lf 136905641238713) (lf 129749619949576) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400875) (lf 109964249645128) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9371909846634584522782) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 8855401031261475225664) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 91262015356940) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 1062930883168305172) (lf 4630585349)) (node (lf 9002857884217955877012) (lf 1008893188419354654) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 8855301941074556616748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192058031) (lf 118757658681432) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5838659603) (lf 117658213859395) (lf 1044926379995037734) (lf 5838659603)) (node (lf 499755) (lf 105563585888320) (lf 499755) (lf 499755)) (node (lf 680011) (lf 8265105211006091182126) (lf 680011) (lf 680011)) (node (lf 113039213253971786519461942) (lf 1107975678689460260) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 88255274378863047984037892) (lf 1008901980485607470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 7527082316872943042590) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 918834384776822838) (lf 1876163) (lf 1876163)) (node (lf 2089087) (lf 1044917583901540360) (lf 2089087) (lf 2089087))) (node (node (lf 15906218149) (lf 1008918477656555596) (lf 15906218149) (lf 15906218149)) (node (lf 1053954476615417994) (lf 8264952085320225423400) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807456308923179341512744) (lf 963880277192065096) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375413) (lf 107757508788236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543626759) (lf 3342701) (lf 9076626829067826954262) (lf 1543626759)) (node (lf 135802505339063) (lf 783720903631814700) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 8855401020266358947884) (lf 119311441649815) (lf 119311441649815)) (node (lf 7584194665) (lf 10401988620) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972877333) (lf 810737553727979550) (lf 7969885253729721565240) (lf 5972877333)) (node (lf 1548349) (lf 1008918477186793548) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9150404814656219037748) (lf 6510321741) (lf 6510321741)) (node (lf 140204310323415) (lf 1098979474550980664) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120685952352403462) (lf 963870381587324982) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848834) (lf 7527136360068471586846) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 9150548930943806783542) (lf 7047258181) (lf 7047258181)) (node (lf 8120967233) (lf 882806686598234120) (lf 8120967233) (lf 8120967233))) (node (node (lf 16040583343) (lf 136352529055822) (lf 16040583343) (lf 16040583343)) (node (lf 61028331806791) (lf 9371810772940340330536) (lf 61028331806791) (lf 61028331806791)) (node (lf 9150666052579048063176) (lf 7896161338824648720460) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3440961) (lf 1044925280483049486) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1206988890263601156) (lf 3342711) (lf 8781397866791225835556) (lf 1206988890263601156)) (node (lf 1515577) (lf 900815593455288366) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 9150395804158429397038) (lf 66526963769431) (lf 66526963769431)) (node (lf 1108019665060905138) (lf 130852286480398) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1269899) (lf 1080950779504255006) (lf 1044942872669454404) (lf 1269899)) (node (lf 8523358271) (lf 1080981568782991446) (lf 8523358271) (lf 8523358271)) (node (lf 6376054863) (lf 8855355988668131672116) (lf 6376054863) (lf 6376054863)) (node (lf 66528440295513) (lf 1108013062084804712) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999399) (lf 963875879145463872) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 8855355976573503766558) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 8265060184905422045248) (lf 16443547813) (lf 16443547813)) (node (lf 3178765) (lf 1071965570347876360) (lf 3178765) (lf 3178765))) (node (node (lf 3691421747) (lf 1080981571400237142) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1144006672785195048) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722466349) (lf 1008922871206674510) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375437) (lf 1044953867785797646) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 7969822183543728963604) (lf 1335431)) (node (lf 103916265447589) (lf 1144050657881211000) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 9150395803058917769260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574767) (lf 9150666041026793046100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626117) (lf 105564056289344) (lf 8560262117887677497380) (lf 99516339626117)) (node (lf 101717107974313) (lf 864791194482769974) (lf 101717107974313) (lf 101717107974313)) (node (lf 136904298930389) (lf 8265060175009817395246) (lf 136904298930389) (lf 136904298930389)) (node (lf 16443416757) (lf 972859991139221526) (lf 16443416757) (lf 16443416757))) (node (node (lf 1843393) (lf 878307491996762156) (lf 9003083083436616695896) (lf 1843393)) (node (lf 12953559225) (lf 7895981169550786134046) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 864791189248278582) (lf 876645) (lf 876645)) (node (lf 1121531563521933496) (lf 747678904554258440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906183) (lf 9150666011339979096094) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 9150593972437638709312) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 972858889278226444) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 31339772698647) (lf 783718704608559144) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 8265042159511796252716) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144046262788374758) (lf 85222217662472) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5838921751) (lf 131952335356016) (lf 8781623047872106397734) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 1080969474155085888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 8855446057362144362542) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 972868789379727398) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 125906229469349) (lf 878307492533633076) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 8855247890182446678046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 8855355989767643299894) (lf 1892547) (lf 1892547)) (node (lf 140204243271870) (lf 891802890870751240) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 25841409253391) (lf 1080976073842098252) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 7084369471799921393704) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 8265096218100487585864) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506485) (lf 972858889278226446) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3457393) (lf 891795194960723990) (lf 4764917767)) (node (lf 135801968418983) (lf 900814493943660588) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 9150593961442522431532) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507192107241) (lf 101165472088076) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825377289) (lf 878307491057238046) (lf 1062950674377605176) (lf 3825377289)) (node (lf 12953559221) (lf 116558702215246) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 7822284277342989189172) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 972885279906660420) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 127005875364007) (lf 1080963977066709046) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 8265006123018195828766) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 9371954895824997842998) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 1044936275599491080) (lf 3195139) (lf 3195139))) (node (node (lf 1433769) (lf 1008922871206674499) (lf 1433769) (lf 1433769)) (node (lf 61028197523471) (lf 9150485872852442087464) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150666052579047833768) (lf 9371900864724097204300) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3547567) (lf 91264834125838) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863536651) (lf 3416479) (lf 8560118002699601379364) (lf 43433863536651)) (node (lf 66524279136309) (lf 963865988238589998) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901719) (lf 7896026214343152943150) (lf 8120901719) (lf 8120901719)) (node (lf 13724918087124272316468) (lf 747682760227078164) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10551816850382935736334) (lf 774711505823563816) (lf 8707836088069808390212) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 1117015863360159840) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1080962874132250676) (lf 8523603999) (lf 8523603999)) (node (lf 66528306077785) (lf 81365202731016) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 963857187447881758) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986815079) (lf 954868679756595264) (lf 7986815079) (lf 7986815079)) (node (lf 3244303) (lf 129749620490248) (lf 3244303) (lf 3244303))) (node (node (lf 12282388627) (lf 1080987063388209219) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078771784) (lf 9150548923247225389096) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16175177963) (lf 1008923970718318670) (lf 16175177963) (lf 16175177963)) (node (lf 3359055) (lf 7231799298206673846292) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 7305793440084505690132) (lf 1597579)) (node (lf 134702591025317) (lf 810734804814692382) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400518164) (lf 8264961094718503436332) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 61030076637231) (lf 9150593984532266614870) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 810733704834072708) (lf 109964250284104) (lf 8781695104366632828964) (lf 810733704834072708)) (node (lf 136902151184565) (lf 954863187030343734) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454570708) (lf 1008901980485697582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 69827109511255) (lf 1107970730551590934) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 417827) (lf 1008900880973979692) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7084333437505344225310) (lf 581699) (lf 581699)) (node (lf 942183) (lf 8855301946572114755638) (lf 942183) (lf 942183)) (node (lf 1040507) (lf 81369229328392) (lf 1040507) (lf 1040507))) (node (node (lf 8633859947400709554314) (lf 1080973874818842696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325892) (lf 8264916056523206393896) (lf 127556839325892) (lf 127556839325892)) (node (lf 1908841) (lf 9372062987713613070400) (lf 1908841) (lf 1908841)) (node (lf 3260711) (lf 1071946878649925644) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 7969732112650693017622) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 918826693429919784) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 9371864818334892130348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144046262788341934) (lf 107762541953032) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 819742003734659206) (lf 136349911810115) (lf 7305793459875714990136) (lf 819742003734659206)) (node (lf 1548443) (lf 954873082634993736) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 9372026949020989390894) (lf 1827019) (lf 1827019)) (node (lf 140204444672215) (lf 882806692436803640) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8412490009117514285188) (lf 1008905279020490804) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 7379517371482252951582) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 1008906378532208694) (lf 1925283) (lf 1925283)) (node (lf 8523817073) (lf 1062939679260966920) (lf 8523817073) (lf 8523817073))) (node (node (lf 11142112669538808283150) (lf 116553870327875) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 9150404808059149271080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 9150593976835685220424) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424567) (lf 972859988789870606) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3228021) (lf 1071939182068891670) (lf 13356032135)) (node (lf 135802505322647) (lf 963864888726962220) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 9372062976718496792620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507124990184) (lf 135250333057036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056275651919880) (lf 107212987547678) (lf 8781623057767711047736) (lf 1261056275651919880)) (node (lf 1548469) (lf 136349911810126) (lf 1548469) (lf 1548469)) (node (lf 1810637) (lf 9150449850652492824628) (lf 1810637) (lf 1810637)) (node (lf 9372058511608756486326) (lf 1044943975603830854) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486285992611741450374) (lf 918839882200670272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 963880284776317062) (lf 7527172388865490616350) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 900825483825446976) (lf 15906709733) (lf 15906709733)) (node (lf 3449251) (lf 107757508788232) (lf 3449251) (lf 3449251))) (node (node (lf 1417385) (lf 1117009263874179139) (lf 1417385) (lf 1417385)) (node (lf 44535523156041) (lf 8265060171711282511912) (lf 44535523156041) (lf 44535523156041)) (node (lf 109412288176133265261412394) (lf 9371909871923351961676) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260741) (lf 882806686598234126) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9961593105863866925062) (lf 3244417) (lf 882795692287361060) (lf 9961593105863866925062)) (node (lf 3825655849) (lf 1144009973333737518) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 9371765740242601426990) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 882786895388696596) (lf 16712114419) (lf 16712114419))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 1044943972181082182) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1144050655263965304) (lf 12953575599) (lf 12953575599)) (node (lf 17114587351) (lf 8855392017465150701620) (lf 17114587351) (lf 17114587351)) (node (lf 8120901689) (lf 130849265778696) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416524455) (lf 1116998271643877440) (lf 12416524455) (lf 12416524455)) (node (lf 57729796874309) (lf 1144001175227056158) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 1116998268757852224) (lf 7449927751) (lf 7449927751)) (node (lf 3473689) (lf 1071975465952673800) (lf 3473689) (lf 3473689))) (node (node (lf 1482805) (lf 1117015865977405536) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 9150666016837537234984) (lf 14430150867) (lf 14430150867)) (node (lf 16175177957) (lf 1080987063388209230) (lf 16175177957) (lf 16175177957)) (node (lf 3211601) (lf 8781325800401094754324) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 8707601874500905631764) (lf 1106053)) (node (lf 93089501971846011145191444) (lf 1117024657037197379) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 9150368781461153497132) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 15906676909) (lf 1144050653250650190) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 94568469520428) (lf 8781541981979301953572) (lf 12013707411)) (node (lf 3825639465) (lf 98966516121652) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509781) (lf 7896071250339426730030) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712114405) (lf 738675561106538518) (lf 16712114405) (lf 16712114405))) (node (node (lf 12953313437) (lf 1080956280485314600) (lf 8781623065464292442182) (lf 12953313437)) (node (lf 17114325175) (lf 7895963155152276619294) (lf 17114325175) (lf 17114325175)) (node (lf 6510338129) (lf 8855446060660679245876) (lf 6510338129) (lf 6510338129)) (node (lf 136905775456441) (lf 108856348885000) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128105521160357) (lf 1144021520621748288) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333810761) (lf 8265105202209998159902) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 9150539929242110165056) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1099009158747635720) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3375457) (lf 8707754996888236507156) (lf 872488965)) (node (lf 9002857885867424759972) (lf 86871888216094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 7822284272944942678060) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735787) (lf 9372026976508780085344) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 116559172567124) (lf 8707691956389057855526) (lf 1237015)) (node (lf 1116998273120780456) (lf 1144014371380248630) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 761931) (lf 8855392014166615818286) (lf 761931) (lf 761931)) (node (lf 69826975031351) (lf 972867689868099620) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 864786790463569966) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9150368773764572102686) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7896107283534492270646) (lf 1892581) (lf 1892581)) (node (lf 16376365244) (lf 828744798566531080) (lf 16376365244) (lf 16376365244))) (node (node (lf 11068532865973856059428) (lf 112163272900684) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772262603) (lf 9150368779262130241576) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 9150503904843137646664) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457327) (lf 1044936275599491084) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 7969822184643240591382) (lf 1543577607)) (node (lf 135802102669491) (lf 1080956280015552552) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748167) (lf 8265096202707324796972) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211049) (lf 130852286480392) (lf 7584211049) (lf 7584211049))) (node (node (lf 7896026205551422750854) (lf 756694358199435294) (lf 8781532985775163473976) (lf 7896026205551422750854)) (node (lf 1466523) (lf 1144024266984898632) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 7896026217641687826484) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 140204310421719) (lf 972878684984377400) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88858040197222780681601030) (lf 864791194952532022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 8855256897381701435422) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 9150539923744552026166) (lf 1876069) (lf 1876069)) (node (lf 8523620417) (lf 1044926379994693640) (lf 8523620417) (lf 8523620417))) (node (node (lf 16040452267) (lf 131954482479182) (lf 16040452267) (lf 16040452267)) (node (lf 129756131049668) (lf 8265006128515753967656) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905372803241) (lf 1080976068271784012) (lf 136905372803241) (lf 136905372803241)) (node (lf 3350935) (lf 891802890870751246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3252619) (lf 7969741127546529169444) (lf 1138699)) (node (lf 9076626847213796245654) (lf 810743600907714606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 7896017207143898185774) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662515) (lf 108862053597198) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286299) (lf 1008893184392585246) (lf 8781541999571487998020) (lf 1286299)) (node (lf 4362592311) (lf 1117009266290393172) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 918833285265195060) (lf 6510338127) (lf 6510338127)) (node (lf 8121147497) (lf 1044953871208480856) (lf 8121147497) (lf 8121147497))) (node (node (lf 22542605918217) (lf 107215269249088) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 7822338308443889827870) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 918839882334961728) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 108857020432392) (lf 3227913) (lf 3227913))) (node (node (lf 1974465) (lf 1008923977362178134) (lf 1974465) (lf 1974465)) (node (lf 62128917192783) (lf 1008898681950814248) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 9372026965513663807564) (lf 16040943787) (lf 16040943787)) (node (lf 3293511) (lf 972886377069330446) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 7231952420594004721684) (lf 1597573)) (node (lf 101716973740181) (lf 1144046259834699888) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610133) (lf 7896017206044386557996) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856929871) (lf 9371909876321398472788) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5704687637) (lf 98966516031540) (lf 1071946878650286116) (lf 5704687637)) (node (lf 8120705081) (lf 1080962877085319220) (lf 8120705081) (lf 8120705081)) (node (lf 136904298930391) (lf 9371810776238875213870) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641074869) (lf 85222218137622) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1581213) (lf 1144021519011135528) (lf 1071984262045827152) (lf 1581213)) (node (lf 1581121) (lf 9371702681051725103134) (lf 1581121) (lf 1581121)) (node (lf 15101305049) (lf 9372026952319524274228) (lf 15101305049) (lf 15101305049)) (node (lf 136905641107641) (lf 130849265795080) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3154485291) (lf 954873085252239432) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 8855446048566051340318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577847527) (lf 9150548936441364922432) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 675621309442588684) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1071938082557263892) (lf 1409392645)) (node (lf 9002857885867424645268) (lf 1080950782457413662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 9150449846254446313516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 10401972232) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563207) (lf 123156242333792) (lf 1062940778772955174) (lf 2080563207)) (node (lf 516147) (lf 954868684588482624) (lf 516147) (lf 516147)) (node (lf 679963) (lf 8855401021365870575662) (lf 679963) (lf 679963)) (node (lf 113038991888536552793096246) (lf 828753601303609382) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414891845003001860) (lf 1008913530592428078) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 810734799580200990) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 7822338321638029361206) (lf 1876131) (lf 1876131)) (node (lf 8523800687) (lf 747687700647411720) (lf 8523800687) (lf 8523800687))) (node (node (lf 15906349229) (lf 1008918473160097859) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 8855247895680004816936) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 1080973869248528456) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391797) (lf 134148203872268) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3244399) (lf 7969876227838769135638) (lf 2617368583)) (node (lf 101717107859607) (lf 810742501396086828) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 9150548925446248644652) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584194641) (lf 85222083428364) (lf 7584194641) (lf 7584194641))) (node (node (lf 3825393673) (lf 878301993499017246) (lf 8560181064089500958776) (lf 3825393673)) (node (lf 4362575925) (lf 1080976071224852556) (lf 4362575925) (lf 4362575925)) (node (lf 6241820749) (lf 9371765743541136310324) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 1107986673805738040) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100617059377319) (lf 963877534855512118) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 864777995108745246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 9371909859828724056118) (lf 7047258149) (lf 7047258149)) (node (lf 7584096321) (lf 891813885987192840) (lf 7584096321) (lf 7584096321))) (node (node (lf 131403384971431) (lf 139646433083459) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523106831) (lf 7896107275837910876200) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 8265096220299510841420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473729) (lf 1062939679260966926) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1207006482449645572) (lf 3449251) (lf 7231952429390097743908) (lf 1207006482449645572)) (node (lf 35737953558581) (lf 918829991964803118) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 9371756733043346669614) (lf 6510288983) (lf 6510288983)) (node (lf 2007157) (lf 135250333057038) (lf 2007157) (lf 2007157))) (node (node (lf 12684861589) (lf 1080971123556745246) (lf 1062957271447371844) (lf 12684861589)) (node (lf 4228309039) (lf 1117010365802020950) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9371864822732938641460) (lf 8523604055) (lf 8523604055)) (node (lf 66528440295481) (lf 1099009161364930670) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 57727112241161) (lf 963877535526600768) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 9150503881753393463326) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 8855355995265201438784) (lf 15369543845) (lf 15369543845)) (node (lf 3195149) (lf 1098987168514752520) (lf 3195149) (lf 3195149))) (node (node (lf 7717953587) (lf 1117010363385823299) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 7896161319033439420456) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429734148749317144652) (lf 1080980466318344270) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391821) (lf 1071975465952673806) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 8560117993903508357140) (lf 1597575)) (node (lf 103916265447573) (lf 756691609286148126) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 7084369473998944649260) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856700463) (lf 9372026969911710318676) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108525670533) (lf 105563585798208) (lf 8707836070477622345764) (lf 117108525670533)) (node (lf 136901614297269) (lf 900819991501799478) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 8855355985369596788782) (lf 136903762026697) (lf 136903762026697)) (node (lf 9150688575524852891828) (lf 1044920335768289302) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 123158188507292) (lf 900827139401121836) (lf 9076870059731589120088) (lf 123158188507292)) (node (lf 1581245) (lf 8264916051025648255006) (lf 1581245) (lf 1581245)) (node (lf 942181) (lf 7822284278442500816950) (lf 942181) (lf 942181)) (node (lf 1121531563521802424) (lf 828743699054886920) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15772000427) (lf 1008916274136809539) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906181) (lf 9372026940224896368670) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 9371954901322555981888) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 1044916484389896204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3228003) (lf 8781695095570539806740) (lf 4630683653)) (node (lf 65424767508519) (lf 810740302372831272) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 7822338316140471222316) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372026984762366017710) (lf 90170355646472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47832447049751) (lf 131951865233475) (lf 8707908129171172032550) (lf 47832447049751)) (node (lf 1564861) (lf 1116998271174115392) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 9150593962542034059310) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 1044926383417786406) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 125906229502117) (lf 900818892459933748) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 9150395795362336374814) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 9150503894947532996662) (lf 1892515) (lf 1892515)) (node (lf 140204243140798) (lf 90165322481672) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 61026049810447) (lf 1117004865827602499) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 7527091329569755938856) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404873) (lf 8855392028460266979400) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522869) (lf 1044916484389896206) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8781541974282720559126) (lf 4765048839)) (node (lf 135801968418967) (lf 918828892453175340) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571270) (lf 9371954890327439704108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16175194349) (lf 10402529292) (lf 16175194349) (lf 16175194349))) (node (node (lf 5972860937) (lf 900809546275553310) (lf 1107986671322398776) (lf 5972860937)) (node (lf 1581245) (lf 117658213859406) (lf 1581245) (lf 1581245)) (node (lf 14832804045) (lf 7896071253637961613364) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968232630) (lf 1044942876092203076) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005875298439) (lf 1080971125167358006) (lf 127005875298439) (lf 127005875298439)) (node (lf 118210990497927) (lf 8855301933377975222302) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 9150666024534118629430) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1062950674377408520) (lf 3293443) (lf 3293443))) (node (node (lf 16174669993) (lf 1008922877850550356) (lf 16174669993) (lf 16174669993)) (node (lf 100949364644900102929465414) (lf 918826688195428392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 8265105227498765598796) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178821) (lf 1044926379994693646) (lf 3178821) (lf 3178821)))) (node (node (node (lf 25840603750407) (lf 3359103) (lf 8707691955289546227748) (lf 25840603750407)) (node (lf 35737953558569) (lf 1008901984512376878) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 8264961095818015064110) (lf 53332287332425) (lf 53332287332425)) (node (lf 13724918087124272185396) (lf 828743699054944276) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 10551960965571011592206) (lf 783718705078321192) (lf 8781623064364780814404) (lf 10551960965571011592206)) (node (lf 8523341871) (lf 1144037461124431968) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1116991671688085556) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077753) (lf 101158827950088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57728185999369) (lf 1080969474624847936) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964745) (lf 1008893184392675358) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 963875879145553984) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 130849266335752) (lf 3375385) (lf 3375385))) (node (node (lf 16308953267) (lf 1080987068958376032) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755400) (lf 8855446054063609479208) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873101) (lf 1080981565829988430) (lf 132507057873101) (lf 132507057873101)) (node (lf 3457359) (lf 675621313334919188) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335443) (lf 3440987) (lf 882786896194338836) (lf 1335443)) (node (lf 134702591025301) (lf 819742004069449758) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 8855256905078282829868) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826438094895) (lf 9150666042126304673878) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954848892909928580) (lf 112160655638595) (lf 8781713118765142343716) (lf 954848892909928580)) (node (lf 136901614280873) (lf 963870386285101110) (lf 136901614280873) (lf 136901614280873)) (node (lf 1117012018962530504) (lf 1080959575597367342) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 69827109511223) (lf 747687708499165220) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 1008913530458210348) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7527055295275178770462) (lf 614467) (lf 614467)) (node (lf 843843) (lf 9150449851752004452406) (lf 843843) (lf 843843)) (node (lf 1007723) (lf 1044916484389896200) (lf 1007723) (lf 1007723))) (node (node (lf 1417261) (lf 1117002666804314179) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 9150359772062875484200) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642341) (lf 918844280381472840) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 91264834125836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 7969741119849947774998) (lf 13221798021)) (node (lf 93696104703966975552176150) (lf 92369446354984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 963864884029276204) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144045712696983726) (lf 108862053597192) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963857191810515078) (lf 136352529350776) (lf 882806687403638840) (lf 963857191810515078)) (node (lf 1564851) (lf 963880281889751112) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 9372062977818008420398) (lf 1826971) (lf 1826971)) (node (lf 140204444672183) (lf 891813891691561016) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 7527091324072197799966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990851) (lf 1080963973643878454) (lf 1990851) (lf 1990851)) (node (lf 8523817057) (lf 1071946878649925640) (lf 8523817057) (lf 8523817057))) (node (node (lf 11142328850567594852390) (lf 117653516173347) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130305886871749) (lf 7527136365566029725736) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899593) (lf 9150666034429723279432) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506487) (lf 1071939182068416526) (lf 3506487) (lf 3506487)))) (node (node (node (lf 108862792450183) (lf 3277173) (lf 8707836062781040951318) (lf 108862792450183)) (node (lf 135801968320663) (lf 1008900885000749100) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7084360467899201519662) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1990771) (lf 90170355646478) (lf 1990771) (lf 1990771))) (node (node (lf 1261056277933637652) (lf 954849988058832926) (lf 8707908139066776682552) (lf 1261056277933637652)) (node (lf 12684992669) (lf 139648446742606) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 9371810779537410097204) (lf 14832738461) (lf 14832738461)) (node (lf 2039929) (lf 1071965573368102982) (lf 2039929) (lf 2039929))) (node (node (lf 8486322021408760414342) (lf 918841539252813888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035937878814244998) (lf 900806792127774750) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 8265042170506912530496) (lf 16443580645) (lf 16443580645)) (node (lf 3482023) (lf 972885277557686280) (lf 3482023) (lf 3482023))) (node (node (lf 1581229) (lf 1144030862041055299) (lf 1581229) (lf 1581229)) (node (lf 53331750412365) (lf 9150503887250951602216) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960235) (lf 8855446073854818779212) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 101160438923278) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9961593105864873598982) (lf 89620802142238) (lf 7969876235535350530084) (lf 9961593105864873598982)) (node (lf 66524279136297) (lf 819754098697355316) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901717) (lf 7379562416274619760686) (lf 8120901717) (lf 8120901717)) (node (lf 136905641320661) (lf 85222083919892) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12819095703) (lf 900827139132686376) (lf 1062958370958999622) (lf 12819095703)) (node (lf 12953575583) (lf 6715371534432717832222) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8265105214304626065460) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 81365202747400) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637749927) (lf 1116998268757762112) (lf 15637749927) (lf 15637749927)) (node (lf 44535120437257) (lf 8265096195010743402526) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1144019866924728384) (lf 7449927719) (lf 7449927719)) (node (lf 3490073) (lf 1062977062656868360) (lf 3490073) (lf 3490073))) (node (node (lf 64325255864371) (lf 1144037461594194016) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 9372062974519473537064) (lf 16309199059) (lf 16309199059)) (node (lf 132507057823949) (lf 1117015860944044110) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244369) (lf 6789140490831622602772) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 8781388850795878055956) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 1117024662070427760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 7084360466799689891884) (lf 1744981) (lf 1744981)) (node (lf 15906480301) (lf 8265105231896812109908) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 95668451639342) (lf 972867685371740196) (lf 14161191059)) (node (lf 8120639541) (lf 954862087518715956) (lf 8120639541) (lf 8120639541)) (node (lf 119311441764553) (lf 8265006131814288850990) (lf 119311441764553) (lf 119311441764553)) (node (lf 16712114389) (lf 828747553654112278) (lf 16712114389) (lf 16712114389))) (node (node (lf 15100797085) (lf 1080971124227833896) (lf 1044953867785797712) (lf 15100797085)) (node (lf 17114325167) (lf 8264898036627138740254) (lf 17114325167) (lf 17114325167)) (node (lf 6510288977) (lf 9150593965840568942644) (lf 6510288977) (lf 6510288977)) (node (lf 136905775325369) (lf 5368823816) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15637881001) (lf 918844280247222339) (lf 15637881001) (lf 15637881001)) (node (lf 48933703852041) (lf 8855401012569777553438) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 9371900858127027437632) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 1108016358136594440) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 972858889278717972) (lf 1409359877)) (node (lf 9002857885867424759956) (lf 954849992890810398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470204565) (lf 7896071249239915102252) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192090799) (lf 9372063005305799114848) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 2080563219) (lf 116558702215235) (lf 7305793449980110340134) (lf 2080563219)) (node (lf 1116998273120764072) (lf 900825489059938368) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778323) (lf 9150539919346505515054) (lf 778323) (lf 778323)) (node (lf 113039213253971786519593046) (lf 1044925283906158628) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 29140078370853) (lf 878307492130979886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 9371729702649489375262) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8265042165009354391606) (lf 1925349) (lf 1925349)) (node (lf 15839494332) (lf 82468740972552) (lf 15839494332) (lf 15839494332))) (node (node (lf 11068532865973856059404) (lf 954875276826345539) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13758980235) (lf 7084360464600666636328) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 9371864833728054919240) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3506479) (lf 1062950674377408524) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617319431) (lf 3391851) (lf 8560117995003019984918) (lf 2617319431)) (node (lf 105015777091751) (lf 1116985077034582056) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 8855392013067104190508) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856913489) (lf 134150821412872) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675913) (lf 774708756708950046) (lf 9076680890955053170744) (lf 1543675913)) (node (lf 1400987) (lf 954875281658249292) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 8264961099116549947444) (lf 1810525) (lf 1810525)) (node (lf 140204310421687) (lf 1044936279022436408) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88859811084653856798556166) (lf 878307492667850806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9150404802561591132190) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8265105215404137693238) (lf 7315726437) (lf 7315726437)) (node (lf 8121098337) (lf 1062940778772611080) (lf 8121098337) (lf 8121098337))) (node (node (lf 12819226791) (lf 136350381572174) (lf 12819226791) (lf 12819226791)) (node (lf 129757137707210) (lf 8855301938875533361192) (lf 129757137707210) (lf 129757137707210)) (node (lf 132506789159081) (lf 1117004865827618892) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375425) (lf 90165322481678) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3277175) (lf 8560036937906308562980) (lf 1006739467)) (node (lf 9076653869361651826838) (lf 819750800162471982) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882133) (lf 8264952088618760306734) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880275) (lf 10402529294) (lf 16577880275) (lf 16577880275))) (node (node (lf 1302683) (lf 1008913529518686238) (lf 9076689904751377694788) (lf 1302683)) (node (lf 4362592303) (lf 1144030864054665300) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 7896125296833490157620) (lf 8523620447) (lf 8523620447)) (node (lf 8121147481) (lf 1071975468972752984) (lf 8121147481) (lf 8121147481))) (node (node (lf 57727112241189) (lf 954868679756505152) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964805) (lf 7896125284738862252062) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 7822338327135587500096) (lf 15906676901) (lf 15906676901)) (node (lf 3293449) (lf 972886377069330440) (lf 3293449) (lf 3293449))) (node (node (lf 1080969475363537064) (lf 1080981569252753494) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 53331750395977) (lf 1080956277062484008) (lf 53331750395977) (lf 53331750395977)) (node (lf 1071986469458493610) (lf 9372062994310682837068) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3342663) (lf 127550328799246) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 7305739396888977145876) (lf 1138823)) (node (lf 134702322573477) (lf 1144050655733727352) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 8264952087519248678956) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856929839) (lf 8855446078252865290324) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 99516339626131) (lf 100066498150454) (lf 1098968476817162276) (lf 99516339626131)) (node (lf 8120639529) (lf 1116991674104348724) (lf 8120639529) (lf 8120639529)) (node (lf 136903762043081) (lf 9371846805035894243374) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547861) (lf 972859988789911574) (lf 16443547861) (lf 16443547861))) (node (node (lf 1843357) (lf 783720904101576748) (lf 8781695132953935151192) (lf 1843357)) (node (lf 1441187619047702584) (lf 7084324430306089467934) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958095064) (lf 9372062981116543303732) (lf 123709958095064) (lf 123709958095064)) (node (lf 136904835801273) (lf 675621309442588680) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3020251147) (lf 963880277192015907) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125765) (lf 9150593953745941037086) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 9371909865326282195008) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 882786895388639244) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8560262109091584475156) (lf 2483134469)) (node (lf 1499191) (lf 1116979579476443166) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9371810775139363586092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203773485231) (lf 10401988616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 123155772080195) (lf 1071947978161913894) (lf 3691241495)) (node (lf 1007679) (lf 963875883843240000) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 9150548926545760272430) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213253971785714155574) (lf 891803996086911014) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 88255274414894044026257412) (lf 1116988376039227438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 7822230222052832739358) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 7896125297933001785398) (lf 1925351) (lf 1925351)) (node (lf 115457101795695841518534718) (lf 828752495148040200) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1062952877763674276) (lf 1008918479804039244) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 9150395800859894513704) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 1117002666804363336) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424565) (lf 1071975465952673804) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 8560172038198548529174) (lf 4764852231)) (node (lf 135802102669479) (lf 819749700650844204) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9371909854331165917228) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584161873) (lf 90170355646476) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972877321) (lf 864780749256523806) (lf 972878680488017976) (lf 5972877321)) (node (lf 4362575917) (lf 1117004868243882060) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 7527136372163099492404) (lf 15101305045) (lf 15101305045)) (node (lf 140204310192311) (lf 891820486613844036) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005875314855) (lf 1008906383028650038) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 7822284265248361283614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 8855446061760190873654) (lf 7852630117) (lf 7852630117)) (node (lf 1729451534196801600) (lf 101160438923272) (lf 1729451534196801600) (lf 1729451534196801600))) (node (node (lf 1071961176664260774) (lf 139651063988302) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 8265042157312772997160) (lf 61028331806735) (lf 61028331806735)) (node (lf 8855486620552901755048) (lf 8855392030659290234956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506497) (lf 1071946878649925646) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9887797121270128132100) (lf 3187075) (lf 828752496758816804) (lf 9887797121270128132100)) (node (lf 31339772813353) (lf 95667981238318) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426882121) (lf 7084369475098456277038) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 698140415546802196) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 990895282651873428) (lf 1116979577060089886) (lf 1071964470836330564) (lf 990895282651873428)) (node (lf 4228309023) (lf 1144031963566293078) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 963869282075787316) (lf 6376054815) (lf 6376054815)) (node (lf 8121131113) (lf 1108016360619688046) (lf 8121131113) (lf 8121131113))) (node (node (lf 31338833158153) (lf 1008911880586788928) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 9371864810638310735902) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 9150503900445091135552) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 118753162035208) (lf 3244301) (lf 3244301))) (node (node (lf 12282405043) (lf 1144031961552699459) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292552) (lf 8265096200508301541416) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13429734148749316948012) (lf 1117009263874179150) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457357) (lf 6124994653782087483412) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 8781478922788425629716) (lf 1204363)) (node (lf 134702859493557) (lf 774706007795662878) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974708232082422267924) (lf 7527091331768779194412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826438324303) (lf 9372062998708729348180) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117110136348821) (lf 107215269888064) (lf 8781623046772594769956) (lf 117110136348821)) (node (lf 136902151184567) (lf 918834390011314230) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 9150503890549486485550) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 1071941933532561430) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 918828892922937388) (lf 303139) (lf 303139)) (node (lf 1581241) (lf 9150359766565317345310) (lf 1581241) (lf 1581241)) (node (lf 827459) (lf 7896071254737473241142) (lf 827459) (lf 827459)) (node (lf 1121531562716496056) (lf 882786895388639240) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11745452171) (lf 1080973872671359048) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258756) (lf 9372062969021915398174) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15503777959) (lf 9150666030031676768320) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 972859988789870604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 6789140491931134230550) (lf 4630814725)) (node (lf 65424633159703) (lf 819747501627588648) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 8265060173910305767468) (lf 65426915254295) (lf 65426915254295)) (node (lf 1080995317913796782) (lf 91269867290632) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 131954482839664) (lf 8781695105466144456742) (lf 118209782210711)) (node (lf 1548467) (lf 1144019868938387520) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 9371954891426951331886) (lf 1810587) (lf 1810587)) (node (lf 136905775538359) (lf 1071947981182058534) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 6641602578041397330052) (lf 98966985883700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 9371756724247253647390) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 9371864823832450269238) (lf 1990891) (lf 1990891)) (node (lf 140203706269886) (lf 972867685371379720) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 61026049777679) (lf 1144026463994478659) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 7896026211044618059816) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835915977) (lf 9371900862525073948744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 828744798566531086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3178869) (lf 972859988790345750) (lf 11208417415)) (node (lf 105015642742935) (lf 94568469610540) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 9150666019036560490540) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194345) (lf 127553751547916) (lf 16175194345) (lf 16175194345))) (node (node (lf 5973155861) (lf 918821190502998046) (lf 8560262128882793775160) (lf 5973155861)) (node (lf 12685058221) (lf 123155772080206) (lf 12685058221) (lf 12685058221)) (node (lf 1810645) (lf 8265006135112823734324) (lf 1810645) (lf 1810645)) (node (lf 9150697582724241866934) (lf 1071964473856475204) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6715398561535624495238) (lf 900825489529700416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127007083520135) (lf 9150449838557864919070) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 9372026953419035902006) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 1071957873766367240) (lf 3318163) (lf 3318163))) (node (node (lf 1581231) (lf 1080980466318344259) (lf 1581231) (lf 1581231)) (node (lf 100948774286038799349235726) (lf 7822338313941447966760) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925227) (lf 8855401037858544992332) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 1062940778772611086) (lf 3195205) (lf 3195205)))) (node (node (node (lf 43433863667727) (lf 3383707) (lf 8781478931584518651940) (lf 43433863667727)) (node (lf 4362543159) (lf 1080959578550435886) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769429) (lf 8855256906177794457646) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434528969722038816768052) (lf 828747553519894548) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960982613777399830) (lf 878297596123529256) (lf 9002983993249698086980) (lf 10551960982613777399830)) (node (lf 8523341855) (lf 1117024659453182064) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 1144013269854961716) (lf 17114603743) (lf 17114603743)) (node (lf 8121032793) (lf 5368807432) (lf 8121032793) (lf 8121032793))) (node (node (lf 11342766245) (lf 1080969471201927232) (lf 11342766245) (lf 11342766245)) (node (lf 57729259986953) (lf 1080950779504345118) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1008911876090347584) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 1044953867785797640) (lf 3408153) (lf 3408153))) (node (node (lf 16308920467) (lf 1117015863829921888) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 9150593959243499175976) (lf 1728595) (lf 1728595)) (node (lf 15906726093) (lf 1117010363385823310) (lf 15906726093) (lf 15906726093)) (node (lf 3539279) (lf 7969669061156398088212) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597587) (lf 3473755) (lf 8560172037099036901396) (lf 1597587)) (node (lf 134702859460757) (lf 864778000343236638) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 9150404810258172526636) (lf 134704470319253) (lf 134704470319253)) (node (lf 110621361578709332567834702) (lf 9372026971011221946454) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954862087519248530) (lf 10940022862) (lf 828753596270444582) (lf 954862087519248530)) (node (lf 864792845495992488) (lf 1008906382558887990) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1117015867454570696) (lf 1116988373153202222) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440148023) (lf 828752501791981604) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 1144008874291871788) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 7895990176750040891422) (lf 680003) (lf 680003)) (node (lf 876611) (lf 9371810780636921724982) (lf 876611) (lf 876611)) (node (lf 16443613373) (lf 1071938082556772360) (lf 16443613373) (lf 16443613373))) (node (node (lf 24741897609229) (lf 1117002671837872200) (lf 24741897609229) (lf 24741897609229)) (node (lf 127557845983430) (lf 7084333443002902364200) (lf 127557845983430) (lf 127557845983430)) (node (lf 66528037642313) (lf 7822338331533634011208) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 1071947978161569804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 107763146588293) (lf 3228009) (lf 7231952421693516349462) (lf 107763146588293)) (node (lf 93696104730989123407757334) (lf 954855490448949288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 1008900880974069804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 10402529288) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 139648916750462) (lf 7969876246530466807864) (lf 963870386419851410)) (node (lf 1564843) (lf 1008916278163537992) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 7084369478396991160372) (lf 1728715) (lf 1728715)) (node (lf 136905775440087) (lf 101160438923291) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8412526040113556504708) (lf 1080962877555081268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 819741998834958366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990819) (lf 1116992771199713334) (lf 1990819) (lf 1990819)) (node (lf 8523817025) (lf 828753594659684360) (lf 8523817025) (lf 8523817025))) (node (node (lf 11142328850567594852366) (lf 117653516173379) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 864783492666884136) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899561) (lf 9372062992111659581512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359035) (lf 747687700647411726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2751537157) (lf 3309941) (lf 8781623039076013375510) (lf 2751537157)) (node (lf 7010591510958326464662) (lf 1080958479038808108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 7527082325669036064814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 91269867290638) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056277933637640) (lf 963857187447791646) (lf 891820483728162884) (lf 1261056277933637640)) (node (lf 1548461) (lf 963886878959517780) (lf 1548461) (lf 1548461)) (node (lf 1810589) (lf 7527172400960118521908) (lf 1810589) (lf 1810589)) (node (lf 8121147509) (lf 127553751547984) (lf 8121147509) (lf 8121147509))) (node (node (lf 8486322024707295297670) (lf 105558351282211) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 7822320294045380313118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 8855337980866691924032) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 1044942872669356040) (lf 3547567) (lf 3547567))) (node (node (lf 1974445) (lf 1144030866671910996) (lf 1974445) (lf 1974445)) (node (lf 62127843434573) (lf 9371864816135868874792) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726091) (lf 9150593979034708475980) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 972878680487821326) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204243) (lf 86871888125982) (lf 8707745998485074772004) (lf 1204243)) (node (lf 8120639543) (lf 864790094971142196) (lf 8120639543) (lf 8120639543)) (node (lf 6510288969) (lf 7527136368864564609070) (lf 6510288969) (lf 6510288969)) (node (lf 136905641320629) (lf 972862741596012564) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14966579351) (lf 92369916117032) (lf 1071965570347958342) (lf 14966579351)) (node (lf 17114341567) (lf 7084306415907579953182) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 8855401024664405458996) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554777) (lf 90162369511432) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128105521160359) (lf 1116999922857476160) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745221) (lf 8855392005370522796062) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 7896161332227578953792) (lf 7986798663) (lf 7986798663)) (node (lf 3522841) (lf 1071984262045827080) (lf 3522841) (lf 3522841))) (node (node (lf 31339638464533) (lf 1144037459110920259) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 7084333445201925619756) (lf 16309215443) (lf 16309215443)) (node (lf 16175177933) (lf 1144037459110920270) (lf 16175177933) (lf 16175177933)) (node (lf 3293521) (lf 738671708118220820) (lf 3293521) (lf 3293521)))))))
set_option maxRecDepth 524288 in
private def p30759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4944031876710461e743b487c50fce0c6c08c858300e642449078149207208bc92e5251804600ac0139250a4bb42442c1811906361d8c3b4876710e21f1441188330fce1e741a78149028e10c435081b1017e148c2eb85d9211a161431e924d861213fc39a40738b060464024870300e640e492c8767249a208c117879d0291496603180c7004600ac928cfff20f6108c190855f00ff0e541a140738b060464024831b089a494412880c100fe020c7ff802700c646f43b1876710e2208c3a9879d0006051c0398fc6a4a3160c08c804924b208bc0a492510f294966837844d01a603040418ffe97a749645e9525b8b16492292cd08724aa491c37d906f0dba09440c39226a49b161c2c1811906361d8c3b48767249a21c43e288230cae20cc3f3879d211a495c2ec865d0a45495e18d81190b0605241a7822f08621b5a5e9d087248a491c92a87050b0e09445e9524d8b06046418d87630ed21d9c43887c5104620cc3f3879d069e051c21881b1249a1b5a5e9c18717a60e642af85cd03ca0a9292ad083210e0124848923f24a71f7c928c86f0ec24882927c7e5244a051a926c5370cba18dc291924b8bb24232924d17b248f033c81c5245a10e490e06c906ea48305f40ae523f863615fc219834ea47b15ec8b8908ca47700ac91cc331076e3e628b8c1c922e148de0e4815aa46b001400a8569246710841a15231a45248be377908ea45b1634377922ba3f2423a914c0050022109410e80a0a44f0c5c152522590461e72911c6e52121488690880628a8f151c2d64617a36620ea306c60d0c2e186c65d521f863215542048332a43b1f143f391cd08bb0f4c7e3445b88b612e422e521b87f6116290cc6610ad2150a90bc0431f8d448e1909122a42b08dc028521386c60e3c2d6854b20f5484601480251f31483e2bf8439069d483607f91de84cf208c3b3426584ca0af4133520b8aba1c242e852098aba1c2c2e852078096019c001405182320142902c119046a05ac0a491c10b5d480e3cc920190ca1dca8ffc44b06bd47f60048005017547ee00280bc80a315dc0288148a3f3198438086d6845b0c8c1ac4229845a0adc114513d80b644f28fbc44906b147d629186a7106621c443151f38962030e1828734817f030c00880bea3e31af48ba51ef850247aa8f6c5730a92197c2d3883b10de218435451eb851e0a2466d51e98106026a3d1c8550f45479e2ba85aca3cb06340df51e38ada04fa125c5dd0c690916125824505914786180825ea3bf020c05e4feb8df23faa8eec7c5108904ae08b802f034204aa36cc08301411b5636a85310db1476e2ca815e8f870acc3e987c28f7721b43dd43fd87fa19aa8ecc87110b1064e09081930041475e72386e31c8146f602491bca3ab08d40a451d3836218da8e8c0130a85473e2c191cd86360d323c9c79310bb213c42e51cb83de0b228e4c03b0139471e08f85910a85471631d8760a38721c43b151c18c7620ea3ffc8230ffd46fe8d987f8a37b0c6c1a680630fbe21bc3b0480790da201a8ddc31b02321e543ef81490d3e0d3a097c117005e153409751b9872a172a8dbc5850b9946d618c833086970c6c1a551b390de1f7a8d8c4b709860f0a8d7c117025546b618c854b06f60cc23c8c76f0f2146ae0d482c8a353198c26251a78a960dfc2d651a58d261c928d1c0830139468627f83090e6d467e26a83350785467627d86cf0e69466e07182ef015e03da8ccc0e305e601dc07c51978d661cd28cac68f0d02150a8c9c2ff09ee1cd42c682d509a61c9c2ee9186a32313dc8c7c2ff0e6d463621f918b8eb61e128c4c4db0e4d461e39287270cc2158c2a1409f813e0024051518580760cfa8c0c0592301460e3598735097219aa3bcc86d0ef1460619184530b260d828bfc3070e7145f62af833ca2f7047c126817f02b945e62a6812aa2ef047c0bd824d02b945d61828732a2e7109424d5171823e162c0be815aa2df15c432285aea2db1ab428a85aca2d707d4164516989aa0f1a8b3c1ef04c1459601d80a0a2c700ec21380a0a2c3020c060515f8642047401e8020a2bb15941df834490bf0e448aa47578eae217a735ce6b0989456e2b6803d06811e3e438878ea2b307ec15041c78b124552034c0eb00d1070e0e381c30591455e1d584c486b70c8c1ad515586460d723c0c4e909e230fa04ac0950f01454e1eb91518eba1e1a8a7c4fb0e6d45362ee8632a29716540ae5149823e057a8a3c0830175025643b8824812302540488020a28b0c8c1b051438646165c1b0513b823e165c0af476f90ca1dba3f9c8770fe52126198913b0bd91ed643288488ebf1d7c3da514189a60b6c393513f90e21f5a89ec59702b944ee42488650fb1203e41287f590ee203a3aec75d0fe91e8643987a08eb71d6c4094815902a20bc3de51398fae21c441e45d58b0e172a2e9c5d30a4a1752429c75d10a544de0908123059144961729124a26b081c899c7c90f5b21cc3d65131864a0c9c262512f87f210fa896c3230b1e44ae02c835ca253064416b82c8a24f022c06e512583d608ea891c569068518ee43787948c7318e4297863a8fa31d7c3e847a98ebe1ea23d2c8550f4944863e3911f90ee1e023c4c82f0f1121d643b8874a23b13942748b78a237038c27482e901ed44661d283c0a22f445c6f183dd1c01445e1f283eb1b8d) (ReplayFast.packedGroup 6 0x1e7c43887c50fae1f9c198920f075a40e43048243035a46aa306c22f02324234848857f063645d4396860d211e197c36f86a9197a38a4431860f10e220cc291460d845e04642bf80490636183494387dd0faa208c437879d0fbe052c8e7834f0c2a1a6471452879d460cc419983ad080e182434a871f035207bc10e82c91ffe0924939c0c72071183611781190afe0c6c75186b12072090c124926f075a0cc43ee87d5104621bc41b87df0a4618348e7526f8c121c7c8d546b18afe0c6c90784390fca1ac48e1c82310d11b662ad816124b910362ad81610b0e497207ec11f02b902ae05583230b1203f436e840d21221b64831816920de1c3c3859087211e197c8e1924b8056102490f86710eaf1d5c3ee486190de2182924c0cd207110362c4832302c21c14837816920c6047c0ae86c306c103f605585892116058407e861b20f600ac20686d920c6011c924816920de05849135249a122160408c8319210e08bc92485cd0a4e157484786e30cbe487c3ee8823106e1e74434852302961aa42ec81b10e5618d48465249a122421c32b9175211a1b9c39681d917a632f236cc0ab01fa49ca206c161210e1034831816920de033c81c8251244d10362c48161023e10340ae461b8b120e442af85d0881b421c127924281fb49a4055d08b21060c6c05586dd01fa15bc2c585850b0e418c8469091023205a42ec906f0e1e1c2c843908f08661cb432f91f481fb1b74024816101fa421c06c906f0e0a1c2c30d9091211e418c2bf923f0866197c3f087e510e2208c42c88690ce219cc3568407081210340fd823720f63ffc81c845d80761b6207ec04906360584381870f212241bc2bf816920c6047c0ad91710362499c846834d0bb203f2055d0830092422c0b080ff20de186c83180ab244e16148468583023208bc22e87e510461e7491cc14b17a706dc7e342178cbe423c1ca842117a645f410b918888bb1614846845d239d2146213821d0d2902ae0b0908b0c36418c2c180ab210e489c424c049045e033c06a90391ffe094418b9091054e48fc219821d0fca423c41186e30cbe21a435640aba44e422c928861b20c6160c08c8049063608bc05590911092149c2af855d20f6423c32f92390fba208c41b879d0a46052c2ec8850a4730c6c91c908a90a342340d886570c6d2126845861b20c602ac84885830232012418d85cd0ba2195c1ca9175211a41ec39685d910921f743ea882310de20dc3ef88510a460d3c7cc8699076e284c5078de70a860e941e24849a11617441ca907b24a20c6c91c40aba4a2160c08c80490636094481c8f991092157c83d83b706621f5443787510fbe0d3c05592071f8d21262e685d10c7e195c1ca908d20f617641db884890a314a432e85cd0a46195c925461b80920c6c08f858b22f6057481c824f2122483c3f088710fae186c310c0cf210d186e18d9251018e3ffc930923920f6157c03f40ffa106012418d816102d2418c08f858b02b645c493381b1211a17642bd834d01fb1f9441188510c861882039d08900e6186c2c49269210e4a1c937906f0e0a424492490630232011c2c092210ece208c3ce8149028e033c06a822f036240e47ff914701fa03fc39a8fc7036e092e8468659049549262c49248a50f49bc942d06f250719642c4855b030e17328eac58123a94a062ee8608a4f70e442e546f1849e057230dc0732112420c37890630c361a8484392550e0a490a908c5dd0c6d1a8602492510e061c3c031909120de1d9c11a88230f3a499230dd0832422160c08c80490636018c8de87630ed21d9c43887c5104620cc3f3879d069e49940a381b124f6424435085230bae186c846927d8ca6161431b527b8b0604640a381b1063649ea378c0732112162c93e86f120de1c3c8bd9247210d1bc6936858b023e1bc4841804924a21c0c38480632122423c3b4857f0cbe49063e2886b24fe4904354527f8e561cb48468653229949f684480730b1649e62ad9274a4bb19642e6407f864201fa92cc66124b91bc684186f120de496483192110b0604640249279028e06c436e831b00c646f43b187690ec221c43e2886f10661f9c8dd909124f7161c92b85370cba148c30d908d0ca618da93cc04906361e7c3ca87c510de1f9c3b0834f00c611cc93bd251210d4966024831b023e162c8bd817f207205741279091241e1b9c3ef908710de1d8492c46f18dba012437d908724a2018c3b487670ec21f14411886f0fce1e7493b90630b0646ec84885870de2495a920c22f248149de2ad86dd0b1649d632c817d0b9948ee36b825d207101ce844908b00e649d4831804724421d8c43887d7038e0e4491d5275a4d249ce843858924de4924837527183320b22935c58906460d7c36b83910cc241ec935908ea4df49a4936c0d9210d470e83d86af87220d72355d1c30fad146e357851b0d5549ae015921ea47741ec18c923aa4d3162491ec32307260d725e9c65d0cbe423c384855d0d2901ce845908921062f4c844804924a2018c3b388230f3a01cc117926520c648f4024908924a2018c3b388230f3a01cc117926520c646f4933d17108ba423203fc03b00fd497634a840708424972932c1190b060522931c58b22f51bc633086f1211d4986203842324bb0ccc83d407380e64974831525f90e6209c284525d8b16047c92040738092)) (q (ReplayFast.packedGroup 6 0x3f1c0c380ab210e146406a87e51ffe208c18b8869054e0a94357821d045e424484784330cbe1b8c35652518a5e1732055d0891e6a4944039810705f6418c84185832356061c7e38119063601040028ea3062e0a9c15281ef045e092405c80ab042a0b2492b814b0f2e21c43eb924b0936043c8d15257a11206c40db908d0b0a195c2f286368157160c08c831b1ffe495c0a587970f3e21c43e287d70fce491484685850cae17342a2855f20f602ac1995257836206dc84685850cae17340f3855d05ae08aa28cd087210648fc9229091211a161c32b8518a38702cc1a751ab85f60172055c55f0aba02ac83d42fb9e6a015c81c82fb0c411a861e991ab24890bee7e380572072041c0bf858b21060104009870f018e3ffc91486a105f6423c18d822f049e42442bf920f0cbe470a17dcea305460a940ac820d042a0bec0d882c9039a42341e992450fc621943b9923d80f6019c7cc46a182fe162c21880b3087202c4848824f0dae1b540ac85290b9a18b484691a107a62cfa083d06f21063cd4936906f0082001492a805720c605a435080d31ffe160c0b4811924a20c6c031923d0ec61d9c8488871104611343eb879d249649948d1849b045e041c05f5255a49241ba925c6e724c149162bd83d3239948ee29b863680e701cc79a5239823e44f2913d20300f548963ab8676a43b1b0c22d51d586420d0a8e1c7e5104621a436f86aca35701ec90087e2a2f7161c2e6483384660522373c423084a491483d46d9889a094405f46d3843a109434a46af84a20a9234cd1a10da9183608c91d48a371cb428d45798dce388228cc5cd0ba6157c1cc440d8a6614d4010424b863608dc9079265244a1f9207fc55f24f502ae207908e80e7422403985110a2a151405580ff0dba092c8488519211615e4837870f0e161a64843908f20c61554023907b0c1a16242c29083211a48fc219872d0819183632c804702c2173c1c888332105146635780fe8497183407fc0ab02c2151407f85890c36173483d86590aa2422a07fc24b015603fc831816920de058484186d30db21614846816102d241bc02392270a3214441178bd3029648743cf46d3a122011c2a285150a22422c2a78551211e41ec36985311092421c91f84330fca208c434917b045e489a8bdd0870dce1ab2424c321072a108434a917d05b64622369c5cd0ba2195c1ca908d210e1cb4373923f086610363f291c30d4d092e05580ff20c605a483781610a8a14442c3840d0b9a174484586570a9e1544847907b0cc20e541c89087210621248fc86d309f6463c15240ff815605842a2858b0b9a174407f906f22f640e4125907b0aa21b64845424b872a188207fc0d9210e19641c980ff211502ae28c85150a2202ac36e91ab211648e4848923b20c6011c91e906f0e1e1c2c92a908f0646162491085550ed21d9c83d87c510460e44435879d06be051c21881b10d4e1cac396824aa47b011c11a81490f2a21bc3b0806301b249da91dc0ab24761a64837523b8b1648ec841923d24d949162aa908ea4830ef4262523ba4da01242c5811f247242448d5908b01561b7428a851124a2018c9208768a473183405551bb8d66150a8d5c0ab0d5f153c84787090e1649120d6c049247d02ae28c851101561abc8d59091035a418c02392210ece208c3ce8149046a4a128dcc665059146ae28880ab0d5e49a48438519035a418c02392210ec61d9c43888230fae1e740a4822f250649ac8378453249106b6357858903590966129825905911abe05585190a22420c02486af0b1616142c39063211a424492a9251237a018c3b38761104621bc3ce91bb24ca051c11a861520de061c32c8bfa8d5f420c357925521220124055854524a2018c3b388230f3a06b48319265046a46aa0d6c1ad01551abe84180ab0a8a1abc8d5d06f030e4972431c65324211abe93680490156151492880630ed21d9c3e288230fce1e740d6906324ae1984847855520f619648dc41ad8a8a49d2055d08b0aa241ec19080ab0b121aba055d08b0aa241ec190854f211e15142888ea32106012405585310b16161c831909124aa49441ca842100fe018c8be86950ec2136c16d886f01de46ec56140ab8092422c2a8907b0a9e423c28b85110156421c91087690f8a1f9c91f90910cc2145c28887690ece1f1441187e70f3a0d3c92b8431086a48ec83140ab809249441ca842100c61da43e287e7069e10c424e4073a11201cc0b080ab0ab606b436e860d212215e4837870f0e16421c847865f0cb2492c83d8863210616241c885ce90c702ac0d6860d212215e4837869920c61604023870b211e197c38790870dba48fc21988630fca1614411908d10d21cb43534863815606b4306857920de1a6483190910b02011c385908f0cbe1c3c84386dd106748fc21987e5104621a493f86a68d331c3c92d90868af31834848855b02c205a4831811f0b16057432c822f0b9e3f1c021926d22e242342bc86dd07261c24841908f0636499c1a6872d0cbe1f948e186a88c1b1c0c3829244835b02ac2ad8161035a162492e41ad815610348488161210601242bf86d90a6214bc2c5858520c642340b4906f035a421c91f87e510461e749138119045e48e20d6c16102d241bc91386590ba60e5483d9251023242442bf80490636156c751822f0c1a06c4180814b0f2e) (ReplayFast.packedGroup 6 0x5ec1af913d02b60e3c063824f0482070c83d8fff212200ac07681c5042a027a325c7690f8a21141258107064601cc08f805b0b2e05ec1af913d02b60e3c12781c920f64244846854b0ae619142d5424b9e6a485c837824b24423cd2125cf35242e041c19180730ed21d9c3e28823108a1e7412580590c9642442b986ed0c1a484c831859706bd192e03985930c6a20d490985710aee423436f906286c304640a4424b8ece208c3ce87690f8a2114083832300e640e441a836120c6016c2cb824b06be42442b9921286c304642bb883284970d84083415f80e649642b1864b2115041e79a807321060c6c2ba804923ea420c8b786a920c604643ef908302be092c81c810721223cd402480730aea0c6c2cd87690ece1f1441187e7108a1e741a686f10b5e05240a3908f0c7e08bc0d886150e1a1a6405f908d09f218e418487348d531f7c841815f049640e408390911e6a01240bd80570d511f7e083874f909a424234cc49f093610841cd424b820e4244841815f1e6a012418d80730496483c21c90630fca05ec41188430de2423c38686e517e5041e841815f1e6a012403985750e0e041c12886d50e561a642c691ab0dae47e429b865d211e15248f3883d107620fc438886f10ca21643ca887b0dbe418c08c8147036218dc31f874f0ce60c348ac46df8392476a34cc15f0db21c1c12886988bb3046492281b7249d041e841815f0e0e3cd402480730aea0c6c2cd90390bb2418c36f80c71ffe041c1cd861f211e15248f3883b10de1e543ef91c300a11b7e841815f20721c1c79a80730b36031c7ff81070dbe0e6a8d5d22d00e517663838ea3023e05ec12785950dae056433481c306260a920afcf35009201cc837815f20c6491c81c85d9089a10c484886ed046a46aa2ecc15f20c641bc79a804922de1d9c2ec882321221e74306516f9e6a012491045d9823201cc2ba831b0ed21d9c3e288230fce21143ce834d0292051c11781b10bb2151c2d7908b0c7e1bd630a908d0b1a48422ecc6f50b1a423430a85d882bf3cd402480730aea0c6c8fa815f20de3cd40248073249240e402b916f21221bb4354d22f023e01cc2ba831b0fce2114435834d23ba479c2d7815b02ae14542c8822f23ee1aa2924d06f248f033479a51f58862494c1a7415f80e6166c0c4906f1e6a01248fa815f245f1f143b49220a2df01cc2ca825d23b61bd40e491dd211a1f94411884322dd057e02b811f00e615d418d87e7108a21ac1a691dd23b6424437691e70a8e16bc28a908b245e057c2c88645211948be31f822f029e1aa490891f78c2242328edc057023e09748ed51f5a0de492479a51dd83923f1c922908c8deb01cc36e86f50dae198484751ab8aee04640a4879f0f8a45b6422886b22d9458e41c9246a2871bdc039512b8a921bcc8f35089a34e16b483d8549211e08748b14839823e20e21b0c59306460d826dfc05906bd34a6211849c9093011c424811f20c50d8602d836090a310ec409c4af102621b440e484d8dca01ca424c047008a418c81c8839849a44f241ac6f900e51efe92f8804842f085c7ff46f18a921b848f346dfa45e187e330856910a1186e2ca86f08bb301cc37c85ae842f009c03141c780b6450a0e2c0730ae60e3c83d831906c61094925908f0fba1b8441188432425041e03983770636127420384230dce109483d908f0dde00ac199913923cd01fe3b491dd0b5501ce03f807306c642242c483230f7e3cd40e39089038a3cd40838119038e422403f8589064601cc1b1821702c2482430d85d30ba2423c83d85450ab6195c18c838121164234843857d0bb247dc848865f0e5a1b7c30f91f4842f422403f8589064601cc1b187bf106a041c0e3908900fe01cc11b9091042e421c1c0907b030e186a41ac107008e071c844807f0b1201cc1b188352412186c2e985d1211e41ec2a2855b06320e048459087020e0464844807f0b120c8c03983630cae42348fb857d0bb242440a4865f0f3e148c3e28838906b42240c381c68f7f44ac81c463586460164229835e8c3f10c41ac4217a11201fc2c48323042e01ca083d08900fe1624191807306c6041c831435d884e0d0a0e3d06f1e6a01fc0e380592491085e1b191f6838f01fc0398363038e4222083c05b06b901fe84180732112085c03f870f020d153e2aa840f0ced085e841807300fe041c039821720f60dac79a4217a11201cc1b181870ba6195c8468659211617642bd863f06360c842af85d10a62162c2c3884920c6424484781190e5a085c2a786df23ea148c1a488350c3e0bee432884c80ff420c039807f020f041c843407f9e6a420c039908906d641ec03f82fa8a33108424e407f8abe01fa17dd06f0397034c7ff41ad8ba2078c2e5410786ea3cd203fc42300fd02ae43b87bf056501ce84480730156016481c8f35020e06b40e2c70f0c4106b60838f3500b240e402d9063002a18842c48393030e174c9058657211e42348fb9091046e1b7c3968d2922ea36fa083cf3500b2495207fc58901fd02ae8448073020e420c7518f3505f6418c2c180ab0dba1c3c382870b210e424484781ad0866197c3f2882310d21ab4353822f0e561cb48468585030e195c06a8fff062e0a7c10682150a32072c0e282c88a3318d40f385e50bba06ba055d08900e6420c17d90630b063cd408380412356))) (q (q (ReplayFast.packedGroup 6 0x41bc751816102da418c02f805b0b2e085c189883920720c8c0638fff01da085404f82a7091212541af405f80e63cd4028816d20c6047c0ba906f02c2420c18d857506ee01ac218834f0fc621943b980a31ffe017c84380cf2072093402b9177228e055c2c880f1036242347e383d300f9017e79a807300a205d483780a31ffe420c2ba831b06ee01ac218834f0fc221c442c87d702da418c0b0805f24960c5c1259091109a01e400880052452028484781fb0a92197c33940799e6a01cc028816d20c6420c2ba831b06ee01ac218834f0fc621943b987e5104621a47e3815d0362072403c908c82bb3cd4039805102ea41bc0b0816d20c60c5c1259091109a047c0ad81570b2208bc28d908c81473cd403990830aea0c6c1bb806b08620d3c3f188650ee601440b69063023e05d48378161038a40e4126805722ee055c2c881b1211a3f1c03cc3d3247901ae0398f3521060ddc028816d20c6047c0ba906f02c201ac126805702ba055c2c891dd211a3f1c3f183d310ca1dcc0398f3500a205b4831816100ae047c0ba906f049a055c7e381b1017e03c403e406b9e6a40e431080731e6a01440b6906300f23f1c0028011207207147ff908306ee15d418d817520de05847519229211e152402f83170496424490786e10fc21f9443888230fae1db4421924b0b4e0284051863f041a070c0f38f99033a019c035424b849e1c1c15241cb823e093c2ca815880f340e479a862100e63cd4028816d20c63a8c0b0817520de07147ff908306360ddc0329091241e1f8443887d700be492c2cd84390ea6072c1cd803b0146085c2c8908d0fc621943b98f991f8e0f4c03389bd0006029c03c4217823e05740ad82410385028e10a80ed0145072e4c7849902163f1c7cc8b61014e481a0e2c0c71e69019608f861a80a33cd4039806506c60e0c1bb838b20f6420c843832100a20104023804520c640e42cb91fe80a33cd40398065070641ec190838b210e0ddc8418363038a072c211803b0686151429685250aca15a4845908f06b210c4224844b212240e42b9824b0dc2197c3568867109e1e6c42080510b52418c320817b00b648dc84641cb838a3cd40398065070641ec190838b210e0ddc84183630396112c02c860f06be418c2b785930b1e424484682170f3e1f14422815f211e152437086450b51085e190805906be163c84681190ade2f4c0a341cb9e6a49cc7ff41c59e6a01cc032838320f60c841c5908706ee420c1b181c5084600ec1a18525249240e42258dbe838b41bc0e58f34820f21cc40240659e6a0714831804700e60714831857706660c8c0838065210e3cd48a185191ffe0cc481c844f08a20d7483d834d042d0d7603991a7069b210c41187672441071619981c500ca421c79a817b22c50cce0e28107086201948438f3500e6166c841839f063615d4024834f0fc21f9443888230fae210c89580d5211e3ffc19991e7234e151483d832100760d72199c0d51ffe01cc36e86eb2122187c83d854b005611f41994217807601cc75185ad0a8e15142a4908b211e109c1a2915d2481041e03290871e6a01cc0e28217069a041c84885730cba020c33380590c1e4584831822f0232011c0a4879f0f8a211484446678cba01cc08390910ae60d3410b81c500ca421c79a859b21060e7c024923f08661f944c98db9179a208c14c884322c2469c2d6912b000a41ec2a2835d211d197679a8065210e03547ff460f82f620e2083c34d042e071479a82510a323ffc8b0804100b2015c8419063020e488228cc065210e035479a434da0720cc60329087019e3cd210bc0652286421a0e2c065210e490c79a4107823201cc2ba831b0ed21d9c3e288230fce21143ce834d0a8e16bc0a3908b0c7e06c437a40659e6a01cc083806508621124225909120720114066906f042e092c91781c4849708bc11b906302f648e210bc07300ca041c2249222838b15cc8b64065820e3cd41258065008e21240bd906280cb092c0838f3500e6019481c83310a32071484885730c1e085a325c119036e051a307c05900e64584117824d20c604640a4879f0f8a21142d692130a921b9c847870d0939071628c810700ca40e402c824b1e6a01cc2c9825123f245dc8b0908f20c63ffc2a48577004e16b489c81c48a3301cc91186dd00ca40e412586d904a21b548d591a08663041c032903900b2092c1918f3500e61d8c3b487670c9621c43e2882320c61f5c422879d023215dc0a4822f22c203047ff8009004e0714848884d0b5a484c2a285490a96423c919907a838b01648b08fff00e6164c31a91f9071e423c83d8549081e02a618c833280cb092c0838073038a418c2bb8065212248543cf87c5108a02a42d692130a92152c847907b02bf1c3428c40a98e9e01960e290631e6a092c0838707018e3ffc0af806520f60e3c6944065818e3ffc2c980730aee04641918ea30632152c01585ad107a20ec438886f0fae1d4c3ca833124c201441d6849b045e02a4286850b0dae000c29b866700ca455a0afc59300e615dc34c838f20f60c642a5802b02be16ac41d886f0f2a0144377822f2455057e38380730aee04640af87dd104620dc3ce814700a208bc36b91ab0cba4234307852282bf1c1c03986ef211e08740af4699864601cc918835e838b3cd4125810706463a8c08f805b0b2e) (ReplayFast.packedGroup 6 0x1c9c33d9206a2331eec3e545e38bc61312243c5ff09b60fec243833523f210a488c91948777132c1dd52078bf617cc2a152058d061a442a1520389c6139c6c751ff8a62149434a51f98b6a47de1a98396a3eb086407751ef89ce13a45ac51eda1d63dc41b590faa3c7136434391e185c21c928eec3f908d210528b1c4df22c5426679d909902da41a21d7c4ab075e104a8edc307239f1aec8e2c4fb0e690f062ff83c0829b053413251c38c5a46fa8e0c0210a760d0a8dfc3070e6d46b603b861d037d46ae2698726a33b16540ac519985aa1c9a8c9c18d028606f23d4c56702750f6603b81bf0f520f626dec5631b7a1822751c6691d4546468bc81bea30b159c09c517d8d7a1cd28bcc7890f4d45de0a181baa2df112419e516d8ad6159c39444ad840e1eac3d980ab0d3212b420a516385c21c9a0d3c7a10f5a069a1ddc3a3077545861fc8467087d069e0d382b1040d45763448724a2b7158c9405159894e10528abc15123c1424616f9090a27b1a1c89e43c789760f1a8a5c56523a9450e3af880ca27b0b7c89dc4d30e4944ae1d183b8a24b1eec3c2509189a6421a847c59102b14236406875f0415422e278807701f504c60988224a1130e8c1ec50878c021c9a841d15107b108b62c9822ca0f7201c208506f86921102104c0b30475067e0cf82088f531ea43fb50638ad604e281cc34309890cc601d8330826f00e409b4fff8ac204e27e3c05906b53e6618080a3039d3cd62c181469d4702140fc4b3b96760b226dfc4f70e691fbe20787ee9b7b14dc34a4db98a6248ea4c7c05908b1009e0138381109d15b62b6898e830b00e40c24d298cca07e2692c057049a03f25e9c81108751fa61c787e8979b15b401e834080ff15d41bb80290a9a01fa5b0c19b05912cee2f2819a810f021c1994b018a6e149c34a49bd804a018a4c9c0250086018a4c7c03d23a9111e01285710c8e01fe03f8062888b111c22284c48fbb108c1a6405f8ae2191c1e5805e843300ec3ee4185830a158410c813c90ef080443b487b8ab246d2434c57d004a21a243bc55702591f162ac87c490e70e942f348718b12173a437c1ef04c521b62c48391241121a60db8063238a051a2e8c5890e1e0e4c2e848678b2e056a02fc05f23992196403854690b312c422c48558f1e20f42d5484f881602a2426c56d02750f262bb816d028d0f161e284b507911e6e3cd877c909319ec2a1484781e204522d6c65f243e1ab42d687da8f8300c41d987c08ff3114441347c187e21fec3fc913f23661f02422c59502b521060fa83fc907f06642a14837a37e473241ac427068120ce89c85a6905b1204416482f8d1a10a2416c46d1c39208e2818114904316142ad86530b99207e1d891ac903b46b42d783f0903713e4287481989a2143a405c3050591201638682a48fff134c39047fd843a10a23cfc64f0a0e0fcc3cf85108fe346fc1f8477d80621df23f7c55501511fb63f68b61015e34923f6c0b301622cea3f4c42323a91f965e680b116011f7e15a82688b6312e428745af8b361f62202c405108914462d885110b5d1f7621391228faf13fc08043a789ee143a034c3a700d11f4e75084c48f8b0ecc8da47c1a36a14448e6479ba2721e6a3dbc6ef1b791ebe2ba91cc8f3f1ffc421479b8a9616aa3cac58f06791e2e8df83f28eff156c2e5477d876646b23b9c7190cc21c5a3b8c277198d1d663ac835886631594198476d8b0a45323b4c3cd07963f3a03dc07b2406051a3b3c647036e0f3c64e47598fce05740a34755839216440ad47538ac649ba2ecc577240915ee2bd85d88d63014c35847518dc247b23a7c32124311b4e38686d28e5f0c6c90746f5861a47ba08bc11722f11bc68c9919081e7038c07940f981c603e2096c11702591bb6136912481f7038c07d40f781c603da07ac0e301e9052e08c814a828b04640a241478232051a373c71b0e5d0d4618d83508dbf1f4c3c546d58fa61dfa354c82f10591a66417880a8ccf20bc3f8465d905e1df2202c7c5080919163e287708c831f143b4444f9046113a31ac8230fc9188642a87ee8c3f21543f4461b90da1eba2a9c8730aa511464398450856721cc159461790e61fb228cc8770a31176e43b87b68b5b213c433459b90ca1ff22b9c8710ed9000e43780028aa7211c2ed4523906e148a257c821095d151e40e84ae8a37207c2574519903212ba228c81b095d0ace3e082b280071d44001444f8eaa000a202c75900050eae2c7822c86bf013c922435d823a478a095c55302550d6602a91ce869f13c48cc434d864246121a2c32122f9066e090819a82b7047c0ad4159823e05621a1c325075503be07280ee827f047409f413d823a04f209cc11d027104ee08e813a82af047c0ab433f86420cfa1a0c32106890cf6191835e83f3048c0fc4333864e101209bc11d026d0406073810086630c841a0431386420cf2035c05700d509762c98634849f015c931424b860a467210bc05b22750856190915a82930084299815a80e715dc08c80730291083610882c8838b019c03d41c3821e027a0aec7c50f3d028e12082c880fb47042d540798b1a17742a14073a38216b2035c11f04ba452a02fc6170b5501460398f3500a205840ba906f00be0124424908280bf01cc79a805102da418c0ba906f02c2017c41c90390c423cd4039805102ea)) (q (ReplayFast.packedGroup 6 0x39642c583930b9a3af43818edd079a3b3439c80991d9104be0b0803f008a130c25e82c1096e13040b78e5b00a2156c32c8e590b160e4c2e687d30e063b743b487391d563aa404cc72d0c92380a022ceb51c6a38dc0b18e38807f05840978161007e00143b78041097a0b0402281dd0132156c2e892470e1e395439c85d30b9a0d8c1ca858b02be38fc7228e3d1c5a488c71d415f82be10e432483c91af2380c39f8e00813301140ee81d102c200fc002876f01ca039c733805b00ae072c76e81150132140c9258ee31cd60f4c402837106be1f8c2cd864907e501160b0803f000a1dbc02283ad0c1e399c02d8edd0ea2492c7718e6b0fe2201602881731dbd1fc61e9837106be1f8c2cd864907e11d4671f8e2f1c86391471e91c707920d7c32387f08c1f01140b084c3096e1c3c2e98395078510e675b81651d51057e02881651d6101160b0803f000a1dbc0af8e670ab601120afc2bb096e0c5c0f3872502a2201201fc161057612dc725803f0356086c392412f83ca06d2022c6590e1e4944728403f9c96058415d84b7007e196438785d30b9a0e542988e6d081900fe0b08e670eaa0194022815b02ae1034733824d045e05840dc80e501ce0c5c08a81b503ce06740af82a703f600fc1b1839b007602649258ea11dc639ac1af80c70fc239347408e710f1e04ba04cc4bd0982117c16087391c7e390c7228e491c6638f432384390e5a387a01fc4bd0982117c24e8099007d057e733824d045e039424b82950926027c01fc15f007d01160b08e67057612dc0eb804502a6492415240459cce058407e822f1a4a07640d8875500ca047c07480eb18860c8430780210076057c1b1875124963a847358ee3008a1a8403380c71c991d460728e3f1c86391432383c915b1057e25e84c108be057c89c8e3f1c86391c7228e491c7a0dbc323872d0ea144e69258ea11cd63b8c1e99139018e3a0289cc17306ee01443238dac988707640e88e4b098612dc89c8c430786182289cc1d903a2392c15d84b72362182429b8e6d8e4a1b4c01f4e4b82c2149429385650ab6159c8d88e6702b607640e88e4a9ccf39b47338e428eaf1d5c2a74ee39cd205cc72e4edd8b2207249084ea19d2a05cc7424e6b9db605cc7504e639cc639aa75aceb502de05a474e4eb59d5a059474f4ea79d8e05cc74f4e5b82ea396a736ce6d1d6a05947534e6d82da05cc74e4e6b9d8e05b47564e679c6e059c71a4e6382ea05a475a4e5f82e205d471a4e5b9c8605bc7534e598cb2162c922494981d203ac4a4894d00413956382917a9ca319642ad860890e319642ad88709c970aec25b86090ac61c92621c0e901d614e429d80208f53163431b476f83561ea23b2c06d0ede1d92618c0e901d6047c02d802080f706dc2be83cf00f52c3615d84b70e4d1f6607280e706fa46d43ec859b10460fd2537c4f301f116be2d791b490cf169c89c877c9003059c0284641897a111e1608736879339941e783cd1db906d632a82c1097a1cdc32c84c30c7e039425b84c103be076472581b51c5e399c7358e690792397c0e581b91cda399472c43c98ae20e24023816d1ca2111c3cd8e5d0a8a396c73141b58caa0b0425e87370cb218fc07381b50c820f3c1e68e451dd23b74021838903723adc0b689930ec2099c31d88430792144403b8b0d0e7e2bfa320c0e51c7e3b8476f83d31db206e4758816d036e28ca0dcc05b10cd06d632a82c1097a1cdc32c85e904d629bc3208e3f1dc23b7c0db81b9036a3ac40e58ee30e5a2fac6218d7d02e60b3c72a46418caa196431f80e501ce30c47228ee90712190441183f28c830e243fd8801227e19043be89931dae05cc2b28ea91cb700f409d4c318caa196416084bd0e6e29bc07281b718623ad40e58e591dd530c61358655058212f439b8a6f036a06e40db80e5186238dc0e58e491cb31cb456e4c318bd2039402183891ca230c472c82cf155530c625e84b71846310c618873f0e8a310461f84970a1d39660d292531555395e3e4830e9cab0c3c92781a49ca30e242a68173088d29be0728a6e9c970b0425e873701ca38b47258e551cb2395c1e78add0e5a396c0e58e5102da06dc5d05253861e493e3d187cc8c1f12f4260805b0b2e183c8a29155071e019422c524b9d5205cc7744e65898612f425b84c11cce39ac1e58e64a4931c343925247802600542c2923aa38f38f41b78e3e82ff17742c882c1058a156c0bf8821238e1adc13152458ab6173a42ac54d10a9490e2ee927c8fdf3b5c7418ec90fde086c7764e839d523b240c28e829d2f093c74b52418cf619aa0bfc11f02fe48ea91ece9f01b23a9291dc55b058a13042ee88210a861c2c382866aa46f19ec392520f8e1605fc2e647918f2201ba0bcc2bb058a162c0bc85cd1ffe483c07e868900720a5411352338e6a1614319522d858248b2918ce3d06d238ea768d23107060e2476852319c7e0dec71d522f8dca392203fc04900fd48b639a8632a3d300ec8f4522b8bba471a1cec32106460e723fec0e901ca12dc260809d0ffa026a914c6870e49103607480eb0819488e1e586490f81488607480e70179486671d803d1c69485e12691fca427162c0ad520f81d203ac90745c78b8e0e6a907c13b023a14ac01040f5816203d28d2c4d705b6469210dc21b027117f62fa85fd0a85482617084df23c2) (ReplayFast.packedGroup 6 0x82092c3d31db101ae00a91d080cb12f41609196808b160c3ac403f8cc2150a01ac54b2369009e5868161098612f416084b7098200fc013855b0cb200d4032812500d6182c39c814b008a057c0ac870b0b9a162422a817f02ca1f4c0bc8eaa82ff0b0425e860b0e723ae4757817988661cb42bc415f9d660594752414b82c2052c0acc2bb096e1c920a5c55b035604bc32c814b0a5e46c4304414b8ab606ac09c86590d121732092c0650cb2156c0b085871caa173402286fd0ede00e4092406b8cb212f4160806b0bba48ca07ec5850bba156c15d82c5023a1dbc0d58039001a04e491d9205044d01ae03280350ab600fc0b08eb708723b9c777816502d21dbc0d5812f1d923a0c01181391dae086c0fd83811dda1fbc32f86e30ead01960328161013200fc773803500d63aa40b780cf1d2e3b2204cc58b0eaa072400a805702fe0562035c55b0cb2162c2e6876f0356001409c917101fa0a5477380d91d9101960b080650ede00140af40658ab6058432c8035013201ac72a803f00ca05bc91e40998c16058432c8e5906c600d401f84c3097a0b0425b84c10e7202647528e5d1d56010c0a584550fa6393c21983d300ce37d46fc86130d41052e25e858b0982039c191805b228a30c422c92172479026616084bd0c161ce432c858b006a00fc26080e702de052c191805b228a30c422c92171d9a398476083cf0131052e01f80e9097a130407384550296015c05e414b807e00d40b784bd01ca12dc0738065062e143c08a40659d0e033c76240358cb2156c0b082c5098200d408f8e590b1638bc1b180651caa093c9078e491c6619ac025814b045e48e407e81591c7a005492381b10afe1cbc2a18e450fc6175c39683d305f6188a0a5c1610cb2156c0328e551c9200d42c5920f1c8e197c16084bd0e6a093c719803f0982116472c83631c82052c02d92471c7a391439686b080cb058401a8e591c5e00fc72084c3097a0b0425b84c100ca38cc02b806b22e2392439c8e45029611541c88e3b1c7e0f3c71683c307661cb46e4414b9c5e162c8a28e3d086645c47228e3d07a61cb46fc4065807e38e40688e40806b00fc72080351c6601940658e3080cb00d47198e37007e390432c855b02c212f416082c5098205e40228e5508b209a47248581046e10dc6a480651292491c72287391a9a184469c406582c219642ad8e551c9200fc7208023007638ec03282511a96475c10e82a2806b38dc0b08035029601140bcc0390edd052e01f8e410cb2156c0b080e9097a13040738e55030a392471a858102f208bc0a58e3b0ffa019401b8005017a10c422a85890b9a094636e870b0b5a391a0a5c22f02c2156c72a8e490b02061471a8e4101d2039401d814b013a026c72391d7080e07ec2ab865f0cee215c43082950d5a03fc2198e3c82f312f426080e7228e02fc02c8454806b38dc01f865902c20aec25b8035025e0114392814b82c2156c72a8e490b02390425e82c109821c2c43685d3104238f422a83631c8a1ce402a84331c7e48fc1e58df90fce37dc6fa861302ba1a740a5412f807a1dba01ace31007e390432c84b7098210ac71d840b006a04bc06b8e38825f39042ad8161097a0b042608e550e1639242e688210b12391439c8e3d08aa10cc3968e0c806b019401f8e411c62102c01a86590ab605847238555243e1f6c42e81251caa39248eb865f0ce104960b082bb058a011411381ab1ffd019601f8e4102c20d8c1b388711c79009e586803f02c203a4073812f02f204942b3876f035600e410d8005004604e40fd802700ca48647218e411c62391c2a5837f109e1bcc3ed885d0196153c719865f1c92094405d406580ca0fcc06a8e8087e705b406a8e7280cb3b940b68eb2804f2c340bc856702c206ac09c81fb025e086c01f876f007a00e400283f300ca10d422b8e951d1639bc7488e9b1d321bac2a580270816197c9124457819e031c73f44359c8238c40658e3282f304bc01f8161097a130473383f302f238cc7218e411c5e10d403287551c9211647228437062e06d471f8647079e37d221ac12f1cce05e47218161007e39041f98e33097a130402d8e3d238e115c21a8e3d1c5e38fc1cf83cd1b5505e60b0803f025e399c1f98ea102f2033c77243f381d212f426080e700ae01ac126883908aa03120bcc03f02e63a94733812f07e605e406a8e7082f30c84752811f01d203ac01d802100ae05e21f9c1731d4a399c06a8e711d4a039c3fe921702f3033c742412f825e05e472d8ea682f338e472f8e42825f0584092876f007200f42cd8161000a1d540118178807f058426182bb096e0b1401f812f0ace1dbc0d58039007a04e41e182270c1e0fcc2cd460f8cb2394438492508b37398c7218e3702d638e21f9c12f02c21dbc01e8023000a00e4092803f0eaa057c0bcc1790b360fcc76081751dbd166e76481751dd10fce2cd83cf07e5166e73481751cc10fce1f98ec701a63a021f9c0e502ea191c7298ebb15b20ecc2a581e50fb105e60118e3f243238bc7168e4507660f3c72186471da220720afc1ab0ace19640bc412f807e058415d84bd05820b14022812f1c7e38d47178e391cbe390c2ad86591cb2162c1c985cd1c7a1c0c38483cd1dba1ce472482251c8e3914396820119ed04be0b0803f008a12f4160812f1d4e3984760855b0cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x78c5fc402d961a008c32a8e45006a3924396802d004e0114721863f0a2220ec8d98e3f058212f439b80531c7a016c71783cf22aa45145f58e0502f6123c38b4053961a008c32a805f1c8900d60168027008a390c011863f0a2220ec8d98b0d0caa391401a8e3700a638f402fc35f1c5d014e58680231c7e195472280451c86009c02d8e2f079e4514224879f1c8100d601380451c86008c31f8511107618ec58686551c8a00d40af404180aa017a016c027008a390c011863f0a2220ec8d98b0d1c7e1954722802d1c9216542c98e371c7a0f2c1ac402d804e01147218b0d004638fc32a8e450a66051431f8511107646cc2b882c1097a1cdc07480e70e5a00b402085971c7a0f2c1a5805317d610c4719814f0189010671b8035809a38ba016c533028a144441d863b00be38f42cb8e3700e64854117817f1c65008e0228e43004e00b42b781191c7a008c02091c702f2045c8f3883b236638fc01a91cc822f05e408c80451c862c3401191c7008200b4292854b0a9a152471d8e351c8e06ac097803f02ee38e471b8e3f022e163432785d91c9105e608c80451c86471c01685250ade05e42a685490b3a38d47238159007e1be471c4179823201147218023238e00b429980271c7e0514722858d245d008e71f81191c7a0114721836f02f200b42068035004505e60278e2e806b0f3471740238046046471e802d0a5e14942b780451c862c3407291cd0fc244fc3c780810c120eb401a8e3b066e2ae208cc02d02f2163c72282c1097a164c39c8e490b2e38dc16382c500b238bc0e78e3304d206dc11b811882f300b42c78e450b2639242cb8e370ade01147218027081a05e40328e410dd638bc0db804d028e18ec41d91a72432153471f86470b5105fe20680e723f905e6016858f058212f42c987391c92165c1628e3304d238bc71b82371c8a0b1c16081b7039e046663d8c770c2231c2016c0451c8605e40168ed0807f060410d402d82f20d8c0228e4301d203ac016854d0a9238d4723915f246a38fc1c28e40805b05e41b180451c8600b47238e3f06de0e1471e8e41246a4552016c179065200fc72280451c86009c0168005243202643c7883d1c7e0d8c2b8836f070a191c71e8e410b520cf4370817e805b19b40bc8363161a38b419080451c8600fc7228571004e0aec16291c7229638fc1c286471c82108c718802d023206ac097835d030b060411341199c6230c471b866d01d20aec16280eb1c6a08ac101893f025a00843c680410c7604620bcc03f022d057e0228e430ae2009c08c41458c8e15c42d5883b0c760014020805f1c7a30c471b81198c9638ba08bc0451c8639142b88e3f0c8e009c08b8e3b0f3638b208bc117008a390c7228e3f0c8e04640a24159808a390c0138b0d0356020442a8e34828b039456041199c7e39141c78e3d0796039456c41179c8a01147218e3f0c8e039425e84b71c82143c2838af081fb0cd41d04099804600ec096807d840638c2032c44b244100fe01f8b0d0bba03f201fcb0d0bba011472182bb097a12dc01f8065064601f41c78e411c7e143c327850713e2461a03ec065007e01147218e3b0a960e842248e3f06c6009c5868edd2422451471b81b1008215dc327807d028d019601f8363161a38f4908815900c902060228e43004e2c340ce81ab1c5a38d4017811680cb009c0d881c902f238da01fc065161a17740228e431c7e051432780810132266c4cb803f1c8d020671f80451c86193c0a28065004e3b448e3838504ba39047168e331c5e1124033804b0f2a001402d92350fd238dc7238e31023215dc2a486ef005a02042d48a050809051671f8065008a390c58685650ac63b4472380998c9e1eda032cb0d0bba0194035c6330d7608b2032c6dd00ca38f458685dd008a390c0138e3b2462152c8f3883b02be3b7471b406586422c342ee80451c860aec25b91c71c7e193c4cb9186808b2c342ad865900ca38f404c8585028a01141b185cb0e0639041b68e3e808b06145868659013216142ee80651c7a01ac71b8055004e474c022418580ca38f40acce2f079a38fa0a2c0990b0a2c342ee865901fb12f491640999c8a019471e806b1c6e160c02a8b0d0cb2156c01382c7097a0b0471781cf036e15ec1e98ba11e6a0d8c0c181870f3a18d41a8809901fa172c64f85871c921ce434d8ca081fb1c2437e8e410866392204cce391c6a0aec1628e47044a0804630406b80ca38f45868027057612f416084b702fa02642c592791c5e39141e9873717d61cb472486fd0e4901965868659004e01940be80991c5e391471f83cf0c922f9a032ce370b122c3432c855b004e38fc0358e2f009a0f3c0c28e450362177431980fd00ca38d41c98e41028a0e443cb81591c75051658686590ab6009c0a381450b0239248c08e33046638e40c38e5480d738fc71b8b0d0cb20b1c1608e2f00d639140e781b70c923272035ce2f009a38fc2c48b0d0cb2156c01384bd096e17749088633036201941c98e41038a051c0a285811c9246042878e330a0e08cc5f281871c7101962c485cb22aa019403541c59c5e1e6490081c51c5905661bc815881fb060c07e4159806e44fc3c7887b02b20eb40ce8e50830b0f3c4318e4482ff1124724417980aa01120afc58300aa18ec8e9814682b300dc2ac91ae829703a407588f511ee) (ReplayFast.packedGroup 6 0x9b41ac499784da265a703c74919691e6618480e7226e1e643934ca18d7632826fcc27104751e662fc87989b77022c1024403880619aa6d5c53d003e07e207ec5c9092a03f26a6c08d15c1020616f80809a53135c9144d258c22326a650c4892435327e2ff872098f70b941758d5298e302c406e4c4397d6017a618c7431bc12fae26d8bea97f30b543924beb8c062f9e34287208c4f0c14313484989b6462439285f70c0621225d0c6870e412c363a18d088f830c0c3e04ab9869e30fa537c74315e927c632e87b2935f0ba4187467d83ea19f41fe49ab82de3f2a4cbc6ed22320c3a127c2ef049d25263a18d528cf302d4277823b224a03da30dc61b0f0919d633a8cc70502346233ac26f04ea335a28ac6790a2a19d247bc2cf03490bee31782fa91eb001404e487b85b610dc39448718076088a434d1a30ad5218e11380390449218621b872290bb13cc17b80f690af0bdc537445990ae116468c465f8cbe36cc23e8dba90af116413f8d928c6b18d468c827b178901a60cb806890ab0b94187484f816602bc5c2484d8a6e14bc36b483fa37e1ccc27d883b8b2a1b5a41cd125047115ae111856b027520d616d915c904344dc402481d88fa381a402c4df01ca458c3cc85dd2341200626d91890bee1e622a4c4dd05b215220ddc1430375082634f82088ffb1e143bc80dc8cef0c0c33b47f1935626bc01047ef860a45f22b5c2230ad6089a3f4c18d0f6d1dbe3b78b908eaf13bc23487568fcf092c70c4437844a159c21b47e390f21b9a3f0c47b0656104425583b88fb706340d147d989fa04023ebc5c30e311e5e2bd87968fa71cfc62947c58e7e32d23e0c4fd016e04023dbc61508151e7e34f83f908ce02d421f41bba2f206ea0b8cf3f1e5a05c47a245f58c4a17d22bdc79f0c0e15ea3cfc6071c4d1e7634f811787f213bc08b479b82ca3e723cbcd930f2e36423ccd24d234213fc2c6857e8c47188c5e2828f1b251e5e39d8d948c6714cc29c86328f1f0b5c34886050e451dbe39d8b8e8eb31c743c2467f87fe1ad433f81f08eaf0fe408b475589f646fa3a8c3691ec91cbe0f7825e8e3b1de406f46f39dfe3c0c0b88f088ddf17348db85870e651bae08391dc8dab423c8ce87328da7041c3bb46b18bb61dd2206c30708191ab635e924c8d4311a489746778d8602dc1314671815e08ea32fc48308f6384211ec4d90479192e279919a8c8f467410b815700ae116a31ac28904ee2ee2315c1c904c1189e36787388c470a341448bf68c1f0b6c2b845f1859e29722f7c6010131144e2f885130bdd181e39f87431c450aae155830e8beb17d4439440d8c6218bc20645d98d7a47cc39245d78d12057a2d6cb8f0b531d245c6459d8c02458a2cdc34f1bfd15fe89891868af71d2471245798e922bca2b8c5ff231115662e487188aaf0edc85e455589620f1a2a9c195059104d616b81350d1608922a7c44d0935152604980ee8a23015c0ad44c388d23842260c08f01260082252c4f12335116614682771aa1115e19a83c4858f1f1c88f834f1bf50b0e16182b9058e0ef221ccd4701622d0a0f8c1f10cd510de1128227007204ea21ac65d0f9d108e4f889f50a8510860f8867f2305103616b9129226e07c42a1440b869e0bcc8c8440589ba03ba162c6cd05890fce0029145073d0efe18386cd0d8e0ef689b883f05910eee17482e516850ebe17382e518e90d7e05a80f280bb164c02e435d900242b21acd121061d0d4600b80c086971b5440b433789fe0c2439c42fb8c62150a162c6c70a850ab6317887284a31f1c18740a98dbe02a2127c0b5047f13bc07b423d812e03ba098c1ef026108c635b86c10a8508b6313862b0a85086e1b287c080f7013403d41c5894a0eba0d5c325238106760268868828b15a40a240c589c603120c2c3dd077503d627780f482630b5c098407f82e601fa0c0c02f0f8905fe38e855281330b6c04c403f8ad600fa02ac0551e6900d61088034806715a4019403d807a21320bcc2d52355057e26f91e082b300f41ae407985fe463c03c8734818713dc0614145862613748fa412f815e446a08cc62d2341045e8c680f681d713bc05880f6818b118c89740a98746133425740998d121c8a040c607231101f6183862d0e65019627887350e620b8c305908301f1017e35c91ba80b70c243eb405985620b9418782310375014e1de83bf098901162b1922a808308fc156823c806b02146944033807620d2016c0b101662d1a011c0e901d601147218e3f005a0d8c76883851c82008c2a685491c6a391c91a915e804701147218b0d004600b41b18ed11c7e0dbc71e83851c8200cc716856506f6195472285710c7e009c15d82c50b5220f43c78081006a391c0208e35243204bc1ae87e90309010604c802f025a1fa403e4035804601147218b0d005a0d8c7688e3f070a39042b284210bfe0c4a019c6ef0dca391c72492350b2645ba016c0451c862c3401186551c8a15c431f802702b200b436e86f70df21bbc3728e411c72391c7248563007e198471a86d30a9a38c42d58033107a44fc3c7812d03f61a542038421015238ea016c0451c862c34011802d0a96153471d8e3503c604ba016c027008a390c011863f0a2220ec31d8b0d1c7e195472282c1097a1cdc25b80351c921cb40168e37242a01047198e3d00b20194720850f0a0e)) (q (ReplayFast.packedGroup 6 0xfc61da83f0809f013c1e687ae8a2b1454483854517f514562e185b51216150a018c0310a290e762e1839c8ac3031440785088abf0e8c3fc45458b6e150a015c02b103d14561db91b480f7019c03d447588963f1a1fac3b10aa216bc1fa440985d20b340f5830f03661f1a13ac4f305ea0d3c30e87890fc5097603b87e884030b6c269915c825b0bfc39a406b815e466c13887fc80ab0b5c89485530c6d00de23a85bf04ea157c2ad85bb0ac216f429387050dfa161c3818037025a08047ae907d21e643dc321802921ea21dc035878d21c218ec31b81b10392015485442018e06161c38285270b7a16ec2ad855f04ea16fc01b812d040219347b7836b21f20974066905684033de41b5910304ba033482e412da1b242fc7a8864306d6436c03590ca806f11d42df82750abe156c2dd85610b7a149c2a287050dfa161c36e812d0a2a1e4c1b38201081200dc7ef806b1e651026798864300d63cf2100cf6d0c8601ac7c24037806e10241008f3510ed1e4e2c386fd0e0a151429385bd0ac216ec2af82750b7e11d42ad86dd025a14543268f5a8a2b0dd41c080d90c8642ec03590c4825b04b41c080d9218504b67aa8f831e763d842048201006e14543c9812c88eb16fc13a8f2d0abe156c2b087050dfa1c0c8b180991742100c5f5872109a611d45dc8c210e9a2a2c1408cfa984330843a68cf898430a0409390750bd61d346e64bb997721d346224bb997721d3461b4bb997720a043a68c0e97730cac1f490bc88eb2ee46038c251852308423a832b21ee42fc100907c97732ab45dc85eb199e35ac09383ed00a12ee65dc832b199e35ac093847521292ee6879907f08ea2ee22dfcf2d0ab616f42df9163154d16fe13a85bf0ab616f437e8c330e42134c3a68bce98671c0c37e87050b7a15842ad855f04ea393c3a682811742100c39084d31b6630cc67dc12719f5393e3a680990ffe338a67dd07920da102483842759e5a16fc2af855b0b7615842de87050dfa1c0c13a4c3981661bb213ad16301322e842018beb0e42134c13a8d911ada33646158d5f178e360c195812708ea41f213acac1148a30e414082751a0a332435e8c478e8a343261ccc39188e3f84727847519f5311e83c906d08122b8a61cd0bf20e23fac0938c47065630e27f5ccfb065633aa727ce4f1a093f860938e4f08ea311a7efcf550c863d5a7cec1631e813cce7a583671e993cc679883671e653d160eb819a897f12fc25a84289e7f133c2d884289e733ce479d8f5502c63d1a79ccf3902de05a48344f39a0ea059485248f5802223d279ac7930a293cb637e855b1ddf0b543914eed8992138c3dfc7bf23b93ba62ff8ba098872e8492685f718853b9e16a85709cbf0c1c39948738bee21ca3dbc0770f6d396e17b80fa88831a6c22046f38de6397a402c2e110091e7e277879e8c0f1d14303440385be396a1afc2ef06bd0ab60cc82ac83ef07dc20141a785a2069a772c2f118dd3b8e7ae837b1eed164e2c986da8293047c0a44b8b89ce13a42718b8a9dbf15a41a04edd85d203aa76cc17302ca42aa76bcf4b06d23d32768d0c106d64332760cebd1eba3b047bb4ec985b61ca216cc4df0e5108f616c823c9d8f0e0c8744ebd9d7a43c41b591009d830da47b34ebd86ee0e0c8704d63899613246b34d619ac21cf46b1434d899613246484215842a0c4c1a6856904513aee2ae856104493ae623c8ae69d6f11e42368d7e9d6b11e46c34eb3899613245634eb185b64814394456b813a15aa757c5fb0bfe0d02755c1ef060a097a754c2f3173d155e2ab90d29d4f43e488383771edd3a862b283129d37025407b480b83de202a0b8ce9b1d4a3a840b3817302e13a9674d817502d605c2750cf2f02da418274dce9b1d42058c0b781709d43428c0b28f529d3741cc83381691e713a6674c8e9b02ce05cc7a14e9b9e6e05b48324e99a1263ddc0b290b09d2f447c8cd4e9599162e7c2d28c7c9d23120423c8b809b0b120423c8d849c1711b424084791c1510ee271843a9d1711b42408d8c86a3003c1a841b385e6038c0d94801861220025d0c4d717413a0e17582e917213a060868a8a9cff093c67e4e7185e603aa044c0e701120402736c15f22b6458a735c5630c1139a63d081a49cc7184c8c94e61807a46141e24e2f89ae46543924dab88e602c43fe80ea8367447c2ed80ab01e606cc11c4bb9824e335a427c55b0ac61c4a2bfc0e50afd10e64278438967736ac717457f89be15fa338c2ef0ce126ae4d58fe10dee3f7a4d5c6fb1fd5022604482c883e7005c0f98b3a8ceb19d45dc8bab04da2f12215c4d90855208618480e505c2208212ac3090d5a473c060408984aa02224cbc2e5132d1bce37981751355397e7e08fe102e61bca72ec123003a004c05e82689cb7181434287229cab418c8c287209003039c89b88008ddf0bfc16a86ef0aba156c39140898112395272cccf908d233f272ac66903f119e617786789ca7059c7b84e4f97ea049c6284e4da0c646143914e4b8d8602f2724c2d51a51391e16682069c6f1e0c0458e369c8339046c04e458d6a0ffc22a4e41811a081a71fc08d23b938f6325869d0ce31e143dd86709c77063416882b28ce307ac138867093e327c41034e398952466a71bc7ad040d38d607584cd011a1bac3c14e3181a64772717c66505f538b616f92369c23) (ReplayFast.packedGroup 6 0xf261b783891eb104961938323079239940928ee0864f125426e89c50a161434193913105761954393439d88c21e4c1ce847913191f8e09e801f001a0c842b0889705c2175c0818d291266234c4b480a1011a27d480e87e310ee2562466c8cd134a0f9c4c548cd87ba0f844c447e3891e0e72319cf8d07663fca24ac4950e8a0c9c32a81e522c6225a24ac495064e04f44dc87e30c6604f4295800d03ca078c0ef8561121a04ec490809900a2049c4a148bd89be1a1c7b648b786b23b723f1c655064d18ce1ee89ce8ac315844c2873d12fd15863a2874b142512561e08327864e18cc24a84d30ac20aec39344958fc612543194327864e219c29c852b1b661822433c5390a5620be26d86088fc714e429981d70c6d1c0e27485088ac3134c3d7449589ba030411443278a7214cc0e8863683f3271426e8793134603040fc43158e82266a114c22912f21d1c4bf42298e9a1d2c50341f9938a13743c9899b0e8e267a0e4c0b30ac104060698ff68183072418491cf03921ab40e4830909fe007c00a80c10201072600a801f0fc602ec1938229039204f424a88db03f225544a089eb08da1c0c03541f991b61d344a3896d1266259418a81f904e211b41f2882e8fc708a40e4813d0a7214cc00f8015060a1af48e78733017a18dc0a684950fc623ec3a689068fc71f8c3a6896507ca225c1708d2913e920be3c2911f0ef2209406e8509112e022c26582e1080a25723f1c979128230844f5846d01623b743c2877901ba1c0e45b808d05c234a44ec453d8e1a057a24ac8bd11d9053614c814c864f0c8c19384fb0d76117a18ac867129a02c446642298392140c2eb811483f3466c49382e9128d07260eb82ff027a007c00a91cf017a07240868533229214e431b87330e6e12c4114853d03f212f429c801b062a07747a282c8845304f4295801f001a0c84193829b03c207746d9813b0fc62754114809d105e1c0c24a8171101e23f24eac32306421bfc37e8793073205c447e4927a33603ac4a641c98a7214cc35e91f1052e09940e48636917b1d34469480f86460c8440791ed06d2226e1bb8f5a8abf0fe42af480f86460c8486f875121f504f609e8323064222f44938793101e226a493c927027a3fac28183230642418424c493d861a0452493c13d117a240e00f800d06420c9c26b8687120520ae2848621105522f61708dcd117a04f2489c46d012a3b7245ec4b1003e00342eb8d291ed904f609e88bd1b9a13ec170815f09be03bc28191730e961e4c5dc899e917b04f43a588bc8a9f182c1ea449f8612473a09ec1e5027a234c18484ff0202127c4bf801f002a095224fc49f0dba33ec281854f2499171e3ae882b0a11153e2a7805a893f039c796413d893e04f428191a519f6118449384b109f620d424d449f89960f044ae413d99f624f44ea89330a5600342308927096213ec24f85c711f604f402881270fe2244a493c96509ca24f48e1892713cb02541a7449f8a06127a4eac0f112ca27944ea8fdf13eb25b44b4893301e2007c00a800d017a028404680b11fe9279619183210f26203c4ac49d581e20c8c00f8015092a12244ac80bd12da0d2405890529387059402848db89ca13a446d4973811a01aa04ac0950a1124f61e081e5125b36744ae491d869e0e8c03b83dd210522c62ff916289bb13744584903a34a026c21748e785be180439147f185be421a2a0c2e7061d13764fa8f3b22c6057c300866d123a137449e82d1021a25cc14181e303b2240c496812705ce082c899830e89bb3ccc2eb89fb234a275423e800d003e006c00a84dd0fe237342a0873f1402201427d88e713ca126c05e80b11d26270a1e0c4db078141862e1839aa0bb11ec03080e09fd7473c1848fde9fc3393c7688f529fbf0c8c00f8015064e092c27d86bb0176117a7c2cedd01621ff27c1c18d081701dc20544dd864a0c8426e83c2938713ec4e180a913c927d645889f505c204344b9874913f6175c69482e109be007c0068f6d814203ba7b0c2ff239d3cee4588f3589be022c79840a989e2038c1fc80a91db93cce086897288570c84193842a9e630b840774f2d89fe135c8984ed789b620d275ec689044f0b6c1134e4f9dae0ddc1c190ba84e707ac139869f0cf1373607284df226137160f7829105f2097a6d9c32506420f0a6cec3dd12c933ee3c98bb912b127161918321073227121e0c32506420f02619c4bd0a1d272e4e789650e7e272a610c979050225025dcc32306420e62506c8b70e86230a4e2c793021e226a4d9c4d3074d242e26988e189ea143a43bc95d065625a240fc81f12f21d14506481f8e9a207a433c0af01662382419cebd06ea0e2c1c090e286cf0d9c1b98f5e903f1d044c247938f260c8c190881f1eba3d9c1b28f6e903f0c8c190881f06e20df4870481f86460c84874836b21f1203e2e183968f271e4c1918321101d1d461c18750901f1fe47ac836d1eb51fe61bc83671ec91e4e1c087928b8f0c8c19085c68fd318841dc47e38fc626941f589c48fc70f741f289b28f5f13dc898479386460c841c3837521bd1e362c686552421091e3be837b1065028e12380a28c87149429786088b7f023451f45ab8a9a16aa2a8c03301dd00c62a880308b7b0fac1f28d9c8b770f9c1f683e11b8916be393916309a604522bac1df007915162ba854b10cd))) (q (q (ReplayFast.packedGroup 6 0x4c00e812304bd1a36005801d0246047411282230d1a02723fdc0e505c244da3fcc4f723851f8e27484f309e237fa12fc25f1c9609823f0c1eb1bf1179e35c86b304ce2e8225ac5f3096a1cdc25884bb0e4e0ae42f344b5856a0afc39384b50bcd1f5616291748f7f1b2c280479d87be4222140c2cd05020c3a3c9c7931e4e410c0698ff48f271e4c78d80cd20211e4e06480c71e9d0d9e4198ec10ff20d9c7ac4791805614f42c2839688cf119c3ce4199833221ca043cd3d021e353c0868d1b0e8a1d2c3c98d571aaa2d142eb82e105d2332469482cd1a86132404383dd1a661e4463b82830f5f0d641a74793821e353c0868d1b12a61d144028d568f23043c6a7810d1a36254c3a58d55081a1e2e35c86311cbd1df619584cd08351d9626687e08ec7152c39a45cf8d961b1401540f1a3ba16f407540878b9e30743a28d5712a620145a284e905c21d2c6aa8d291a86057c33d91630ac619b426f80e501de022c0438d33081a1ae40788d490a02182c3188f8318ed03c623187be810f350c1d680f10c1217742ef8731098a1aec04345cf8e8a355c4a98805168a0b843a58d551a52350c8b1815f0ac617e42e7808100be0c1c6998c77074601dc0788064885310b48f484288a0313ec39844f989be458c0af85611cd503c60788b4509f213fc6a78d57154204143b240f19a7a03c46a784f50ec63522078cd3d07ba038c1d184cd09c203c46ab84fb1a920fe42318509104a447c28c82af01d503c628180f10e56140427d8d5709ea353c550810d0ecb1d1468d476389ee044c6ab8d1b0e3602a23abc2e90de31ff407b46e185b61c92355d11f069d173e16f8953010234cc2fe8d4f0e96355420185cf0bf2458c55045fd89ee134c39a854b0e6d173e4a985ab239e017c33d8d490e6a1ccc27784f70c160bec69e8d4f123a31da2dfc0b10ead16f6403878483030df40c045bb899e3cfc28784b923d210b22d5c725096212dc39a913700bd15de0338765132515ce34488608ac30b7c71684030e4e17e4015454b8b1a1c9c2ee80308a871af4061453d8bba163c015453982b20142299cd2917420adc15a91830e6618a4133452b89ca2dea26ec3f909c610f2260c4e91d36142224ac5690e5100360068c42890f00347584447801a38ba215c00d09811036006884885f7003417d43c1801a10321dec00d07790b0e00682c2858b003416243bf801a0efa02fc00d00bd0e76006922a808b0034022422d801a08b2118c00d046101e6006807886bb00349044267801a481a10dc00d090d084e00685fc832700349024091801a02420bac00d0325013e0069194809300343784031801a461a015c00d0a85008600680208053078c0ec81df0c7e442401491110cb2443c015821b212e00f487a8f7b1f5e0dec0b681752166436c0dc81cb007e441488a91130dc21512015cf7b221e44247f68faf0712264c3b1876104ce44fc8d988430efa013c87a9105007a06e484b90b30aee16aa014d10903c6077c7f6802b1ef600c484b80291f5e0ed40338048825713ec35d8730806300f487a8faf06fa00c43558992809306843c8812a805717a488481e303b2077c015910f1ef601240dc90b302ca05a484b90db1ffe00fc10987228057442410d9097007a43d47bd837b02da00ac85987d5037246cc0279104843705cc7bd4049a20a01241b88659222218fc1ae8fed1f5e0fc4012821b076a019c3fd90f50ae600f403781a1212d0da61b7878b009d0d761ae8fed079a44121aec3cb079e3f920abc84504c6055a0c0c1810d5626f2193ce3b0f9100de2e98587006e173a192c325050e0a0c5e44325974e0a345d742298b7e28d209ec13d17de11b45f6413d88f211a45f8401f9d6e007a004c00923f504960928d710e96379a092c73d0e8a35ba076c5bb0b7a368a060c3ad07ce0f742de8dac803f36042348d88802b05b40ce400d801a007c0818903003e042c26e80150451007e00f80c109ba2714286850b064d030600a80c0803f003400a801f01da1224242856109b903b60068015138a137408a842b01da34a4114401f801a005409e801f002a124c286850b226204944e5413d802a271400fc1150a023732006c35d09ba0c94006813d002a25943a289ce801b0d7426e8325002a0f041b483250782111c258835d09ba04f400a801f001a08a43a28835073a277c4dc80a112860f74141808d1186404429e9026888f0d7426e8325027a373422387451185111e19283c106ba137400a8369925a1f8a1aec9c50a1a142c898810f024a228a193c32706d10c96193832506ba2714286850b06d3111c3d7435d864a005426e80c1818208a2192c325021e283400a8896864b005440f84dc864713dc39842478a96091a190d1a5093508a6114813d0ac10c561828736802b077400a414985f205220fcc29122cd0526148886e82770bdc075401b85fe1cca00ac01503ca0c9419083c310ce0f1200ac11309ba125446684950a6614ac00a81e103ca173a00ac5390a5600540f28608802b07e424a910b064643f419090ed06d214ac00f8015001a006c0eb81e1029204ec1ae88fc83f307e424a83270bd2196c407887683f317a424a811309ba14cc29581e50b963bbc38481f90f260c5243bc915131217ac4cd449586460c841cd8bb903ca14e429586090a663bbc38481e10b99) (ReplayFast.packedGroup 6 0x17a48b180130cb605c431e801d037621f42f49163023a047c009892102e2002c0ec853b0a6a196c31e801d005e182c7c18886805f002c0f281df03b2244448c890f118e220c46487ae803b002c0f281e30216493402d801d0d5d004e005811f023a195c02388a50016195c02388a90c7e047c009802f1f3e059477d402f80ce0ed40d0802f0a2601bc322884a8027002c32b80471152078c31f85350a5a047c009811d1f3641ac79e8169004a41dc122908522aa17441b1839100520ccc8404245809a0f341b8858307e1011e00586570c7e047c08e824504aa0bf477f8fbf1f12011c012857d02d23f041fa8fc50ed20dc41f8c83707e10fd600581e30c7e14d42968013023a45542e8836307223f247e183338a0e0fd217ec00b0cae091412a85e903be14d408f801305fa3e2c0dd83b503420f2c48b8fd110be0f1217ec00b0cae091412a85e903be078c0b181651e063bc41da81a1122e246426d83c507961c844368f0484ab047c08e80511e0e05947e942458016077c0ec811d048a01443cd81a11232243c03b861d118e468448f4245879e06ee2f49163113d06ae16d86948297002c0f281df03b225844918911128a063403b82f303760d3a05dc1e50229006600581d9079e06dc494400b8032091405d800b11b625d2005c00b0026075c0f081dd05fa0b5440788cb11fe23cc48288c504ba052a05dc01903560c5c05d880e848b0c3445b81ab8136108a00cc53b0a6a219c00c863703a60c1c3fd81ab048a0ccc04d801d8026007412a81148667230c45c42458a6a14b408f8121023a0ccc42485cd1172030c0b88e67048a0b6c153433384961af435688ec835714ec29a80190c6e0c1c3fd886711250066433811f0242468400c84b109ee13ec43091f1106a0ccc0d58897060e073a0d5c74d11c6253c4f081ab12710cce4ba89e7127e254c47481ab859a235200cd1a110ce14ec296811f023a201439b82b5060a00640ed81ab03120ccc43086fd0e4620bc39243338a6a14b429f809b13661b5c24585ca8357219c0d5809b021e22cc44941ab90c21c040af811480331cdc15a91bf10ce079c04088f90026002c00e8019035619048d0853f10c21a340958333098a137c08a48678a7614d40eb8637231e12f4407c311101d108e29d85350a5a14fc433842312dd2186424897512de1d1c4bd483390c220ca43bd163117d21864308876917f22b43a288be884727f43a184229093212429d85350a5a14fc211874913ed23e604d88f9116e242445c48f992ea23e446d8909804e255c461481983ca078c0af82e1103e087440c82a6920307940f188f91102057c08782e112021d2c48488351031230e0b085350a5a047c08e85cd1185232617382e91191095612a805a92af0c1489b495585aa1032394c4db0e512536847919d0e61251e35b81f504c5250e25d919e9283135c3438ba10bf617cc3928711056e16cc1fe802a85b30b8416c455d8aba156c39049358bce14ce343853289bb0f3c5ea444189da1102233c46309b903b6177846681830304076475186f61d4205dc2bb017507e617c81f8858713cc72d42a9857e0b0a0f9c08715410166154805881d303a40f9412382462cea41fc307107d24ce1768e62925b0b344cb492785de38f2104c27f041124861358ea48f330b7c3cc491589f645fc0cc85ce921b13ec2e78734920f29143a38a46920713ec47ec2d505fe1d8e3b1918e91f70ba475448ed823e3972441c2cf1105236e4c0873b12f523561748e11049d234e13681eb1c8d233e32b873690cf219c4c0874112e91e6e08f811d1dee1e6c02848cd9ca2458a465c311004e44da461c2a502e122e64848749120922ce4598749117122f618082688137080404d42fd81ce0bf245bc8b70e7e1d0c50148b794121d2450748a9823e04747868fd902ca3f3a452d0af13863dd2451c0af2085225e4918975119e25844b780770c2a0f947f44369879a0da2447c2e9116d102e305840a90ef21dc4fb48618e962182419c83312f5222e274919a88cf02d423348778e7e27f2439c4db193d16c624285b090df11cc7c248678e9a1d1450448618e8a283a424c74b0e9a280a421c30f0e960eba419c96f0e7a260240fc4df1e612066005801d11790bf617e880f85aa44da402c53b0a6a1cd44028730900f0fa419590ea8cf31a9433c4805860e18da2d8c4cf11c10cf627b8237899e124c287409b8136124c2468497046e118440280130a6a0cf4296800b23aa0074050810f0b6202344454805926a264404681130216255c46a87fd85063e1237fc0b10ead16c62d886ff20460df480d46ff86d60dc480e45b19e323c5c1b28f1a846f026c249810f1149026e087801d0016026c11b86ff0b621ff4452423789a608da3fec11311260a0c269808d0ffa143c27084f50eae02c445447fd88d2238445446ff821621f211bc687046d1a3629d852d1a522e8416f8608878f134c40c85ff078d16c6087888a84bf134c61942378b6210b2119ce890811080e1598e5683ff13ec65040bb8016004c00e80e701ca1a3404d825f01761ff40ff88cb015e3a1c73780d31c6507fe00e801301ce097c05d811f023a07fc7568e9f1d0e39dc11b82031d9a3b2c37f80cb1d8907fe08f811d100a07fc74282331d39201673982331cdd1ff612f80e5111d097e16080e7023e)) (q (ReplayFast.packedGroup 6 0xbac2e884af015e1c140468891111a1b0c14a87148bcf13342e8884b11de179c45d484b8e7e212647888c113ba04444d0847b13ba13342e885e781c6044418c831f063a0b840af866d028a104476988030bce1462419c87f105f1e4445545d1821e174423088ab0f22042c43f453f8a7e2f4a40cc27303e5203e3f988028ba3153c2e88805821e22d22e8c48d0ba218f427a824b2386043c448888911760b9413c90910216221443f82cf061e1f1c88f834f11411fee08788a68fef13cc28c47d586263a842b487208f5f219420945d18ec61c6c23084f30e7e17443d78493090a1e444f647af88c2276c3c8848d13a11746071846106320c7c18e84cd0a32200c208866d0f5e12343c885d08f5f057c45d479b8bd219b416c454f821e153a3c8c4ef0b9a462c76e454f8ec61d0c46087490a9d1bd603b86f48a9f0ba4088889911760fa42a1889109ee0c6c18e88a1015e13c437a80f700ee1e1c444875d0a9e46fa160c2c10576099a088c1110ec7042c3b14769892e0f1a3b1c10f10fd1d3e059892c8e0f07bc33b44438a7e204421e4111822226cc22146f586360c74278915301f11a362f482d88887110c31ec10f1181110e08884d30a1e13d427982f7021e110c45580eb08d218f2221c1110226134c28784f50d1a0bdc37a87850eb61c1c279831f063626a44ad89a7016219143a18443136a26c434b85148e0f0444269850f1286044408989670e860f1c4eb46f58dea03ac4a189d08e0b03ac45546f581d626a2346c4d30222143c27a86f50e8613cc17b831b063a1a3430883df07aa1fdc36f80f70162044c4b546f58222134c28784f50d1a1abe269850f09ea044c08784f305ee1c6c18f831b116a22ac44a80b101d6191405487851176229c3ad85150d2e110a346c9bf09e60bdc38d80b101d612bc3c284cd0eb622844dd85cd23c611cc4e444af81c60c7c18e84af0dbe03da322c4ef1dba11cc31ec7850eb617322f3c4f109e62732088c4910916125c23085e7020e18f427785cd102e1b7c76e8645022200bc44a84ef0b9a205c36f82e104ce0b8c075411193060444460464589de173440b86df027518f64e889ed0ba213344d488ab05c204444b585710e9227a22fec74313d1179e245849708c21e0c40885fd094217344f688ab05c204444b5919b1296179c39f89ee8bfb124424585fd09e213bc4df45fd90221e0c23080e3063e0c742e689d10ba2200c28c871b13de466c455894b05c2179e18282668ba3118418c831f082219b40af88aa8b9f41ec2a345cd863e0c6c058843c8b070b4c8e54417882e128c20d457f85b61a242ec457d890235ea101c2eb0e36063416782028ac31bd4192454b891a2382113c1ef044d14fe18e831f08a114f62fb80268a77134c38687070e4a0ad46df453584e209dc66d44f985fe0b5426d84f8886710cc8204337a2ea0cda0b1c1631ea20594838416382c605a479b4533a0ca05bc8504337866e140405f452d9502023455d400b8016255228ac00b1281144e005893489f3002c3b14487801623f2223c00b120510ae005890c8847002c48a440d80161f521fac00b0a650fc6005853c86bb002c2e7433380161e4217ec00b0a950bee0058560858b002c27c4267801617f212ac00b0bcd09160058514801b002c00642318016121a116c00b088d086e005842a8427002c2bf41bb801610320dbc00b05f5064e00582c480bf002c02f414b801608b2090c00b046101e60058078823f002c1ae411d8016099a04dc00b04350246005821280df002c0c9404f80160242024c00b0e9d00c6005804e805f002c024402b801600c2013c00b005500860058020803b46e439240198c3a3e0a009c30f2242466a005c00b03c6004c44084df1201004e00581df003a2464009811f004e006403781bb1fae195c1e790b8804f002c0ef81d9003a243c48c811f0cb21954017809b023a187448f8027234201dc46340278016077c00e89190caa00bc04d8659023e009c0b98fd4823b3d240b990b68137047c08e80511f7e0f3c835402f8016195432c81df03b20074487811d013600bc0db80510242426a04dc0270016047400c816d02ca19647e540278026002c08f811d1e163bfc78086590caa00ba00ec0270016007432c81030295007601380130016079408f811d003241a409390ad0216040c04d8f391fae195c00e90b910660f3c04c89368033004c005806f0cae06ec12281651e1600647c04245823e04748348fcd003242720ddc11f023a42b402881651ee500be0b38244804f00bc013814b8016026c32a811f037609540b981671e023d240a58f4084ab06ec005809b0caa047c1228fd5216e052c855424582ca3dfc7b880191e1106ee005809b0caa047402881bb0242426c00c8fca8377047c08e8fbf20d6052e1e7889e824304740b68eff00323cf204dc01300df047c08e909900de42d40b28f7c80df05cc0b38f46804f002c0ec8659002600bc037802703ca14b408f81210a7e047479c826b013644dc393872305c6134c26b870b10661a54405814b059e0c3c45687c709d21d2c88f81ba8137002c32b865903ca0ad416d8893048a026c382873310ed091600581e503c60a9a0ddc0f9138e01dc497406f805e21f2023c127041500be0058013023e047440c8f390cb205c2009c00b03b214ec29a811f023a) (q (ReplayFast.packedGroup 6 0x14a24cc4d1085905ae11a842d00021d2c24c816b09a313642238361072512663a5842d02d608d427d874b000210b418c831f09be057c22388210cda0e4c4b388d12386132420889251006447c1a7896286c3458c0af85f30062095631487be846b032400089ed046a1d2c4b54235821a10b20aec10d12f9000621680c90001014e1ee8254800305748b18001136e17fc505805302d704344c1405382221d344ff400185c20574088816b0002278c4d48571046900060af916305c234a426f883501ca000427d834100a6207c200916482d70b84694815d0222146c28e816b09920e544f1851712e105ae1708d290a36057c336811106320c7c20888030fe605ac0958f6106c2182c4b884e5093105ae0af866d063e0c641708d290a3610440838827104204444f184d102d514760ae851d13d222c44d4451d85c234a40af916309be00047b083410ae225da28dc9a713a2259c28bc4fb09f113461f28361021a25aa1b0cf6112c505ae38188de82bb0b8426f811106320c7c18e83ad09a2458c0af8d290bd219b42a8839502d600044f189d102ba27a211ac74d13d105ae1d6839502220c6418f831d13fe2774505815d88220fac3f48808800319ec2b186dd0a420c64000851d06361aec8e7812b060e0fc4022924321ce438485390e30d4e492443590bb02ba08d40b5836089a30eb40888319063e0c748b191e302be047c2f48341072a19b428b8411101218841dc84d113c6121c4ff451793a2121c4ee44d187ce0f744df8487134212be24791f8890f18a4095442d8192044445788ab114210b444a87450e9a1d2c46088b5117613ec8e186bb239e222492682b510fe15c444e83dd09a110b608888af1142139406488ab06320c7c18d831d085a230427d918f090e3d8417f860b11761cd43a386cb0d8a22d408e82d509f2101c391889d114e19b41ee8411101e0f52216c111115e1d0445a8ee7113a1cf445d8e491d66229c38d84af01c610b2257c8a1022222bc1ee84e506320c7c18e851b0722188404683b9111a17a404c449986360c741f283d4890f131c24343a781c614621cac111072a274c26689ac872b132426589a687270e4c3a6874b14090e4618c831f063a13243d7425586360c742e383d4819303241c8825501620e544538499074e225224cc25501620e5443f80b311220e4424c874b117512663a286ad118110ee2b88a04872b03241c88255021a02c421d42558722032412a810d01920e541c8405980b208ea221c73d12f90e561ca825508770b8431e874b0206237469488ee84ab0e5445383a7112a09543a288c084ab0e9c44a887f0e9a1d2c92688b504aa22ea1d3c87f074e230427f840789ae121a1d3c73d1c9222ea1cac31b063e138c21e88170dbe038c3c880f7055e0e9c2658395114e225444e8ee71c9222d43a388ba872b0e540868966872b04344ad82e11a5215c41c9c97d0e8e25da1c8c111115e04441c8810311c90e4608887910bcd0d0640f803b00660d042b282d881930324088854711ca0e3e08188ae819310ec2e680c90a8e1d1422140c9899213b438d84070862148418c831f0a3a145c28f831b0ba214fc1d3854f1006104c208808d0192031c3a0872d0ce6216c8ec87b5107a17b41c9849906c6169c1ca838f07223dda1cacf67072a3da224cc111063612647b38f7b1ef21e54002914a8727044418c839309323d721c9c3190a3a145c1b185a71eba044418c831b09360e4c85d870f21c50e4e1c98f5e844f0a541134443895e110c31ec10311a11736264843b09da0c6418e85cd0c7a20ac1dc463d87ba10ec2a384431142040c3a288d088870c3408684428b9b10ec2f485470e8a458c221443b8a8e17344608111115e1324271854710fe0c6418f831b249a1a5c21d88110eb6041c41484130a12023444682db100222741ee88a08bfb050c02045cd8b9a17f408188f08bfb13242718319063e057c410866d0822041c413850911b20f941ee88eb1162235a2e6c11113fe2084472454782220c7c18e80e30f2213bc05885cd102e1d6c36f80f7055e151c26488af0bcf04344b845d1863e0c7438d84ed0a3114fe18f831b0a7d153e38d831f06360c74276869b10a1134617986f48223044c088810f11290e961d28026895f038c221c895085b042443f43a7863e0c6c2214111874e1d24088842d095e261c4cc85ff22c62262257c10b095e10b446b84d10ae20b8443f44d1895e0e9c3a488ea895f12bc08788a0895f12bc1d384f1090613443a4880489a313441d385b10ff615c417082db111a0234035889104961cfc31e44d1821e20ba257c42d021e22721d3c3a7021e22ea1d3c10f0216153c26883a7095d134621684d11139153e230848d106512be08788c1021e10b444e84af021e13443b1854b105d12be21684af0222133c268898708f6269a257c46111c21184395842d022212bc1e385d10a9d052e33d814a8ba311c42fe89ee8a9f26643a189a0895f261c23889a8885b17444d985d1075a0444257842d0bce0cc42d888f1142219144f7442d8bce12bc2e8854f075a044439f833111de1abc4e44331899e143c25c868717423cfc198842c8bcf12bc26785d1103512be08584af0ff6043c088847b113112be3fd88490bce043c266831f06321c6c18e887f01c613cc28c8803082219b420984510f06) (ReplayFast.packedGroup 6 0x14d613f85348e5b07bc134470584561c041114703a3da1d4444d90de8deb0bac17a8ee4880312cc2008f6c8dbf11fc23c8db68cd709dc1418ccc87ff0ffc33546b9802e100481c46b5800e028440f46b3890211e470b4673899219ca357c48108f237ba353c4c909962d92339c4cb1ba519c60a182388cc72bb43a38aea8c8b064c03e463d80220014050462d8d2e0e52310c747171117d670487411c1917b62f68e1d0e823882042c017010a2d822f6c7470e7a387a2f3c4df01ca0b548cc815f0ac617e40d48753003a084434a45d19c16207470d45cf8cda234a207cfad1f56103c7c845cd82a622f22e3c743189d16d63058f828b4f1d245764575a23e0946166828304a1159604688d28aa309dc1418cc48a9f0b7c69441bf8542228a02cc2e7015e01640798787223e1a5c3d287c7037e1cc22a3c73b1b1912d631684b5238612c403e86b90d66148c08e8be68a7f100c02f452380be397a28fc2e102be2fac0dd867b0a3d148620182fb1c5a147e0db86b91cbd147612e8d748a37023406e44d98c0a17e401344d189b21342098c2990d1204c226cc74d0e8a387a268cd8b0e82363a262cd8b0e963872235c6150f39096612c8669107510a62148c3c889f113c23544bf95d61d0457741bf8c1606fa02cc2e904ee02bc07987870f0a447c3d287bb0f8e016224cc5c50e25000e3a18aee80030004001446b8002148a227c001089d117614682771a95110e657834f1bed10ee24b87d6885b16d40aa859885570bb43f041bf855606fa214cbe3024e33ba20cc4f11be5104605784c087fb13c41d4c61500ee0d3c8a8879c874f139c1ee83a3069e01dc30e9082872b19c48cd43938b1a48443d48055013207bc426439185fa0fc422a42bb89f60aea1c7c4fb07f6135c39087270d1e0aee15a82bb0856178c39b43558d8605221a5c4d700621c8219cc04504c90cce8c0805a863f1af43f784b9063a47cc8f886290c4a04745f38026863b07d492042bd906a026416d8689096612c42fd85f30b56017c15e866b0e6218a408e431b8ae22fac2ff82b5057215542fa805f0e690c665d084890a2a17ec2f9820f8d7e1ad401341118c864842064c4d70e4a1c8415b86030bee064c20683fd036d025e1a580dc80a70ffc0f8404f841e06ba007c625096900060298111000203244fc800f08fa274a007c11100a603244fc8001001e11cc4f1400f80a6044418e89ff04960c6c18f811100a60ccc4728971019227e44a8827f015e00042418995063a27fc27d88af01ca13641fd84c508c20c6404b893b0542003c027835508aa0cd634b892c801f13ec00783a9228e486c81f833906b90c7e0298111103e22ba18ec053022203244fc831b0e7e25c218dc11100a6043445740c98222014c06489d3115e000423084df05c20c6c23d8469132a278c2028835037616dc35f8353072e117422d431b8222014c19988e501c603244e988af06320c7c18d831d072a0d041c889e309de0e3c4ff815f22c60cd433d8685223e146476783f123e2093c4a8438f8222014c06489d3066623941ca88af071e0cd21c8c0c9072a014c08889ad066623944e988af22c60cd43f9838f13fe473c10c812b060e2704243860b125613c44f980770f390e3e071831f063a1c6c3fb433582be19b418c831f10063cd420c43338222014c1c742dda286234a11ac2dd01dd0326088805323c622ba04dc57502e1014e029800108c211e4240846d114e22ec45583fb013623040ff84d70d0e20d4214409b80a6000424088bb08f2229c3a28e491129014e029809b000204343a2847912cd014e04d800100a611e44ee40538002026c064805282d704ac8b1858f04310326064847908da2742064d16302d60d4c064821985c204ac0dd811f0bba0b120b5d16308c205ac27d85f30bf6057c1ae85010b1e0fc48aa8663131d05ae8b184df088e057c2b18393028a1774095414586ba10ac28083070b1e18da029c2e108c20864029815f046a0d040b581448433086411a803b8076207a11ac3190636141c86f421989f6118410c8341019239140af916302561a142ee833284330b8423080c902d706ec2db839e8137478c04d415d866a12fc1e1409b800208640b5823508fe2674273871b06320c7c18e809b136a132c3a2850722c625f42f48105077223bc1d387ea8137026c502874302b908d6000873d02d50866240846d13d905ae240846d142213444f640c988f212044ed405380a627b423b89d080a711ac23189da800310b4086800100a61d14064403b807608648a582d881930324045800100a6139c38d842d0e7a25f48f189670722038c31e40c98002014c0b580c90e8225da0b5c42d0002014c3a2844309ce1c6c18c91e30bae22c41a0874512ce24c40468e7b0721032602987450001014e000842d01920444086897105c2014a064c111021a25c408188e509e6038c38d8319063e0c744e9874302be27cc33688b1072a173a029c1110e7e34a44fc4001885a0324088800100a6278c4ff811109be111c4b889f902d61d244f9416b8222137c223897109f60b8418c831f0ae216741b091c3072a246c0af824b13a60b3c3368951082209e440687d11085014e2168001046a05ac50884df05c2111c27d897d0932276c264882111de13a43a68a05087626d48b185f30bf60d7439889c90c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc645c1847902fe14ac284417f85ce20c43e88a310bae2cdc049c283059a0c3a032c4fb0496024c0bf86bb239e0ad4694832d090e047c759834308f22b4c0328ac6868713a417384c10a1202bc412911f069e2a62196d1cf056a34a435d824b09f60b9c19682bb08f2373c0328dec865b132c2648dce8577130405781f282ff024c0bf83fb09ae0e3c8d2832d001e17ec15d882f0a6208b2196c4e9049613ec6f18d551a160e5434b80651c0105fe049824b09f60b9c425817f08f21abc6a2807700b309dc02c417f89d2130428480af104a1aac69f409381261aec8e782b51a5205fc230847f08f21ed45bf81ed8b861c44342870682ff473c15a8d290d4e140c31391cf056a34a41258b4516fe05fc413872d0a1105fe3d68a2d02be175c33685651665024e5c98b6d09964474049817f1d21024e1258b4704ee024c284417f86c228ba049c2e710621f44517859d162e0b3c18740718fb213a4049844f00e2218418c8d631ace11e42848825223e0d3c6b240718fb2024c22783430e821fcc26f82e102be458c41a8d290cda17a41d384cb0e360bcc27480e31af2257c6688d73023e167404684790ade308c2608509031a0b4405680a7104a209c41887c3223e041c0f6885708361054038832d095618640bf444f86861cf409283a71af50d0e6b883431afa132c274834f07fa447c6cc88250632104675a85088687132c274880f089e1422049c7d905e6092c04991cf056a34a46b183431a2209346b343438d7613ec1798065239e0ad4694824b068611e46b94343898202bc689409384961f64179834310ca35bc6888481015e024c2604343849613ec3ec82f30082132c2a980e509be057c8b18563103a217c208800f105e0d8435c91a90d6a0d0a208cd97010e1204208485f8e8e20f61fe8d7a903b057c8b18563049608f43418d85105e13040578d1d0e8e346a2a9c55309022ad22a9c4cb04960bcc27484c10a1202bc412911f0aa51f660208b4b099620748f78b590e7a1d045ab8b5506322d3c23c8509104e041c3ec8a1f169212be1a084af023d20760208b4b099613ec1258b39103a1aec09591cf056a34a45a784791046057c8b1816b0bae0d04336821916521614046827110be1004070848f0e1a20f45a4481d84962ce417684cb16ae12043a3827f16aa208c0af91630b3a158c587882f031a13f4341850916520a8441281eb05a23afc76180aa8fe7010441147d986322d3c19587d91652287c046815f0cda106a3ecc5d7143d113e412911f069e35f2196c32f065a113a396c4e516ed189e243811f022905d68cd8d108127358c1b08aa880ab039418286cf09f6189c0f7880b0126023c02a81750b2202e439647078cf620722a9cb39069e344a27ec4e509d22d3226cc1e3053d08ae3a5874d197106f61158c8a808301040de874509b2040c53d44d980821d140de84d902062b4226cc041037a040c3a6874b0e8a115457d8add09960b9c2728af906323ae45318509059e20c43e8830f04ee0a0c5528707152111563a6874503be2be21eac74b159d06f641080410e961d3492686c50d96092c24f8af7105e0474099838f0a6a0a8402d844d15ca11e4867404fa49a1b1436591a10612127c07382df03be1e6426c872308aa135c2f28b01009e154a020c103155229a4020849f099613f443e8319155a2aac55b847909ca0e8c38d82f50c3a14244128827105221d43f987790dce0f5434b83470f822a4c0de8a7f013e023413880dd014a1f6422f845b056a0fdc25992491cea114243ec041093e21de559886d8e822ada3d3c7411b0d01060208a6884571d1c6444041956a010439e8ab68083199c0208aaa82670b6c348872280830c24007842b0bf64934365834b1b0a1a5c26584e50a12209441485db0ef2016c0528ab504962a4c176827f00821f8406e823b028629fc04581e914720b6c34881330455199e55a8747156506f604c85ef0cfe1a242f485fb0be60474528820f0b6606343898711053a123c51c8aa702860cac0de912b0cce1e9a435c73d1569219e3a58c5a90cb35b43a38d6e90c335b43a08d708d17184c6bc45e79af61cf46be421b8cfe1a2c013413f8436207a01cc13f0072207a126c4790821072e0dc81cb049a116a188c0810622179c40f485b86a616dc42d485f8eee1de4083882922b2142242dc6bf0b3100768b184df003921665c98741172d21465ca8747172d007600e84d888ab18e43d491c48803116c22a91fd07f6100241dc1531075212e26584c91ba1212627d862690771b44132453388f22b8a0b7c1630a0e01440b78f4f02ca427a0b7c16f1f39058e41d81630a65210e23c8db4907b393c768483b82c63d0a419c20f0e2d20be007835d004e18a4280482b8fa20c3a1bfc38b06fe3d6a40ec487001e009a40dc479011a1424102875f106101961d1807700c92046408873d0e82365a408cd990e8e366a407c4811b35201623c8d828ff71a243fd8ebc900713ec8e147fb90c6468a3fbc00f04aa01ba3f5c4db04610f5e27283a307ba0f5a3f4c1b70845122627d87ee83ff12241fd84fb0d7607fc280912d08a91f5e2648aac8f6b11e45af479d88f22dfa3cac5f916020b6229ac79d0a6a1e5468e479d8a6a1e723d7c4e916c51e76146828319951e561438cbe8f2309fc5d94707852a1c1a3b1c4b310b1) (ReplayFast.packedGroup 6 0x1a9e68d874b1aa9181e28188110c0e1d2c3a68e288c8f191c5cb874b16b1191e3a2873d16ad141628285768c330f74702874b1af915de55b852b8e962bea282c74510d50c96192828523d513560eb8040898f13a429544af8e561cf442c447f904a447c8cd81f287b30fac5bb43d7831a0bcc1d1861507b10aee39e874115ed010602082bb08fe3d8427d82ff0e6a463c36583d7192e1d1c64a862502fe29b2203ca770e8e29e21ebc2bb008211fc7b084d5088e137c27d8407049614141eb84af0212131a257c4cb09d212bc284450589aa0aec1ee83eb1939131e5918747164912be412911f2336299a23fc2bb0082135423f8741021a29da15dc0410576131c22382bb0082186408684ae86ab2b643a38ada8577010415d83551ec2111c26f848183ca2b343a38ace86ab0aec282848100810aee02084d506aa3d8422384df057615dc3a38109145d15de0848a2c857701041aa84fb231e182c22384df0496101c7b084d505e6154c15d844f87d62b6215dc2bb0e8e2a8c1268ae4857714cc15d43558a0a01041aa8109089d0d5602086191c92135428282f30c8e175c3138eb90982029405783550aed191e30c84d50a0a010431382f31c92191c260810d1d71191e72480a5015e15dc14b810d013e1e4a30cc4d50a0a1864020462787ba0fac7014619821a160e57c874715f515f668687471a1d15de0868aa48ac30ecc284455389d224722a2cc17186a3024295c47912e514162828741008213540868acc8a0f2a0c4b98a968a0b1d0402084d50212043451683a715b113560f28040895f39247594481821a2b4223fc10d14f5113e0868a30885b11fc421441b95ba0d3c518440988f238521f3cad914ee187457c43d788f21204572435786ae10b20aec4d502b90f5601285768397072c3234353861a158217cc2f90b050c7635b831c858b09b4204421b88da3bb2109c11f058907fe277891283db0dbc2a2417f85c2084a060c74b0e9a378a038c2e705d60ba4593405985ce0ba4591404182fe010402c80c100e2141428387450e9607b41f08dc91b8e127c0ff8489057a2d8c6e08d2b12e633920f6cda71b4a127c0ff8489057a2d6c6cf8d2112e6337a0bfc04100b2030403883e707ba141428387450e9636c46d7849f091207fc15e8b5d1a4636a44b98ce080b30f540bf80710082141428387450e961d3402c8dc903da371a02cc0710e8a0104283850507aa05fc20d848f00b2170c18c83d7089e086c6e98ced0506023403587571a6e029490e8ad106a6047a227c3d502fe086c5b740598e9a1d145b58c951bca01dc27d848900b234ca20dc0710e960f540bf812516da325c27d824b00ee016469a41f1801e07c210dc5c3091e13ec35d87310e221c5c12584870c4a086c26c43d580820fac1ee817f00e20f5424785050a0e1d140f68b7b1c060c642e18df107ae33dc141808d00d61d5c6a080a5243a0d4c08f8adc83db123c35d8489239e0ad469481ed16ee34f46f68277015e1d5c0468ad90bae33ca1eac04107ba05fc03885050a0e1d143a58b791c0a092c69f8277015e1d5c045881f15b507c616d83fb00de12cc39185fb023a0d740f8417f82fe01c408183d5093e0fd63a28ad087ab040c0bf83d500e105fe0bf849f00820f740388103069b1d1456e417f820601041ee80710e962b6a038c07102fe01041a68d6507c23564092848f0b860e7c1a9811f15510d3602083dd07ce05fc1fa80711afa356c411834d063212ba1fac3f502062aa21fdc2db00de1c921fac04107ba040c55543d78d1219fc04c87110d7e04721a6c73d1af50cb61ee83eb1af105fe020817f00e2092c1eb86bb07ea0af427e834d07ba2d2c6888d67199e11e4196806a869b13f41258b4d1a2635cc6688479069a01aa1ebc24b0a0613f41fd8b4b1ade34440ba8481015e09fc3c2877901ba0cb41eb8d66865b0234554832d199d0fee28184fd04960f746bd8b4d0afa344c8cd80af04fe1e143bc80dd069a35cc1ebc36102290d360468aab19a20cb63fb815e82ff01044108aab07ba2aa2038c04100cb01946b683dd1af101961f283eb1ac90106038874d0e961d14032804102fe2c9c64c8cbd197613a42658319195211e428488270c2e041c53d815f22c6047c1a0866d0bd216cc3b28c8f091e47da0bfc0710e9a0194020824b02fe473c15a82e31a520d3419683d7090e047c1fd847914e10fee26080af14cd0f5e652847905750cb65918487023e28620bfc24b00e21d343a5806500822c9464b8cb918f20ba426580af098211e4653836114f101c6032804118fe2c6c27484cb00e2323439e874105ee322c6448319190611e42608509014a02bc4138c6f0c2e041c534815f22c6047c33685e90eca31f42478353243901c61258c6f05de02bc26084790902320c6458d29056a473a032c04100e21d343a5874500ca05fc196841b0e8a1d3419683fb06321b7c2e184791ba611841eb8df0883701940bf83fb063219cc2748509104a20c488f87d1069e0b9c56e85d7012633da1ebc34f00ee1e1c3ae83d7068e0e7a1fdcde507f61a1c0af8af887f7132c27482e71c2a2be423c84df0a1220d44188d0d06871f44049432d85ce1d2c3a28125068646946878283059a0c3c19687c68687132c3a5874509d21acc2848825065b447c1a78e0482ff2dbc5cb8b950996)) (q (ReplayFast.packedGroup 6 0xfac1a845f5808201f4062813702be19b417084df09961d0408684110c0e04ec69488350f06360c66c85ed820e38fa256c08d01e10d466c3884319b90716599884316fd04de08684d0818b010403e8351171612fc09b83eb15f20fac51683eb01c602c409d87830f0a1d6c25680c51c922aca062c1070e360fac2658ae307f2031422886a5038a07cc045808d044e2a32256c73d15ed04de26581370a12209488f8ab7146203ac17981d714f504de265813701620bdc260435188da11e426885ed1c9217d209bc741145901f603e81371042042492686970232132c02083510d5a0af42898eb7155e138c55583dd0a1220942ed8a9314fe02cc4284351808204dc03e81091d16208492691a10c52189408c84cb06a21b5c05d82db155e138c55583dd0a1220942ed8a9310ae29fa1a8ce8b09961b1c0c9811d069604cc55784e315560f742848827020e2ad453f884b155902ee8d086250232493418480e70cc219a44738351059101f609b80410a0602ec086807d095a11b400782bd09be458c8d2832107f617ec314840d017e191c7478e930ce2138c2658b57169a2d3c59c869f07460fe440980c48ce31b4c0ec86708da7132c17784c107ba35ec0768d728ce3132c637872f1a2512b6086850316a219c405f8d17015e0af41908e8b1aea0f7482b407d808204dc05d810d00fa1b4c0868647017e11b42658503001e458c0af85fb0cda1c1c289811f00be12b4314873305c603ac260878307ba041c6688e3f1ae51c1e0af810d0a6a0a848229173103d1b4e0ec830501ca167400782e122c617ec35ac40d0c5203a4116811d22d61ad40cd407d96a233542748671017e345c05783950d2e01f46ba8c8507ba01dc7dc4671863e076474583a686430af41904647816602c459c451195322a142638ad2874f13f42658b511aea32141ee89e4856706340f582d1024e19c473487b8826f04dc08181370566175c1d344ad96722d3c59480b30a361b4c71f43a78082077c1598137021a0e9c265916302be478c0ec85e90cda14442568cdd1b0e323404682f301e114465a78b0f16522c6c1688e3f031a20243d181e30eca2bfa256c46d099602c417b813b09821e0c1ee87a1020e078c2568cd105a238fc5e08511190512b66038e3f18490e9e6c78b5103b20e9a207c18d095904de15981df008202ec08492030c8e04dc8d2843708da132c55b8aad15261a9405986a10eb620a420741378c8e01040ef82b3017604249018136881f103c2844137826e103e1ee8aaa826f078c23684cb0a12209c08387a114fe294451c812700a205648c2813720c62e8455683f9011a1c1c20783b70825191e02080bb02122aba282c12709330a147fe443785b61a2404c829503de17ec2f9843702421262159c50502061414440810d0c8e010443f8e8b056602c4265887c9103010428284cb0e7a04343238e8b1b1a02c417b82b30981141605d81090a0902ee28180ba90d721ac55b487f9b1e1cf46c6487d89820bcc0ec8c8c8e5f0bcc1ee84c0825f2c4c0978c1885270a4c3974645801e19142fd8726909b213472f487582321ab453348698cf61cc431480268f530c34411435183360d4402d41f98f5218dc2c881f8855702cc155486782be1a448b180e505a6202c2f086c90caa1032432c2d3017e00240f7829103c221a242fca89011a2b7a42cc825223e28a44458a9c889f0f74227467185da19c216bc2d70d12026420185f90b55215e05988510d3e2ad2428c7e105da29a2425c66f1c7d0ac6166812711ee0ac410242278d12089a338c27b0ce1210e046821a903b11b4638472d85a20a1409381a505621cb2407cc7323362c7a2e2c65522c514460c68764874f32141d38d7489ab2e8428a85fb0be604820c2c71704c609842e285b30a21010626a81850082203c8ed881d0e8a1d340ec8de4903b13540c28041101e476c0ec88608f5f13943d7481b85120a0c5d44811850609dc660480f824a13ec8e180c181822192402c2cf14a91ed65b5874716d9141e56384790a0d15168f185448ecb049c0d24185830a010408187b50eca20148ed880f15f21d3455b480f8e8a1d04559480582061aae35587f28fef35e43a58e008fe72acc3ecc74b15ed1f0e615874b18ad1ed608481848a3709c428d44e789ca139c6be44af895e2142359c6b3185e1d3462c46b38e8a1d0461546278c4e219c61746278e8a1cf4616432d8602472a0c2c0410d66061427d830702ff1d5439a862f0c6205fa0c2c6b309aa132c0c287650822181c27482e11a520cb43a2874d0812189c284432d89960cb2159c3dd0bcd061635984d5104a209c418911f0fa21d94208860709be20d40c282e90e8a1d340498d0c830b13a48cd8185010e067e3a08d1e830b458c303815f0cf61a1433682e11a52137c41a87ad01ca010418081d10c860ef40f4819f03d217a40c2419f985e361c66e81d3011a0b445e58285040d061607186170f5a1c6c17b874119b2360c6158d7905a202340c2819f05651d960ec804087b30f741ec472d9b76207a383c2d1024e0a140d282b110351b2626f91630c860fea118c6c9023a08c235cc0e505c20c040f782c9032e054409f46b389aa208a208c4110e8a1d345ca441196aa1d045ac432d865a0fac3a08410865b132c402832d0a111abe5c9874b16a91aae3a687471569) (ReplayFast.packedGroup 6 0x374c141808d1c7e202440687a30fa21d7c15880c517be075464c41258232137c17087250cda010401681bf1bb62dbc0ff8d71024a3b7441a91e30f0633b42f68dd283ff043408c41bf823200b40df85d7038906fe08c8103037d07260828124837f046426f82e10e4a19b43a2802d037e01f48f181e5199e2d2c6b382f7095907160868124837f1d1408c802d008204346b44119823200b41fa412f8bde10da08cc02d03ca2aa203ec02d03ca0492016c12f020604bc020807d005a04643a6874b099606fc0e482e122c6057c2eb8d290cda158c33d81c503fe021c1ee83d919e6131c6f641ff899607141ee91f1036e01641ec8cf3095a37b20e2c1ff038907263a6874b09962e4c88b81fe837f2e1c70e82e122c6057c2eb8d290ac619ec67f8e09098e35248f88df50c1606dc2a98cac825f010403e802d02321d343a5812f0612493434b81bf09c6072411686ad234a0b5c0f9827705ca02cc5718a5f0d420b3c129c82b102d08b63a687d8839311b4271924d0d2e132c57b86ad151a07cc05986ed0f7a1aa42278508837f010403e802d0e9a2baa097c7a900f904663a68745061a1344303846d0232137c17088351a52343470a8283011a3e14081841082331d343a28af8805b01f4265804104a6003c08c859d1042458c0af85fb0cda00b418f82bd096a144c08f805f0c5216cc398873309c20b8c097822d07ba06fc0498c0b1986072463041bf8f8e1f2488f81071dba06fa116c46d099607fc28488270f5a207c045821b1682234c59741bf965a38fc5b8412f861a154409781bf08c2136438b41bf899614241ee8b731a7233bc4b98de8825f2094418911f0fa204bc062880e805b010403e874b04a604640df846d22c617ec0af8821001e140c11691a5064201bc1a08629081a02fc0168e931d1e41341a683b31f2d0d3623684e3099607fc2848b790abe2e02116c1bf104208b41ee8b7919ea0ba415dc5751db908b60df846d09c620842ce84cb03fe142458b8b3510620a0c3e880c503b22c920dfd1630bf60b84410800f061a132c5c48df707ba0aec705822d0c52103405f8d4b234a11740df42bb89d21424412911f03b2110a08cc25300fa132c0208119063e0af425a85130576138c236834d0746493434b83a70a120f74542874f15310e9e41288310bb61f441d383eb14ca072453e43eb8506031461c8874874f293461c8a4e8747132c1d183dd0a2228921d1c46d09c607fc2848a19143620c41738342869b003c3f888e7080614fc258886885770af428984b5063e003c18685511046493429f85f509962b5453984e514b603143e883dd1062142208cc00f0e961ea48d0924d023218a457684e308da077c15d82db00de1c8c2fd811d032602ea15dc4cb057614241ee8ada857720c43e88a7914c20e9c547425384a6040c15d425384a60f741a6807c84a701f43a2804107460ee423684cb09c6142412988310fa207641f5843714c62a940e48a7a87d72a4453d83a714c50ee63a28aee874701f43a2852a857701f43a284cb00822e2c1d184df22c6057c3f885e90cda0aec2eb91e307720fac1ee8b7b0cda3b743c1810719ee38fc6f843eb88da14240ff8827166e17b45c143b9a3c6175c5c584cb189e340c706828308f202340ec8cb1018a1f243e78107034e1aa42b08416857701f43a2874b061a132c020861905750e8e03e874507460f7456e43a7850603121d1c04100fa1d142658aef03fe28c215dce2103fe2e5a129c45500f9072613b80c483234484062c2cf0a8101f603e8103003901f6062801d0082064403e87470e820fac2658ab7249a1a5c55a8a51155e1ab42f584e308da2a4c28480b3104a209c41487f50c2e1de4350843f155a12ac1fb91a509ae1a1c1dc8a7f065209c4893842e8323031400e804100fa0fac3a0874705be132c55a8ab7155e1ab4694924d09c611b45498aad0d2e072203ec0c500fa2aca09bcd0b0e7a15f2096c2bb0b050316084801d80fa04b4086815f0cda0b842658041003a2d545a883eb0e8e138c2368b570a12175c6948827165217b45a7401d80fa0314096810d22c6057c2b182e101ca132c020801d0c1217842ee813707d61d1c0c8846d0162130417182f30e660b2440f803523e2094c0e78c8a83230b846c685d71a5247c466a8d7f098e345a09bcd8b00ca02c423684e909961424260847f05c60bcc8ba82c91912094c0e7401d89d20314096810d02be19b426f84cb008204dc1f58747003a153c2eb85211d6e0e9c28480b1104e130408382f3190638fc62e401da2c617e40af856305c203947458d8d0162130417182f305de322c68e8191081a18c400e413780fa04b408680411b16132c03280b108da130417981d1191104b6062807d0a060454265804103ba04dc51683eb0e8e28a451784e308da39241a88509144e2874412882907f202cc3fa8779087e146c34b8a1b025a12c441a413783ba132c07184e9026e11b4058866107d614242608825055e0bcc17786251c920d4454d8a9907f20e8c28c466183ba04dc22780b108da13a42658509098211fc17983510c4b075c20341378082077457583eb026e39241a884e90996216428485f588f22b7a1a8c2d50fde17648f884b10d0a4a048cc41378e8e2bb2062c07d0082031426f82e102be19b409b85f5021a181c6cc8d29106a))) (q (q (ReplayFast.packedGroup 6 0x377a0d8c6310c5e1fac037860300a61fa2055c2e109be1b1436582fd0fd20664026c6030fd5004e0268af1009a004c0818b8c80270b8426f804d00260ba40558e250362353c325878302be20d469487ad0cda34142b28e0e83630eb4009804d05d20b8426f80e518a20b3c8b1815f106a34a4321866d1a0a383c109808d036232cc180927103d2141a0d8c04d00260ba40558e2518a2063e00c8dfa828f1e6c10540ab85c20eb42eb8d2922c6057c6828e0f0c86086433684cd011a03c470c404d809a297402680ab01e71d0c62a40ab85c2004c1d685d7020634a40af8e6d181e2c54622866d0256023417484cd01e23122026c23b14de040c26f823b05ba004c41a85eb0a5606c43a18c7b059e2e446a98d090cd6038c057809303d624b43e387c9223e176c3d087ad233603cc11c872d095213c42c0804d0156051c0c792268a571d0c63d8b911aa6342465b80e301260c9c290c7c70a3312a474b42dd85ba08ec53742dd820608ec74184df00260eb48b1815f106a190c33685630cf6146416e83c08a330b8407282cf06020ef40f4881f01162c34283c283095b44d404942dd961a024c3e3911f0e86166c65b423b859e004c25682dd0a0e127c184924d23421a5c167851101320b6c8d286890bba16ac2b3869715d22a7c57080b305ca09dc234830f0f8e1f2c2ed8779047603740f4808b0e0914465458ae90e9e2a7a283c2cf061a004c256811505bb004c1d685d705c2040c0af8e6d1a520eec336812b09962e145a18b3116fa133404682dd1c7d132e252911f0f8e0c3c0498770894b03ac25244ad875a1ab42bf848923e239b451582bb85d22a2c15d8ae887831d0c5c8401380260f04210cb8d07bb040c57843c18e92048e5c7810315e5004e2bd830d075a0f0422c8123002631447118d4f1a0a37ec278919b223e1f1c1d180c51c322bc465987550c5e1b22009c30d07821164174874918a637f46a882cf09e2004a1e0c57b02460ba41d6830504960f047118dfb1a0a386416d91a508e6383c24d85bf015238ac578869710161b242f2917487830eb43a48d0707820b6c0f78af30323039493886c8824715ec25681fb075a0644183817f1c4607cc57883a301ca0b848b1815f07ba386432185630d021d5409183bc82ff0c1c3a484ab15e613ec0bf43a785fa1cd20c8c28303f60e9c6288cb303221082252cd47094a37ca210c0e303e638e421044b59956351c62480bf08723a2419344ad8af60a0c12584ab1c462bc470c84df05c211cc7c2808b01dd12ae17487490576386a01cc2e109be45b401c44818782388a23fc7c7223e03ac235c7490fcd0d7e3cf918b06bd117639f8af488b703b462244558e7e3152227c73f171d10d609384348887447c55c443583c6290a1c9ca2b153e2bcc57080ed15d10956007834b006217ec1c9811c83e306441a7413384aa07c2092c00f026647cc3668124885f09746e144219966314468283271a9d102e643840387fa35da13ec69f04fa02d43cf88150bf90fde53a8a5d06a22b5a1fac45b0ec60fc439343eb80ee11aa1efc6ad23e2102c5c643dda2c636f40af428b85160c3a1ecc749171d0f5e1838521096246fc39a862f0a7d0e461c887be878337f41fe8cb4874f0e9c1fe8e06874f1d246fe43a381da09cc70791a51a090e4e0c9884087030b6c133435187be13c41eb434d800e066a19ac1eb0cf10c9e173826d03d60c9c062420384da07ac10140e78612468492680e70f1e0f040278392835f2f340d741d5a1d6441c1c08f70839301447ba8173221907161d08589073105d603c807d005a010411688210f5e0c8419a846d037e05d48d282bd03aa07140e48d6701da35ba0bac02d00fa01e41908821008208b419a81bf08da02fc2818707005a01f403c8321104201041168335037e11b43d7859d05c234a425a834d06a22cac6678c0918be05d413b819086a300b4116807900fa20843d7832100820cd423681bf05c234a41a684b50b3a09c41a88b4b163a2c445b280c5086a146a1a8c02d045a01e403e88210f5e0c84020833508da06fc1708d29069a09c425a859d02ea1514263911f1ace32443e380c4869b34446608b3d1a5a20440468756866b20841708b671a5e045c2eb8d2919ce131c6e54321a2c617ec2ce84df001e0b8407283050266191435a422d821a01e60168079045a0b5e554874d15990a6e6b4874d1bad08b603c807d005a01045648aa909c61d2c56782bd0a260c7c5418507152e288c05981ff866a49320eacd110e9634d20bacedd02e907165a5874b16d9045e6b4874b1bb102ee92680bb0dad01e603e802d008204240ea8e4903ca07fc56484e308da06fc0e282ff03c2392441a80990536108425880790ab6159c0eb8735129a05c434b8bb516062f5c177811683ff07741a841d5805a12020e4c277103e08f4045875701ba2db45b287750d3e1fd48b041c58a0e288a0dfc0b301622cf2099c00f07f604162928104824b1b1c0c9811d02650416314840c80fb00b403e81051bca04943a68d70824b04340168ad1020b01f401681050e8a218208cc4d70d2621ea082c10d00fa00b43a08acc80fb00b403e8119020a19cc8f181c480fb041408c807d23c61d140f28d62820b06fc016811909be1fc461d82e10e4e17a4392866d0082376c09281c9020a20d48f18d7119da) (ReplayFast.packedGroup 6 0x4660868066811f1cec11c406780ce008408a80011b2a137c39d88351b25019e00080211b2a2d4c66b82d100ce3464558864b0f061eb44938d9303d609c4170815f1a5219b47204067800200846ca8b5300ce04540008cd705a2365407282e100721e5c3618d7704ba1844643916302be34a42f4866d0ac619ec6c0808d03a62f14142812704161eac3d887b3223e1e8c32e885d034a4174052818b1aba123c1fa8f9920ed019e5a981151b1204ec3c187ad0f42335c6bb825d190e458c2f4872d036d008600080f9011e0434515808f021a008427d84f903ae0fdc0d3402180ce008404791a5021a046426d883507250466047810d00ce04645798835013212c432181d72422463a08cc02100ce023c8d2810d0dba0e4a047c02100ce00045a980011562000468c80af05de175c6c98459047a360423e8d7709e23cd4378402180ce0b6c0f780210522043412581e1023221940eb8eab0292211400880050ad500860338001025235dc08a857f1b262d4c12e8c8700a6362423980b109e20c1416d80e5047a152420281d310163604045808f178a188c0cb83f90042168406e81510eea1dec88f87f510a603d4350843d07a61a5c1e691670ca20874346412980022d4c03381ef060a0b6c6b58d7706a2321c0c88ab080cf000403380f99852043452e40678252000403380f919ae075c0cc40f9828e043451584db09f21384223810d153e2ba407c83950d3e02b4579414796a6346408a81eb04e20b441708405011635dc12e84f1190e466c1ca806b015a1e0c6c987ad0dc6081a033c001031e00040a38067021a075c07c40678002051c0948ab11aee0974643824b015a364c14382e1080a022c1688d89016211cc06e87770f421eb403381b783a62f12094c001025230a461b8b15021a075c1fb41298002051c0c78129036e2ac45658a9f05fe0fdc56b84f1072a1a5c00d87350c5e12c48cc8e6b17f106de00081470252063c0868d6b1a3239b46bb835109e2321c1ca86971cbd063e7408cd6828f2d4c0868a2a82530004094814703ae2ac20a3c24b060a03941708e6d22c6057c8f88e5f0c86158c6de8681077e0aa412c81ce825303e40868013881635aa000c001084200040c78d4f028e004c6ee84db1c4a13cc175919b0252447c1288d04831f00041ee8001171a24f400081470026377426d81290002051c71282eb18a20b3c6828283061e000414180131bba0b84202808b028e38940c78c510f8e1f2488f87a10f5a217409d80a51c321cfc71186c3029a07fc8b14147831e00040098ddd028e353c2108dfb09e202b471183070746386427d80530e6a18b468241478002084421040c9828e03242fb86030d0206dc206421185d200040098ddd031e02b47118c51059e0a3423f830e831f00040c78d4f18a232cc0098ddd0842136c108826d04f2341441a8e2283ff17a41588bf4831f0004210800118a232cc0ff818f1c4907fe0008c51196606340ff8e23051a084616380c483ff0f7c6fd405b88861f1a000c00114de0ab41088219042600041088a9f1516016c05281fe855b00040098aca8427000453782110002084a10cc2db1001084e35685788423000449e41b1861a0a8422c84b519f9069e5b4842f1925066610c8b3082ff0b6c17e8727073a459a0b5c2eb196d051e15680c906961a3c318840c825320d42bd4053825217dc30187e906ba1a0c029412989b63b2415687eb0d2218c4211411b89de106207cca7504ba2b5a079cba304ba2f92056c30717d602b40dd82b701e606dc0cc802681e719ec8c140ad8a5e18c429140ab9cfe331a053c3050d7a17644a391f106721c9a036c5f70c06064a000c00101e600041708013186e040c58a8405011601b462484fb0f02029c60d8277015e1d5c230874918a6175c35d816b0801029e00082e1002630dc0818b15080a022c036824b189101b617480eb223e1f1c0228c530bae024c6074045851a21ba000c013008a02ac08183c109be040c741817f0f8e447c00087e323362522000c4df05c2040c741817f0f921f1c88f84050fc603e407b80a5015a029c10881b100d20002033c72d024e051a000c08b22c6057c2f4866d00022c340f7813f043a455a000c2830f5a0b3c283820b034e046c094806700021dac036421184ba1d0c6ff41b18e8632da0bfc0930af61d0c41a8d08815701140098c30808b0b3c1708103008a0eec1098405011602ac5a18277061e1f243d682110bae057c2e78b3081570b8410984050116040c02283bb059e02ac28f85d702be0864336850703d631d412e8d3a8157084c167804505ba0f64055874902fe341a055c30709f602ac0d8873887b31d2411c42dd82060eec16e85d709950b761868459061e1f1c88f84a48427040c02283bb059e004c5b48d3104ee0c3c3e3911f233613c46e140458426011412582e1080a022c1828103059e084428f85d71a521af42ec8b2122c647c45f58b310c7a19b433d82e7073a0b72108c10307b101161708213080a022c1828103059e0ba4108851f0bae34a435e84890bb2458c8f882190c7a19b433d804505bb477c11dc50703d209a2108c24b0421073616481cd04d108e665a825d1bf90866633825d19e108461708213080a0c143a484ab22c6057c68385f70c061a0c108821d032610341ce82608427004c3a48e6d23e2)) (q (ReplayFast.packedGroup 6 0x2ec08cc74915e102ee40f808b008a11ac2bd40a187fa33c2023cdf3023632ac70c83a91ba90006000804705b615c400081e50142011c05d85d714b902ee0508c2918a60004023845518a6049409980b9234a306c624845b1629028600081e50142011c2eb8acb0142046402385d7156209dc16780010142011c16d8d290bae2b8405d82f1106a12c425980990bf617cc344812915d219fc107811d0b661c4c388829d08c2123c5218abf00c20cac18787cd0f96187c3bc80df014a117c1a3818b071904a613b82cf05e213b435280b304a61a8208cc001008e175c21b8a9e817700040508047057a175c57a40ab88e6130a050c00103ca028405580668173049405c40ab8156028408181508157011c05080010156040c57a80b985b646840998629017502ae02380010206049457a40a1814202ac0948c868157028405c8d191b262d4c0558d950d3a09d46bb40ab808e000409991a51b1236041af8d7700ee02aa05cc0a116a6364c5588047047a360426f80e5000204946ca81ef05b603e46c48119190e0c0435c832d24e2065c05c82690da208c205cc0b9027d04660008047024a04f46ca40f985ee1a6c2df40a1808e000408c80a102a2469457a81330725028608c8459014203e422783bb059e1cfc6a883590c9503e6023800103b232d45908cb718ea04cc8d28cab01da328a050c0a108b2011c00091a502be1a4434180f9105e10e41dd80c50f8e447c3fa84a5171e2d0c5ba8b7d170a13ac34f86a08233051c000811903b21f1208cc001008e049408c41478002011c09280a101f3389c5c8828d01f1047e2ff800f0ae20d2c15a86290e66161c32d411983b232da077c5ff10e615c4024d1ff056a0122055c1d9190d028639f8147171d02162ff8873009315541e280490e69011e00081e5010a29740428a8b008e0214558404781420214023800101de02ac18c8513153e2ba457a86a50a2102ae0008047010a2a7c0f582831a9a02ac16880c50f921eb421a820481df0a840778a9f03b207ac14182e515e629d406287c70bb60824574845d001e49341c785fb06b903be141809f1a9a39d473c8a9f064e02ae0ec8a7481430454042c04700020464458811f02be478c33680851852303c60d8c37188a0b3414181eb011a133410387ab0f66447c34c8e3f1892040c2438b150c963152042c00103b2040c0008119023e011c0428cd7198e319c5988277018a02bc3e3911f015621742438d08810b046400091630be6478c0af803905c2137c072804702d60c2c0778035010a0b241a680a082d7057c08f91630be6158c02f84870c520cdc21c81e3053e19d48219049206e3edc09383cf17c9046608c812983b2000208cc119008e00040818c531836303c6148b1501c61cfc1398c5503620d843c08c4508fa25ca08cc0010206076408c8129008e335c5d58c671a0e2cc41d782cf051605ac3e341198252011c0c88119031e364c65a8b8f1aa2038c101418f808e063a0c8c00102be04a402382a108b200e4170800f0ae2458c466865503220d8421c80bf0e0e40dc82381270dee2fda0c8c2e109be47fc1a0802b066e140424d84390742197c822418f8e7e34644938b52808f00040f2804683172b2c56b83db157d05ae88f834f19e1011e00081d9008e05ac5584105801e041412a416b808e30a46438001064236540818b53027b00646bb405b9ffa1c348004047808e29740c78047031604a402d8a8b00020c7c09e8093018a05aa09ec5f100021f243d681070322136c2ff8ee90e423534336820b078a049c3e0832917de04f420b41918f921e84521812703222e842f488f7031a29d20c8c1270f921eb43d085f1013e353453a8acb056206340d183b5076e14e480e418f822a011e0c581290206011c02dc28905062eaa023c001063e3a0c0af866d22c617a48f1811f11620b8426f80472492063c6078c03162a016c049418f859e0c3c3e487cb0f421eb408387790682071440f808b031e0ac467c905d19c5063e5ed8bef179e11ec3be404780020c7c8f1815f0cda3a0c08f86c10b6622c41a080390e2e11840238c0317362c543798077187d011e167830f0f921f2c3d68779103e022c06e80a504ca06e41cd8fe119c6011c5e7418b831605440c7818b02520a9c311800115ea0c0c92684ff0666233c579824b001e041412a849b0c7e26ac1cf865f21ae433c1b490ca831f04540c5c00102be04a4190810302323a0c311881f0fa6022c33682cf0e7e0c3c8998d07008e2fda08cc623196e315408c8b9082a31cfc5794147803237f2094c1e3000104666ca80f983e237fa010c2f52359000601080011b22043457840f388de41ba047c8350f2d0086010810900420004033c10315610086010800101f1008603381d7011e008407985d714550086010808f17222c843098067166203cc7248b7d011a18e4086809f062e078480b8285160d03ce04780210edd023e03381d7011e008408c806702a2175c57a8a9f0c961e1c3d28a7512660784521408f80ce075c0948067021a00840f08317011e3924079411980ce075c033811903de0a440a38129021a1cec579414785aa07842b94129804204a208cc06703ae046403380210252054472481e1052e03ce04f81990c72051c0798d4d050a405a0a8c021011e04a20a3c6131a4904a665b825d1bfd) (ReplayFast.packedGroup 6 0x140c8d2849b1c16057c05f81e702c202c482b881f1f2e088403a83ad07660d0482640759f763e5c7949057207601d41ea818106c600ec82641bd805a03020d9c5d7034b1abc3a6874716ad045e0d281e5022d069608b81dd008a044408b81a5036604340dbcaeb14b6097456a41b3836600b45b341b3970e3b5c31041b180ee2b620d2c11703ca069204ac4e9069e0f8404a41a5808204340d28ed70259069628b8040832f065c30e86151729065e5bd861316ed045e0d2802d008a065c0d281b1022e06cc15e87451bb506ce00e8d68822f069401681b1034a045a0d8c1a5008106be0c69176834f132412641a58c1e065e050819683470d3c6bc4197822201140cb84c503331d343a38d8c832f4694303824b032e1abc17981a30e96384c6aa8af709d20b6c020840508f202bc13b8198834746946c18d97099211dc0d184e90fee01944f241a38c0e0b6c26d8081231217dc3fb87c307f616d43df419981161bc20cbc74d0e8e2d5c0cb883d0181065e0408c2d032b09746bd419196aa0f945a6418b860a18dc399416b8e823232088c11102d60644635818b008a2c647248c631dce31a43a08c6d1ec2319407a8c608223062c186816b008a007462f40f587f202c423c84c909d2038c1f285090982209441382af223e1fd4228811101e906460c5816b0e8e31a40c7cee70459062e0b58c5d0e9a1d143a58c6918da31ac0b6c31b02e905ae050816b03ca0434203416b82a208ac0de41518c1e05d2022c1090089051e0168cea808b029c022810314fd050e66c874119b9050666d874719b104de2be8741026d04f666e873d19b504d63a08a908263123c41940a7814e040c10c807882532bdc0f9812381661a7c21f411b83f2179417c41198f222f22088c3d108cd03ee30e868a817718546be40a785b6042405380bb00f903760a081c081a71d34623404581a6037402281030e9a2a34042d1a1249a1634184800f0109037603e80450e9a1d1468688b11521011606e810300f203ec02282db061a02ea07dc10300f20c3407d82db017503ee05c82db0d121c8c8d08801022102e615e80b881cf0b3c3ed40dd861a0374053860681bb0b6c2b880d380f2208403e40bb900215c430340b589922b92055c6b70cf9029e76b807c81431a2441a815f09b601e2048c6cd0d8e0244044409d85e6422a04cc16d1f7d023e0f58143049e02d441c4089878a45a419d83a4806b019c01a4083856e1f7a033c06706fe0752033c379070a0e1c7af404f830e0a9a023cf711d4e0dcc7b240359dc63dba008c3f31dbd00060008081002100c6018803501ae036478f4035a062034c7bd4031a1b6405c06a8f568027020c8e44011802204240008013006217bc0088045020600d455840458bde039a018c00103be004c000801101ce1e5a008c00103ba00040e88013000200c4008403594de2bc2018c68902be17bc0274011822a011400886350002137c3f88047103e00440af803522c600c4009815f0002458c2fc806f0cda207c04584df0fe246941a080e50ea6019c17180dd0de21ddc25084a709e2041c20a8dea80cf11840e2865e808b076c00040318002180400880af0061004600081d103ba004c0f7800105be01140988689052a089c43181350a9e02640af87fb013a17e400881210e26484c1324045808a0454009800109be077c0474045808a045202ac4b7097a0e9c32040458026049400082df103e076c311808b00aa0114023c5ad16a501160948047008a36ac1798c86802700040ee8012806331d40188b42809f2b2c5788a7514560ff456b40138002074400081df002500ae75081ae8027004c6438d6b15623644081840316a5004e000801319d2077c6338d051516040c0508b30802700040ef8013005600040278a2b00ce046c07d406785be0c2427f924d0a7e0654044404f908e004e1668013075e040c40f808b02be19b40278b4303d6141a027c04f18ea326c46984f11d2e1eaa027c283059a00c40f588d3015e1eac28c81b28063353c69883fd1a7500ae141801300020a84015859d0fe2135c027845d15e500ae00982a10506000401580310af616b43cc84d7009f000404f8d4d022a013c24d901301561742018c8470057040c05d8001103e022c26f810300260a8414182df0056029c2bd916302be17e420f842500621a04094804500ce13ec1c840a78c0a1a3c16c4067817e10e46a38233195500ae8b180010026040c40f863d228e1e5404584df05420a0c16f857b02be47fc01592110e6214042708439008e45143ab84332095004e00081df0026019c00980a70232046e3a18af08233040c3a18b8c8027004c05382f70e8634146598dfb0aea0d3a05dc13d171d029e05d80a7023236543568b528233000416f80fb1a521ab424485d916fa2da45988b21170a19b426682e71c7e0d0c40640fb9722040c57a40a78176000416f80a71b2a321c66b8d6b1a5212242ec82f31b02362408d8d770cda133405880771c7e16f407d40a78232122415d86bd23e60004053881e823332dc7128dff07fa3782053c08b05be34a418286bd091217643f782fb0c7a47c4023866d241a164476e80a704d21e0c13581e90f5a3e147238e58817702ec08c806780ce2d4a08cc0bb024602ec08c813d820616a205dc0bb0027004c6c840bb817604a62408dde8177)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc2043c2d500f202cc04091890bd204a42638087147d04a650a82b3142d046e084800d803a046c3a687470e8200f45348ab5156e29fc236807901022944555825d143e1ab4926800d15261a5c55680b305da146c35887e08237016c00e811b0e8a1d2c01e8af714ee2be454682e7059a0a0c049888f0f8e28b42ed86ad249a07cc34b8c388237016c00e8ab281e33e0c60840e98e9a29dc56c8a2d0aa60b5c04080e59f06297a060cd7d07fa097443080810d65023e12e8d12810f09bc043405b83ca016a043c2f3011d017e50b81271429016e00e805b0c1e01e202dc05f003a021c3a28577003a0394043874500be0074236809f15222b9c141808d00f2136c04085ff14c6078c39081690382016a043c05f003a03a406080790bfe021c22b8d6081d3007406080e59dd201e2060c01d0fae077c03c84db0ae217fc165872103c619b453f8aad1472015471f8065050a4232043c08707c2179a043c4d70fe2078c09e8627010e049c0288139230a1494293834a810f2f2c39e8bc880cb0234556405f803a140c03c8085022901565288a7f024e28e200ec10d0039007e5d88741175900760e6815f0cda0b8400e84e30a0600f400f81b300fa34a4081840508da1044045818f01621bc402a82090506082a02ac4c901e1007e410801d007a07348b1815f05c2137c218850300aa10142fb801f034a45cc23680b101820c140368735031612ec8ff84270785007e1708055080a022c00e803d039a10c400f874d00b20194043846d00bd019623682771f090166410805923c60b84202808b007a057c336879d1666017c166850703d6021a00fd1e305c210140458081104200f40af866d09c610c4281801f00ca017c064c06b0191017e41082e1080a478c31e91df22c617dc0af856300be19ec0408039075a137c18291f101d2490c1f8839d22ca09940c0829924923a64094406b81ca33440358d1281cb03940358c0704ba3362072c08704ba3052032cb4f0322086a02ac821003a00f40e6916302be158c33682e109be10c40de91e30cf601543a68059028e039416680651cda0bf41ce8235011618f40c991df010e046c13281e904d612b2032c82101ca00f40a3815f0cda47c40438f35032501560e681bd00ca015441081cd02be19b426f801d09c610c428191e31ac6007c2848825223e07e48f88e6d046a022c10d8d83169e359c1fe8c8283f300b43238b4b013a31fa0e6c8b102e9064e469861b049d03960168b6a819304440358c6e80ab00b46b2401d8862043408181f905c2076400e874d0e96032404080ad080a01540d2882d01161ff468540c983b2043410681bc803b07e40ec916302be158c17083070206043407284310a06007404080ad080a17dc02a81a508da45cc05880c10192064c20686950c7a1cd4332920d0399030605f85350542411200ec1d902060434106801d018108360ec916302be158c170830701ca175c3c583d70cf60ef47368e5f23e23a8c40f42098f4e360a0fcc209041a01f408688b1028707e40a1420d83f6082403e846d0206043427184310a060b84458808102be458c40f841103661acc33686870d0a17dc04581bb05a218f403591df033e0c04090815304ca09a413581e913e220720cfc19f1a35082603e805d0412082e45880d28413040c086828300fa11b427188b1103e104404586fe840f05a4531413f827e35e41f08d5e817703ec05d42058dea32341768d1e8407323403b8d7c83ff0ff4555412388e6048a0fcced70c0d03ce27580f2838b0b9c14541a79dd2069a0d7c2ed035d019e23080668383077c730401d875a00720d9c6070f2d063e174818e807b07ec01e411783f6045a016c3ad0059026e0b0809a834f124c1984027804e09120d1c2d500162fac8c485f70b6e04c20c7c2f705e632320b4ca91024e29220a8c1a3191104fe1f683e51ab5046e1828268814f190c3bf40a1843e0832034c11b1b0501760b4815100ab028402e81fb007a0b6c03e806903de0c1c02a92710d9201e2034c05d00fa01040fd803d00f21b24736884c80bb136c16d87250d0646242fb83fb009a029c0fd803d0a06063c303811500a618c4034840d1cbe20fc09f80bf00b9063e0fd81d7007904a61b387e5025101362928527009906061e283f1073505fe17781a682d307ec0e8803c82930dc488041299e523eec1ea8f96823735cc3088d86804f16e42e08026820314a429286da807b028401e407582023ca201ec11700ea10c4022803d05a646940c7811b00fa136c8c480810bee0fec08688651b8a16540a4411ba34a046c03c831110cd00f60228117022201d40c7803d016b0434096403d8862140c8d2849b017e00f411691a505e603ac3c2875b08da138c26d8bf9021a05a425180b50e8e04a20b4c66d08da0bcc0758783020e0c5c17f80b1208a07847dd86d51e5201dc81e81691c622f8201ec17f007a3b9c08d84ae807b05fc8d28ee7007a12ba0bfc175005a1ed201ec4310a06126c2368ee709b6020427c84bb062e0bfc0f086d5078600f40b18b0b0e8e2c2208dc2ff05a6136c02a9199023601b400d407582a201d40228503022a137c0408835037901d60228503022a137c41a8607008a140c08a82db022e044402280e509be175c0d9815f22c61a443418075060a202c2f0881f081a08740bf40758862) (ReplayFast.packedGroup 6 0x7c09b810d00f213e427d8026803f006c0f0801e804f33fc3a38d00803f002c00d801d016a0074005801b021a241c00d800b003a1bbc16a81fb004e077472681d705fe007c36a8170804f07ec005801d0546006c00580b5003f006c125810d00160034331400b8036078402c801b0072010401d801d004e00340ee81d7022e0114088801f05aa392400584db03463934392803d00d61c24379863900b601dc0948197039101ae35f87170b16058a02dccf70e8233ca02cc317003500f621687410dbd00ee00d810905aa00e402084db0e4a002c35f81fb01022fac09c810d1c92007401381d7062e00ec01e87090de607ec072874114ee06c4516403d8e2e162c0b7403b948a1d045244039804e006c006801d021a12fa013c01b001a3d84013810d003a04240568081005b29cc0db8a28804f08b400d401d83ca006e281801b004e06cc00e87450e9600b44588afa805b00743a28027003600343a580411c410076013801b0a0606cc00e88b110d5009e00d800d004e00b43a6874b1c3a00e401d8059007900ee01680270e9a006c3f98027003600b43a6800d0e96387412586a704da07ac01c80810f860b3c08182e102be0694202866d09d238dc8cd402d8036009c006802d007600e40a0805980a6045a01dc01b004e199c01c801b004e02040fd800d005a092c27d810305c2458c0d284050c0617dc274808b028a0d742158401060e118406440398036009c0de402d8332362a013c01b001a00b43a580270072183c2b880850102340459a82b519ea304c401914f0b6a044201cc04100763402013c01b03f6003c0138174805b006c0068039001e0164099802c80b3335401dc1d9022d00e600d800d03f6003c016c087004f047c077401d801a021a00dc05b003a00b400d805d01a5006e016801d0e8a1d3402d80270036380a013c01d00b600b43a6806c8037139400e805b005a0a0c01380810d660b343a2874d0036040c170815f080a104469481bb0cda022c1748e1508121afc37884c7014a355c0f88cbb0602054c11d402d803a1d3400d805b001a476c095849f022e182c0168111166633cc2a98ceb010203c2016c05b003a1d3400d849f004e04ac8e782b5037616142c8858f09b60204694860b001a476c08b86bb09f6122407481f3007209b4200848f249200ec0c481711fc22f42013c0410035007602d802d004e0072016c0270036016c00691db022e336466891cf056a34a4669849f1652122465f83e502fd009e016805b10ee00b4273805b00fa02043598beb03f6006c08182e102be458c01c8405082234a40dd85e90bee022c10484c908f2131c0cf8059004e1d046be83e50a12209c3d087ad0e5a074c5e5402782a61afc33d84e71b320bdc01380a510760534386870b1d322f1a013c6dd0de213041358285027e009c09840598c72063c02c8d99191235e40a880fb031a025403b87871abe1e9406e885a80b31d04060816a805b07ec00d805b23b604ac244849f09f61aec8e782b51a52010404081bb09fa16442c78585005a287c54984c7155900b626d8039080a10040458461249206240b88b9f00d62bfa00dc05b001a00b400d874d19fe175c575402d801a016c268801b0e9a00b414d80ad195a37d417380930f8e447c1a7805915d5006e006805b09a2362c00d80ad01023214613818d155e35d40568c8510421edc5a8401b801a006a043c0410035016e0ec816d00b6010408a8745010e22c453d408782da003408b81150e8a021c5488087022a0b9c3a2800d022e016c02081df02da0c642b8887303c6418c07a80b701261f1c88f841a822b016c08d80410a06021c2b8887303c6045405bc2b70d8602dc33b80830e1a072a08dc05b0082046c4588a688237003408b808714fe021c096816d040a003408b805b0082077c18c857110e60b2c0f1866d20c603d438d811b1672305400c8d12825b021c0b68205001a045c02d804103be011418c857110e6027c16581e30cda418c14f80f50e36046c60a8bb300ca141208dc1eb0fae2ab4528806504e211e420740f5853e0392043c05b1162010202dc00d02da016c45883b9155d016e0b6807c803700b46b4400d801a075c00d401d828601f200dc01d0036016c3a6886c80b7006c02d801d00db2be43a28ab2807b33643a58d0a803700340eb801b00b60074355401b801a00740568078801b016c00e801b025a006c01e805b003a003409a8a8c801b007401e800d1c920b5400d806d0e82021c14b81e103ba3934072c09f15ce2924103808d093101b60068e490036016c00e81e10212138c57c8a7715c614cc5228a2d05ea023414280b10de1006e00e805b001a046c07a810905aa101c09e80790102462403683550036051c305874701c903d608d87ef0962016c8f88db90c161af400682970d5a00740ee803d05aa39240f091991c9a213c1ce924302e205a451f8a1501ea28f20b4c6ad14ee297c5168f8315b1046e01e805b003a046c0b48a8d0e8e2a3a0b4c11b001a016c00e8109080e01e40408355027a051c3a38818828f2bdc12e8a60827b28bc3a38a2c8237021c022800d007a016c00e8e49023504a659983e51659046e5468a1b150e03d45424087801a007408d808714ce392450c84c714e1021e08d800d003a39240f0808709c6287451b8a9b05e602c4231808d050a)) (q (ReplayFast.packedGroup 6 0x143c25c831d023a16cc0ec85fb0be60484017810f0c020afc0cd8269000e165c757839f0182003200bc249048602f41648017033500e65d882831795004600481d9000204b43ff87270cb61c2c008400980120002008c7090dfa0adc15a81848013195401c87ff0cae2e8400480870ed20e8408c80108073134c3ff868522c6195c5d080090a1e021c10086dd075600e418981e3013e011c296807e8013002432987090ffd002600486550ffd00260f18201010e125c34280590172134c32a87270b8a424408584970756182c0608139056a0adc3868493092e448c91a800902ae05c451e8a3300763e0c50a40b98b8a003203fc179212218fc09c810b00fe016c05c8f9107623e3a05cc3b7076a407202dcd591b3e337c5ad805b1b4101fe8129033200a40ac810807f03da3bca033c10f00190166342814a801b016407980bb144201640068ac304022a041668283111e021c55e402f89261352006c05901e603dc02c802f154e1d2456087f914d6041403380b9157a04cc540800d0216288205cc10500ce01640178aa70e922b04848803b051a1fe453580c50f8e176c88f869f049e0aac51080b91501041602c802f154e1d2456086dd0496041424e89b281ef1cfc56240f382262a9a05dc10b00b1019e033810f1529011e02380f3017603dc7b34131885202c40598b3e81cb03940df8d2e825b134c000412b87fe07dc05e41298056079a08dc5c3072e1c5c3b985928233170c2c7839e80cb019453f40d986263a8424a40d18232034481b80cf1e5d034606880d91e41046681d9071019a3cda08bc6030a7904560878ab482231cec5ac408190360a341008bdc8057000408a80810216043c0ed81d1005628ec5198a1507fa28f2015c2df0002134c08581dd0b5e06a408a8081021e077c0ed811709ea16c4287848d0916174c01581190e922b3c5728ac300c2168c088411995522ad45568aa70b42201a08bc001022a0204085810f03a2077408b8119023629a40ff8aa882370774000810f0216020408a8117023207443a48acf14f20ff456d4119943e1d24517411785be000426987250cda042c0ee81150102043c0e88201227a045c50f8a23143228a450d8a2705ce0a0404684cd0dd61f2208bc11714d22aa453f8aaf155a0bcc71a4117822e2b2453983fd15a9045e14482e901d613bc4478787059a1d745328a8307d62a1208ac0810002042c08781df03b6077426982df145a291455982890b5e06a408a80b515d6080444782cd00790456522804509ea16c42878ae3091a122c57b8ac10ba600ac03085a502230cac7af410da1ba43441da8fa4821318e4018410385120a3c6cb40fb817e1fb4036409981323c247ea81651f95026604c8f0102ce3bfa04cc173013103de079836f1eed002e02183cd106e002a07ac0511db2394c7a040f3808e02ec1c2836d1ed102ee1c483870291011e0238ea707160dd487d400b86e2002a00fc0bb003e3662078c0d70231030606087030ea20f22077c289051e09ec68e40e9a186434c1d98fa681cb06fc0578b6681bb0374144827b1a2103765de82771769035e146828904ee2eea069d0d51f520ecc86340378e2a00dc38c40c98ada21c405b40c18e0603041be83651ed103067af837121c502ee00f80bb191902de8a5833f22461ca205acab315ee022c5754045808a043c566408b8dba01060008041011607cc05680b5021e28b205ac27301da00f408791a515c502b60878af681170104087808a81531c6c76e87850eb61de43c18107016213bc1fc846901521a842668413087a3e1406d86a306560cbc14491bc81172bdc516828d0e7e022c57c4095807a0234571408b860a099c165888e8083042c0818040810b134c370407d8216000203cc2010001016e2348084807700ec50b810b00b501d627982f70eb203da01dc03b00ea294201dc09514c6016c27b807914b200ec52f8749046e298201dc07914b2016c03e803b090a298452b808b14b5025639f874314c200ec52f4079812a298401d8a5f00f21d0c5314079812a298402d84f70fde01e45278a5b23b6292c006820114990036057800d0a420b1204ac2e90e7e298c04a8a5b08fa02b43a48a5e815b092c5278133149a295c278897281170ba402d80b11dba1e143ad873f14c6025452c849114a603cc34b869f0115025602d85bf01da1a5c045c0c3149d00ee03e807514a2016c24684970926296c5298a5914ae02c401d8edc80fb01d4528805b00fa2964267808b14c2152c52d80b11dba1e143dd82010a2a135452686970dda293a045c07514a2016c4d9873f14c501f602d890b00f9021e269854a80fb01d4528805b14b611a403e8201149a0216141808d1f0901f652d805b14c203e44d98a6280f3016c27b87ef149e0bbc76e911f0f8e08040498a4c8077462c01d40758226016a036c06d00ea036406b8f0e80db3c9482280d51fe101ae73e80c71d19002e1e6800a807b00f4546400b80160fba033c00b1a4d01760058b7c80b7002c52e405980162afa022c00b1bb901060058af0807b002c0878d04807713ac1fc8465069210f2000c00b000100e62ff8554806b00d4033803903aa0df4878403987123b1a00fc0fb003d009e9248264803f32243088c80803b28a400dca7315aa07c452d400d84da0b3442a400b801a006c005805d003a) (ReplayFast.packedGroup 6 0x2e42dd905e809300e405980410012000405580150056019402a8461092e01a40e980bf07f20bdc38d80b109de038c09d86f10f061e1408387790eb6036c21e80a5082e00ec53f804914d101a6230801500ca0bdc05884ef0de203c41fc801500ca02c4277813b0f0a1de43ad80db01d210f202ac00901660054032809f015600e4395800109a600ac03480ef03a63954078846900aa4002078ccd3050a2f02077c01500ca027c05f8469003e18e481840bf802a00ac6c18c25190609746b9406980820024059801500ca027c01c872b015601f405f80ef03a60a64809846900d20422077c0ab00720bdc0598009016213bc00a80f108d203bc66940f180ca1bc2077c00109a600ac72a80090166005401c872b1b062f04612812701de014205fc0b1086202fc7fb846919a60cd468a4039816610c40208009000202ac058807d002a00e40788543022602fc04f80651fe214ec4d940f1801202cc00a8ab6807301040558009016603c400a802b050a03f46cc803903a63234617825d1af903f613880150002150c54940f1802a29fa059c041001202ac01580f3111e09dc141803d0e8602cc000854314f902ce1418a908157010407e8009086201f400a8001145a287c50d8283022e28c42a18113017e287402e809f01e202cc23480ab1fed045e00a807d0e86287a07ec079008102ae29d8ff0806f00dc055829e819f1a1c0008113092600ac2e480fd0ab21c4414c80ce82270cf4000404180fa01040048a2e8223074c06a40418082024e00a811500010106015800102260ba476e911f0f8e024c02082cf0e86223c13b800915f62a3c551830500e9010600a80411b2d016e02d8749022101260fe8e3a801f183c08f857110e617fc00780488227043c01d410580da0412085cc27185a309460a8b0f173209f45ff41058aba172a036c5310a4a190c0364101a3fe482a074c02f008e2efa025cf53017a4302013c0e90096009a07dc277051a307a07bc0c500b23592079c2cf007503c602e808d1435037606e8f7c81572fac03c8ba11a52124c34385bb015617dc15b81170242173201bc007006d03be032809f0c9a19243279005200e1db4801403789261a1c0ae803681cb0f3c1e582c32316110206ecf71076a3be204ec18d013a45e401040d997d22e745d2801917f9017602e810f144d03560ca8c8a81a31cfc56d40cf82021c043ff86430c1214dc36d406386c6018a008c5a30021032e1c18010818b0f8c00840c18906004205ec37d002102ee1bd8010817311c400840ad86ee0042054c371002102961b5801081470d94008408987120042043c5a5002102162cf801080170dc40054081825a0fea03fc085000101d61c0800080e718ec3064071815a0002036c72703561c82033c58509a6157428584910b96194c390834b083a178a030c5471b1d016e5ab8743172d01661f4801080af040c5e3828d17f5012e1da8556808f0d240084035961e30b461780f9184900c607780f0805f01840084029873e011c008402781d23e841d88fa2802f0e6c0608010802b044c000401180ce0002006c117011100260878000800f001c00090910402042c04380bf001a044c0f1829f078e00540ac801700da00240084017802a00340038001078e080408981e3053e043c04f80330876069a004c0d1000e00040439091040200243c9806d0062039409883db079e1fb42e186f2802b00340038001078e080408981e3053e043c4d98087021602fc848811b034e027c3c9806d01f6039401a83db1ffe04c4068400d800e000410084d3001a492416a84d8801b001c0008493092e021c08580bf2122080426980170e4e15c439280d90e1207940ec81e3230a009c087801502e2085c060805b0a5a1fb40064027800208040e140158002078c0f2810b017e043c114801501ca03747f84017800e00042498497010e042c05f90910402002416582e105aa027c00b865b0bfe3a8438f81d903c61c4c8ce918502e2005406e8028802f000438486590ffd0056114800d0023004457e80b31609004605880af176d00363198ff4800f00442fd85f302420004269807d000e00342d987090e1e047439281f5056a09841318057025500360088001005e17fc00384971d421184097860103c6461404381e500fa134c18f81d9002a0294087800d0182009c1359249059600a40258a1f002e018403a8ab6809701c418780170f96018438e40299552288c4478ac8804f06e40b8801716062ef44028bd90102223a00bca15045228e45248a41015228fa006c001021e001c24b800c802b004400081e303b217ec2f9812109a6001c00a81b9005e17fc24b8ea10182019a00ac083004d001e008812f0c0200040f19185010e00bc26985fb0be6048411780090dba143c08784b9013e0c7408e85b3000e00141ab81551d5e166401a8fc70029001e00885fb0be6048400084d30a1e12e418e811d0b661c4438f800903b21c5c097802f021e027c25e860103c64614043807d045e1b7400b80290482001c05140298b320d6c1b18015802a00a48178f1d019e3fe2014c2291d3203540658f2a802b00541148e9901aa032c79081671e45005600a80291f66033c77e4029809600a47888f1302ce15340394029819e00a474c8f93033a402200acf0f1fde3e347fd80151f61001e000801109a6))) (q (q (ReplayFast.packedGroup 6 0x4e22590c88023000424680150c7e00440948161001e1d24000848b091a005431f801102520584004807d0026287a019c017089600cc063901f017a40a2019d059017a413a008c001091a18fc000848b03a6174c008800f0e920004245810f00fa00540098afe802300042458015021e00440628aab0e922b6a00fc73f15f1004601780111ee1004e000850d0b62003c042863f002a00ac39d801f0026031455540138016005400985d3030e15740e98fdd035a080c2c287be802700042d8800b00fa00547f390d10066092c15282a103a60b6c8a08013009a17dc057814520b2005c8fe80b6806700545e581d30405007e31f87d5020a01b400b915508ea23d407b90291ee2031c82c400f80fa0054015800f17922d5c61681e303a603546cb400f801e000403881e3021e291a007c00b00fa00ac0078b17173a074c602800901e626bc3e3911f003d003e000800f021e00d40198ada806b01f45174033859e002c4d784f103e21f1c88f919b1776074c63c400f8016003403e802b001e2fcc5c48c4d03a600a665781f11bed003e117863f001a01f4015800f0e86092c0198b9718b606343db8028803f0d3c620400f83a600da005c00d002a003c005801f006a074c02b803117e600de3a1824b17f900d6007800b003e09dc006807d002a00d45c48b93168e092c02d4035801e002c00f8277001a00ac01480350e8600cc12e8c4d01f6092c62d40359aaa387462b8cb9049600647144033995e31e41258743197900a66fb8e011a7e092c3a18e04804b043c576401f8016003c03e801500562f246cb8b57022230b2005c00f00fa0054015828d050e00d40e9800b165200f46038c5d04ba3342005c03503a60a34007800d00fa0054015800b16a2309c6c5851d1909002e01a81d3001e002c13f828d00270054637802b182a346c03e808f1671002e0078035004a004c18281d30c720a340e9801500260c1400f800109160ad40f7826b090a0324096802b005203340198475002e3aec0d6856f00da0eb401b90e51fc6002c8774037814a02f487f4033a0b602f482840299eea3d8c37480a31f0e11247b54025801e00d4009830503a60a3400a80290c72007c37d8f7b1fda3ebc0668043004a417c031825704b61d848598073222900a60608639003e3dec8848089017a02a488790f501fe4412009c1ef04d60004019829322ce043c16d8453089a00a40c18ebb044a088c2ea869300260e62019c1ef04d600040a7817702fa0b6c112822300de1ba437c91410bee178401980a104be3b547758e43091602942248eda806b0a34007826b001a00540948031064a2f0c18081ef006a1b3c3158848806b0054007828d00ae1cec5e5400f801a00540f18031001e2f0c12580219796078c00a802b173207645cf807d15fe00645df400f802a078c01881d9001a01f4015828d16162fcc12580d8801b00040878039001a008403e80370069003601c803700fa28bc0208039001a0004015802101e600dc0ec81e300fa134c007803b1432288c0e2818d0f8e1f243fa87a1008e286c72a805f11ee039c1da8050808f01f451284eb001a4694092805d143a0fe40914041807200340f1807d142900e601b8021001a07640f1802b001203cc447828d06a6035c144812501b100de003800c806b28bc39f8a30804300dc058800d006a21743c387a5004100d60048035000200544d98ab6806b00e401b800d03b2078c03e80150056000401a8009008e30bc6128bff0082308a023cab709ee011c6418bc11ae639c403b8f830f0e182c3d28315035e3452023ca691556010603b8e710f0a1d6c3c387a505e6118405884ef08620fe42df843d0d2e011c19180c3092e182c8f2810a806b00dc058885d0f0e1e940068021804200dc058872b007200340ec807d002a00ac36e80f9006a320c04e8d72807300dc058800d03c6000400a804108e6012442e87850ef2002402a84910071015602086dd002a00340f18049006e46941538325001213bc34d82f7016221743c488790dce11cc86780e515550126000810f00821b74000803709de00340ec81e3002a0124248805509ee01640758e7123360b8c47d8c6f1d2a36fc39b802f0f1a024432b80dd18fd016600680010922010423980370162078c00a87850ef200e651c828f0071015623980b1031e2f2c11f828f005e1d62024c001099e005428784f7156d010600680070125008600381d9002a00ac6458c2d031a00846bd4037800201f400a810f143d003600a803700fa00340048a1e806f00dc3a4808a801b002401b802b0082002400a8049156e005401b8009001a2a4c13980ed14fe4694556400d802a00dc0048001060a030c03a8697001a019405884ef08e629fc5568287012e4582006c00101861b343638015006e0154182807509ee0c54058800914fe0a1c00082c10dba01f400a89b3001a12440338aa9010a016482c86d921a1015600480370dba10c400a80b48093002401b86dd0862005439d80b480830a34079888e807300bc06f4037808201e405580b1008210c400a802b0002002405980390e5601242498d290d0e2e8415a82b900aa00dc321914d0b76073c0e38aab156618447de905b079a415201bc1d3002a00dc00040558002010402484930d0e00e439580b30862002405580b1002a04a400f8639019e) (ReplayFast.packedGroup 5 0x1f40028a2905d2004c575802b01e6000c0008a4105120c3c3e58779002a125c2d3401588c21274017807910be0382009c00700fa00140068a290022001400681d90056003c00d4011801a001400a8aae80070014006801500122abc0088007000226cc002800d0012000c57540118002001400680250002043c0068005001600440ec80130e922baa009c1d9000a003400a80011b1626cc0304011800a003403e801500560004087801d155d002e147800a801f0a2400540058002242c0088001091a005400780050206002a002c00f000a0044000848d002a004c087801702522acc57b8053003d005e00081d300fa003c00a8011021e00ac56c8ab3007628b40f88a7680270004087800f0022000424684850916005404f8095002605840e980170542013c0bd824b0c72006401083e7205900860448f131dfa1d9c78f4019a052402c7da8f9500f640d200bd0111e2a02f40548089201a403c07f9014802700542e982a7202a40440448f14801f0004002848d090a122c0078013002e00bc0f180090056398400a82a71e5e3bd401d81a10bfe3d5200bc1e30012027c00a82a70452404478a808910e6040480a40138c1e0012007c1d903c601f400a802b001600c4144828f049630b45ab8c8b1af600646cd40058002123400a800500160a241478114800b00040158027001e134c321848b091a029c00a8013000a121400b84490896008415382a11b7a05ec041913a8043005c225807f010208742ef8445004601ac0448032801f009c009800500220004246848b002a00ac0f181d90caa196415282a7049604b40878017036a112422581b9010611142ef8725010200fc2b7800f005e026407a8035079e00840438ada80433d7c77c83b30042359201acf7f1ec63bec04382468043034456e400f83c6003c010873f149100860f180150041009e0098005000212340138187002e112c224817b002a00d48a082a0806b134c0418726804f00540009141054d004e000848b090a14343ea40058022000424684850916009c1a282150fba0cfc1898ea1000a14942b48035021a00dc7a78793015a004a01bc0891dea0ed47aa4035808a078c0ec815b0136003c5eb8ba9011a19bc80c40278022009c02281e30002122c087850d006a00dc7a7802f147500de00880450cae078c000848d091600dc05e80a31e9a16242ae81ac806f3d2c7ed90c5005e137201ac039006e02f405d8f52804f0004246848b0056009c01a8659014d00d6000848d0916005c22480d3006a00e685e8f4f0196434201ac035001e1b9402540379e960224860403582c200bc7a580bb07623d4c7aa86590ba5)) (q (ReplayFast.packedGroup 2 0x1d0c0014011801a0014001802b0022003c141807918190046001802b000a003403e8b13001203cc4d787c7223e00440ec8c01069e30f2008c02b00060014006800118960044006802b000a312c2e380028023044c3a48c4c8007002400840018002043c0158005001a01f4009800303a600b2001c011001a) (q (ReplayFast.packedGroup 1 0xc03e8005001a00040ec8011001e00a45c44001802a000c00080130226003400280090b4d004e0098015801a00140048aea80270034002800915de) (ReplayFast.packedGroup 0 0x15807d001a001400180090002076400386dd00160072003c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30759 : (runProg 6 (evenMask 217) (s30759,get4 s30759 0) p30759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  intro h12 h14 h64 h72 h80 h88 h103 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30759 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7208,(R u1 Z11 1)⟩,⟨Z1322,Z4708,Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z5425,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2775 126),(R Z5832 u103 103),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u14 14),Z7527,(R u1 Z408 1)⟩,⟨Z1424,(R Z5117 u14 14),Z1424,Z1424⟩,⟨(R u12 Z2261 12),(R Z5534 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z2978 126),Z6210,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z776 u71 71),Z4294,Z7776,(R Z776 u71 71)⟩,⟨(R u93 Z1590 93),Z5198,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2433 u103 103),Z5640,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3082,(R (R Z6735 u68 68) u71 71),Z3082,Z3082⟩⟩,⟨⟨(R u88 Z1026 88),Z4550,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1833,Z5295,Z1833,Z1833⟩,⟨(R u49 Z2590 49),Z5733,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3460,(R Z6874 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,Z7252,(R u65 Z34 65)⟩,⟨Z1353,(R Z5063 u14 14),Z1353,Z1353⟩,⟨Z2176,Z5455,Z2176,Z2176⟩,⟨Z2810,Z5861,Z2810,Z2810⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4159 u14 14) u103 103),Z7581,(R Z509 u76 76)⟩,⟨(R Z1462 u76 76),(R Z5134 u14 14),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2297 45),(R Z5565 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3015,Z6366,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2502 49),Z5663,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z6765 u68 68),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨Z1114,Z4587,Z1114,Z1114⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5332 u103 103),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2646,Z5755,Z2646,Z2646⟩,⟨Z3528,(R Z6982 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3797,Z7344,Z88⟩,⟨Z1388,(R Z5082 u14 14),Z1388,Z1388⟩,⟨Z2214,(R Z5485 u103 103),Z2214,Z2214⟩,⟨Z2841,(R Z6002 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),(R Z4187 u14 14),Z7691,(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5153 u14 14),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z5589,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z6502 u104 104),Z3034,Z3034⟩⟩,⟨⟨Z936,Z4456,Z936,Z936⟩,⟨Z1761,Z5251,Z1761,Z1761⟩,⟨(R u113 Z2520 113),(R Z5686 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u64 Z3272 64),(R (R Z6810 u68 68) u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1174,(R Z4631 u103 103),Z1174,Z1174⟩,⟨(R Z1971 u104 104),Z5366,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2670,(R Z5789 u103 103),Z2670,Z2670⟩,⟨Z3591,(R Z7084 u71 71),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3850,Z7490,(R u12 Z161 12)⟩,⟨Z1408,(R Z5099 u14 14),Z1408,Z1408⟩,⟨Z2242,(R Z5513 u103 103),Z2242,Z2242⟩,⟨(R u113 Z2921 113),(R Z6126 u71 71),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4232,Z7734,(R (R u12 Z591 12) u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5173 u14 14),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2382,(R Z5609 u103 103),Z2382,Z2382⟩,⟨Z3054,(R Z6614 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z989,(R Z4522 u103 103),Z989,Z989⟩,⟨(R Z1817 u103 103),Z5271,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z5714,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3351,(R Z6843 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z4674,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2035,(R Z5390 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2714 113),Z5810,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3644,(R Z7122 u71 71),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,Z7220,(R u65 Z21 65)⟩,⟨Z1332,Z4718,Z1332,Z1332⟩,⟨Z2150,Z5434,Z2150,Z2150⟩,⟨Z2783,Z5839,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),(R Z4135 u14 14),(R Z7540 u104 104),(R u65 Z446 65)⟩,⟨(R u12 Z1430 12),(R Z5121 u14 14),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2271,Z5538,Z2271,Z2271⟩,⟨(R u126 Z2985 126),Z6251,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4302,(R Z7799 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1595 93),Z5204,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2457 u16 16),Z5646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3092,(R (R Z6742 u68 68) u71 71),Z3092,Z3092⟩⟩,⟨⟨(R Z1039 u68 68),Z4556,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1837,Z5300,Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z5738,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3465,(R (R Z6887 u70 70) u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R Z7266 u104 104),(R u1 Z38 1)⟩,⟨Z1357,(R Z5067 u14 14),Z1357,Z1357⟩,⟨Z2183,Z5459,Z2183,Z2183⟩,⟨Z2818,Z5870,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z515 12),(R Z4166 u14 14),Z7590,(R u12 Z515 12)⟩,⟨(R u29 Z1469 29),(R Z5139 u14 14),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z5571,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3021,Z6386,Z3021,Z3021⟩⟩,⟨⟨Z900,(R Z4390 u103 103),Z900,Z900⟩,⟨Z1712,Z5236,Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z5669,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z6772 u68 68),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u88 Z1125 88),Z4599,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1917 109),Z5343,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2650,(R Z5761 u103 103),Z2650,Z2650⟩,⟨Z3543,(R Z6990 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,Z7349,(R u1 Z92 1)⟩,⟨Z1392,(R Z5087 u14 14),Z1392,Z1392⟩,⟨Z2223,Z5494,Z2223,Z2223⟩,⟨(R u64 Z2848 64),(R Z6022 u68 68),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4198,(R Z7697 u104 104),(R u12 Z568 12)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5159 u14 14),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z5594,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3041,Z6518,Z3041,Z3041⟩⟩,⟨⟨Z960,Z4490,Z960,Z960⟩,⟨Z1770,Z5258,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z5694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u64 Z3282 64),(R Z6814 u68 68),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u88 Z1181 88),(R Z4639 u103 103),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5370,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2674,(R Z5795 u103 103),Z2674,Z2674⟩,⟨Z3615,(R Z7088 u71 71),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3856,Z7496,(R (R Z244 u70 70) u71 71)⟩,⟨Z1412,(R Z5104 u14 14),Z1412,Z1412⟩,⟨(R u12 Z2246 12),Z5517,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u113 Z2934 113),(R Z6146 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4238,(R Z7741 u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5178 u14 14),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z5620,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3059 64),Z6658,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z997,Z4528,Z997,Z997⟩,⟨Z1821,Z5280,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z5719,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3359,(R Z6850 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z1254,Z4679,Z1254,Z1254⟩,⟨Z2042,(R Z5394 u103 103),Z2042,Z2042⟩,⟨Z2734,(R Z5817 u103 103),Z2734,Z2734⟩,⟨Z3656,(R (R Z7148 u71 71) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R Z7240 u104 104),(R u65 Z25 65)⟩,⟨Z1343,Z4727,Z1343,Z1343⟩,⟨Z2157,Z5439,Z2157,Z2157⟩,⟨Z2795,Z5844,Z2795,Z2795⟩⟩,⟨⟨Z492,(R Z4143 u14 14),(R Z7544 u104 104),Z492⟩,⟨Z1440,(R Z5126 u14 14),Z1440,Z1440⟩,⟨Z2279,Z5552,Z2279,Z2279⟩,⟨(R u126 Z2990 126),Z6266,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u80 Z819 80),Z4326,Z7823,(R u80 Z819 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5213,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2490 49),Z5654,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3099 u128 128),(R Z6750 u68 68),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4566,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z5743,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R Z6909 u70 70) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,Z7274,(R u1 Z42 1)⟩,⟨Z1362,(R Z5072 u14 14),Z1362,Z1362⟩,⟨Z2189,(R Z5465 u103 103),Z2189,Z2189⟩,⟨Z2831,(R Z5962 u68 68),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z519 12),(R Z4172 u14 14),Z7612,(R u12 Z519 12)⟩,⟨(R u29 Z1477 29),(R Z5143 u14 14),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),Z5576,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3025,(R Z6418 u104 104),Z3025,Z3025⟩⟩,⟨⟨Z920,Z4427,Z920,Z920⟩,⟨Z1735,Z5242,Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z5675,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6796 u68 68),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z1148,Z4607,Z1148,Z1148⟩,⟨Z1936,Z5351,Z1936,Z1936⟩,⟨Z2654,(R Z5767 u103 103),Z2654,Z2654⟩,⟨Z3568,(R Z7037 u71 71),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3824,Z7358,(R u1 Z102 1)⟩,⟨Z1396,(R Z5091 u14 14),Z1396,Z1396⟩,⟨Z2233,Z5499,Z2233,Z2233⟩,⟨(R Z2863 u24 24),(R Z6050 u70 70),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u12 Z575 12),Z4211,(R Z7706 u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1505 29),(R Z5164 u14 14),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z5600 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3045,(R Z6538 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z979,Z4495,Z979,Z979⟩,⟨Z1791,Z5262,Z1791,Z1791⟩,⟨(R u49 Z2528 49),Z5699,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3317,(R Z6832 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z4651,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1990,Z5378,Z1990,Z1990⟩,⟨Z2678,Z5799,Z2678,Z2678⟩,⟨Z3619,(R Z7098 u71 71),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z314,Z3868,Z7515,Z314⟩,⟨(R u12 Z1416 12),(R Z5108 u14 14),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2251 12),(R Z5524 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2967 u62 62),Z6178,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨Z724,Z4251,Z7748,Z724⟩,⟨(R u29 Z1566 29),(R Z5183 u14 14),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),(R Z5627 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 Z3065 64),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z1004,Z4535,Z1004,Z1004⟩,⟨Z1825,(R Z5285 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2576 49),Z5724,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3380,(R (R Z6857 u68 68) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z1287 93),Z4694,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2053 u8 8),Z5403,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2760 u62 62),(R Z5822 u103 103),(R Z2760 u62 62),(R Z2760 u62 62)⟩,⟨Z3677,Z7177,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,Z7245,(R u65 Z29 65)⟩,⟨Z1347,(R Z5059 u14 14),Z1347,Z1347⟩,⟨Z2161,Z5448,Z2161,Z2161⟩,⟨Z2802,Z5853,Z2802,Z2802⟩⟩,⟨⟨Z505,(R Z4151 u14 14),Z7552,Z505⟩,⟨Z1448,(R (R Z5130 u14 14) u103 103),Z1448,Z1448⟩,⟨(R Z2290 u76 76),Z5558,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3002,Z6282,Z3002,Z3002⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5222,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),Z5658,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3104 u128 128),(R Z6755 u68 68),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),Z4575,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5316,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2626,Z5749,Z2626,Z2626⟩,⟨Z3501,(R (R Z6951 u70 70) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R Z7312 u104 104),(R u65 Z69 65)⟩,⟨Z1381,(R Z5077 u14 14),Z1381,Z1381⟩,⟨Z2209,Z5477,Z2209,Z2209⟩,⟨(R Z2837 u103 103),(R Z5986 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z558,(R Z4178 u14 14),Z7623,Z558⟩,⟨(R u93 Z1486 93),(R (R Z5149 u14 14) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z5581,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3030,Z6442,Z3030,Z3030⟩⟩,⟨⟨Z931,Z4450,Z931,Z931⟩,⟨Z1752,Z5247,Z1752,Z1752⟩,⟨(R u113 Z2516 113),(R Z5681 u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3263 u125 125),(R Z6800 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z1168,Z4620,Z1168,Z1168⟩,⟨Z1945,Z5358,Z1945,Z1945⟩,⟨Z2664,Z5776,Z2664,Z2664⟩,⟨Z3574,(R (R Z7060 u71 71) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3843,(R Z7371 u104 104),(R u65 Z129 65)⟩,⟨Z1404,(R Z5095 u14 14),Z1404,Z1404⟩,⟨Z2238,Z5505,Z2238,Z2238⟩,⟨(R u88 Z2879 88),(R Z6086 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4223 u103 103),Z7713,(R u12 Z585 12)⟩,⟨(R u93 Z1532 93),(R (R Z5168 u14 14) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2362 109),Z5604,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3050,(R Z6570 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z984,Z4516,Z984,Z984⟩,⟨(R Z1812 u103 103),Z5267,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z5708,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R Z6839 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z4660,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2001,Z5384,Z2001,Z2001⟩,⟨(R u49 Z2682 49),Z5804,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R Z7103 u71 71),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3885,Z7519,(R Z322 u8 8)⟩,⟨Z1420,(R Z5112 u14 14),Z1420,Z1420⟩,⟨(R u12 Z2255 12),Z5529,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2972 u62 62),Z6191,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z748 u16 16),Z4270,(R Z7769 u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5189 u14 14),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z5633,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3070 64),(R (R Z6725 u68 68) u70 70),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z1019,Z4540,Z1019,Z1019⟩,⟨Z1829,(R Z5289 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R Z5728 u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3434,(R Z6864 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z1304,Z4699,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z5411,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2769 126),(R Z5827 u103 103),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3689,Z7182,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,Z7209,(R u1 Z18 1)⟩,⟨Z1327,Z4710,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z5426,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u126 Z2777 126),(R Z5834 u103 103),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4130 u14 14),(R Z7531 u104 104),(R u65 Z434 65)⟩,⟨(R u12 Z1425 12),(R Z5118 u14 14),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u12 Z2262 12),Z5535,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z2979 126),Z6218,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4296,Z7777,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1591 93),Z5199,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,Z5642,Z2435,Z2435⟩,⟨Z3086,(R (R Z6737 u68 68) u71 71),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z1028 88),Z4551,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1834,Z5297,Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z5734,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3462,(R Z6875 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7257 u104 104),Z35⟩,⟨Z1354,(R Z5064 u14 14),Z1354,Z1354⟩,⟨Z2177,(R Z5456 u103 103),Z2177,Z2177⟩,⟨Z2813,Z5863,Z2813,Z2813⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4160 u14 14) u103 103),Z7582,(R Z511 u76 76)⟩,⟨(R Z1463 u76 76),(R Z5135 u14 14),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2298 45),Z5567,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3016,(R Z6370 u104 104),Z3016,Z3016⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4378,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5231,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5664 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z6766 u68 68),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z1116 u24 24),Z4588,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z1873 45),Z5335,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2647,Z5757,Z2647,Z2647⟩,⟨Z3531,(R (R Z6984 u70 70) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,(R Z7345 u104 104),(R u1 Z89 1)⟩,⟨Z1389,(R Z5083 u14 14),Z1389,Z1389⟩,⟨Z2215,(R Z5487 u103 103),Z2215,Z2215⟩,⟨(R u64 Z2842 64),(R Z6006 u68 68),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4188 u14 14),Z7692,(R Z563 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5154 u14 14),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),(R Z5590 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3035,(R Z6503 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z941,Z4468,Z941,Z941⟩,⟨Z1762,Z5253,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z5689,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3273 64),(R Z6811 u68 68),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u88 Z1175 88),(R Z4632 u103 103),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5367,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2671,(R Z5791 u103 103),Z2671,Z2671⟩,⟨Z3596,(R Z7085 u71 71),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3852,(R Z7493 u104 104),(R Z164 u8 8)⟩,⟨Z1409,(R Z5101 u14 14),Z1409,Z1409⟩,⟨Z2243,Z5514,Z2243,Z2243⟩,⟨(R u113 Z2927 113),(R Z6130 u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4234,Z7735,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5174 u14 14),Z1553,Z1553⟩,⟨(R u45 Z2383 45),Z5612,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3055,(R Z6622 u104 104),Z3055,Z3055⟩⟩,⟨⟨Z991,(R Z4523 u103 103),Z991,Z991⟩,⟨Z1818,(R Z5277 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z5716,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3352,(R Z6844 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z4675,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2036,(R Z5391 u103 103),Z2036,Z2036⟩,⟨(R u113 Z2719 113),Z5811,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3645,(R Z7133 u71 71),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,Z7221,(R u65 Z22 65)⟩,⟨Z1333,Z4719,Z1333,Z1333⟩,⟨Z2151,(R Z5435 u103 103),Z2151,Z2151⟩,⟨Z2787,Z5840,Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4138 u14 14),(R Z7541 u104 104),Z459⟩,⟨Z1431,(R Z5122 u14 14),Z1431,Z1431⟩,⟨Z2273,Z5539,Z2273,Z2273⟩,⟨Z2987,Z6254,Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4304,(R Z7803 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1604,Z5205,Z1604,Z1604⟩,⟨(R u80 Z2468 80),Z5647,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3093,(R (R Z6743 u68 68) u71 71),Z3093,Z3093⟩⟩,⟨⟨Z1042,(R Z4560 u103 103),Z1042,Z1042⟩,⟨Z1838,Z5302,Z1838,Z1838⟩,⟨(R u113 Z2605 113),Z5739,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3467,(R (R Z6888 u70 70) u71 71),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7267 u104 104),(R u1 Z39 1)⟩,⟨Z1358,(R Z5068 u14 14),Z1358,Z1358⟩,⟨Z2184,Z5460,Z2184,Z2184⟩,⟨Z2820,Z5927,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z516 12),(R Z4167 u14 14),(R Z7606 u104 104),(R u12 Z516 12)⟩,⟨(R u29 Z1470 29),(R (R Z5140 u14 14) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5572,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3022,Z6394,Z3022,Z3022⟩⟩,⟨⟨Z906,Z4403,Z906,Z906⟩,⟨Z1723,Z5238,Z1723,Z1723⟩,⟨(R u113 Z2509 113),(R Z5672 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3211,(R Z6773 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u88 Z1134 88),Z4602,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1920 u103 103),Z5347,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2651,(R Z5762 u103 103),Z2651,Z2651⟩,⟨Z3563,(R (R Z6993 u70 70) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3817,Z7351,(R u1 Z99 1)⟩,⟨Z1393,(R Z5088 u14 14),Z1393,Z1393⟩,⟨Z2224,Z5495,Z2224,Z2224⟩,⟨(R u64 Z2851 64),(R (R Z6030 u70 70) u71 71),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u12 Z569 12),Z4202,Z7698,(R u12 Z569 12)⟩,⟨Z1500,(R Z5160 u14 14),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z5595,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3042,Z6522,Z3042,Z3042⟩⟩,⟨⟨Z962,Z4491,Z962,Z962⟩,⟨Z1786,Z5259,Z1786,Z1786⟩,⟨(R u49 Z2525 49),Z5695,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u64 Z3283 64),(R Z6829 u68 68),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u88 Z1183 88),(R Z4640 u103 103),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1983,Z5372,Z1983,Z1983⟩,⟨Z2675,Z5796,Z2675,Z2675⟩,⟨Z3616,(R Z7089 u71 71),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z3857,Z7497,(R (R Z268 u8 8) u14 14)⟩,⟨Z1413,(R Z5105 u14 14),Z1413,Z1413⟩,⟨Z2248,Z5518,Z2248,Z2248⟩,⟨(R Z2942 u125 125),(R Z6154 u71 71),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4239,(R Z7742 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5179 u14 14),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),Z5621,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3060,Z6666,Z3060,Z3060⟩⟩,⟨⟨Z998,Z4531,Z998,Z998⟩,⟨Z1822,Z5281,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z5720,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3372,(R Z6852 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1255 29),Z4680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R Z5396 u103 103),Z2044,Z2044⟩,⟨Z2750,(R Z5818 u103 103),Z2750,Z2750⟩,⟨Z3671,(R Z7152 u71 71),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,Z7241,(R u65 Z26 65)⟩,⟨Z1344,Z4728,Z1344,Z1344⟩,⟨Z2158,Z5440,Z2158,Z2158⟩,⟨Z2796,Z5847,Z2796,Z2796⟩⟩,⟨⟨Z502,(R Z4146 u14 14),Z7546,Z502⟩,⟨Z1441,(R Z5127 u14 14),Z1441,Z1441⟩,⟨Z2280,Z5554,Z2280,Z2280⟩,⟨(R u126 Z2991 126),Z6267,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4328,Z7827,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u88 Z1643 88),Z5216,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2491 49),(R Z5655 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3100 u128 128),(R Z6751 u68 68),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1852,Z5307,Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z5744,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z6910 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,Z7278,(R u1 Z43 1)⟩,⟨Z1368,(R Z5074 u14 14),Z1368,Z1368⟩,⟨Z2197,Z5468,Z2197,Z2197⟩,⟨(R Z2834 u103 103),(R Z5966 u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4174 u14 14),Z7614,(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R Z5144 u14 14),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5577,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,Z6422,Z3026,Z3026⟩⟩,⟨⟨Z924,Z4428,Z924,Z924⟩,⟨Z1736,Z5243,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z5676,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6797 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z1160,Z4608,Z1160,Z1160⟩,⟨Z1937,Z5352,Z1937,Z1937⟩,⟨Z2659,Z5769,Z2659,Z2659⟩,⟨Z3569,(R Z7046 u71 71),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R Z7362 u104 104),(R u1 Z103 1)⟩,⟨Z1401,(R Z5092 u14 14),Z1401,Z1401⟩,⟨Z2235,Z5500,Z2235,Z2235⟩,⟨Z2867,(R Z6058 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z579 12),Z4212,(R Z7707 u104 104),(R u12 Z579 12)⟩,⟨(R u93 Z1527 93),(R (R Z5165 u14 14) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5601,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3047,Z6543,Z3047,Z3047⟩⟩,⟨⟨Z980,Z4498,Z980,Z980⟩,⟨Z1799,Z5263,Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z5701,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R Z6833 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z4655,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1996,Z5379,Z1996,Z1996⟩,⟨Z2679,Z5801,Z2679,Z2679⟩,⟨Z3620,(R (R Z7099 u71 71) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z316,Z3875,Z7516,Z316⟩,⟨Z1417,(R Z5109 u14 14),Z1417,Z1417⟩,⟨(R u12 Z2252 12),Z5526,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2968 u62 62),Z6182,(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z745 u16 16),Z4254,Z7749,(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5184 u14 14),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),(R Z5628 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3066,(R (R Z6714 u68 68) u70 70),Z3066,Z3066⟩⟩,⟨⟨Z1005,Z4536,Z1005,Z1005⟩,⟨Z1826,(R Z5286 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2577 49),(R Z5725 u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3385,(R (R Z6858 u68 68) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1292 93),Z4695,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u8 8),Z5405,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 Z2762 126),(R Z5823 u103 103),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3680,Z7178,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,Z7248,(R u65 Z30 65)⟩,⟨Z1348,(R Z5060 u14 14),Z1348,Z1348⟩,⟨Z2162,Z5449,Z2162,Z2162⟩,⟨Z2803,Z5854,Z2803,Z2803⟩⟩,⟨⟨(R Z506 u76 76),(R Z4152 u14 14),Z7553,(R Z506 u76 76)⟩,⟨Z1452,(R Z5131 u14 14),Z1452,Z1452⟩,⟨(R Z2291 u76 76),(R Z5561 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3005,Z6286,Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4351,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z5659,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6756 u68 68) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1091,Z4576,Z1091,Z1091⟩,⟨(R (R Z1867 u68 68) u104 104),Z5322,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2628,Z5751,Z2628,Z2628⟩,⟨Z3503,(R Z6955 u70 70),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,Z7313,(R u65 Z70 65)⟩,⟨Z1383,(R Z5079 u14 14),Z1383,Z1383⟩,⟨Z2210,Z5480,Z2210,Z2210⟩,⟨(R Z2838 u103 103),(R Z5990 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4179 u14 14),Z7688,(R Z559 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5150 u14 14),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z5583,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3031,Z6494,Z3031,Z3031⟩⟩,⟨⟨Z932,Z4451,Z932,Z932⟩,⟨Z1755,Z5248,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z5682 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3269 64),(R Z6801 u68 68),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z1169 u24 24),(R Z4623 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,Z5360,Z1948,Z1948⟩,⟨Z2665,Z5780,Z2665,Z2665⟩,⟨Z3575,(R Z7061 u71 71),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3845,(R Z7373 u104 104),(R u65 Z130 65)⟩,⟨Z1405,(R Z5096 u14 14),Z1405,Z1405⟩,⟨Z2239,Z5507,Z2239,Z2239⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6094 u70 70),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4224 u103 103),Z7714,(R (R u12 Z587 12) u16 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5169 u14 14) u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5605,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3051,Z6578,Z3051,Z3051⟩⟩,⟨⟨Z985,Z4519,Z985,Z985⟩,⟨(R Z1813 u103 103),Z5268,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),(R Z5709 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3333,(R (R Z6840 u68 68) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z4663,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2031,Z5385,Z2031,Z2031⟩,⟨Z2705,Z5806,Z2705,Z2705⟩,⟨Z3637,(R Z7118 u71 71),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3889,(R Z7523 u104 104),(R Z323 u8 8)⟩,⟨(R u12 Z1421 12),(R Z5114 u14 14),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u12 Z2257 12),Z5531,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z2973 126),Z6193,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z750,Z4272,(R Z7770 u104 104),Z750⟩,⟨(R u93 Z1581 93),(R Z5191 u14 14),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2420 109),Z5634,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3071 64),(R (R Z6727 u68 68) u70 70),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u88 Z1020 88),Z4542,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1830,(R Z5291 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R Z5729 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3436,(R Z6865 u68 68),Z3436,Z3436⟩⟩,⟨⟨Z1307,Z4700,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z5412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2771 126),(R Z5828 u103 103),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3690,Z7184,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7210,(R u65 Z19 65)⟩,⟨Z1328,Z4711,Z1328,Z1328⟩,⟨Z2133,Z5428,Z2133,Z2133⟩,⟨(R u126 Z2778 126),(R Z5836 u103 103),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4131 u14 14),Z7535,(R u65 Z440 65)⟩,⟨(R u12 Z1427 12),(R (R Z5119 u14 14) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2269,Z5536,Z2269,Z2269⟩,⟨(R u126 Z2983 126),Z6238,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u80 Z806 80),Z4298,Z7778,(R u80 Z806 80)⟩,⟨(R u93 Z1592 93),Z5202,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u64 Z2443 64),Z5643,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3087,(R (R Z6739 u68 68) u71 71),Z3087,Z3087⟩⟩,⟨⟨Z1030,Z4552,Z1030,Z1030⟩,⟨Z1835,Z5298,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z5735,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3463,(R Z6878 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7260,(R u1 Z36 1)⟩,⟨Z1355,(R (R Z5065 u14 14) u103 103),Z1355,Z1355⟩,⟨Z2178,Z5457,Z2178,Z2178⟩,⟨Z2815,Z5865,Z2815,Z2815⟩⟩,⟨⟨Z512,(R Z4162 u14 14),Z7583,Z512⟩,⟨(R Z1464 u76 76),(R Z5137 u14 14),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2299 45),Z5568,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4379,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5232,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z5666,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z6768 u68 68),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4592 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1905 109),Z5337,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2648,Z5758,Z2648,Z2648⟩,⟨Z3540,(R Z6986 u70 70),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7346,(R u1 Z90 1)⟩,⟨Z1390,(R Z5084 u14 14),Z1390,Z1390⟩,⟨Z2217,Z5489,Z2217,Z2217⟩,⟨(R u64 Z2845 64),(R Z6014 u68 68),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z564,Z4190,Z7693,Z564⟩,⟨(R u93 Z1494 93),(R Z5156 u14 14),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5592,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3037,Z6506,Z3037,Z3037⟩⟩,⟨⟨Z957,Z4470,Z957,Z957⟩,⟨Z1763,Z5254,Z1763,Z1763⟩,⟨Z2522,Z5690,Z2522,Z2522⟩,⟨(R u64 Z3274 64),(R Z6812 u68 68),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u88 Z1178 88),(R Z4636 u103 103),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5368,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2672,(R Z5792 u103 103),Z2672,Z2672⟩,⟨Z3613,(R Z7086 u71 71),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7494,Z194⟩,⟨Z1410,(R Z5102 u14 14),Z1410,Z1410⟩,⟨Z2244,Z5515,Z2244,Z2244⟩,⟨(R u113 Z2928 113),(R Z6134 u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4235,Z7737,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5175 u14 14),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2384 45),(R Z5617 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3057 64),Z6630,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z992,(R Z4524 u103 103),Z992,Z992⟩,⟨Z1819,Z5278,Z1819,Z1819⟩,⟨(R u113 Z2554 113),(R Z5717 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3353,(R (R Z6848 u68 68) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z4676,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2038,(R Z5392 u103 103),Z2038,Z2038⟩,⟨(R u113 Z2720 113),Z5813,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3649,(R Z7138 u71 71),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,Z7238,(R u65 Z23 65)⟩,⟨Z1336,Z4720,Z1336,Z1336⟩,⟨Z2152,Z5437,Z2152,Z2152⟩,⟨Z2790,Z5842,Z2790,Z2790⟩⟩,⟨⟨(R u12 Z475 12),(R Z4139 u14 14),(R Z7542 u104 104),(R u12 Z475 12)⟩,⟨(R u12 Z1432 12),(R Z5123 u14 14),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2274,Z5541,Z2274,Z2274⟩,⟨Z2988,(R Z6262 u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4312,(R Z7804 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1606,Z5207,Z1606,Z1606⟩,⟨(R u80 Z2474 80),Z5649,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3094,(R (R Z6744 u68 68) u71 71),Z3094,Z3094⟩⟩,⟨⟨(R u29 Z1044 29),Z4564,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5303,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z5740,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R Z6901 u70 70),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R Z7268 u104 104),(R u1 Z40 1)⟩,⟨Z1359,(R Z5069 u14 14),Z1359,Z1359⟩,⟨Z2185,Z5461,Z2185,Z2185⟩,⟨Z2822,(R (R Z5954 u68 68) u70 70),Z2822,Z2822⟩⟩,⟨⟨(R u12 Z517 12),(R Z4170 u14 14),(R Z7607 u104 104),(R u12 Z517 12)⟩,⟨(R u29 Z1473 29),(R Z5141 u14 14),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2308 45),Z5573,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3023,Z6406,Z3023,Z3023⟩⟩,⟨⟨Z907,Z4404,Z907,Z907⟩,⟨Z1729,(R Z5239 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2510 113),Z5673,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3216 64),(R Z6793 u68 68),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u88 Z1136 88),Z4603,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1924,Z5348,Z1924,Z1924⟩,⟨Z2652,(R Z5764 u103 103),Z2652,Z2652⟩,⟨Z3564,(R (R Z7013 u70 70) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3821,Z7355,(R u1 Z100 1)⟩,⟨Z1394,(R Z5089 u14 14),Z1394,Z1394⟩,⟨Z2225,Z5496,Z2225,Z2225⟩,⟨(R u64 Z2854 64),(R Z6034 u70 70),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4208,Z7699,(R u12 Z573 12)⟩,⟨(R u29 Z1501 29),(R Z5161 u14 14),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2334 45),Z5597,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,Z6526,Z3043,Z3043⟩⟩,⟨⟨Z967,Z4492,Z967,Z967⟩,⟨Z1788,(R Z5260 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2526 49),Z5697,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u64 Z3284 64),(R Z6830 u68 68),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1187,(R Z4647 u103 103),Z1187,Z1187⟩,⟨Z1984,Z5376,Z1984,Z1984⟩,⟨Z2676,Z5797,Z2676,Z2676⟩,⟨Z3617,(R Z7090 u71 71),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z3861,Z7512,(R (R Z269 u8 8) u14 14)⟩,⟨Z1414,(R Z5106 u14 14),Z1414,Z1414⟩,⟨(R u12 Z2249 12),Z5520,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2946,(R Z6162 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z709 80),Z4240,(R Z7743 u104 104),(R u80 Z709 80)⟩,⟨(R u29 Z1564 29),(R Z5180 u14 14),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z5624,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3061,Z6690,Z3061,Z3061⟩⟩,⟨⟨Z999,Z4532,Z999,Z999⟩,⟨Z1823,Z5282,Z1823,Z1823⟩,⟨(R u113 Z2558 113),Z5721,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3373,(R Z6853 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u29 Z1261 29),Z4683,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,Z5397,Z2047,Z2047⟩,⟨(R Z2755 u62 62),(R Z5819 u103 103),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3672,(R Z7154 u71 71),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,Z7242,(R u65 Z27 65)⟩,⟨Z1345,(R Z5057 u14 14),Z1345,Z1345⟩,⟨Z2159,Z5443,Z2159,Z2159⟩,⟨Z2797,Z5849,Z2797,Z2797⟩⟩,⟨⟨Z503,(R Z4147 u14 14),Z7547,Z503⟩,⟨Z1443,(R Z5128 u14 14),Z1443,Z1443⟩,⟨Z2282,Z5555,Z2282,Z2282⟩,⟨Z2996,Z6270,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4332,Z7828,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5217,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2492 49),Z5656,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3101 u128 128),(R Z6753 u68 68),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z4571,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1858,Z5309,Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z5746,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,(R Z6911 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3769,Z7279,(R u1 Z44 1)⟩,⟨Z1369,(R Z5075 u14 14),Z1369,Z1369⟩,⟨Z2198,Z5474,Z2198,Z2198⟩,⟨Z2835,(R Z5974 u68 68),Z2835,Z2835⟩⟩,⟨⟨Z531,(R Z4175 u14 14),Z7618,Z531⟩,⟨(R u93 Z1484 93),(R Z5145 u14 14),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z5578,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,Z6426,Z3028,Z3028⟩⟩,⟨⟨Z927,Z4430,Z927,Z927⟩,⟨Z1749,Z5244,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z5677,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z6798 u68 68) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z1164,Z4611,Z1164,Z1164⟩,⟨Z1940,Z5354,Z1940,Z1940⟩,⟨Z2660,Z5770,Z2660,Z2660⟩,⟨Z3570,(R Z7047 u71 71),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7366,(R u1 Z104 1)⟩,⟨Z1402,(R Z5093 u14 14),Z1402,Z1402⟩,⟨Z2236,Z5502,Z2236,Z2236⟩,⟨(R u88 Z2870 88),(R (R Z6070 u70 70) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u12 Z580 12),Z4214,(R Z7710 u104 104),(R u12 Z580 12)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5166 u14 14) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2360 109),Z5602,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3048,Z6546,Z3048,Z3048⟩⟩,⟨⟨Z982,Z4500,Z982,Z982⟩,⟨Z1800,Z5264,Z1800,Z1800⟩,⟨(R u49 Z2530 49),Z5702,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,(R Z6834 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z1234 88),Z4656,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1998,(R Z5382 u103 103),Z1998,Z1998⟩,⟨Z2680,Z5802,Z2680,Z2680⟩,⟨Z3632,(R Z7101 u71 71),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z317,Z3880,Z7517,Z317⟩,⟨Z1418,(R Z5110 u14 14),Z1418,Z1418⟩,⟨Z2253,Z5527,Z2253,Z2253⟩,⟨(R Z2969 u62 62),Z6189,(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4258,Z7750,(R Z746 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5186 u14 14),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),(R Z5629 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3067,(R (R Z6720 u68 68) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z1009,Z4538,Z1009,Z1009⟩,⟨Z1827,(R Z5287 u103 103),Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R Z5726 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3432,(R (R Z6859 u68 68) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1293 93),Z4696,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u8 8),Z5408,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2763,(R Z5824 u103 103),Z2763,Z2763⟩,⟨Z3684,(R Z7180 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7249 u104 104),(R u65 Z31 65)⟩,⟨Z1349,(R Z5061 u14 14),Z1349,Z1349⟩,⟨Z2165,Z5450,Z2165,Z2165⟩,⟨Z2807,Z5857,Z2807,Z2807⟩⟩,⟨⟨(R Z507 u76 76),(R Z4155 u14 14),Z7557,(R Z507 u76 76)⟩,⟨Z1454,(R Z5132 u14 14),Z1454,Z1454⟩,⟨(R Z2292 u76 76),(R Z5562 u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3006,Z6350,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4352,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5226,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),Z5660,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6758 u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1095,Z4579,Z1095,Z1095⟩,⟨(R Z1868 u68 68),Z5324,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2639,(R Z5753 u103 103),Z2639,Z2639⟩,⟨Z3505,(R (R Z6963 u70 70) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7325,(R u65 Z71 65)⟩,⟨Z1384,(R (R Z5080 u14 14) u103 103),Z1384,Z1384⟩,⟨Z2211,(R Z5482 u103 103),Z2211,Z2211⟩,⟨(R Z2839 u103 103),(R Z5994 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4180 u14 14),(R Z7689 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5151 u14 14),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z5585,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3032,Z6498,Z3032,Z3032⟩⟩,⟨⟨Z933,Z4452,Z933,Z933⟩,⟨Z1759,Z5249,Z1759,Z1759⟩,⟨(R u113 Z2518 113),(R Z5683 u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3270 64),(R Z6802 u68 68),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z1170 u24 24),(R Z4625 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1956,Z5364,Z1956,Z1956⟩,⟨Z2668,Z5783,Z2668,Z2668⟩,⟨Z3578,(R Z7064 u71 71),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3847,Z7378,(R (R Z139 u68 68) u71 71)⟩,⟨Z1406,(R Z5097 u14 14),Z1406,Z1406⟩,⟨Z2240,Z5510,Z2240,Z2240⟩,⟨Z2893,(R Z6114 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4227,Z7718,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5171 u14 14) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2364 109),Z5607,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3052,Z6586,Z3052,Z3052⟩⟩,⟨⟨Z986,Z4520,Z986,Z986⟩,⟨(R Z1814 u103 103),(R Z5269 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z5712,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3335,(R Z6841 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z4671,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2032,Z5387,Z2032,Z2032⟩,⟨(R u113 Z2708 113),Z5807,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3639,(R (R Z7120 u71 71) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z4122 u14 14),Z7524,(R Z325 u8 8)⟩,⟨Z1422,(R Z5115 u14 14),Z1422,Z1422⟩,⟨(R u12 Z2258 12),Z5532,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2975,(R Z6202 u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z756 80),Z4276,(R Z7771 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1582 93),Z5196,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z5638,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,(R (R Z6731 u68 68) u71 71),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z1022 88),Z4543,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1831,Z5293,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z5731 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3437,(R Z6869 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z1311,Z4706,Z1311,Z1311⟩,⟨(R u109 Z2115 109),Z5416,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2772,(R Z5829 u103 103),Z2772,Z2772⟩,⟨Z3691,Z7204,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,Z7211,(R u65 Z20 65)⟩,⟨Z1330,Z4712,Z1330,Z1330⟩,⟨Z2136,Z5432,Z2136,Z2136⟩,⟨(R u126 Z2780 126),Z5838,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4134 u14 14),(R Z7539 u104 104),(R u65 Z441 65)⟩,⟨(R u12 Z1429 12),(R Z5120 u14 14),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2270,Z5537,Z2270,Z2270⟩,⟨(R u126 Z2984 126),Z6250,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u80 Z807 80),Z4300,(R Z7797 u104 104),(R u80 Z807 80)⟩,⟨(R u93 Z1594 93),Z5203,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u64 Z2452 64),Z5644,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3088,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z1033 88),Z4555,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1836,Z5299,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z5737,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3464,(R Z6879 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R Z7265 u104 104),(R u1 Z37 1)⟩,⟨Z1356,(R Z5066 u14 14),Z1356,Z1356⟩,⟨Z2182,Z5458,Z2182,Z2182⟩,⟨Z2817,Z5867,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z513 12),(R Z4163 u14 14),Z7588,(R u12 Z513 12)⟩,⟨(R Z1465 u76 76),(R Z5138 u14 14),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2302 45),Z5569,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3020,Z6378,Z3020,Z3020⟩⟩,⟨⟨Z894,Z4380,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5234,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z5667,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z6771 u68 68) u104 104),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z1119 u24 24),Z4595,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1906 109),Z5341,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2649,Z5760,Z2649,Z2649⟩,⟨Z3542,(R Z6987 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3803,Z7347,(R u1 Z91 1)⟩,⟨Z1391,(R Z5085 u14 14),Z1391,Z1391⟩,⟨Z2220,Z5490,Z2220,Z2220⟩,⟨Z2846,(R Z6018 u68 68),Z2846,Z2846⟩⟩,⟨⟨(R u12 Z567 12),Z4194,Z7695,(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),(R Z5158 u14 14),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z5593,Z2329,Z2329⟩,⟨Z3038,Z6510,Z3038,Z3038⟩⟩,⟨⟨Z959,Z4472,Z959,Z959⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z5693,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3281 64),(R Z6813 u68 68),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u88 Z1179 88),(R Z4638 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5369,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2673,(R Z5793 u103 103),Z2673,Z2673⟩,⟨Z3614,(R (R Z7087 u71 71) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3855,Z7495,(R u1 Z195 1)⟩,⟨Z1411,(R Z5103 u14 14),Z1411,Z1411⟩,⟨Z2245,Z5516,Z2245,Z2245⟩,⟨(R u113 Z2933 113),(R (R Z6138 u71 71) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4236,Z7739,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5177 u14 14),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z5619,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3058 64),Z6638,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z993,Z4527,Z993,Z993⟩,⟨Z1820,Z5279,Z1820,Z1820⟩,⟨(R u113 Z2555 113),Z5718,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3357,(R Z6849 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u88 Z1249 88),Z4678,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2041,(R Z5393 u103 103),Z2041,Z2041⟩,⟨(R Z2731 u125 125),Z5815,(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3651,(R (R Z7146 u71 71) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7239,(R u65 Z24 65)⟩,⟨Z1342,Z4726,Z1342,Z1342⟩,⟨Z2156,Z5438,Z2156,Z2156⟩,⟨Z2791,Z5843,Z2791,Z2791⟩⟩,⟨⟨Z491,(R Z4142 u14 14),(R Z7543 u104 104),Z491⟩,⟨(R u12 Z1433 12),(R Z5124 u14 14),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨Z2276,Z5550,Z2276,Z2276⟩,⟨(R u126 Z2989 126),Z6265,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4314,Z7819,(R u80 (R u72 Z818 72) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5211,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5651,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3098,(R Z6748 u68 68),Z3098,Z3098⟩⟩,⟨⟨(R u29 Z1050 29),Z4565,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1846,Z5304,Z1846,Z1846⟩,⟨(R u113 Z2613 113),Z5742,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z6907 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7272,(R u1 Z41 1)⟩,⟨Z1360,(R Z5070 u14 14),Z1360,Z1360⟩,⟨Z2187,Z5463,Z2187,Z2187⟩,⟨Z2828,(R (R Z5958 u68 68) u71 71),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z518 12),(R Z4171 u14 14),(R Z7608 u104 104),(R u12 Z518 12)⟩,⟨(R u29 Z1476 29),(R Z5142 u14 14),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),Z5574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3024,Z6414,Z3024,Z3024⟩⟩,⟨⟨Z908,Z4410,Z908,Z908⟩,⟨Z1730,Z5240,Z1730,Z1730⟩,⟨(R u113 Z2511 113),Z5674,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3237,(R Z6795 u68 68),Z3237,Z3237⟩⟩,⟨⟨(R Z1146 u70 70),Z4604,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1925,Z5349,Z1925,Z1925⟩,⟨Z2653,(R Z5765 u103 103),Z2653,Z2653⟩,⟨Z3566,(R Z7018 u70 70),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,Z7356,(R u1 Z101 1)⟩,⟨Z1395,(R Z5090 u14 14),Z1395,Z1395⟩,⟨Z2230,Z5498,Z2230,Z2230⟩,⟨(R u64 Z2857 64),(R Z6046 u70 70),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4210,(R Z7705 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1502 29),(R Z5162 u14 14),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z5599,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3044,Z6535,Z3044,Z3044⟩⟩,⟨⟨Z971,Z4494,Z971,Z971⟩,⟨Z1789,Z5261,Z1789,Z1789⟩,⟨(R u49 Z2527 49),Z5698,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u64 (R Z3286 u62 62) 64),(R (R Z6831 u68 68) u104 104),(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩,⟨⟨(R Z1200 u71 71),(R Z4648 u103 103),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1987,Z5377,Z1987,Z1987⟩,⟨Z2677,Z5798,Z2677,Z2677⟩,⟨Z3618,(R Z7091 u71 71),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3866,(R Z7514 u104 104),(R Z270 u8 8)⟩,⟨Z1415,(R (R Z5107 u14 14) u103 103),Z1415,Z1415⟩,⟨Z2250,Z5521,Z2250,Z2250⟩,⟨Z2962,Z6170,Z2962,Z2962⟩⟩,⟨⟨(R Z722 u70 70),Z4243,(R Z7744 u104 104),(R Z722 u70 70)⟩,⟨(R u29 Z1565 29),(R Z5182 u14 14),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z5626 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3063 64),Z6694,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1003,Z4534,Z1003,Z1003⟩,⟨Z1824,Z5284,Z1824,Z1824⟩,⟨Z2575,Z5722,Z2575,Z2575⟩,⟨Z3375,(R (R Z6856 u68 68) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1281 93),Z4691,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u8 8),Z5398,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2758 u62 62),(R Z5820 u103 103),(R Z2758 u62 62),(R Z2758 u62 62)⟩,⟨Z3675,Z7175,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,Z7244,(R u65 Z28 65)⟩,⟨Z1346,(R Z5058 u14 14),Z1346,Z1346⟩,⟨Z2160,Z5445,Z2160,Z2160⟩,⟨Z2801,Z5851,Z2801,Z2801⟩⟩,⟨⟨Z504,(R Z4148 u14 14),Z7548,Z504⟩,⟨Z1446,(R Z5129 u14 14),Z1446,Z1446⟩,⟨Z2285,Z5556,Z2285,Z2285⟩,⟨Z2999,Z6278,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5219,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2493 49),Z5657,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3103 u128 128),(R Z6754 u68 68),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),Z4574,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u104 104),Z5311,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2617 113),Z5747,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3500,(R Z6925 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z7309,(R u1 Z45 1)⟩,⟨Z1380,(R Z5076 u14 14),Z1380,Z1380⟩,⟨Z2199,Z5476,Z2199,Z2199⟩,⟨(R Z2836 u103 103),(R Z5978 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,(R Z4176 u14 14),Z7619,Z557⟩,⟨(R u93 Z1485 93),(R Z5147 u14 14),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z5580,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3029,Z6434,Z3029,Z3029⟩⟩,⟨⟨Z930,(R Z4438 u103 103),Z930,Z930⟩,⟨Z1751,Z5246,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z5679,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6799 u68 68),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z1167,Z4619,Z1167,Z1167⟩,⟨Z1943,Z5357,Z1943,Z1943⟩,⟨Z2662,Z5773,Z2662,Z2662⟩,⟨Z3572,(R Z7057 u71 71),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3842,(R Z7370 u104 104),(R u65 Z128 65)⟩,⟨Z1403,(R (R Z5094 u14 14) u103 103),Z1403,Z1403⟩,⟨Z2237,Z5503,Z2237,Z2237⟩,⟨(R u88 Z2873 88),(R Z6078 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u12 Z581 12),Z4219,Z7712,(R u12 Z581 12)⟩,⟨(R u93 Z1531 93),(R (R Z5167 u14 14) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5603,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3049,Z6554,Z3049,Z3049⟩⟩,⟨⟨Z983,Z4514,Z983,Z983⟩,⟨Z1801,Z5265,Z1801,Z1801⟩,⟨(R u49 Z2531 49),Z5704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3326,(R Z6835 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z4659,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1999,Z5383,Z1999,Z1999⟩,⟨Z2681,Z5803,Z2681,Z2681⟩,⟨Z3633,(R Z7102 u71 71),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z320,Z3881,Z7518,Z320⟩,⟨(R u12 Z1419 12),(R Z5111 u14 14),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2254,Z5528,Z2254,Z2254⟩,⟨Z2970,Z6190,Z2970,Z2970⟩⟩,⟨⟨(R Z747 u16 16),Z4260,Z7751,(R Z747 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5187 u14 14),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R Z5631 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3069 64),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u88 Z1016 88),Z4539,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1828,(R Z5288 u103 103),Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R Z5727 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3433,(R Z6863 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1299 93),Z4698,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z5409,Z2083,Z2083⟩,⟨(R u126 Z2768 126),(R Z5825 u103 103),(R u126 Z2768 126),(R u126 Z2768 126)⟩,⟨Z3688,Z7181,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3738,Z7251,(R u65 Z32 65)⟩,⟨Z1352,(R Z5062 u14 14),Z1352,Z1352⟩,⟨Z2172,Z5451,Z2172,Z2172⟩,⟨Z2808,Z5859,Z2808,Z2808⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4158 u14 14) u103 103),(R Z7580 u104 104),(R Z508 u76 76)⟩,⟨(R Z1460 u76 76),(R Z5133 u14 14),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2293 u76 76),(R Z5563 u103 103),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3009,Z6358,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5229,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2500 49),Z5662,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u126 Z3202 126),(R Z6760 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z1101,Z4580,Z1101,Z1101⟩,⟨(R (R Z1869 u68 68) u104 104),Z5329,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2645,Z5754,Z2645,Z2645⟩,⟨Z3506,(R Z6967 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3795,Z7343,(R (R Z87 u68 68) u70 70)⟩,⟨Z1385,(R Z5081 u14 14),Z1385,Z1385⟩,⟨Z2212,(R Z5483 u103 103),Z2212,Z2212⟩,⟨Z2840,(R (R Z5998 u68 68) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),(R Z4186 u14 14),Z7690,(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5152 u14 14),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z5587,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3033,(R Z6501 u104 104),Z3033,Z3033⟩⟩,⟨⟨Z934,Z4454,Z934,Z934⟩,⟨Z1760,(R Z5250 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2519 113),(R Z5684 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3271 64),(R Z6807 u68 68),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z1172 u24 24),(R Z4627 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,(R Z5365 u103 103),Z1967,Z1967⟩,⟨Z2669,Z5787,Z2669,Z2669⟩,⟨Z3589,(R Z7082 u71 71),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3848,Z7379,(R u12 Z155 12)⟩,⟨Z1407,(R Z5098 u14 14),Z1407,Z1407⟩,⟨Z2241,Z5512,Z2241,Z2241⟩,⟨(R u49 Z2895 49),(R Z6118 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4231,(R Z7733 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5172 u14 14),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5608,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨(R u64 Z3053 64),(R Z6606 u104 104),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z988,(R Z4521 u103 103),Z988,Z988⟩,⟨Z1815,Z5270,Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z5713,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3339,(R Z6842 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z4672,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2033,Z5389,Z2033,Z2033⟩,⟨(R u113 Z2713 113),Z5808,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3642,(R Z7121 u71 71),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z406,(R Z4123 u14 14),Z7526,Z406⟩,⟨(R u12 Z1423 12),(R Z5116 u14 14),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u12 Z2260 12),Z5533,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2976,Z6206,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z757 80),(R Z4282 u103 103),(R Z7772 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1583 93),Z5197,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z5639,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3081,(R (R Z6734 u68 68) u71 71),Z3081,Z3081⟩⟩,⟨⟨Z1024,Z4544,Z1024,Z1024⟩,⟨Z1832,Z5294,Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z5732,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3439,(R Z6870 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z1321,Z4707,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z5420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2774 126),(R Z5831 u103 103),(R u126 Z2774 126),(R u126 Z2774 126)⟩,⟨Z3694,(R Z7207 u104 104),Z3694,Z3694⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30759 ok30759)
