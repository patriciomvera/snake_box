import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s40225 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054572732) (lf 1130537659237564472) (lf 57349)) (node (lf 1269907) (lf 864780749122306076) (lf 118753161773088) (lf 1269907)) (node (lf 101717107957927) (lf 9297915701458217795608) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 1135007170112225334) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13356032135) (lf 3408159) (lf 7305550239107557474312) (lf 13356032135)) (node (lf 95119098552453) (lf 94564442988588) (lf 1107976775717486630) (lf 95119098552453)) (node (lf 1564861) (lf 864776898818342940) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 1130512367248523272) (lf 14832803997) (lf 14832803997))) (node (node (lf 783713206178758790) (lf 3342663) (lf 675616913140924428) (lf 783713206178758790)) (node (lf 128105521160329) (lf 116561319460936) (lf 9076770970644182138950) (lf 128105521160329)) (node (lf 12953567416) (lf 6715398561528040243240) (lf 12953567416) (lf 12953567416)) (node (lf 7986798631) (lf 698140415546802196) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 3441023) (lf 7969822180245194080270) (lf 100615582834835)) (node (lf 35737416622125) (lf 86867861291024) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071978770662473870) (lf 954857685445673004) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7852679221) (lf 138004279394336) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1130538759554515012) (lf 1204363)) (node (lf 1302559) (lf 810737553727979550) (lf 1044942872669356064) (lf 1302559)) (node (lf 1515577) (lf 819738701508034584) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 8456339528) (lf 6510288969) (lf 6510288969))) (node (node (lf 92919001325701) (lf 3326247) (lf 1107960283042938888) (lf 92919001325701)) (node (lf 88859811120685952419553314) (lf 107214061273134) (lf 972878680487821360) (lf 88859811120685952419553314)) (node (lf 1548349) (lf 6346436652957855711262) (lf 1548349) (lf 1548349)) (node (lf 843843) (lf 76967961649164) (lf 843843) (lf 843843))) (node (node (lf 1543675923) (lf 3490135) (lf 7969741114352389636108) (lf 1543675923)) (node (lf 8633859947400709554314) (lf 116554675683395) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 819747499614322728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 972862741596012564) (lf 15638257833) (lf 15638257833))) (node (node (lf 7895918115861830975622) (lf 98960543219728) (lf 972858889278324756) (lf 7895918115861830975622)) (node (lf 3557187603) (lf 94566456066064) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 864786790799114286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041811574325428) (lf 1062939682415673380) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630814725) (lf 3260681) (lf 1062968269717995608) (lf 4630814725)) (node (lf 18144022437905) (lf 107212987940894) (lf 1108019656671526944) (lf 18144022437905)) (node (lf 3825639449) (lf 83571340214296) (lf 3825639449) (lf 3825639449)) (node (lf 1007711) (lf 963886874932985940) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559947) (lf 3375413) (lf 828737101985349640) (lf 15944059559947)) (node (lf 26940786663461) (lf 98966986031156) (lf 1108004263508508720) (lf 26940786663461)) (node (lf 16980091061) (lf 783713205037154334) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 1130522263121756172) (lf 1990819) (lf 1990819))) (node (node (lf 99516071190675) (lf 3228003) (lf 8560262104693537964044) (lf 99516071190675)) (node (lf 103915460010125) (lf 8456503363) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964805) (lf 1134999473396383784) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980484325) (lf 1130511268676403222) (lf 16980484325) (lf 16980484325))) (node (node (lf 18143619751945) (lf 878287699444989976) (lf 9076861015148939018260) (lf 18143619751945)) (node (lf 64324987297813) (lf 1135012667535654928) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 7084369478396991160372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 974965) (lf 1130537658029604902) (lf 974965) (lf 974965)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 1099008061853302892) (lf 4764803079)) (node (lf 303139) (lf 783720904101576748) (lf 1107975676205858852) (lf 303139)) (node (lf 864792845495992488) (lf 774704902915325980) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1728667) (lf 1130484879457419272) (lf 1728667) (lf 1728667))) (node (node (lf 94568470126724) (lf 3350935) (lf 8560181037701221892104) (lf 94568470126724)) (node (lf 31339370061833) (lf 107214598553654) (lf 7969885260326791331908) (lf 31339370061833)) (node (lf 12953575599) (lf 954849988864278558) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309074) (lf 3285391) (lf 891790796242812942) (lf 7822230220957885309074)) (node (lf 61026049810471) (lf 711654505045000208) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 3221487643) (lf 16040911023) (lf 16040911023))) (node (node (lf 101715094462601) (lf 1135014318682636312) (lf 90163174998048) (lf 101715094462601)) (node (lf 9002857885867424759956) (lf 5829873772398985314328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 98964503003188) (lf 119311441748119) (lf 119311441748119)) (node (lf 860249) (lf 134150821412912) (lf 860249) (lf 860249))))) (node (node (node (node (lf 286731) (lf 115457101795695841518534718) (lf 1130512371275055172) (lf 286731)) (node (lf 85835946946058649289785356) (lf 107212853313564) (lf 134148203610144) (lf 85835946946058649289785356)) (node (lf 135802102669463) (lf 7895981166252251250712) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 105561572573248) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 40133852209159) (lf 3522847) (lf 6051198663690790535176) (lf 40133852209159)) (node (lf 125905424130181) (lf 1135014320024813612) (lf 7969876236634862157862) (lf 125905424130181)) (node (lf 2056381) (lf 954848888547278876) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1130531058946473992) (lf 8523620447) (lf 8523620447))) (node (node (lf 18143082831881) (lf 3440973) (lf 828739301008474124) (lf 18143082831881)) (node (lf 8560118005452542083208) (lf 138546787188803) (lf 8781695132953935151192) (lf 8560118005452542083208)) (node (lf 581699) (lf 783718700582027304) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 738671711003901972) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 89620666875920) (lf 8560172033800502018062) (lf 118208171548823)) (node (lf 35737416622097) (lf 819747494782369808) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 1135001672419639340) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 135250333057056) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3260675) (lf 1044943975603830854) (lf 1597587)) (node (lf 86441664369572614550798358) (lf 89620801454110) (lf 972886377069330464) (lf 86441664369572614550798358)) (node (lf 3825655861) (lf 83569326751768) (lf 3825655861) (lf 3825655861)) (node (lf 119311441764505) (lf 116556688949320) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 756688309476966532) (lf 3391789) (lf 7969732104954111623176) (lf 756688309476966532)) (node (lf 100617059377319) (lf 95663954616366) (lf 1107986671322202160) (lf 100617059377319)) (node (lf 4094074925) (lf 756691603649003550) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 738675560435449868) (lf 1925349) (lf 1925349))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 828739301008605196) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 116561454579844) (lf 864783495888109608) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040960235) (lf 1062934734143586324) (lf 16040960235) (lf 16040960235))) (node (node (lf 7896026205551422750854) (lf 105557613084688) (lf 1098959680723746836) (lf 7896026205551422750854)) (node (lf 12282405043) (lf 963865983540641808) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 954858784151896110) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 137999849750566) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221568645) (lf 3244301) (lf 1130537661385048152) (lf 13221568645)) (node (lf 53328528793617) (lf 819747502097350696) (lf 8560036937906308562980) (lf 53328528793617)) (node (lf 3825541145) (lf 711654508132024348) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 116556689047636) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3506485) (lf 1044909887320358920) (lf 42334217707533)) (node (lf 31339370061863) (lf 98966986276916) (lf 1108016358136594480) (lf 31339370061863)) (node (lf 1564735) (lf 7896026205547059920926) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1130533258238197772) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321931657349) (lf 3211625) (lf 9076861010750892507148) (lf 86321931657349)) (node (lf 1062952877763674276) (lf 138551552360572) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933166964745) (lf 7084333445201925619756) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 1044920335768289302) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 48929945329673) (lf 774708756306296856) (lf 1107967979624333334) (lf 48929945329673)) (node (lf 93091568025196665124454420) (lf 6443040784) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834291348) (lf 864790090944610356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974953) (lf 107762541953072) (lf 974953) (lf 974953)))) (node (node (node (lf 2617434119) (lf 3375385) (lf 1099009161364930670) (lf 2617434119)) (node (lf 1368227) (lf 810742495423397932) (lf 7969885242734605287460) (lf 1368227)) (node (lf 864792845361676440) (lf 7084333436405832597532) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 137997836353544) (lf 1810525) (lf 1810525))) (node (node (lf 25840603750407) (lf 3547567) (lf 9002983960264349253640) (lf 25840603750407)) (node (lf 89462576903014139050622984) (lf 107215269232704) (lf 9002902928456405270596) (lf 89462576903014139050622984)) (node (lf 12819226783) (lf 1134993975838244894) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 1130504671069667342) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3252619) (lf 1107963581577822222) (lf 1237015)) (node (lf 91277957943850287122169870) (lf 810733698323546128) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 864785692898099244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941737) (lf 101165472088096) (lf 1941737) (lf 1941737))) (node (node (lf 119307280490633) (lf 734173611149213724) (lf 1062939679260966944) (lf 119307280490633)) (node (lf 1499191) (lf 702645109854011416) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 864791192469504054) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872483031964266987576) (lf 138005219033136) (lf 13872483031964266987576) (lf 13872483031964266987576))))) (node (node (node (node (lf 1138821) (lf 1040481) (lf 1044942876092203076) (lf 1138821)) (node (lf 85837127663780156267462668) (lf 1134996726765027356) (lf 972878680487821344) (lf 85837127663780156267462668)) (node (lf 135802505322663) (lf 9297942723055982067736) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106505241) (lf 954868680561950784) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 40134926082057) (lf 3260709) (lf 747672307484590088) (lf 40134926082057)) (node (lf 6641602578041397330052) (lf 810743601377476654) (lf 8781623047872106397734) (lf 6641602578041397330052)) (node (lf 2056383) (lf 85770363306012) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 1130534357481406472) (lf 8523603999) (lf 8523603999))) (node (node (lf 26939175837705) (lf 3391829) (lf 1044912086343483404) (lf 26939175837705)) (node (lf 3154485291) (lf 116559171977292) (lf 9076870059731589120088) (lf 3154485291)) (node (lf 1630403) (lf 810740296735686696) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 81372115238932) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985488019) (lf 92363473354768) (lf 9076770939857856561166) (lf 100615985488019)) (node (lf 35737416572945) (lf 92367432777744) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 810743596881182766) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 90170355744804) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1071965573368102982) (lf 1409359877)) (node (lf 999886538786652302) (lf 963859941058854942) (lf 1098997064119549984) (lf 999886538786652302)) (node (lf 31339772715033) (lf 1134990677303197720) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311374647448) (lf 138546921832520) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1006739467) (lf 3359023) (lf 747672308155727880) (lf 1006739467)) (node (lf 100617059360903) (lf 107214061682734) (lf 1098986069003108400) (lf 100617059360903)) (node (lf 8389107757) (lf 6420241643651337650206) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 828747552983023628) (lf 1925351) (lf 1925351))) (node (node (lf 29139004497941) (lf 3318163) (lf 1062926485121531916) (lf 29139004497941)) (node (lf 90671650296583557193433100) (lf 1135024762163740739) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1134999473396187176) (lf 1630279) (lf 1630279)) (node (lf 59930162339885) (lf 1107970730417373204) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 31337759301653) (lf 6442999824) (lf 9002749779680795328532) (lf 31337759301653)) (node (lf 16308953267) (lf 98962489376784) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 95663954690094) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805995245751) (lf 891803996086911014) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 1071984265065775208) (lf 11074183301)) (node (lf 53328528777241) (lf 92369916100648) (lf 828752495148138532) (lf 53328528777241)) (node (lf 101717107974297) (lf 6346436651858344083484) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1135024762298269782) (lf 2056413) (lf 2056413))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 7231952413996934955016) (lf 81000834017446539126980612)) (node (lf 57728185999399) (lf 107214598111286) (lf 9076680890955053170744) (lf 57728185999399)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1107962482066153484) (lf 7315693637) (lf 7315693637))) (node (node (lf 117108257235077) (lf 3178861) (lf 675618011578810382) (lf 117108257235077)) (node (lf 1062952877763625100) (lf 783709901133381648) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57729259970569) (lf 783720901618548780) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 1071941933532561430) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 48932092846089) (lf 819744752580083736) (lf 9076545764274534137878) (lf 48932092846089)) (node (lf 134702322573461) (lf 8456339472) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 98964502806580) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986815033) (lf 118757658394672) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 630578716770140168) (lf 10134560903)) (node (lf 29140078370853) (lf 878307491996762156) (lf 9003056033251550101540) (lf 29140078370853)) (node (lf 1007677) (lf 810733699665920028) (lf 1007677) (lf 1007677)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693))) (node (node (lf 9961448981879765196806) (lf 3260741) (lf 9076861008551869251592) (lf 9961448981879765196806)) (node (lf 92919941079177) (lf 105564055797824) (lf 9002983993249698086980) (lf 92919941079177)) (node (lf 4362543153) (lf 6641602578033813061672) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 1130512367651176462) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327059) (lf 3219847) (lf 6789149494732342476814) (lf 30238650327059)) (node (lf 131403384938639) (lf 85770362912784) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827015) (lf 94564443029548) (lf 1827015) (lf 1827015)) (node (lf 16577896691) (lf 138001863180320) (lf 16577896691) (lf 16577896691))) (node (node (lf 972861642219094152) (lf 878294296783290396) (lf 828753594659684384) (lf 972861642219094152)) (node (lf 65424767508503) (lf 711652309108768792) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 100062001201206) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 1130512370469748792) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138823) (lf 1024065) (lf 1071964473856475204) (lf 1138823)) (node (lf 990878240020267148) (lf 756694358199435294) (lf 1098979471933243424) (lf 990878240020267148)) (node (lf 9076653869361651925142) (lf 810731502253277208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332377) (lf 1135012667535917120) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 891787497707929608) (lf 79791760605869319544422404)) (node (lf 8412526040113556504708) (lf 107214061240366) (lf 9076861025044543668262) (lf 8412526040113556504708)) (node (lf 1400987) (lf 963856090620674076) (lf 1400987) (lf 1400987)) (node (lf 6510288929) (lf 698136016963354636) (lf 6510288929) (lf 6510288929))) (node (node (lf 10035172900632860393480) (lf 3359063) (lf 738667307924226060) (lf 10035172900632860393480)) (node (lf 11611234443) (lf 10939777100) (lf 9076897092324469669996) (lf 11611234443)) (node (lf 46734412161093) (lf 819747495990444072) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 882790749048438804) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 107213926793232) (lf 747678904554356756) (lf 118208171532423)) (node (lf 11215908654132681310224) (lf 94562832187408) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 64327403610133) (lf 819750794793762862) (lf 64327403610133) (lf 64327403610133)) (node (lf 1135041812513980596) (lf 891802896575283236) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 2483134469) (lf 3383707) (lf 1107994370387132486) (lf 2483134469)) (node (lf 18144022470681) (lf 1134996726899245086) (lf 1099008059235991584) (lf 18144022470681)) (node (lf 35737953542169) (lf 954846692342661144) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 117656200593484) (lf 761939) (lf 761939))) (node (node (lf 11476787339) (lf 3211569) (lf 7969741112153366380552) (lf 11476787339)) (node (lf 8486285992611741450374) (lf 98961147322420) (lf 1044953867785797680) (lf 8486285992611741450374)) (node (lf 12953559197) (lf 774706005782396958) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 891797947766325260) (lf 1990891) (lf 1990891))) (node (node (lf 46732801187861) (lf 3473761) (lf 9076626823570268815372) (lf 46732801187861)) (node (lf 90673421238059478307602444) (lf 138549404860512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12027736550504384708614) (lf 954855486422417448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13429788191944845393964) (lf 85222217875478) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 48930482233367) (lf 138551552344080) (lf 7969822183543728963604) (lf 48930482233367)) (node (lf 64324987412517) (lf 100064014286864) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 963865986225324078) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805928128694) (lf 1130531060959739942) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1105927) (lf 3457297) (lf 1108013062084804712) (lf 1105927)) (node (lf 35736342700049) (lf 1134999476013858856) (lf 1044925280483147812) (lf 35736342700049)) (node (lf 106115288703145) (lf 6420241642551826022428) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056415) (lf 1130480481410842632) (lf 2056415) (lf 2056415))) (node (node (lf 85771370446980) (lf 3359035) (lf 7305793433487435923464) (lf 85771370446980)) (node (lf 57727649128485) (lf 100062001127478) (lf 8781623057767711047736) (lf 57727649128485)) (node (lf 4228243487) (lf 954849988058906654) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 698140415144149006) (lf 6778560549) (lf 6778560549))) (node (node (lf 117110136348821) (lf 3342701) (lf 747675606019473422) (lf 117110136348821)) (node (lf 26941189316623) (lf 954846689523597328) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181279307) (lf 810742497369554988) (lf 7181279307) (lf 7181279307)) (node (lf 1958119) (lf 90170355646496) (lf 1958119) (lf 1958119))) (node (node (lf 84628054252200188107194376) (lf 89620398997528) (lf 9076626829067826954262) (lf 84628054252200188107194376)) (node (lf 134702591025301) (lf 117656200593424) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 954862083492184116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958521) (lf 129752774836272) (lf 958521) (lf 958521)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 8559919828922833928200) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 107213927055404) (lf 972868784883105830) (lf 88255274378863047984037892)) (node (lf 417835) (lf 819740898920677404) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1130504670667014152) (lf 8389369933) (lf 8389369933))) (node (node (lf 96217938911367) (lf 3211591) (lf 8707502790911056789516) (lf 96217938911367)) (node (lf 128104447402121) (lf 1135012667535679552) (lf 8560262136579375169606) (lf 128104447402121)) (node (lf 106115624304824) (lf 7895981175048344272936) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231))) (node (node (lf 84023517438318590189256710) (lf 3539325) (lf 972855590743572494) (lf 84023517438318590189256710)) (node (lf 1071961176664260750) (lf 819741997224149008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1958031) (lf 94564443062316) (lf 1958031) (lf 1958031)) (node (lf 16577880243) (lf 118757658394656) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 878297595318222876) (lf 1107976775717404704) (lf 237595)) (node (lf 93696104730989123407855654) (lf 6641584554839210524696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 963870382258569270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 114852565098911132447113276) (lf 1062950677531951160) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 1139548160517701820) (lf 1107986671322202139) (lf 90117)) (node (lf 1269899) (lf 107212853280796) (lf 127550328537120) (lf 1269899)) (node (lf 105015777091751) (lf 756688308737998872) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106603593) (lf 954868679756546112) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7969633025762309292040) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 107213927219244) (lf 7969822193439333613606) (lf 125905692598437)) (node (lf 1548467) (lf 954848888547246108) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 972862740790706184) (lf 16980353181) (lf 16980353181))) (node (node (lf 9346855575561) (lf 3457353) (lf 738667307118886924) (lf 9346855575561)) (node (lf 828755251310133384) (lf 117660831105096) (lf 9076843028238220197958) (lf 828755251310133384)) (node (lf 12953551032) (lf 7084333443002902364200) (lf 12953551032) (lf 12953551032)) (node (lf 6912794663) (lf 1130485979774369812) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 3506559) (lf 9002839848374808018958) (lf 118207768879251)) (node (lf 26941189365777) (lf 86869874556944) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839167571) (lf 954857687458938924) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 129752774836256) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1335435) (lf 3195139) (lf 972886377069330459) (lf 1335435)) (node (lf 18144022421519) (lf 819744752982736926) (lf 1062957271447273504) (lf 18144022421519)) (node (lf 35737953558581) (lf 819738703521300504) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287234073) (lf 963886874261880904) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 756688309476966532) (lf 3424553) (lf 6125057697579801018376) (lf 756688309476966532)) (node (lf 88859811084653856798556166) (lf 954858789453594670) (lf 1044936275599491120) (lf 88859811084653856798556166)) (node (lf 4362575925) (lf 6420223629252828135454) (lf 4362575925) (lf 4362575925)) (node (lf 843811) (lf 85221546655756) (lf 843811) (lf 843811))) (node (node (lf 10134659219) (lf 3539287) (lf 8560036924712169029644) (lf 10134659219)) (node (lf 1417261) (lf 116561319559252) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 864783492264230952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241449) (lf 1130522263658627092) (lf 15638241449) (lf 15638241449))) (node (node (lf 7896026205551489900690) (lf 100066497314832) (lf 1044916484389994516) (lf 7896026205551489900690)) (node (lf 7717953587) (lf 864786790262095888) (lf 7717953587) (lf 7717953587)) (node (lf 102762974708232082422267924) (lf 7896071250339426730030) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 1071946881670430756) (lf 2023543) (lf 2023543)))) (node (node (node (lf 9463472261) (lf 3293449) (lf 1130533263338471512) (lf 9463472261)) (node (lf 35736342749209) (lf 774711505823563816) (lf 747687701318516772) (lf 35736342749209)) (node (lf 35737953443865) (lf 1134990677437808664) (lf 35737953443865) (lf 35737953443865)) (node (lf 778267) (lf 9298122900026426048596) (lf 778267) (lf 778267))) (node (node (lf 42333143932939) (lf 3391797) (lf 882780298319101960) (lf 42333143932939)) (node (lf 31338833174565) (lf 98962489499700) (lf 1062977062656868400) (lf 31338833174565)) (node (lf 12684992669) (lf 7896017198347805163550) (lf 12684992669) (lf 12684992669)) (node (lf 1597603) (lf 1044920335097200652) (lf 1597603) (lf 1597603))) (node (node (lf 117108257235091) (lf 3309923) (lf 8707836057283482812428) (lf 117108257235091)) (node (lf 130304812884133) (lf 13087260768) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729259987013) (lf 92367433236520) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 891797948437413910) (lf 15906676909) (lf 15906676909))) (node (node (lf 31338296188949) (lf 734173610880778264) (lf 828744798566613014) (lf 31338296188949)) (node (lf 93089501971846011145191444) (lf 105561572507664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 819754093328646196) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913385) (lf 1130538757541249062) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1543626759) (lf 3211543) (lf 1130537662727225452) (lf 1543626759)) (node (lf 319523) (lf 783720897659125804) (lf 7969822192339821985828) (lf 319523)) (node (lf 864792845495992472) (lf 7895981168451274506268) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 698140414741495816) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 3375425) (lf 8560262102494514708488) (lf 1171471)) (node (lf 57728186064937) (lf 107215269199936) (lf 8560181070686570725444) (lf 57728186064937)) (node (lf 12953575583) (lf 954849990877544478) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 747682759824424974) (lf 16443613413) (lf 16443613413))) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 1044913185855111182) (lf 7822230218758660702340)) (node (lf 61026049777679) (lf 756690501989793808) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 819749696624312364) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960233) (lf 10402267168) (lf 16040960233) (lf 16040960233))) (node (node (lf 119307280507017) (lf 89620399243288) (lf 828752495148040224) (lf 119307280507017)) (node (lf 9002839869819446395028) (lf 6346382606463792283672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1135006070600597556) (lf 122610110881991) (lf 122610110881991)) (node (lf 860217) (lf 138005084799024) (lf 860217) (lf 860217))))) (node (node (node (node (lf 286739) (lf 1040509) (lf 972885277557686299) (lf 286739)) (node (lf 85837127537679366701088780) (lf 89620667432988) (lf 135247849455648) (lf 85837127537679366701088780)) (node (lf 100617327796375) (lf 774702705234247704) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 105559559340096) (lf 6510288983) (lf 6510288983))) (node (node (lf 22541666230281) (lf 3178789) (lf 9002677715489687502856) (lf 22541666230281)) (node (lf 99517413499013) (lf 94568939765804) (lf 7969885243834116915238) (lf 99517413499013)) (node (lf 1564851) (lf 963856087936237596) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 1062934733338279944) (lf 6510338079) (lf 6510338079))) (node (node (lf 26939175854089) (lf 3457357) (lf 882782497342226444) (lf 26939175854089)) (node (lf 1044936279962468488) (lf 138551552344136) (lf 8781713147352444665944) (lf 1044936279962468488)) (node (lf 614467) (lf 9297942731852075089960) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 747682760227078164) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 107212852920336) (lf 8560181040999756775438) (lf 100615582834823)) (node (lf 35737416605737) (lf 864783491727163408) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 94566456492076) (lf 14295916691) (lf 14295916691)) (node (lf 68727329169461) (lf 138005219033120) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 1130531063107223622) (lf 7158066364012550996100)) (node (lf 86441664369572614550798350) (lf 86866519416862) (lf 1044943972181000224) (lf 86441664369572614550798350)) (node (lf 35737953558569) (lf 1134990677303164952) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564376788) (lf 117654187327560) (lf 14564376788) (lf 14564376788))) (node (node (lf 92369178402950) (lf 3440941) (lf 8560027915313891016712) (lf 92369178402950)) (node (lf 96218610196615) (lf 107214061436974) (lf 891820483057057840) (lf 96218610196615)) (node (lf 4094074909) (lf 7895963155152276619294) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 747682759690207244) (lf 1990885) (lf 1990885))) (node (node (lf 1220629) (lf 3473755) (lf 891789696731316236) (lf 1220629)) (node (lf 59926672416805) (lf 116559172321364) (lf 59926672416805) (lf 59926672416805)) (node (lf 125357547602052) (lf 954855485617012776) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 1130533258775068692) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253401) (lf 13086851088) (lf 1107966880112705556) (lf 1253401)) (node (lf 12148170899) (lf 95663954444304) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771155) (lf 95663954657326) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826975260759) (lf 1130504672680280102) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 1130538760896692312) (lf 10000375941)) (node (lf 53330676293663) (lf 864783498371137576) (lf 8707610890496253411364) (lf 53330676293663)) (node (lf 94298575369917379513745432) (lf 7895918118056491204636) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827037) (lf 1135023662786642004) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3522869) (lf 1062924286098276360) (lf 42334217805837)) (node (lf 26940786663433) (lf 98964502765620) (lf 1108019656671526960) (lf 26940786663433)) (node (lf 4362592311) (lf 819742000042917918) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 1071941932861472780) (lf 7852597349) (lf 7852597349))) (node (node (lf 99516339658901) (lf 3228009) (lf 9076897039547911536652) (lf 99516339658901)) (node (lf 1062944631225090188) (lf 702645106632753168) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259986953) (lf 783720898263105580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188937) (lf 878296495538143256) (lf 738672805482364950) (lf 31338296188937)) (node (lf 93091568025198314593222676) (lf 8456306704) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 864790092957876276) (lf 1761367) (lf 1761367)) (node (lf 974937) (lf 138001863180336) (lf 974937) (lf 974937)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 1130537662861443182) (lf 4764917767)) (node (lf 1400995) (lf 878300894926897196) (lf 8560262117887677497380) (lf 1400995)) (node (lf 499763) (lf 783712101901647900) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 738675560167014408) (lf 6510321749) (lf 6510321749))) (node (node (lf 81604190059559036492267526) (lf 3178821) (lf 9076770936559321677832) (lf 81604190059559036492267526)) (node (lf 89464347826477860678582308) (lf 954868679756505152) (lf 8560262135479863541828) (lf 89464347826477860678582308)) (node (lf 864796144030826654) (lf 86869875097630) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16443547813) (lf 882790748645785614) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 3375481) (lf 738668407435853838) (lf 30238650343447)) (node (lf 96218744414351) (lf 864776894657298448) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663175) (lf 864785694911365164) (lf 1663175) (lf 1663175)) (node (lf 15973843176) (lf 138001057775648) (lf 15973843176) (lf 15973843176))) (node (node (lf 119309428007061) (lf 711654507528044572) (lf 1098968476816801824) (lf 119309428007061)) (node (lf 31339772796967) (lf 702645111196188696) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 100062001168438) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024123) (lf 882806692436803640) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 1040449) (lf 1130531062973005892) (lf 1204357)) (node (lf 103914386137229) (lf 89620667678748) (lf 1044936275599491104) (lf 103914386137229)) (node (lf 135801968320663) (lf 783709906502271000) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 954868682575216704) (lf 5973401625) (lf 5973401625))) (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 74770012176392) (lf 79790579942186610048679940)) (node (lf 8412526040113757855906) (lf 819750800632234030) (lf 9002983976757023670310) (lf 8412526040113757855906)) (node (lf 1466539) (lf 7896161312436369653788) (lf 1466539) (lf 1466539)) (node (lf 1827031) (lf 1098963530357309448) (lf 1827031) (lf 1827031))) (node (node (lf 26940249612301) (lf 3424597) (lf 1062926485121400844) (lf 26940249612301)) (node (lf 3154468875) (lf 116553870311491) (lf 9076897081329353392216) (lf 3154468875)) (node (lf 1663171) (lf 7822230227550390878248) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 137998641790996) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171532435) (lf 107213658325008) (lf 9076861011850404134926) (lf 118208171532435)) (node (lf 91880723694654925561987088) (lf 783720896249823248) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 810743598894448686) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 137999715532836) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1130534361642156102) (lf 2483101701)) (node (lf 999903581552459926) (lf 89620801650718) (lf 1108004263508508704) (lf 999903581552459926)) (node (lf 3825655849) (lf 83571340050456) (lf 3825655849) (lf 3825655849)) (node (lf 14564376728) (lf 116554675683404) (lf 14564376728) (lf 14564376728))) (node (node (lf 9597722763) (lf 3408175) (lf 6789149491433807593480) (lf 9597722763)) (node (lf 127005875364007) (lf 819754099167117364) (lf 972886377069330480) (lf 127005875364007)) (node (lf 8389107741) (lf 774706002426953758) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130504670935449612) (lf 1990887) (lf 1990887))) (node (node (lf 46731190542357) (lf 3375457) (lf 1098955282677366796) (lf 46731190542357)) (node (lf 90673421184014633310388236) (lf 117656200593475) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12027664485213765386246) (lf 92367433039912) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792233005) (lf 1130538756333289492) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346069) (lf 13087014928) (lf 9002758786880050085908) (lf 48929945346069)) (node (lf 8929043885775664726162) (lf 98964502642704) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237781) (lf 95665967956014) (lf 121510599237781) (lf 121510599237781)) (node (lf 135805189939383) (lf 1130512369261789222) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221666949) (lf 3260687) (lf 1130534363923857512) (lf 13221666949)) (node (lf 35736342732817) (lf 92369916264488) (lf 882795691481890852) (lf 35736342732817)) (node (lf 106115288719529) (lf 756690504137375772) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810587) (lf 138546921832544) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 3473719) (lf 7305739390291907379208) (lf 95118293049483)) (node (lf 57727112241161) (lf 100060658950198) (lf 7969885253729721565240) (lf 57727112241161)) (node (lf 4228309039) (lf 864777998329970718) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1107970729880502284) (lf 7315693605) (lf 7315693605))) (node (node (lf 117110136316053) (lf 3195245) (lf 675618012652552206) (lf 117110136316053)) (node (lf 1433647) (lf 810731499300257808) (lf 1433647) (lf 1433647)) (node (lf 57730333745161) (lf 810742496027377708) (lf 57730333745161) (lf 57730333745161)) (node (lf 1648378493627318318) (lf 1130534358420930582) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84626873552489231146975240) (lf 864780748853870616) (lf 828744798566744086) (lf 84626873552489231146975240)) (node (lf 103916265447589) (lf 116554675683344) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 954862082686812212) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986683961) (lf 138003205521456) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 6124949611188743929864) (lf 11208302727)) (node (lf 29140078338053) (lf 94568939323436) (lf 9076843009546522525732) (lf 29140078338053)) (node (lf 516147) (lf 7822230220953321111580) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 85221278351368) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911371) (lf 3293509) (lf 9076897037348888281096) (lf 96217938911371)) (node (lf 128104447402149) (lf 105559559266368) (lf 9076770969544670511172) (lf 128104447402149)) (node (lf 4362543137) (lf 7084324435803647606824) (lf 4362543137) (lf 4362543137)) (node (lf 7986815079) (lf 972862741193359374) (lf 7986815079) (lf 7986815079))) (node (node (lf 30238650327047) (lf 3416479) (lf 7969741115451901263886) (lf 30238650327047)) (node (lf 855780147877691534) (lf 756691601501437968) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1958087) (lf 94566456295468) (lf 1958087) (lf 1958087)) (node (lf 16443662547) (lf 108862053597216) (lf 16443662547) (lf 16443662547))) (node (node (lf 972878684850667668) (lf 774708756574732316) (lf 1044926379994693664) (lf 972878684850667668)) (node (lf 30239992635415) (lf 7895918115857467949080) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571270) (lf 100064014467126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 1130522266074546232) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204359) (lf 8389402689) (lf 1130534361507938372) (lf 1204359)) (node (lf 990895282651873428) (lf 774708756708950046) (lf 1107986671322202144) (lf 990895282651873428)) (node (lf 9076626847213796245654) (lf 810731504266543128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 105561572769856) (lf 5973385289) (lf 5973385289))) (node (node (lf 79791760605869320014209030) (lf 3227943) (lf 972852292208558088) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 95662612267043) (lf 9076897053841562697766) (lf 1368103)) (node (lf 2056363) (lf 1134992876326617116) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517664) (lf 698139315498287116) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10035244966473436872716) (lf 3408215) (lf 9002749775282748817420) (lf 10035244966473436872716)) (node (lf 15772000427) (lf 8456339523) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 7896026211044618059816) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274537) (lf 1130511268542185492) (lf 7047274537) (lf 7047274537))) (node (node (lf 118209782210711) (lf 95668450738192) (lf 81367081943060) (lf 118209782210711)) (node (lf 11215908654132547092496) (lf 94563100622864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 7896026214343152943150) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513849524) (lf 1130512369127571492) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 1130538759688732742) (lf 4630618117)) (node (lf 18144022470673) (lf 1134993975838007326) (lf 1108015258624950304) (lf 18144022470673)) (node (lf 4362543157) (lf 963853889584152600) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 138546787385420) (lf 1007709) (lf 1007709))) (node (node (lf 13624500363) (lf 3244337) (lf 8560036922513145774088) (lf 13624500363)) (node (lf 8486322021408760414342) (lf 107214463926324) (lf 1062968266563715120) (lf 8486322021408760414342)) (node (lf 16980123837) (lf 6715398556030482104350) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1130512367516958732) (lf 1925315) (lf 1925315))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 7305793435686459179020) (lf 83418980732527781374738436)) (node (lf 95119232770189) (lf 138546787385411) (lf 95119232770189) (lf 95119232770189)) (node (lf 15503909063) (lf 954855488435683368) (lf 15503909063) (lf 15503909063)) (node (lf 13429788191944442740780) (lf 137998776008726) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 31337759301641) (lf 10939777040) (lf 7969876226739257507860) (lf 31337759301641)) (node (lf 31339638464533) (lf 105557948629008) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 1135002771931267118) (lf 134705007206549) (lf 134705007206549)) (node (lf 1112522164304265398) (lf 1062940781927301158) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3490065) (lf 1130538761970434152) (lf 1006706695)) (node (lf 53328528744465) (lf 92369916510248) (lf 1062939679261065252) (lf 53328528744465)) (node (lf 106115288703129) (lf 6641602571436743295004) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 698136016694919176) (lf 1826971) (lf 1826971))) (node (node (lf 94567463469188) (lf 3391803) (lf 7969876220142187741192) (lf 94567463469188)) (node (lf 31338833158153) (lf 107214598307894) (lf 9076770962947600744504) (lf 31338833158153)) (node (lf 8523341871) (lf 86867861667870) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 1130485979371716622) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283269) (lf 3162479) (lf 78068547059726) (lf 117110136283269)) (node (lf 61026184060967) (lf 963853888912556048) (lf 61026184060967) (lf 61026184060967)) (node (lf 1925323) (lf 810742499382820908) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 137999715434528) (lf 16040911023) (lf 16040911023))) (node (node (lf 84122774184073) (lf 83569326710808) (lf 9076770944255903072278) (lf 84122774184073)) (node (lf 134702322458773) (lf 138546787385360) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 963869282746941492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852597337) (lf 138004547862576) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 8707493781512778776584) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 954870334929666092) (lf 1044926379994775590) (lf 88255274414891845003001860)) (node (lf 417819) (lf 819740900531290140) (lf 417819) (lf 417819)) (node (lf 6241755165) (lf 882790748243132424) (lf 6241755165) (lf 6241755165))) (node (node (lf 10671480967) (lf 3227975) (lf 666609712812425228) (lf 10671480967)) (node (lf 101716168319113) (lf 105564056043584) (lf 8707836089169320017990) (lf 101716168319113)) (node (lf 106115624304824) (lf 774711501327269928) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 1071941932995690510) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 3359103) (lf 1062927584633159694) (lf 84023517546404981246148614)) (node (lf 1071961176664227982) (lf 864777994168942608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13624729743) (lf 1135001672419475500) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 118755510911008) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 878300893853155356) (lf 101158828245024) (lf 253979)) (node (lf 93696104730989123407855638) (lf 6715371531134182948888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 963870384271835190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527037) (lf 1130533261190987832) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 90119) (lf 9335178535360133824700) (lf 1130538758749208632) (lf 90119)) (node (lf 1286173) (lf 89620667269148) (lf 129749620228128) (lf 1286173)) (node (lf 101717107859607) (lf 774702703623634968) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 963875879145504832) (lf 5973401685) (lf 5973401685))) (node (node (lf 1122313) (lf 3473695) (lf 8559928836122088685576) (lf 1122313)) (node (lf 99517145063557) (lf 1135001675037114412) (lf 9076626837863919976486) (lf 99517145063557)) (node (lf 1548459) (lf 85768350007324) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 1130522262853320712) (lf 1826911) (lf 1826911))) (node (node (lf 18143082831885) (lf 3375437) (lf 747674506507845644) (lf 18143082831885)) (node (lf 1044936279962468516) (lf 6443040835) (lf 9076861042636729712710) (lf 1044936279962468516)) (node (lf 1597507) (lf 783718698971414568) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 137998641659924) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 89620398407696) (lf 7305793436785970806798) (lf 87421443301511)) (node (lf 35737416622121) (lf 774711497837576208) (lf 35737416622121) (lf 35737416622121)) (node (lf 7718215763) (lf 963864884700430380) (lf 7718215763) (lf 7718215763)) (node (lf 8389566517) (lf 130852286480416) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1597579) (lf 3219847) (lf 972886381565771846) (lf 1597579)) (node (lf 86440483642843358226989070) (lf 864780749256523806) (lf 1098986069003108384) (lf 86440483642843358226989070)) (node (lf 31339772813353) (lf 864774697781821464) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 116554675683400) (lf 6510288921) (lf 6510288921))) (node (node (lf 83572078723204) (lf 3457321) (lf 738665108900970504) (lf 83572078723204)) (node (lf 88859811120682653817520134) (lf 963865988708352046) (lf 1062950674377408560) (lf 88859811120682653817520134)) (node (lf 4362575917) (lf 6715371534432717832222) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 76974068596748) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 12013707411) (lf 3359067) (lf 8707610877302113878028) (lf 12013707411)) (node (lf 26941055131685) (lf 1135023665269669972) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115943859833552900) (lf 864783493874843688) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542568) (lf 1044920335634071572) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7896026202252887867526) (lf 100060054863888) (lf 1062930883167911956) (lf 7896026202252887867526)) (node (lf 7717969971) (lf 95662343831568) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 864786792409727022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 1107975678689460260) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 1071975468972752984) (lf 10000343173)) (node (lf 53328528793625) (lf 783718705078321192) (lf 6789149506826970382372) (lf 53328528793625)) (node (lf 4362543145) (lf 6346391615862070296604) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 963886876946251860) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3424565) (lf 891787497708060680) (lf 24740957921293)) (node (lf 22542605918217) (lf 107214464090164) (lf 1108013059601662000) (lf 22542605918217)) (node (lf 16980091053) (lf 810734800788160542) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 1130531059214909452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 99516339626131) (lf 3342691) (lf 9076770938758344933388) (lf 99516339626131)) (node (lf 130303739076749) (lf 138549404876924) (lf 130303739076749) (lf 130303739076749)) (node (lf 40136939708425) (lf 1134999473530830888) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484269) (lf 1130512368188047382) (lf 16980484269) (lf 16980484269))) (node (node (lf 48930482233365) (lf 878288798956634136) (lf 891795194289324054) (lf 48930482233365)) (node (lf 93091568025198314593337380) (lf 116553870278672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 819754094670823476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913369) (lf 101165472088112) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617368583) (lf 3277079) (lf 1108015261108060268) (lf 2617368583)) (node (lf 417827) (lf 878297596391964716) (lf 7305793448880598712356) (lf 417827)) (node (lf 833265998702641304) (lf 774704904257503260) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1663131) (lf 1130485978969063432) (lf 1663131) (lf 1663131))) (node (node (lf 25840603766799) (lf 3408193) (lf 8707836055084459556872) (lf 25840603766799)) (node (lf 57727649128457) (lf 105564055633984) (lf 8707755023276515573828) (lf 57727649128457)) (node (lf 12819292335) (lf 963857188119035934) (lf 12819292335) (lf 12819292335)) (node (lf 15906676933) (lf 1130494775464869902) (lf 15906676933) (lf 15906676933))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 1062927584633028622) (lf 7822230220957683957892)) (node (lf 91276186993368266130636814) (lf 774704900767711248) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052438445024641036) (lf 819749698637578284) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958125) (lf 8254783520) (lf 1958125) (lf 1958125))) (node (node (lf 119309428007063) (lf 83571339976728) (lf 972867685371379744) (lf 119309428007063)) (node (lf 9002857884217955877012) (lf 7084252369413516525592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 864791190456238134) (lf 122610110881943) (lf 122610110881943)) (node (lf 729145) (lf 135247849455643) (lf 729145) (lf 729145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849825) (lf 972885282054144068) (lf 77978150488493595035746308)) (node (lf 85837127663781805736280084) (lf 85768349966364) (lf 882806686598234144) (lf 85837127663781805736280084)) (node (lf 135801968418983) (lf 774702707247513624) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348761) (lf 105561572606016) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 40133852274697) (lf 3195173) (lf 6789077433839769534472) (lf 40133852274697)) (node (lf 125906229502117) (lf 94566456254508) (lf 8560262118987189125158) (lf 125906229502117)) (node (lf 1564843) (lf 85768350040092) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1130533257969762312) (lf 8523604055) (lf 8523604055))) (node (node (lf 26940249612303) (lf 3490125) (lf 891789696731185164) (lf 26940249612303)) (node (lf 1044936279962452104) (lf 13087260744) (lf 9003074076237361938520) (lf 1044936279962452104)) (node (lf 680003) (lf 783718702595293224) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 1130494775867523092) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 107212987154448) (lf 8560262105793049591822) (lf 118207768879239)) (node (lf 26941055115281) (lf 92363808899088) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309215443) (lf 1135001672554086444) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576213) (lf 747687708499165220) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 3326211) (lf 1062958374113345606) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 954852741804097566) (lf 1107994367903711264) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 83571340017688) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311374647448) (lf 138546787385416) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 92369178402948) (lf 3457325) (lf 9002749773083725561864) (lf 92369178402948)) (node (lf 127005338443943) (lf 1135002774548742190) (lf 972885277557686320) (lf 127005338443943)) (node (lf 8389107765) (lf 756691605259616286) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 85221546786828) (lf 1876163) (lf 1876163))) (node (node (lf 15944596496403) (lf 3490139) (lf 972854491231944716) (lf 15944596496403)) (node (lf 59926672416781) (lf 116556688949315) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026937276495052932) (lf 963862685005971496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9224444023324234301610) (lf 1071941933398343700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 18143619768341) (lf 117653515821072) (lf 6125057704176870785044) (lf 18143619768341)) (node (lf 16308936883) (lf 95665967710224) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 1135002771931070510) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975260727) (lf 882796796832153638) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 1062977065811017832) (lf 11074117765)) (node (lf 18143888220177) (lf 92363808899107) (lf 9002758795676143108132) (lf 18143888220177)) (node (lf 106115288719541) (lf 711654509474201628) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1135024762163822678) (lf 1810643) (lf 1810643))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 1098953083654111240) (lf 80999653353768227677749252)) (node (lf 57727649128487) (lf 864791194952532022) (lf 7305793459875714990136) (lf 57727649128487)) (node (lf 4362592303) (lf 819742002056183838) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 1098963530625744908) (lf 7047258181) (lf 7047258181))) (node (node (lf 117108525703317) (lf 3309929) (lf 666610812324053006) (lf 117108525703317)) (node (lf 1062952877763674252) (lf 711652306021711888) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57730333745221) (lf 7895990184446622285868) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324271) (lf 1062934734277804054) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48930482233353) (lf 783715955561054232) (lf 9076536757075279380502) (lf 48930482233353)) (node (lf 101716973740197) (lf 116553870311440) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 954862082686779444) (lf 65426915254343) (lf 65426915254343)) (node (lf 974905) (lf 108862053597232) (lf 974905) (lf 974905)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 1130538762373087342) (lf 4765048839)) (node (lf 1466531) (lf 819749701120606252) (lf 8707836070477622345764) (lf 1466531)) (node (lf 499755) (lf 783712103512260636) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1130493675550572552) (lf 6510321741) (lf 6510321741))) (node (node (lf 9961376916589078724614) (lf 3195205) (lf 9003056017858387312648) (lf 9961376916589078724614)) (node (lf 89464347826477860678565896) (lf 954870336271843392) (lf 8707836088069808390212) (lf 89464347826477860678565896)) (node (lf 1581121) (lf 1134993975972691998) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1130511268139532302) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 3449251) (lf 9076536752677232869390) (lf 47830836387863)) (node (lf 131403384971431) (lf 954848888546885648) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958091) (lf 94563100852268) (lf 1958091) (lf 1958091)) (node (lf 1990771) (lf 107762541953056) (lf 1990771) (lf 1990771))) (node (node (lf 119309428007049) (lf 878288799225069596) (lf 1107975676205760544) (lf 119309428007049)) (node (lf 31339772698647) (lf 702645113209454616) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 100064014434358) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1130511270958104632) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335429) (lf 8523620417) (lf 1062957274601717828) (lf 1335429)) (node (lf 121506572181645) (lf 85770363232284) (lf 1062950674377408544) (lf 121506572181645)) (node (lf 7010591510958326464662) (lf 6715425574329711493144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 963875879816708160) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 828737101985218568) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 864786796906020910) (lf 9076770953051996094502) (lf 8412490009117514285188)) (node (lf 1466523) (lf 954848889352650780) (lf 1466523) (lf 1466523)) (node (lf 14967038111) (lf 1130537656016338952) (lf 14967038111) (lf 14967038111))) (node (node (lf 26940249612297) (lf 3473749) (lf 1098955282677235724) (lf 26940249612297)) (node (lf 7181033515) (lf 6443073603) (lf 9076861061328427384936) (lf 7181033515)) (node (lf 1728707) (lf 810740298346299432) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 828747553519894548) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782145171) (lf 94568939094032) (lf 9076897040647423164430) (lf 118209782145171)) (node (lf 11215908654132681343016) (lf 810742494416699408) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 64327403610181) (lf 7084369475098456277038) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 828752501791981604) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1098987171132375110) (lf 4630585349)) (node (lf 999903581552459918) (lf 86867861594142) (lf 1099005860212703264) (lf 999903581552459918)) (node (lf 3825655833) (lf 7896161310237346398232) (lf 3825655833) (lf 3825655833)) (node (lf 14564360344) (lf 1135023662652096588) (lf 14564360344) (lf 14564360344))) (node (node (lf 11476770955) (lf 3457327) (lf 7231871349203642138632) (lf 11476770955)) (node (lf 6715398561535624495238) (lf 864790095440904244) (lf 1044943972181000240) (lf 6715398561535624495238)) (node (lf 12953559221) (lf 7895981169550786134046) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 882790748511567884) (lf 1892547) (lf 1892547))) (node (node (lf 46732801155093) (lf 3408225) (lf 1107962482066325516) (lf 46732801155093)) (node (lf 90673421238059478307651596) (lf 117660831432790) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12027736542807803314182) (lf 92365419806760) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13429788191944845590572) (lf 82471626735638) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 18143619768329) (lf 138549404860432) (lf 972858889278455828) (lf 18143619768329)) (node (lf 1482805) (lf 100060658843664) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 954858784957300782) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805928259798) (lf 1130522264866586662) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221798021) (lf 3375377) (lf 1099005862830047336) (lf 13221798021)) (node (lf 53328528777233) (lf 92365419733032) (lf 891802890870849572) (lf 53328528777233)) (node (lf 106115288719513) (lf 756690505747988508) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 138003205521435) (lf 1827027) (lf 1827027))) (node (node (lf 95118293049477) (lf 3506487) (lf 7969822176946659196936) (lf 95118293049477)) (node (lf 31339370061861) (lf 963877534855512118) (lf 8560262128882793775160) (lf 31339370061861)) (node (lf 4228309023) (lf 86867861635102) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1107962482402443276) (lf 7852564549) (lf 7852564549))) (node (node (lf 99516339626117) (lf 3244397) (lf 9076473702282449567758) (lf 99516339626117)) (node (lf 26941189349415) (lf 864774695634010128) (lf 26941189349415) (lf 26941189349415)) (node (lf 12101460469257547055112) (lf 7822230229749414133804) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958123) (lf 1130537656955863062) (lf 1958123) (lf 1958123))) (node (node (lf 84628054252200188107210772) (lf 878307490654584856) (lf 1098960780235505686) (lf 84628054252200188107210772)) (node (lf 101716973625493) (lf 116556688949264) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 98962489573428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958569) (lf 127553751547952) (lf 958569) (lf 958569)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 630578717843881992) (lf 13355786375)) (node (lf 88253503491431971867082756) (lf 94563100622883) (lf 9076861023945032040484) (lf 88253503491431971867082756)) (node (lf 516139) (lf 810733701276532764) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 137997836484616) (lf 8389369941) (lf 8389369941))) (node (node (lf 10671480971) (lf 3342661) (lf 639588115048153100) (lf 10671480971)) (node (lf 101716168335497) (lf 107215269396544) (lf 9076843027138708570180) (lf 101716168335497)) (node (lf 4362477601) (lf 774711499716657192) (lf 4362477601) (lf 4362477601)) (node (lf 7047274567) (lf 1044920335231418382) (lf 7047274567) (lf 7047274567))) (node (node (lf 47830836371463) (lf 3441021) (lf 9076545759876487626766) (lf 47830836371463)) (node (lf 1071961176664260774) (lf 774706000279355408) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1630351) (lf 954857684640301100) (lf 1630351) (lf 1630351)) (node (lf 16443662515) (lf 138001997414432) (lf 16443662515) (lf 16443662515))) (node (node (lf 972878684850667656) (lf 878296495806578716) (lf 1071947978161569824) (lf 972878684850667656)) (node (lf 65424633159703) (lf 711652310450946072) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 954863183003811894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 1044936279022436408) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335431) (lf 794689) (lf 1130537660042870852) (lf 1335431)) (node (lf 990895282651873420) (lf 878296495940796446) (lf 891820483057057824) (lf 990895282651873420)) (node (lf 9076653869361651826838) (lf 7084369463003828371480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 1135012667670364224) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 79791760605869320014209028) (lf 3260711) (lf 1044909887320227848) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 95668450983982) (lf 882806686598234160) (lf 30239724216359)) (node (lf 2056347) (lf 85770363469852) (lf 2056347) (lf 2056347)) (node (lf 843877) (lf 1130484879725854732) (lf 843877) (lf 843877))) (node (node (lf 10035244966473436872712) (lf 3424599) (lf 9076536751577721241612) (lf 10035244966473436872712)) (node (lf 11745452171) (lf 963886881576763476) (lf 11745452171) (lf 11745452171)) (node (lf 46734412128261) (lf 819747497601056808) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047028777) (lf 891797948303196180) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782145159) (lf 95662008287248) (lf 828743699054985236) (lf 118209782145159)) (node (lf 1466419) (lf 963864884028997648) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 819750796135940142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1103514964915290292) (lf 972867689868099620) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3211529) (lf 1044953871208480856) (lf 2483200005)) (node (lf 35736342749213) (lf 89620801896478) (lf 1099009158747635744) (lf 35736342749213)) (node (lf 31339638497305) (lf 963853891597418520) (lf 31339638497305) (lf 31339638497305)) (node (lf 778323) (lf 8456503372) (lf 778323) (lf 778323))) (node (node (lf 7453250302387237781643) (lf 3309873) (lf 9002758780282980319240) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 954862087988478004) (lf 1071975465952673840) (lf 8486322024707295297670)) (node (lf 12685058221) (lf 7084333437505344225310) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 972862741059141644) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840614172431630340) (lf 3162467) (lf 7969876222341210996748) (lf 83418980840614172431630340)) (node (lf 130303739125925) (lf 138551552344160) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430036103) (lf 963862685677174824) (lf 14430036103) (lf 14430036103)) (node (lf 16980484331) (lf 1130504671606538262) (lf 16980484331) (lf 16980484331))) (node (node (lf 48929945346057) (lf 8456265744) (lf 9002983966861419020308) (lf 48929945346057)) (node (lf 64325255864357) (lf 963875879145439248) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 95665968119854) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805122822326) (lf 1071947981182058534) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1071986464089030764) (lf 1543577607)) (node (lf 53330676293657) (lf 107213659029544) (lf 1071946878650023972) (lf 53330676293657)) (node (lf 101716973658265) (lf 6715389547731715719196) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728715) (lf 1130481580922486792) (lf 1728715) (lf 1728715))) (node (node (lf 94568470126730) (lf 3440955) (lf 8560172030501967134728) (lf 94568470126730)) (node (lf 57728185999397) (lf 1135007172595253302) (lf 9076861034940148318264) (lf 57728185999397)) (node (lf 8523341855) (lf 86869874933790) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 85221680873486) (lf 16443580645) (lf 16443580645))) (node (node (lf 6641530511650192507012) (lf 3211631) (lf 828740400520101902) (lf 6641530511650192507012)) (node (lf 61026184060943) (lf 83569326358544) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 7084369473998944649260) (lf 1663115) (lf 1663115)) (node (lf 1958063) (lf 91269867290656) (lf 1958063) (lf 1958063))) (node (node (lf 101715094462613) (lf 107212585041944) (lf 9076861016248450646038) (lf 101715094462613)) (node (lf 6936804533563976614036) (lf 8456503312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 963869284760207412) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852597305) (lf 130852286480432) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 639585916024897544) (lf 11208417415)) (node (lf 88255274414894044026257412) (lf 963864889196724268) (lf 1062940778772693030) (lf 88255274414894044026257412)) (node (lf 1007667) (lf 819740902544556060) (lf 1007667) (lf 1007667)) (node (lf 8389369885) (lf 1130511267736879112) (lf 8389369885) (lf 8389369885))) (node (node (lf 11745222791) (lf 3260743) (lf 666609713886167052) (lf 11745222791)) (node (lf 128105521160357) (lf 105561572532288) (lf 8781623065464292442182) (lf 128105521160357)) (node (lf 106115624304824) (lf 774711503340535848) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927719) (lf 1130534357884059662) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546408279848181766) (lf 3383707) (lf 1098956382188994574) (lf 84023517546408279848181766)) (node (lf 8781505959233624260750) (lf 86866250678288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 94566456328236) (lf 14966907023) (lf 14966907023)) (node (lf 9224480056519836713138) (lf 138003205521440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286299) (lf 819744752848519196) (lf 107756703318048) (lf 1286299)) (node (lf 93696104703966975552176150) (lf 756688305114120216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1135007169977778230) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 1071957876786708536) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 155655) (lf 8523800687) (lf 891820488761327684) (lf 155655)) (node (lf 18143888187405) (lf 85767007789084) (lf 130849266073632) (lf 18143888187405)) (node (lf 135802102669479) (lf 774702703892070424) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 105559559307328) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 22541129293831) (lf 3490079) (lf 666607513789169672) (lf 22541129293831)) (node (lf 125906229469349) (lf 1135001672419401772) (lf 7305793449980110340134) (lf 125906229469349)) (node (lf 1548443) (lf 85770363273244) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 1044920334828765192) (lf 6510338135) (lf 6510338135))) (node (node (lf 26939175854093) (lf 3391821) (lf 76969035431948) (lf 26939175854093)) (node (lf 1044928033423917192) (lf 13087014984) (lf 8707908156658962727000) (lf 1044928033423917192)) (node (lf 565315) (lf 7895990182247599030312) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 738675560972320788) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 107212584452112) (lf 7969876223440722624526) (lf 100615985504407)) (node (lf 26941189333009) (lf 783718697226534928) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933395) (lf 963864886713696300) (lf 5704933395) (lf 5704933395)) (node (lf 7852564533) (lf 138005084799008) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3227907) (lf 1130522267014070342) (lf 1335443)) (node (lf 86441664234464075638292494) (lf 864777994370547742) (lf 1107993268392067104) (lf 86441664234464075638292494)) (node (lf 31339772813337) (lf 864774699795087384) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973286937) (lf 1135023662652096584) (lf 5973286937) (lf 5973286937))) (node (node (lf 92368171745412) (lf 3375405) (lf 6789140484234552836104) (lf 92368171745412)) (node (lf 88859811120685952352403462) (lf 95668451147822) (lf 1098979471933243440) (lf 88859811120685952352403462)) (node (lf 4362575901) (lf 7084306415907579953182) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 137998104789004) (lf 1892581) (lf 1892581))) (node (node (lf 14161207443) (lf 3391835) (lf 9076545758776975998988) (lf 14161207443)) (node (lf 33538393350181) (lf 1135023662652096579) (lf 33538393350181) (lf 33538393350181)) (node (lf 125358554259650) (lf 9298023796645367906344) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449976939) (lf 1130531059751780372) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551489900678) (lf 105564055535632) (lf 1071938082556870676) (lf 7896026205551489900678)) (node (lf 92487031301390908245950482) (lf 95662612267024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400518164) (lf 864786794422992942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 91269867372582) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 3195149) (lf 1130534362850115672) (lf 11074084997)) (node (lf 35736342749201) (lf 810740302842593320) (lf 7969741127546529169444) (lf 35736342749201)) (node (lf 4362543129) (lf 7084261378811794538524) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 1135023662652194900) (lf 1007699) (lf 1007699))) (node (node (lf 42333143965709) (lf 3473717) (lf 972852292208689160) (lf 42333143965709)) (node (lf 57727112241189) (lf 1135006073083625524) (lf 1108015258624950320) (lf 57727112241189)) (node (lf 16980091037) (lf 810734802801426462) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 1062934733606715404) (lf 1876069) (lf 1876069))) (node (node (lf 117108525670547) (lf 3178857) (lf 8781713105571002810380) (lf 117108525670547)) (node (lf 846771849111306380) (lf 138546921832515) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745223) (lf 6641611587432091074604) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590573) (lf 1130522263792844822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 31337759285257) (lf 756694357796782104) (lf 972859988789952534) (lf 31337759285257)) (node (lf 93091568025198314593337364) (lf 117653516124176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 819754096684089396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 138001057775664) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764852231) (lf 3293463) (lf 1130538762238869612) (lf 4764852231)) (node (lf 1351843) (lf 810742501865848876) (lf 7969876235535350530084) (lf 1351843)) (node (lf 864792845495894168) (lf 774704906270769180) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9224371956932425629850) (lf 85221278220296) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 25840603750411) (lf 3473729) (lf 8781623031379431981064) (lf 25840603750411)) (node (lf 57728185999369) (lf 105558217089088) (lf 8781541999571487998020) (lf 57728185999369)) (node (lf 12819292319) (lf 963857190132301854) (lf 12819292319) (lf 12819292319)) (node (lf 15906676901) (lf 85221681004558) (lf 15906676901) (lf 15906676901))) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 1071934784021987342) (lf 7822230220957885309060)) (node (lf 91277957943850287122169894) (lf 783712100156669968) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 864785691555921964) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958121) (lf 16844718112) (lf 1958121) (lf 1958121))) (node (node (lf 101715094446217) (lf 107212585287704) (lf 1044925280483049504) (lf 101715094446217)) (node (lf 9002857885867424645268) (lf 702645109585575960) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 9298023804341949300790) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 135250333057072) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1106053) (lf 8523849793) (lf 1130522266879852612) (lf 1106053)) (node (lf 85837127663781805736280076) (lf 107212853477404) (lf 891813885987192864) (lf 85837127663781805736280076)) (node (lf 105015642742935) (lf 783709904489005080) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 7896161332227578953792) (lf 5973401673) (lf 5973401673))) (node (node (lf 40134926016521) (lf 3227941) (lf 738665108095631368) (lf 40134926016521)) (node (lf 125906229436549) (lf 107213927465004) (lf 8707836071577133973542) (lf 125906229436549)) (node (lf 1564827) (lf 1134992876326453276) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1071941932593037320) (lf 6376054815) (lf 6376054815))) (node (node (lf 18143082815497) (lf 3375445) (lf 972854491231813644) (lf 18143082815497)) (node (lf 1400875) (lf 116553870311459) (lf 9076861052532334362712) (lf 1400875)) (node (lf 1614019) (lf 7084360464600666636328) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 85222083657748) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 92369915805712) (lf 8781623034677966864398) (lf 118209782161559)) (node (lf 35737416605713) (lf 92365419511824) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430134419) (lf 810743595539005486) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576181) (lf 747687706351681572) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1130533262130511942) (lf 872488965)) (node (lf 855771350710796430) (lf 954849988058832926) (lf 1044953867785797664) (lf 855771350710796430)) (node (lf 4362543159) (lf 83569326784536) (lf 4362543159) (lf 4362543159)) (node (lf 119311374647448) (lf 8456503368) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 1138699) (lf 3506477) (lf 9076536749378697986056) (lf 1138699)) (node (lf 127005875314855) (lf 95668451393582) (lf 1044942872669356080) (lf 127005875314855)) (node (lf 4094009373) (lf 756691607272882206) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 76974068727820) (lf 1876131) (lf 1876131))) (node (node (lf 29139004465171) (lf 3539291) (lf 1044912086343614476) (lf 29139004465171)) (node (lf 59926403915789) (lf 117654187327555) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026937276495052932) (lf 92365419773992) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1941613) (lf 1130537656821645332) (lf 1941613) (lf 1941613))) (node (node (lf 13745439023113) (lf 10939531280) (lf 738671705970737172) (lf 13745439023113)) (node (lf 12282388627) (lf 954862082686615568) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 95665967923246) (lf 121510599237829) (lf 121510599237829)) (node (lf 69826975031351) (lf 1130511269750145062) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 1130533264412213352) (lf 13221601413)) (node (lf 35736342732825) (lf 107213658587176) (lf 9076545771971115532324) (lf 35736342732825)) (node (lf 101717107974313) (lf 711654511487467548) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 117656200675414) (lf 1810635) (lf 1810635))) (node (node (lf 81000833945388945089052676) (lf 3408183) (lf 1107960283043069960) (lf 81000833945388945089052676)) (node (lf 31338833174537) (lf 864791188510081078) (lf 7969876246530466807864) (lf 31338833174537)) (node (lf 4362592287) (lf 864777996316704798) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 1130537656284774412) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190661) (lf 3342697) (lf 666610813397794830) (lf 99516071190661)) (node (lf 8707709974640019669132) (lf 774702701744422928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933166948361) (lf 783720899605282860) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291503) (lf 1130533258909286422) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48932092911641) (lf 810737553325326360) (lf 747680004737122326) (lf 48932092911641)) (node (lf 134702322573477) (lf 6443073552) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 98962489540660) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986815065) (lf 138001997414448) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 9597689991) (lf 3473689) (lf 1130538762775740532) (lf 9597689991)) (node (lf 1351717) (lf 864785697394393132) (lf 8781623046772594769956) (lf 1351717)) (node (lf 499739) (lf 783712105525526556) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 747682759421771784) (lf 8389402717) (lf 8389402717))) (node (node (lf 9961448974183116652550) (lf 3227973) (lf 9076842994153359736840) (lf 9961448974183116652550)) (node (lf 101716168335525) (lf 105559559241763) (lf 8781623064364780814404) (lf 101716168335525)) (node (lf 35737953509409) (lf 6420241649148895789096) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892455) (lf 891797947900542990) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 3187075) (lf 747675606690611214) (lf 47832447000599)) (node (lf 131404458746023) (lf 85768349646864) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663119) (lf 954857684640268332) (lf 1663119) (lf 1663119)) (node (lf 7986913395) (lf 107760394469408) (lf 7986913395) (lf 7986913395))) (node (node (lf 828746454143238280) (lf 756694358065217564) (lf 91262686642208) (lf 828746454143238280)) (node (lf 65424767508519) (lf 7084261376612771282968) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164759) (lf 963870381587398710) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072827) (lf 891813891691561016) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1597573) (lf 1024097) (lf 1130533261996294212) (lf 1597573)) (node (lf 846763051944411276) (lf 107212853723164) (lf 1071957873766367264) (lf 846763051944411276)) (node (lf 9076653869361651925158) (lf 7084360455804573614104) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288981) (lf 963875881829974080) (lf 6510288981) (lf 6510288981))) (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 882780298318970888) (lf 79791760605864921497911300)) (node (lf 8412526037914533249156) (lf 95668450951214) (lf 9003056034351061729318) (lf 8412526037914533249156)) (node (lf 2056371) (lf 963856088607408156) (lf 2056371) (lf 2056371)) (node (lf 1826975) (lf 1130538755527983112) (lf 1826975) (lf 1826975))) (node (node (lf 82208726765350394861289480) (lf 3539285) (lf 1107962482066194444) (lf 82208726765350394861289480)) (node (lf 11745468587) (lf 138546787221571) (lf 9076870070726705397868) (lf 11745468587)) (node (lf 1613893) (lf 810740300359565352) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1130504671472320532) (lf 15503777959) (lf 15503777959))) (node (node (lf 100615985488007) (lf 94562496643088) (lf 738671705165398036) (lf 100615985488007)) (node (lf 11215841098488869093392) (lf 864785690750451728) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 819750794525327406) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135041812513980628) (lf 882795697320525860) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1130537660177088582) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 107212987695134) (lf 1108013059601661984) (lf 8191210140077751713934)) (node (lf 35737953542185) (lf 954846690329395224) (lf 35737953542185) (lf 35737953542185)) (node (lf 778333) (lf 116556688949324) (lf 778333) (lf 778333))) (node (node (lf 13624254603) (lf 3178801) (lf 7305658325498614562824) (lf 13624254603)) (node (lf 8486322024707362447522) (lf 98966985867316) (lf 1098987168514752560) (lf 8486322024707362447522)) (node (lf 12953559213) (lf 774706003769131038) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130511268005314572) (lf 1892515) (lf 1892515))) (node (node (lf 29139004465157) (lf 3440993) (lf 9002839847275296391180) (lf 29139004465157)) (node (lf 90673421238057828838834188) (lf 138546787385379) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821732469624815622) (lf 92367433072680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 738675561106538518) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31338296188951) (lf 138546787147792) (lf 1098959680723877908) (lf 31338296188951)) (node (lf 29140480991253) (lf 100062001020944) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 954858786970566702) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805928259766) (lf 1044926383417786406) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7231862348606289805445) (lf 3408145) (lf 1130537662458789992) (lf 7231862348606289805445)) (node (lf 53330676293661) (lf 107213658783784) (lf 972867685371478052) (lf 53330676293661)) (node (lf 101717107875993) (lf 756690507761254428) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827019) (lf 698134917183275016) (lf 1827019) (lf 1827019))) (node (node (lf 774704907278172292) (lf 3277113) (lf 9002839845076273135624) (lf 774704907278172292)) (node (lf 26940786647049) (lf 100066497658934) (lf 8707836081472738623544) (lf 26940786647049)) (node (lf 8523341879) (lf 86869874901022) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 698139315632504846) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525670533) (lf 3309933) (lf 738668406630514702) (lf 117108525670533)) (node (lf 26941189349391) (lf 83567715745808) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1130538756467507222) (lf 16040943791) (lf 16040943791))) (node (node (lf 84628054252200188107210760) (lf 107212584845336) (lf 1107967979624464406) (lf 84628054252200188107210760)) (node (lf 134702591025317) (lf 117654187327504) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 98964502839348) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 958553) (lf 138004279394352) (lf 958553) (lf 958553)))) (node (node (node (lf 10134610055) (lf 3440925) (lf 7969624018563054534664) (lf 10134610055)) (node (lf 88255274414894044227608610) (lf 94568939356204) (lf 828753594659766310) (lf 88255274414894044227608610)) (node (lf 1007679) (lf 810733703289798684) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 828747552714588168) (lf 6241820701) (lf 6241820701))) (node (node (lf 11745222795) (lf 3162439) (lf 7969633027961332547596) (lf 11745222795)) (node (lf 128105521160359) (lf 1135012670153392192) (lf 9076861041537218084932) (lf 128105521160359)) (node (lf 96716463925156082222497824) (lf 774711499985092648) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 3473789) (lf 828740400520232974) (lf 47832447049751)) (node (lf 1071952929991475342) (lf 783713199668314128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1826959) (lf 963864884029259820) (lf 1826959) (lf 1826959)) (node (lf 16577880275) (lf 118753161642011) (lf 16577880275) (lf 16577880275))) (node (node (lf 972878684850651272) (lf 783715955829489692) (lf 1098969576328445984) (lf 972878684850651272)) (node (lf 93694038668630720082395158) (lf 711652312464211992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 954863185017077814) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566573) (lf 1130531062167699512) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1107993270875504708) (lf 1597575)) (node (lf 8117414155484147122316) (lf 783715955963707422) (lf 972885277557686304) (lf 8117414155484147122316)) (node (lf 9076653868811560468630) (lf 7896026202248525037592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 6443073608) (lf 5973385241) (lf 5973385241))) (node (node (lf 92919001325703) (lf 3309863) (lf 1098953083653980168) (lf 92919001325703)) (node (lf 88858040197222780681601030) (lf 95662612439086) (lf 891813885987192880) (lf 88858040197222780681601030)) (node (lf 9224227824150015983770) (lf 1134992876461064220) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876645) (lf 698140415009931276) (lf 876645) (lf 876645))) (node (node (lf 10035244966473436856328) (lf 3473751) (lf 747674507178983436) (lf 10035244966473436856328)) (node (lf 15772016811) (lf 116559172075604) (lf 15772016811) (lf 15772016811)) (node (lf 97926090784102505085681668) (lf 9297978760649094119464) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282128667113555558440) (lf 1130512368053829652) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6715326495144419672198) (lf 98966985670672) (lf 882786895388737556) (lf 6715326495144419672198)) (node (lf 3691421747) (lf 94564442800144) (lf 3691421747) (lf 3691421747)) (node (lf 102762089264516544363790356) (lf 819750798149206062) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298262528114529304756) (lf 1044925283906158628) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 1130531064315183192) (lf 4630683653)) (node (lf 53328528793629) (lf 86869874860062) (lf 1108016358136594464) (lf 53328528793629)) (node (lf 3825639465) (lf 1134990677303361560) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 138546921832524) (lf 778315) (lf 778315))) (node (node (lf 1155085) (lf 3162419) (lf 9076545756577952743432) (lf 1155085)) (node (lf 1384489) (lf 954862082686738484) (lf 1098997064119550000) (lf 1384489)) (node (lf 12685058205) (lf 783713203023888414) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 972854493581082636) (lf 1990851) (lf 1990851))) (node (node (lf 86321931657363) (lf 3195235) (lf 7969885229540465754124) (lf 86321931657363)) (node (lf 130303739125901) (lf 10939777120) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 963862687690440744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 882790749182656534) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846103) (lf 13087260688) (lf 9076770943156391444500) (lf 48932092846103)) (node (lf 64325255864341) (lf 105559559241744) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 1135002772065714222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 1130534359494672422) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 1130534364192292972) (lf 2617319431)) (node (lf 53330676293649) (lf 783720896249823267) (lf 1098968476816900132) (lf 53330676293649)) (node (lf 106115288604825) (lf 774704902646890524) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056403) (lf 698139315229851656) (lf 2056403) (lf 2056403))) (node (node (lf 774704907278172292) (lf 3506491) (lf 7969885227341442498568) (lf 774704907278172292)) (node (lf 57727112224777) (lf 100066497904694) (lf 9076897063737167347768) (lf 57727112224777)) (node (lf 12953575607) (lf 7896161313535881281566) (lf 12953575607) (lf 12953575607)) (node (lf 15638241477) (lf 137998239006734) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 882783596853854222) (lf 7822122132367603810436)) (node (lf 25841409253391) (lf 83571339624464) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 819749695282135084) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 137999849668640) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507029) (lf 1134996726496591896) (lf 747687700647411744) (lf 119307280507029)) (node (lf 9002857885867424759972) (lf 138546921832464) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1135006070466150452) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852466233) (lf 138004682096688) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 7231763262812585050120) (lf 13355901063)) (node (lf 99517413531813) (lf 94568939520044) (lf 1098969576328527910) (lf 99517413531813)) (node (lf 94905178124558540946620442) (lf 864776896805077020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 891797947497889800) (lf 16980353237) (lf 16980353237))) (node (node (lf 11745353871) (lf 3293511) (lf 9002677717688710758412) (lf 11745353871)) (node (lf 128104447385737) (lf 107215269642304) (lf 9002983994349209714758) (lf 128104447385737)) (node (lf 12953567420) (lf 6641611585233067819048) (lf 12953567420) (lf 12953567420)) (node (lf 7986798663) (lf 1130538755930636302) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 3408255) (lf 1107963581577953294) (lf 87421443301523)) (node (lf 26941189365801) (lf 963857187447488528) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040648847) (lf 7896161321232462676012) (lf 16040648847) (lf 16040648847)) (node (lf 2007157) (lf 127553751547936) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 819740898585133084) (lf 108856349163552) (lf 1302683)) (node (lf 93696104730989123407757334) (lf 756688306724732952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 100064014630966) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703804) (lf 1130534360702631992) (lf 1139548161054703804) (lf 1139548161054703804)))))))
set_option maxRecDepth 524288 in
private def p40225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51ce2db815ea8e34dec47c45fb8bf62282a37c5b907b2058a2f2c931113d17862f285e10ccd51b61ad82a2a8d7141c36a85950a4517ee47089010a6917e62fc86550bf551a631485890bed519e2cb8522a7b71ba42da93daa67f143c99f544d87ea51320bcc5090a6e05e443288fca8cb1bfc2e98536a8c7253404c94619262210aa2fc1e300e202a220ec71300ea14fa20dc41b09161072a2ec043284d516e031822302f1516636e8724a79b09849e6544d84c65132a2bc1a500260292a2ac26306b20a8c0759453913621464b48850a7331afc3599398a8a3004c007819ea89f003c0d0544d8dee01a4152544b84c604840d883ed054a25860bd889d10cb258443243e7860202aa1f1c3e709060f8a9bcc08126f151260a686810b85069e02180a30032036a0d1c1a70036068aa23d087213e0f04847544584ce013414854438892111460b47a1824605723cdc7a10d561e6aa20c977115b259c456543f86220da2a1ec6ed053150ee05980d6a8731dc43cc543781ea00aa15ec4e709d20af2a1ac4e5082950ce0648c8c929f23844a7543189c613f2410c821128d09e61308039065e09e2a17c12302c550b60ac83e0a85702cc08054298d26199aa13c0b301b51ef69ae849f0ef20eca3dcc7b90d661ef2a12c4e309fd508e13494218e2a0af29c4c4e12711507e70d941990163862401c80328315076242848d09fd26061fd898111a325b4468541b8f521e94611452f8a1e1ba429786810b7a4c72a0cd41917d608ec5fa54198482093462654178d024c72a0ad413282a097c1248beea82b504c5fa82471849504e120825b04b2333aa08c34906a20c6406c423589d208d2a07c7b70f6a104c2fa4409881217d210ec1fd0439140e281825f04b609545f2540d816603629e1c20303fa03623e9d3c30fa5502e1358319005550265a68b4b047e2d72a03c53527ba026a9efc06127bd5016995845f02b9500e1f782a4a803138427c53ff80c200cc9ef53fd9076208641088f791ee14d29fdc01d0d894c4e38185358a1214d296fd2df0fba1f6c96d52dfa5be1f9c98953f98a1201b429b53f78752127a9fac48709320d1a9f9c2690e221b129f8c2a527df4cec41d53ed824e17842c853eb85ea1c4403982b8a7d301bc05c53e7812e223644693e592e220f245dc96911754f8e38f82a327c34cec4a348b792de22da9efc5090a6a025c9eec8f712de20ea489c96d12254f6e28780490a591dde36287f10eee199a9ecc5070a414f5e44593d592de23da8f3d3d527ae47cc16091e6a7af0b6416691dea7ab478490182c723dd4f4e1308278a7a301c405253cf84462dca3b9c7f10ee6199a9e6c3bb0d9e00f413d40b9862e02e408053cb8f2a2002070c12302bd037606e801101c14f26124811aa687139c9a153c783f613540b58228a78b1e443c686c4846707fc11952c58bb24a8e41888829007096c12a824917c1140e2818beb04a63092281c24d04b231fa0b3c7ef1002200c3b886e30d8905860b0801302cd140613380470dd60f5c17d8296815b140c2408500815702b400780aa904b014c2944823801a2094411486d92da21b23e9d2b925461f4c96253c3a7864a843e892c0a7871f9c3e792a8a7831b7c29353bf84d2101417b82baa77b1b3c13c53878222043c030805b270d4eee2889398a77316e431753b78bce14fa9dac41327354ece05c836b02014ec62d78666a75f0ec424f53ad8a221c2429f53aba5061f3c94252958fce1f4494a53a98246069246bc96111ad4e9e287852ea74b143c1338055005521764b8885c92b725bc4ad53a39dfa3bec33353a1a73a25229cfc6ed00aa14aa479c93111e54e764b8888ca7371dc43dd53998bd214fa44ac12300a20f6c0b1482f905e225205ec20301794e5e140802aa71b15d42b9837890ff4e3443f539584d20af29c9c123033d4e4607f8378a71f130c10d538d92fa24ca0a3c157028e00aa0a8c14302a200aa9c5c5751f994e2618b837884371a0410d5387a2b615d48ff42358d2e07fc07f8234a70b09a438b82bca70712e427f538191de21264b48848a6ff12ec27f537583fa4dd242fc96110bd25564b4895491971dc43cb4837906e232a9bec7ef10054dee4b888eca6f31c5c15d491992fa2462490c85b126922a64b988a8923b24ec4904831906224729bbc921127623529b6c1fd26d94dd625c821ca6e723cc4988892a6e312dc9ad536f918a25b443b536d8d06131c10e536b918a25b44ba5369862e0dd29b3c6a70f6d4d9638687b6a6c712dc27c536188be13e29afc45b26514d76135826d093d4d6e18b834c906720cc42c811a90eb239442dc97310e920d641a885aa6b3118c8fd535784fe12f41a35355878e2394461c97311854d4e28985150ccd4d4630285830b414d3e2c185d8a69b0ea49a5c317097a127a9a4c1f90cfa08329a3c4bf02964c7241cc839123217629a2c39f07f54d0e0ff818704654d0622e8798a67f1ba4296533d91164cee4b78896a67303948ad493d904224f4352533788ae027c0c581f4916b259c45a48b192fa22c299ac12300554cce0ff8234a663238c997c97d10fd4cb64c188879276221a4bdc97d12f54cae22c9329896a13e2993c4bd06914c9641a887aa64707e4062820f2643046c98fc87512e6215a10dc1fd029a086a98ec1fd04354c6e39684990ccd) (ReplayFast.packedGroup 6 0xae2a32c90111420a8aa2bc711057151563e89260801b217c006540f834206949f8c4e727c71a5c99953cb8e4e533a9dec7170a7d049e9a98126a7571c54a07417980d605e2991c06528a94c6e03b9456a52b0b3c9f8497d895e4c8a4b9c6f727c525c636495048a43141c290496f8df651fa4b6d2952755259e3f9931a928b07aca37494380b653a24a0c05f290124ee03694a492631424a32492f80da531a496c261277924363f793ca841b07e4106422583f60892115c1fb04551fe63f587f884ef098413b427d84c209f213ac26104e909ee130827a841f07e4107421183f20842104c1f90411082e0fc820a8a3f141c28f45258a0e1492116c1fb045908a60fd8228844f07ec11342a784c60a9a14fc263053d14de28485368547098c15142a184c60a82404c7ed101114e6284853891d31534a88488991d2222243ec8e910f921c6474887091bb24ec46e48e192762432416c8e1105921164708844905724c441548ff926223fa433c93110cd212e498884a9217259c485490392ce240a452c967114921664b38858918b25b446248a392da228a46dc97311b520a64b98828920f25cc48348df92fa237a466c97d1199211e4b88846874f25bc1d3481f92de207a352c9450d4924ae4a186a4925325043524649925e1922493c9290c912496495864891bf249432448dd925a192246dc9270c9111fe46f847e917f237423f482991b611fa1d3c8bf074d0036414800c904f209c006481f903e0032415c82b001920b6416800c843307f410c54a180ce52829ccc07f27310f9e0f683e6a90b01b4a42441d8a221072a4ec54929390af613482bca87b099ca1e53eb84d24faa13cc6d304f14fb628a93eca62701b498953cd85ba4f32412c50f10494d8e2709362a783143c9e053bb80fe4eea9d9c079276504a610081288efb1fc43be432184d60c8215cc26905710ade13482b6842f07f410b421f83fa087a14cc26705310a5e13382968527099c149429584ce0a5215ac269056914a628785288e5b1fcc39648018fde20023ffc7ef0ffd1ff63f787fc8a7f144429f43b384da0eca148c267052108c60ff8230846f07fc11b422f83fe08ba402c7ef100914ae287852a8a4f143c29354db8e26536a9dfc07d277d4e160409384a73f143c9cf551b80561ad415c551982fe00aa1a8c2f529d50d2e1a5848506a1545e02485110dd214aaa8ac12b03e5519e2a69466a79f04349e75513816203baa88c03f28cd543e0ae802101ad4f8e16693e2aa1b14442f3841caa171b94a5a534d89ca4d3243dc87b08fe24ec46f42bb85ea01cc13493eb0e220db41b782baaa1324d434d550780e60bd4a4848a191c22282a82c2e30e3d52de16894b685770aeca81c401093d148601d80c90a414f8e131835b27c54f869f0871e8bf71bd42fd55018dea2082a7fc65d0bf953f613484070e2a0adaa48c269292153ee49a891192e62442a33c5070d9a519aa76c87509ed164628494ec824f1dcc33381270b2153e613183630545148e2838522a9ef1b2c38f42a584c60a92a5bc2630dee52daa7ac4c1093d51fe13194a106c651faa10c103012d104e03e826908265082a79c6f50a69000e0018096a9d709a4a7554f18062072404c54ef81ee00aaa76c5cf0a6d51b6131946ca6f309a42039378a9d710149bc54e98dee5202a73c6cd29cb1bc438f54e38222025aa70c4b509fd524e3b886e92925524638a9490929f21144a7871ea9bf253c42254d383ce534aa6ed3ef0125210e4218397126222f2a54c07f295116b62d686668afb15f433354db8a2201fc2f8853ea89701a4a2554d986061c92078c22301e1254e4b8895292d303bc426c96f1099257e4b4895ea95b0cb436885612959258603081af02422582a6bc897072d25861fa85d312c25212a68c70300da098c1ad94d0916f098c45b54d583d2534e02280a8a9a31c9c15194cf8ea6228447089648a5b1b7c2db852c91b325f446c847ea907210c49888bd2905533609081b32997165c01f813ca903098c1659480a9931dc43da45338a1214caa63c3ed290953160f494c3808a0292a3dc06d28f65212a60c26926f152fea2980ee8b93076c05445c58b8a19342e4547980da51e2a3dd47b114152f6383939a84331a0410c54bb8cba195c2f954038d8a0c7c3ab837891db23b44b8806d280522de15183998732225e45b8896a9731c0c03685faa92f1c2c17c949690c325bc43054b787da0a92a5ac50f009e14aaa59c3d90b721e72a58c3530ea551e6a3c85e5013951f6a3e8098813b098c04e54af86b63432a56c7270e6d52ae090817aa9531c249dd54a78d6a1adc01554a58a120fd4a3294850bcb179447f53b78a221c1c9db54a38df61d4aa50c6fb0a69527e0308534a93b0184a3c44118eea127a206c40d0822127a49fc971127e1a92a4dc2690575526638494978dbe1c92a4ad3e50129524e2de83d90f39500e47c9312813b1c04a01409b8136000404e5491880e0aeaa47c507006a148a296c50f0a59523642d8880a9170c7c24f53e5a7ca23b2a44c03528d5521e277844a8a5b014c296548584c61c0c15253bf8e164efaa41c4f107314fc613181bb07da4fc404d548186b20a8aa3fc8ff0bca0a8aa3ec84528f723844809312a8f3142437f85cd0a6d23de47b896f28ef251c38f5475801e007c37485b50a59)) (q (ReplayFast.packedGroup 6 0x52141f4931b2b33172c29c559780d20fb41525595801a1b3436592f727b64c62ac0c0b1020e514aabec913124d55de1df83bb263249d402395718dd60a5aab6c70b28b1556e1d484e50831555e32585f6a8cb12f49ad545b8dc250a63848724a5bf060c0944b5b8302502a1ccc2ff008e01cc41342bb8dc20a5209dc5892851003698792c7001a04ec98282bb073249d45ad802d0092011402192f7238245242a085970652564a702c113178f081c5b24b5ba61e00349e881e10fca4b724afc5970a4523f6aa5888a9123553438f4399801a4c3c0238399262a1f9c96e82fb2b150e66023800d00e20bfc05342bb80e24b1c8339065057e0aec93a80472b164b7417182c916b50aee16c82c105aa4c5494c93bf25b904ee006930f258e04ec0168049008e011402192f724ea47048a4859705760afc16a80ab03c24b7215dc3290db2564c9e9957d111e464c45d8573020e4c5c1ae839682fb0b642a69592827704ec2ba9192827700349878071014a078496e9577258e01c405281e125ba48ec277810d03b6470405382bf2a620bfc94c927500ca0d641dd803d0732550434e827b1116223c42688bb01de556c0589148801b4b1c8ee800d2292010c09d919300c623f4982807505764c54a9893ad014a029c94c85cb03560afc180835925ba0fb414f889d10ca56340be42bb91fa4c1409d800d22924c3c44886f70de24a6498b895f2ada464c8ee92c720ce419417a82bb090208bc9e7923a92bf01d402192c720ce419415f82e305b2028ca6092dd24ea0aec228834186820a42448c8fd260a477409d919300c62f1c4af88912531257e2e5807523264c3c9638359059a0a8ca88889b262e257caaf869f0c1e25ca5e3c8fd260a01d48ee813b2326018c006914900864c3c963889125320d6416682a3113222749bd8865014a06ac5e392f71c0a079c99f92de978f23a4ab8489191fa4c1403a800d2292010c9878891014d2e5608680f091fb477409d9193001a4524021930f11fa4a640399531014e224498a48fd8b9e018c02192c706b21c0c5ca9315178e23f4480886511425504aab82bf25ba02ac0d581e71c0b48eca2d91c0978f173c29b8541177b54f497b4b958e06151c16694650a6d224617a956c827700348a4804300de04ec05341798d9e1c7a09dd30f23ba00348a4806f008602940d587e525ba0bd4180845f03ce4a6498a923b23821bdc0908575260a17e42a385cf178e38141238178801b4774987800d23262ef409d82fb05fe560209dd591177a0afc03780bf258e49d41a5803906522e64abe92f7009202940d58b9525ba0c040f393152476470449682070c360484448885f02752e560d58049172a4cfc3ef9318972b108493a91c102420eec5ca827507c62244374885f274e164c09e55938db24f4c9b98522977b01bc05f92c7014e012402392f724ea0d2c194957d177a2e62ac8d2c7177b044c91d4ba9925a2df69ce89490e3d2d6e98a9299104f1c2c3708611a9360ae414b934d052906ce3768296801b4b1c08380e3017e4774987800d0c22209c2fc8075014a011c02292750696470419481b3169d209e8ee88270c4e183c5ad4827978e2d5c0b68b7c8c234c3c4138611178e184c5ab4611a58e08bc240848d09d2138c1a695910c222e745de8381175156465a88b5507022d3a413d1dd261e17e434a80750bee02942c48049008a4bdc8e0859703662d62006d2c7020e038c8ee930f001a47040f3923b25ba13bc1118827015a2deaa8ac4b709f226b6246834c904f08bc11884e30d2a2eec5df8609177900360d592c7020e02c48ee8063017e048401b95152476081c0069275069609841948997019a2124413400da3ba048498782fb008e1404053931900ea166498285f9027614242e789ad0019563e3768294ab1b088c91d558b80e207840515589808e0a42ac3c7e3262956162b99316ab074e74214827aab0355b498a5571aae24702abfc697046555f62a09572aaf7217c44855798092029aabbc7e7262955d63f3930eaae715d498255718fce079c96e556f911609eaab6c7e725b955ae37b82d3054555a64149567919e0feaa2bc70300da0d6ca74451f807e147a2d9c37128ad16b62d985ac8b2301ac2c853b58e2a4ed2aacc45509f11fee3b887fb0f311cae24f833f867e1cacaac556589be13ea0dfc5cf037d558e1d483dcaac30c7c3625455a8aa4942a38d4712941557e1ae8752aabb16f49d3555b872603bc19180af01b5556605a832081e3018c0785557859224baaaac7db24bd4e0636880b100760cb4068938127b1554e2df8162a8b70484a2d451f8b2e147a0dfc1bf16b555469a68466a96f01a4a5b554f8fca4942aa6c9472a974f5498955498a6a4f544a3951caa8f1b542915545854a179429b55438d9a25caaa0c359054554fe024953d8dbe14aaa29c35928a554ee3838724aa7312e498e553789c608baa9ac4e7045d54ce1d58128aa630be4a97c073014d54b638394c8aa5721340765529a8e214da99fc5bd267d549e03a93ac9f373e647cd8666aa4b124c20f55238d2e08c2a90d51d0d9a00fc4a4937b0a45547e03283590dee0a8aa8ec6cd0e3d5446387853eaa0b1794a42406780ce5202a74d4652625531e372852aa94b048ca075481a6261c0c1ac9464a8ff02c41b1945381de514c151546f8eba) (q (ReplayFast.packedGroup 6 0x4b741eb82ef052d55ce17794eaa9ef03b48ee85e3039a45249ee800d21e253dcaa4c05f270e018494c809b2a924c12aafc5e92779552638b800d21e24eecada54f78bc6003487881cd229200bc9ee94bfab4a025a9fec5e3262e209c98a86f127ba1c7ca8e86c70d964bdc98c85b527c301549d340ed801a43c402e85e3262e209c98a86f101da4c149fe93dd0bc6003487881cd2292017401793e1013120964a7809681db003487881cd2292569400690f100ba178c0e69149005e4f7404b883b109a15d48c980b12b1a03b22f1c827262a20948ee94bf24ea1b3c2f154bf801a43c441393150aa24e7c97b4825839a45244139315001a43c42a593050aa64c3cac8931727761c5c2ba92992326017c1b180b1297e48ea2f1c1cd229200348789591005e4f7402e85e327c2024a2f1c00d21e2209c98a855125ee154c987854b260a07348a4802f27ba419c832883d10764e7499d827b29ee5524412856b0bc520962d78527104a1ba48e083c1263153de4139315262e0034878808100f653daaa4c00d21e2209c98a854b260a4c5c9de857529ef4a6491d91928bc7178c2ef8666839b209c98a93dd001a43c40e6854b0aa61544982930f25ee013ca5a939f0a521b1c35386e924ea164c2db93bb263200cc8e091dd078206bc090813d827a09ea0e6d5a327ba003487881cd2326016ca7b9585012d53de0e69193262e209c98a86f127ba20eca30895b129a4b1c38f869f2abd07360e69572a4770d8cab5433b8676127a0e6c00d21e2018498b8827262a1bc49ee81cd009e552497b41cda62e00348788061104e4c54378923b039a14d24a2c5b71049073600690f100c24c5c41393150de24f7448088ff108a2534ad18099039606d40e081cd25ba47748e0930f02462514a7b9318ab4700348788033006a49d497b95958dda52d2abbc5770ccd520e37888f6904f003487892c7104e045491d53ff8db24f4c1919426977b1b7ca5a4827977a4b1c9ee9317001a43c4833906529064c1403093ff2aee15242a29149261e4bdc017852d2382565441e883b273a4ceca3692990e1601e4ad192750652568413a86d707764c6441392dcab2b14b48e0800d21e2452401795a901254ffe98b9483260a4b1c9ee93ff28ae4a629ffd59525ee4c5ca4193050df600348788bbd27ba419c83280792b464ffc93a55a380aa15f2acdc053267d565698b9483260a1bec00690f127ba00d49ef54838aea2ef2413c2f728b115f617988268af715ec2be546d8dfa51b25ded2c7262e0034878919306ba042ca4192dd177a4cec426894125324efcad191dc977b520c96e95c3001a43c4963810b00b64f7498b883b012e024c5de9149016256548e0959b035e4c148ee86fb277e514c94c5595801a43c4ae392f70a8a153caca9304ab8f1b7cae2c0530a552ef6abb93052b3647040258bbd2aee4c1400690f10a9e565698794a92b29570e00690f1005a00cc01892752382570617e86e12b7f0f5414b5483801a43c4a41802d006600d493a92f70dc214aa4a0c6fd128156f61de95bca9074b1c98b93dd06ba0034878810b00b6520c00690f1012e024c0e881bb038e4c3c8ee91c1295214b4982854525ed56be37e802f020656baadec6d704f556ee1dd8d10aaf70ea420c413daaf604f2adcc123046556de37e82a2ab6b4c3c0e6923aaaef003487895770a8a013c97b55b387da3462ad8c70928b156be1b180972b5b4fbc15155ab8dc21c92ad4c1c124755696087923aab37003487881af03924774a54930e92d325a441d5595a7c24772ac3c71705714f7600690f127ba49d416b92c6ab0b042491d5577801a43c42a28bbca7c306d491d53dd801a43c49ee929905964b1a9eec2bf001a43c496382e5262a1b849e8c70b0e4914e69ee809486830f4c1a0400d801a0afcabb400d801a4f4429c930500ea010cac24539a7a2010c006853925ba07b49f086f50e064c5494c830100e602a29f0c00d0a724b749f083e726294f869e88043001a14e496e81ed258e561c00c807300de4a648c9951f11324e7405582fb24ea4f842a192f70a52036c2db8323238200f449653e1a58e5654ac38073253201bc8c993e12a3d561e9e88043001a561629c92dd03da02929e8d577057e14e496e82f525324b1c9e891dd00d20c0498a86f705f649d48a48039065224b4445933b2a82464c151835b0af24c5aabbd57700194f468a4800d27a255de29c92dd298b07b405553d18a724b7496382bf05f60c0417a9275262a4a6436786f72b42222c99d951f2326566cab94b9583c64f4229cd2c72b4a4a6416495850a7201c403791dd2326565c1ac889b10a22e5491d4539a58e569494c82c9001a561cac2906720ca53148c9806506b2550444d889f10a223fcabb86330c6a172c3498539260a52a42b591dd0b5a512c8e05577801a4b1c0f1923b172a4772a62d2c72b4a4a64164800d2b0e56142ba8579298a4c1498b91c100da0d6c151889d113e235c47f85390b9618cc0d581e32476477427783ed08960ed41dd957705fe49d2ad2d58705f21c2cad255a780ca5602ac2d5870dde561494c82f92b4b51643ec9318ab0b1c0c37e95852609568e078923aab4300e419493d2ab3f00fc1dd827aab3b011c17f945eab3701b4038800d03c64b1c052802d008e010c93a914906524f4c445933b27aa) (ReplayFast.packedGroup 6 0x1c5415b4c6b9ae2551c25d946703f602b4ad184ff0842116c2648dd118e2321c6358c7909520e7c3f683110f4e22fc46888112bb60fe26e8c0ad08b612ecad194670d064db498e963f017e04ac397964f102236bc6e88ded2c9a34cab27cdcf1b5637ac697964d86fe58a26b8cd71102235cab25c78b078d592609f96478b1e04a2b22c4e126c1590e25d9466ac8312e4a33563f89764df2b1ec079056958eea6d93bd082d58e646283c498e331c411f8dceac6f12a4138843f079558d62ae80bc98d736ac11f8c6aac67052c10b56318dce0a52643cc87047e38bab17c4e126bd58b619283c2ac4b101403e9392aad333545ab9568a65b2024996822caad358b4b128c291ae238bcab4880b1c5955a625c8e2f09ba1fb40fd86831002568c05684ff263a36ac21083d909be0c446e78deb09521e9c0b5839f2ad158b61228811185958ae03e82b4ac5312a41cf842504e20f0cb038338ac4f1b9c1495625ac4a2f9c11f8c28ac4b08e41228c84ac4720a446783f6ac430a741b254178972505ab0fc479078958761548374ac370e7c21483c4ac3312e427e561788b202b2b0ac2932c271bac3738804ac23185c2d0560f8e6619e43fc560d898e4df2b05c4c70435582619a83c72c0f231445556058256167ab01c5830c0a1762b00c2b1286957fe3a1873f0d892d5e5ab8cd599ae204466a55fd88a613e2afdc6832bf312dcaea55f788b602b2afad37707f557ce4688882abe31ba429555ef8e220ada5abcb572bdb57b45dd82491c0d57b61258247179157ae3ae83748b17162c094527b858a49eaaf4c917106e0f2aaf3c87d122d578e1a386e7052d2d5e5ab95e2abcb12dc27f55e39c5e09245e555e182960f82aefc27f07bd577625b95a2abaf16242fa4b5796ae575c4088bc8abb70a746974c799bd608fc63c55d9853a0fe2aebc4b704760924642821b1c4a1374a3384ff015a37ac270842108b6117c6d58dcf1a5e03941c3839f0f121e9c14e83f9119e234c46188b506ca202c2368e2d078e1a0c095931cab9f14f40c685f896af573c5ab8249185157563a2937c9857203461555d389be13faaacc2fb2ab157463d383faab9f09041228bc8ab9b12ecad155cba6fa57263978566ab8b1dcc3ce55c3826208329b5d36b078d56d627c95a9891a0d22ad2c15926394bce489859c8c07146430192f2ab47138427f559189c20de22d5c5ab0ccd56361cf88d887730ee419b5585895219cc065957582720842aa3c45f0159074eaa381d2aab3011c05455498dd60a4aaa3c85b10d5551602994c6a653137c2269328a9eb014414854e585520dcaa37c6e10525519e26f9558a7930324072838304564f249fec85911094e1e36c95a0a67f011c14a533580b6042c0495319838e567c446809a82cb012c0b281fd042a199a987c07726694c1638182a2a5ef1e743cb83a929e94b7648785a4a533568408893e6a4eb00cc08893e7104d470604c9387013503b637b8178801b03b42bc800ca32700c4a7893e528cd43c62cd95468b67172c1f49544867701e42d9400d801a43c419d92992382464c16292dd00a249d2963c8c1078d464e00690f1261e4bdc01a93052326016c963809710764f5419d929901da15cc9fe530581da0034878930f25ee15142b99304a62b23644538334a5bb470419d9299001a43c416282cf05a649d496e95c126294c3e8e0805328de4c5499f931929ca1f6c98754e5928a4702a5fc1eb02c151be36f95c52381501e018854f12bd4f860268294a3bb0eec13a51c1a38203b43b391dca58f4f848c951dda62a4b1c19d9299001a43c416980312326016c076810b2a3e227ca308093012e06bc0e4854b23ba4c3c982870f27754ff69899304a7c30034ac290f0a7bb0b5c36b83c10126223413d531780a257028a4c6952665419e00782968eeb1dd41d9436f80fa1014a4d436d80a21bac1ed82968683013c294433b801a43c48c992c70216016c19d82bf06820dbc1b6930507a649d417792dd2aea0034878805b07a649d437a854b001a43c435485b7238200c49ef48278d9e5682354c6ed27c10dbe15f800d21e24bdc2a88035012e51844a6951d0dea4c141b6c57301d90d061a080ec8677464c96380ed06760d063b3931486770034878810b01da1c44172833b28de0034878805b010201f498291dd0a961bd40dd94068677003487882e5021603b4388805b20ce419496e833b056e5304a4d836f06da4c1400d800f07a649d41a0849f079a0ecc355829686774b7400690f105ca042c076875d0675100645d839686830034878805b07a649d41a086a922910f4e37a854b07a50cee200840301da1c4400690f100b60ae400c800f01024c142a586f5067649d41e9c0330d9e209219dd06720ca0f4c354914906820cea354c6f5001a43c42a5802f27bd0f4e148829507a61aa4190849e8bc700d404c41cd8d721aa43ce40ed904e03b48ee85e3039a45249ee800d21e22534a309549001a43c49ee81cd2292178c4a69461297d2df636786f116fa5682413d31727ba178c413931527fa49d436794e4a97f00bca5f5421805e016ca1054f782460f540b153fdab1a4c3ca7b9461129a4ff2ac6d4f710764cec98b93dd001a43c4ac6929900be51b4963558da9ee51844a685e3262e209c98a86f127ba547438f92f70d8e1b2c3f380552632)))) (q (q (ReplayFast.packedGroup 6 0x4f6429296af1d1e0114b58c0a11e5a04cc60356af8cca196c329866102221514068903101ce5ab62ba93a2943b27d42438499069a08040fe8203274a014450e90191d963cb42b0832d2d3f3184a67c2071f09520e7de905114f31c2c15c4a1d840608049d289f5008e121c24c834d0e4e29e4a678eb51cae1b4450e8eab05721c5c3858eb91d86151403082e5290528761658a1ca99f0cb4a6785611a9633dcb4dc3871735533e1968e7b15123eb415c87170e16401c808854b05ca33d2544c35b059633ba53cc051008e080c10093a5005a0afc1428a79065a2a2473d8f190222533c7d6969986b61bf402f9691872e225c15154cf857e080c10093a505de0bcc7f59011038e1bc4a40897129be4702a40c48f092a152c2a99007201a4e149de871727763c2e2f3841895130cb40fe85610da252b46a58c611aa6255c1ad88f327b2149409c8f0b1cbe0bcc2a88f2494f30afc3938047040608049d28eb51cae1b4450e8eab05e63b0c3789690943b0d6c37e805f299e0a8a4fac48709320d34100848f04065204544826704de4e94b568a79005614444fa8a1d065a5a6c7658eb51d723aacb4c837506b63b0c17f8e570a8a2a6250ec511093207f42478ec720ba40548168a1d06ea3eec1ad8aa1019627e250ec6fb00760afc17882f31d164134088854500c2025ca6f951c93eb121c24c834d1512080c100826700561ab414c96ad03fa123c0ff8a1d13ea5a7c7c1932b047a29c2b4fc48709320d3410182011512099c0158a7904de5204247969b06ea5aba544d481090e12641a68201091e194c101969f2d2a5ac41ba826900564df4547880b15115ac6b4a96afad2e5aac33282010cb6080cb508269005614442c056ab840607fc08056a786ba040474c5695ad4e5a5476356a786520cb47d056a1ad420d741ac8fbcad43199432d86530cc23b8c1ad93a2ad3f121c24c834d1fb25a7c7565481890e12641a694811fb23ab453c969f9f220cbc10082032d5615847e4850f2d4e00aa53ccead1fb2121c24c834d040207f41018267274a00ac7e4856114f2282406289aaa903121c24c834d0402123c101969f2d4215e41b996af2d62099c9d296ad00561444b598eab1d323ad475c80652902150c2a28ec305fe395ab59c32d2d6a5a5ab58c48f090e12641a6969f0af20dccb50820104065acc19696b12d2e00ac28796b5ad5615847d683591dd55ace7558e991d520d641959696ad63121c24c834d2d4207f419689f32d56031c4ca56afad3e0afcb5687672d495ab61008203052a099c356802aad5708041018a7714f200aab54d6a905820b5c73756a99f1a0b2c73556a5ad4a0b641668f8cad4b3e7c1608fb6ad43121c24c834d2d3e080410196a100565a9480a96a78d5e14aab52cfbb04ce3e841608ec7270e222c99d96a50ae640b2b52c70300da5a92b50c48709320d34b4f8fbb1d8e143c2889015205a00ec381806d2d423e8419486d905824f4c445933b2d4b55042bc8ef8ad433eec288902d0e06143c80a803b0d5a0a5415f96a1209a0bfc74581110a8a4f7ab50c2bf1f761444816806d0e06143c80a85432d4223fc29a56a180da1c0c10181ff113e547c1518ef906a60402b4fc201040609a4015850f0a221ab4b4f8ec7202a40b401d96a11f420a5415f82f105e63a2c82681110aa25a8e37a93dead4307f4194969cad3f143c288969b06561b4c53c969f1d6a3ae402087671d861bd42a182d917515a7e0fe832b13ea031c1958998ad371ab4288850f03fa5a6c196969d94f227d40638998ad3708040fe8eb51d723aa43688295057e0bbc17882f31d62395c76180350aa2018437a871f129225349bd94610a4602642c981ab038e057c74d56999d963b1c364848709320d347568201091e080c755837506b65a5c1958ea904ce4e940158eb50a223ae4036854312e55a5e100820314ca2984015569586563aa2b49c2690402080cb4982bf05ca395c023802b0d5a0a52b49c20304024e9475a86f104d25a4401585110d5a3ae414a854305e2527c72b5691840608049d28eb5005a011c0288e571d361544a90871f0b36253476694610dd65a440e38eb105de5a2ab48c099266a018474c968f8aea3ae2b46c16d044d243633f84c11219596612f9658ad170f5c14956898196083ab43c2a908ae0c2ab42c5150a2217d2b41c6712b855a069b6804b18d559fe12b825d169559f60c98199005559ee2fc85fd0b1218d2157c2af060d59e618e8378acef1d0439e86c4aceb1e3c3c986c4ace70e34045811eace3139c34a819b046559be34386891c2d59b635986a70f3959ae33882552cbd59a62738187045d599e34a81890461599634a81890465598e2738197045d59861c6808f023d0ce632e86570bed0cce19c846d0665576e31495daa9ff1a4ca7f8580acbf12bc062820eacbb1a243458cd2acb72dac11f8b7aacb309541248c46acaf280412a89a6acab0aa41bb55ed8b06181c2d04b5796ae57b466a4c6b8d0631aab27c4a50702593ab06c683098e2002713c6832c190dee3418e2686ef0dec2468376aca7053410c5633897e58cab28c37f2c9f0c4419a56038552106aaedc14d0b8155a63d296029c4f052c635c4c726392d5e66a8b5718d655a26f6c7850f12389a6e8c455015931ae6358c8798f238b44058e2e98f3204440b8e3098e3) (q (ReplayFast.packedGroup 6 0x5c243834d022229d45cd856119612e6e1968b9a9aef081c7bf4a7594ea404436894ad0ac2151453cc95711e64f6253ac6fb0a120cb4393870b14f23e547f586e10da252b42b086c512a229d43b6c76d127929e638584950cc24efca488a790dc2352e3628b9dad161df253cc65b0a6219842fe8f971e6e3e942b085d31aed256600a8017092a198402a8f9f14f23e5239bc8bd057e12642478a1d06ea194c32d86650cc2259c4fa8015002e125439b89590a2e352c16c82d51d0e39dc53cc70b0dbe524436294590ef9256639b8e57090e12641a689f5143a29e439383531cf652b44a8895b2946520a39bc9f5008e5a54024848709320d342478a1d06ea22f453c81fd0cb6198439b8d4b1d6a0b6416a90111fd6541c9df83e7203e3cfc80685f70ba2318c6bb80c717391cde24c848f143a27d402396950ca619940228727117a0dd41a9802d090e0d3432d86610e6e3aa4a56895112b61d4c37d938d1f351cde15f84870ca6125433082d905aa1cdc2b08ec31d363ac4385945907ce3b342e183e50b360f046aa47378da21c9c0fe8c610e6e25444ab895912b623cc41787530a4a09f437786f90272526c78a84071e6129e60fe8ecb1d1e0cb4024804520323cb42b0969e917b28744fa802d117a29e46a5832b0da64f4c445895b2d1e3a3c0249018ad1f0d4c24c848f0e4e1d4c37d948300924e3480354838932123c9c68e7e94f3121c24c834d06a629e4247837929065a3c39396931cae52b44a8938d12b6528c73f5693808e3aa40898f58ad1f3a3c0238fa2a9071b4401681fd06564f4c445888f1126256c4aa88f329063b2c7478561008a318467b96b10a49520e3938753295a1becb474a79805a29e4a418e570092011c75a96951d521b441cb93d329bf4e7445c5483865a0e5c45c8953273a52b413c8d4b9a9601540248e6a9a9739ec0238f9694f33b2c747832d009240644b1c561173522f624c848f143a0dd41bc835313ea00b445e969514f21b4c9e9888b111e256c45d83970932123c1a981111d964e3439387530df63ae245ec499091e28741ba837906a627d4243834d0402080c9d288bd02223b2cb49938d0e4e3ae437d80610ea614d447f8962917b01441018201274a0d4c01681ff1a96520ca6f9693065a0e5c45c88bd12a65184a5680931e3206ac0d781c71e7e3facb4cc40528a15a4e75a85452d1d537e1018201274a025c41e883b107e4dec9ea88bb072e0cb475a8e9b0da243c476696931d860bccab654839d964064196856119ee0a1415482ef1aa6357c2148ffc9a97080c10093a500c25a3cb5a832d072e22e44a994ad196315d48034a79805a199432d86530cc25a547548fa302220e5c45c88bd12a65184a568f9700a63c1c53496a7012529a610081ff0356071c0d78f951e6e10140cf4a1d93ea121c24c834d143a5a54a418a7914d232c473581111a96537cb4c8f8ca9bf287453c8cb11a9629a47358111090e12641a689f529065a540168b8529be4e54b5782f71f2a5acc41f88bb073613bc7ac56b3822200b4332865b0ca61984b5980972382018402e81d11f363cdca548f9cad67044401686650cb6194c33096b3266a024c77096a780c25a9ab59c1c703a206ec7838f9d1e6e014ca548f970a8a3e62b57c02d1cd604441868f9f080a3cdc02e96af012e024c2a881af1f2e014c78356af8de21b24332865b0ca6198441f946111762534b4d871f1dc2152cb53c5751f35537e37787170e163e647cf80610d92152c41254cfa9be025a6a5ce6b057e5aa417282b90e163e7a658ca79143a32c415f96a905ae0b6415c870b1d0d32c65348a79090e12641a689f5143a520cb4a820303fe09e444788bb2d3632c40808e5a996329a42438499069a27d450e94832d2a09e4447895511765a6ca56820303fe5abc088969513ea014c10181ff0202121c24c834d03fa3b5c5b282071db929a653c848709320d344fa8a1d29065a54329865b0cca19844b3802d1d52395c36982d727a6222c99d8cb114d23aac02f946c94d31c9c75486d3005a0b5c9e9939d1292224ca30888b10c2098400a80171a963b0c38582f71d6229a475a8507299e24f43b687230d89533e37c86fb1da63ae49db85751d7a3a640e8933494d33ac47548261002a005c243849500a61b7c74d83dd0d8a0eec3b68a691a8e24f43a78d5a9a971bc438f85510a96154c75a8eb91d7a014caaf93bd270a3a6c74f85cb07d201740d794aa9963121c24c834d040607fcb538cee94f3121c24c834d13ea2874a4196951a963aa465882bf05b20b047618a791d5532c6369802d03fa07fc9e9888f11765aac74c835d18b232c41cb823b1d45352e4fa8049090e12641a68a1d29065a5410181ff299e352c13c888f12aa22eca56969b2d5f0404775569b86ba041c1cb4d4b8092080c0ff8f970ac2352c1ae81011dc1533e024969b1f2e1584a67569b857e012416c82c1299e15848088a791f59533eb4d8d4aa9075a547658fa32d5e533c74780492032158467b82d90582520aa67d6af1d9607f416b8c51299e3cb402990190ac233daa67d4cf1d955abe3698ecb005a0afc13c888f11262124a3088f32d5e01240298e8f1e5a04449d1c2bf0cca196c32986612d664cd404993a300c25ad62ba9030ad6707047c256af9d9600b40fe81ff203215846a58c611966) (ReplayFast.packedGroup 6 0x1bce0288f0f008e39cc016820103fe0afc8e081ab035e071c79c8fc528a2068417783e90bd23e9ca428fcc8d3b126424784950aa215147ea8fcd28de15cc9db94a90aea0bf4179938d1fba3f9c20f8ee71f8a3e9c1b183ef1b31056e0238e73050a0a3c0ad85510a8a3f54a148fcc82b7014478780471ce600b49ec88ef11ea2124422815b019e0d460878f62819f02540028351019d056e0288f0f008e39cc0e08f628123001c7568fd90ac227d42438499069a024402380511ce63c3c0ad869d1f8a071c60386f31aa60a1467b82e7059e1cde7ea956d1f4d1bce78781fd18c2145c3298661027235b46ba85510a8a17043148fd5275a3f3234ec15b0dd65a2c17e8fd50aa235b20adcf0f0a2e194c3308fe10b8e29d2048c6530a2e001c7568fd90ac227d4016848709320d347c8869d1ce6015c379809102b60f646ba880517363f82379ce731f2215843688499091e12547e282db04f233dc449830d060623cc38593d90a8a153c7e68fd127764edc9c68419272902462b086d1012206ac0f581dd1fa23ce47b1854f00ba043ca4a93d88123158436881fd180e05842c9852511ea20bc13c80911ad91a760fe8c61008a3c3c1a8c2071ec5001e4fa848709320d3439b8ec70d3a40540038e8b008e5a541a8902d008a011c3798ef9093207f424796ab0af20dd44208b9918be031c6b648419e523e8424384950a82150c820904d07ce0be47fc83dd05aa0eec67846f3808a3ca40fe8107178e3e0a1a8c5730e6e27d40038e8b008e3e84b4a848709320d3434e90151d8e41741a89387111e22ecb4d8e0486a3196c33082bf05820b5416c8fbb1ff241341a895072a4e53142fb444b83fe02265ab8f82800f1cdc2438499069a27d434e90151d8e00b400a8017022202247d08051000e4134225894f0aa2147e17296a288971cdc2438499069a27d434e9015002e00540168ec701123e840288007209a15441728f2902223be402d9421232620eca30904126762534a8f8fbb29ce4174225857327be40b2225c6f30dea419481685e72779001e794901501123e84088844b000e15142a7902d20821c242b985752776417477c8f4d01620d7402d89691acd112e37086650932123c15f82cb05c23eec7fc870b057222f4362872d0676500a003d01501123e843708f2912c620f441d884126f6217499d93d511ae43c483080070a3e40b49898fbb05e61c2c149968b29360ed47fc83e9038e13c4225451f8dc21c2428f93b70e4a003417982fd1f7602747fc451f9e5240540fe86530cc241042e0851f0b2e35bc0658c82800f1b84003806100be01748168fbb1e9a1c24179836f29520a4c7fc9041076a071ca654963822230146b3809720823d3403094a92059022608882d7270e224ca308089205a01842a280968113258c16b938711265184445884d01125084702c5751df1022608880890ae615d482e8ef91af702c41ae80ee92c70b5c9c3889328c2470499a854512c51a76763802d00aa012402996951f423a2c79482d702221a7460290411ace3d346bd904d125a222c99d8e052382024c2a5805f205a557c7dd4e05840207fc0d581c728a206847fc83e90bd2101481694851f7535ee0168d671e9a52a48168061012607047c14d6780ba06bc0494c058392470499a854912c73be44a7c57520591a7676382d7107a20ec9ce933b27aa4f4c41391dd0d3a1b1c36b904d1ff241844ac9041129e40b4ad882f71f76017caa0946d1df215fc82e49598b6a149a4a7c0610a920724a4e8cf50a6e301483284570b9652f2068c0b1020e034239bc94f090e12641a689f50e6e258c4ac832d1af615840ff8cb303fa3184243848f1cce08f427f8d669af7121c24c834d13ea1cdc4a7896312b20cb40fe8e7b00a6397c7028e669a970b643b38e8699634cf413c496392b20cb40fe8049008a258c78c8e051ed9258e022832d0ac2258c2b085731ada3c742a187671e49258e0fe8c61040e15cc6b68963143b3dcc2a18f7e92c701240238045143a1c144b19458943b07f463084870ca6125433083e50b8e354c09c8d7492c707f46308045008e121c24a80a10602301c1ee81311aa525660168e570092011c75a96951d52258c36882d9125a4e744a485731d72150c37a871e929f1cdc4a789590ae63ae24acc94f0e6e27d401685791d32042c4ac89638ece3b0a4a7c73713ea00b42438499069a044450e8963129e25642bc8ef492b3018436482e50a961bd4412494f80c21424088832d005a02c44a78959202201540298f9f1e4a098416b82791116223c449881f10925184066812d01252566088854512b1253e36482e50a961bd44a7942092c700b42b98111065a40a41728cb1107a226445c839706a6258c0298f1d0af23bbca8f93351f6206bc0e38711272a3d0c2028fee92c7258c8034cb18d921994100865b0ca61984101937b273a09e47cd93a5200e15842a893d8973b224ca3091c097371e0c6bd4a758b3635d250ec7670e6d25662b09380917b1254330949117391cde4fa8015002e121c24c834d0cca196c2478653092a19844b38a1d06ea22f415f873705ae0b941708b9b12b23e8c8288a751ff92e6e24a86611d523b0c7588a758dc21c2ca488d4a92b3194c33289f50cb619844b38499091e28741ba88bd057e1cdc16b82e505c225641bc802d002a))) (q (ReplayFast.packedGroup 6 0x253a4b4c0cb025e2a6c54f88229173044401782e51172211c9ce86b11dc202c402d835d019a297c5318d47025e208a45cc111005e20f445c8d672d360e5c76c955f2d41104e088802f05ca199432d86530cc23e6c8039031204a0ca441386e5298e014c293888f11263c742da88bb28c240d41cb8d670f860d4c1ad8f432072104c7d8496792c2030404880071cae3a3c735832905b2209c44788bb2d36396c2ba8e7f0a8e150c7418e7b0dca149c2da87d51d2525860608091093208042478203274a258472b8e8f1cf6150c73f85751cb60de4083835d12ce0afc16695871cdd259e101820104ce144401581fd170e2d9c5d3828112c7032c5c94961840608049d280910932123c17285510a963ad480c900702221bc42ba83791dd602c402d835d28a62e1c7d682ef2901253e41e8092917b3bec7968f51128604840d78fbd02f60fa49ca485d80b6017477993bb1db121060d08f3e8d731ae43a4451f83423a7a060c84101222174060811502223a8a060c0070eca024417286650cb6194c33080c1117a147c7cd8b7d2061147e017851e917b3aa475c83d380c20f4a060c0070eca0244172820104064e940608eb51d963ae401a94e700c2533a060c20304024e9417288bd203240c437a80c0917b00bc1018201274a0b9437880c127be401a060c02f0d9a54744a4894d26f6518429191c1012e164c0d5806101823c740e08f7290bb001c3b2809110820b943f082010406144442e8ebd208a00bc3788b7d1f3a099c9d2802b201a0144a8e8f21129a51848e081c11ef1217600387650aea024424c8487091e12541bc8849171a2e94b508717272a4ef49dd85e708320bbc229834717760e045cc48498216044474c484183fe20be5ab8e668d8f01b44b946b185b2209a34ec573200d0d460308536818308040fe805102bd0246048815b0fc23f52048c15b1faa3ab47e880c101221a747e683511ce6012429cc85d1f910d4615f802d05be0b9c2a582d300c23e447e28fa700a252447878fe706a206ac0f28f631e72043c29c893086a3018401681ff06a25a6479c8931035e14e234ec09102b63f54358869d1ce51ac604882bf01823f440ad8fd5008e3e4416e94c51f891a7615f82d31f4e0abe38b82b90932123c9c6409182b63f5406086c7055e00b47e88ead000e12642438653012220bc73985510a963f247e6805500a60d1c7c88f0f0a4e16d4424827b1126518434e86b110021d22417c1fd009201147e48f0f0a863f347b1820727163b9c082882f01422d8a417c1fd03fe068479c81ad04462f820d0c20103fe17a40d046c78d9a1b3c7e480551f2114861458346855f03040168015002e3f440ad8fd51d5a001c24c8487040607fc36386a70dca1b9c3718fc9068e3e447f08841117a39cc02b85510a42164c0a8852311ea211441795bd1f8a0d4404b805f00ba0aba477c06100be01747e68fa729d63ce2290cfd51ce615447c881fd11de1484449827b2b7a0ed4a5f8fc48a4307f4a3088f327b2148404b806100ba3f349dd8f388a4314840638c5091df39cc7c881fd03fe0c3418381eb2c4a058479c83b504f6224ca3091c1036a3d8a45ecfe11f223f2424381fd0ca6125433080451e1e171c1f2859b078231cc6aa80c5175d21067c88fe105ba0b7c1638fc51ce63e9ca8388408e6f0afc17382df1f8a56fc7c840c19fa2056c7ea8007298e3f241018201018222f401540c1800e531c7e4873702b63f54756826704d23e447d382c70122150c7e693bb0ae615d47b18f391fba3b9c0828069018122f62888fcd10bb150c04848498b6e16d478783c11fc121063e18fe68edb0b3c0e880988e6f080410194a6855f3ce4b128fa682b71da400340c18dfa51fa048c1ff16ae3d8a003c9f5000e02447e4805500923e4473980c1057e0b7c1628fd51f4e033e36f93d08183121c24c834d13ea001c7ec8ead01223f24067805500a63c3c024802d0e6e3f547c882791126518419782611ce607f4157869d1f9a1424030854b02b6025c62f812d018220aa34ed3bb0d390abe7ea8f9104f2222c99d832f1ce61bbc157854b1f9a1c5c3898fa7060e3f9c02f82a50f4e33f2157cf91065e39cc10081ff02b633d40d581af055e067c79c473780aa3e447ec8ead04f2224ca30888b2676014c78780491ce600b400a801703fe1cdc3b68fcd0e161c1c0308fa71fce52144b0809d07d23ce47e281e528a11db636f8f911fb209e4449946111161b4c1308f0f0e6e3f343b385091fb2199432d86530cc2259c7ee86c50e4e1bec3b64737a9521a762ba8f391dce040c6b340cf80a63c3c0248e7300aa3e440168499091e3f440e480cf0a92154c7e68fd50aea1c249c68ee700b6040c34e82790de72234049469d857e0b1415c8fa6819f012473980531e1e3f440e480551f220cbc01681fd0cb619840ad82bf05be0b6c16280cf1faa3f147d39491277e1c2c7f385f71e72526c2e88c63181235fc09c84511aad056e5ce8278819f012473980551f22014c32986610b8633d416f82c50e6d02460038ead1fb227d42438499069a07f432986610a2e1b442b08091065e3e440288f0f019e3f442e08597191203145e640cf80a23c3c0238e730a2e00b40fe86530cc2056c34e93d911d623bc47a933b1092211437982930dd63f842e3859b1ba632240628131019d) (q (ReplayFast.packedGroup 6 0x17fc298865b0cc207fc73185f50446173c5bf4961865258c4735415b812239cc3818e570162030402c945281830304048815b1d5a043c0828e7300de3b9a0adc1150226043472b806f1d3103060488f631d46041c0888edd00de399a048c00701820abc0ad80910932121c0fe81ff12c2011c02280a1068e1d9454c8a9d2d5628747658e9906ba04345a88b6704722dda50ec1fd03fe044c5b2832916ea28745a74b65822607f47d18ee11e0e0d741038b66953b07fc54c8b57000e121c24c80c112c2011c1a38765055e056c048848f06f20dd42ba82f905ea27e427c8113153a2e6c1948ba70a863e7a54ec1fd03fe2e5c5ba823d16c92a660038487093203044b08047068e1d94157815b057e02442478ea31f0a2a741bc83750aea0be46318a98953b011c7ac83292d563b74083835d17252a667bf8ea31eb22df47c24a1d84722d924fcceb51d86150c75c4961800e1da44b08203040228740158511000e0304157815b0122121c2478a990eca27e417a82f109f62a745cd8ba706523e7c7ca8543154313c45714a9d978e29c24fcc49903fa123c1ba96ab2d4227e4b4b80cb15412a664b08203040228740158511000e0304157815b057e02443328499090e196c2478323068e0bc454e8a99200e3eb437a806d18b60abc7d685792b023baa54ec5111f6e40a4381806d153a15e4ac08ef4953b144433284990cb6123c62d4a998a221264247876506ea5aacb508a990a863ec477790312a3e225cb4d4a8980ca514a4b0c203040228740158511000e030475c82af1d6a07fc3b48ec30a86258250ec00701820abc0488499090e07f4247826704d20d1c3b2876906ea5aacb509697152e2abc4fb8a9d1736032c7618ecb0a8615344038eb91d7a543476942af8dca0124295415b818202440fe8c61008e0114157815b143a3aa47838113040e2d8a50ec0c118c2121c24c8047068e0abc0ad8a89008a024450e83291d3528760ad82af090e12640608c61008e0d1c62f809103fa07fc50e8eb501562d5c2a1854d1d723af42ba81e31d324f3c74f4a8983fa07fc6508c5104762e1250ec3291511056e1578487093203046308047068e317c0ad8091180a3a8c7b683290d62223c45d8cf5143a15cc2ba8f852d363b72602c0471eb10abe0608c61008e317c0ad809105b20abc7ac81ff16ad0abeb5282af05b230142a18f9898c728747b64c61814e030262fc0c1014e03040ad8ec3012212642438047008a0d1c7cf8f250652317c0898f7e98bf07f46bb8b6498b70dd4b558580980f1bd4a8e4c05a0220b647cb4bcd9d860ca47cf4b9b97363ad25e3c4f509e23da25d3c6650cb6194c3308eb906523e6a5cecef506b23eda076d54d01d92e6e1948f96973327745078239146d2a7e24c848f040607fc0808a9b8afe0dd2544c20718a11bce37991dc94eb38f44098e0a92c32d5c75148439e42074478a412d812e4fbca3640c380be5374a3640c1818202444b0815b1d86414474380c3025a29d47db82cb00be51b444d8851108529d628890510402080c134802b00a601448088f9f05ae4e1c445884d1087210c52fc5751de9210e088805b1af504b606180c102b63a1c0488ec30222258482884990402121c24782030aea0de477a835d025a4e941a38f9f06522e4a096c0910182056c74380c309322584247857506f204b47618ef5016241441ae805b1e4a1444088802f0402080c4218a5f1f6e09a4015805705de03bc7fa8851038e20fc99a4a5f8162016c08886fd28a5210e04880c102b63a1c061849912c2123c2ba8379025a3b0c77a905106ba04445c3412d857e0b2cac38fb6818703040ad8e8701223b0c0888961000e12641008487091e080c8148061025a0d4c1ba826914be143c37293a500560d1c7cf805305ae0ca479280c312b240f42a4884329e1297e82890290df63a1c088802f2022151452f8f7e94c708040fe805107aa07ac0ae4a5f80c207fc9ef853505c224047fa8845012a06ac0e081b51e4a58947a4484985c23fd2096c0c102b63a1c4b0905103fe297c134812d20221514424412d8df602447618111005e001c24c8201090e080c28786e5274a00ac1a38f9f00a60b5c0618959207a15249ef40c39e4a3e7c19482d704c201842848111005e121c0fe849520aa0f9436b83c127ba56846a98c5b025a222c061881e94bf2584060815b20a21bec743806101223b0c088802f0932080424382031f6e0b2c1ad82a3113e518404b854520224e941a38f9f060e0ca454449f5805e00d475a49698cca196c2c04967a67a0a8a4b0c765000d253e4a785490a8a40324a7d0070a9e409245cc033005e3aa2413c545104d21265ab8f7e904f15cc81440c1800e1d94060469d8ae6147c2a8854b0d39147e73f85431cf503060608091000e12642438961068e259c2a985510a96209c75e8ea91d6a3ae401986e52a8a149c2ba8e9b0b6a212474c8ecd00b64f740d581af0a3d209e1728487092a00bc088841311723e8c82290190652209c37295450a4e224c79685b528c241a41f293a3078233c245cc57505ca25a445c8f9d129e3bca4b4cf97129e3baa45cc57505ca121c24a86e5298e014c29385b507ca22e47838ed7129f0ca441394df2d3522e624c848f0aea0de4088802f05ca07f445c83291dc202c402d835d16ce032c6c789690262) (ReplayFast.packedGroup 6 0x3a2c7a6854b0a9241348208bbd0dbe14b4a3a8ec7274e3ca483081b9005e164c09081af1f420b1409ec6d7078204f201bc1711f76112c0449015000e003c24c8487091e125407180371e9a01c403f8e8b205a152c2a4904d20822ef429694751e5241840dc8fa1069e0f941e08fd906e60d64b4a8d46837314b45de8499090e06e41a6958e83731264243849505fa0d341f0943c806f022480a8007001e06e401b8e8b00663e84376852a806f001c03a902d037235540b48089202a003c32d866119fe2de4763809f007200dc7d08f2905f625847fc90410bea06fa0dcc089202a354c42682bf01124054003805919fe3b1c0588f83044606e404f8e8b037a54ac41d41b98112405467f8ec703fa07fc5b082071e52001c0078961169a06e482041bd811240540038059001e024c6b381ab037a3ca44b09040909b21347458d5516f305a40b88fbb011240540fe848f092a07fc67f80ab1d8e3e0c1118b61040e3ca40f38ff9082a0fb45bc4d55811240546a9ccff1d8e04147c1484d81c605c47dd8499091e07fc7ec837305960d644268ca282e3112c0449015000e016403c808100e601f477c902d1d163d342a58549209a41045de86df0e1614b4a3a8ec71e5241840178103035e1c941798fd927ba3e82044c1ff011205c474585510a8a00d4826902d1aaa3e8436c8007003e003c6398fbb1f420b1403f8f4d00f63be402c8499090e3f641a4810b06b2354c76380b12b4203ac4454d53800e003c6a94d55800e01fc7a6801f001e31cc7dd807b1df201643708fd912ce3fe4654c2fd2851259e165835903760fb499a93ef053d05c6003800f00de01cc03a80711df23eec8168f4d0e06150c2a0904d208205c417f8f8303fe0f9c7ec8ff905924f3a0b8cf4d1f76126424381fd040605c4763834901ad05c67d08f83044602c40828fd905824c8a003c171000d2566374895882e305c482681ff19fe40544b380431d161544044496782e24134654902d0ae64174378851119fe4054366820103fa080c06b8c73005615d41918fbb04ce3be47d0806506c6010416389669a974cf49e94ca982e241340ff8ca9011133fe02793c29953152c74580432785320e24c848703fa080c06c80dd009a0d220b8c00702e23a2c6418cf482e3001c5de901503fe00d46aa8d4b1f76017c0b88cff205a1514381931319524f7c48088a105460d4c072942b1df133fe7dd817109320804243848f092a080c28885750ae61c2477c905d06fa0d8c522802b009a012ca2c8fa11e5241841f283c119fd352e6aa8499091e1c2c15c938d000e2ef480a81ff1a9640b26aac499000e121c6ab8f291aaa0d246b7c1fd01b935b62a285349aab0afc5de9015006a08041018267009a0bcc17e802b1f763fe4288805f038e35526abc2bf177a405401a84990402121c0fe82030096354c1a4826705e609fc0158fbb02ba144402f81ab1aab40b42a2947c9aa707f410180d69a9715140444cf58086029a641c499090e07f410182ff01220d2402180d698e708041018269010200aa630c04b01bd317e36c804127ce4f4a4b3c96727a521361118f82903f0b9c0dd809a8d430f542e1417185963f62075c263109a4cec151829f01d61a840b8881e98b71a441154c518d920b4c38f4c05970208e45b74bc79a4a204c6a14ba796ea2efc5bfc81317b92dd6408881d17852d967ea854b1f992d8e15780751dd6150c7774b518aa2154c8064a9d8102561a54cc8e509ed287645688e692c308040fe947287270e4c7d382e51f6d0e4e16582d31fa9057e358815ba9be0e5a041c091001e39cc0418e5b00f2056c243849907260d3402c80c11d16395c19687671cde39cc24c848f1d1e0dd41ad815f057e0aea1c9c76902b50aee1ad94d728d9056e04880831cb601e47378e730182395c0ad835b0af23a3a0adce5b00f239cc74382bb0616396c15d80791cde0b3402c807b1cfe1c0c151889b1176056c7458899273a1ac473586e700ee398c00781fd07260c8c14c845d07aa397c7338207035a2d2a1c9ce5b00f239bc166805900f639fc3819690857701e473782cd00b201ec73f87030546226c45d815b1d16003c0fe81ff12c20e4c5b98b63047a399a130c41505920fb4680415f85765aa467740838122020c73f807f1cc639cc0408e6f06b2123c071849906e628720adc32d072d020e54e80831ce62a641ae8e8f02b63a0c29885091cae02c40af82ef05e639dc3f18e8682bf024403e8e631cae39cc02c800f1cd60ca401c82611cbe057c3b3830c82bf0afc10081fd03d60bdc0af8e870b2616dc28f95931cf5098601c832904c20afc090881f11161ac48ee8e8705ee39da54eca990122020c03e8e6302b63a0c72b8e730182126424381fd091e07fc7338223279e2d841bf8385040e2dd45bd8e5f068e298c27c4a998122020c03e8e6302b63a0c0718e571ce6030424c848703fa123c0ff8a9905560de47338223279e2d846a582071cd6397c53184f91cee13bc5bd49618646258254cc091010601f47318a1d818207fc733822316ed020e0ad8e830a62038c73980910932123c737837301060d6472b80c103fa07fc7338b6716ee081c11c8e5f03be2d420adc0e31cae39cc0608091001e12640fe848f1cce287403e8e6f06e60d640ad8b672d520b3416482071d0e39dcae08e5e943b))))) (q (q (q (ReplayFast.packedGroup 6 0x72480880350cb6025c41d933b28da15cc828436f825a01ec7ea81c9202205c40ff836f0a2231cc025804d1e4a3e7c36c865b263212547fa805d1e925a640d581e5013640f441e937b280d196e0858a5e892b04b403d8fd5039240441b7851118e601347cf817103fa317c19180dc86df001c0fe820320520dbc7cf8345009a037a1b7c1c920224f0c0258f2506de104e08a8f7e86df1b64030803502e2001c0ff8097263220f441d8ff526f64e749ea852321e2257c13d859320aa40f41da86e30f3a1dc482c89311e920794b4c41c9aa16001a096c07b010a001c0968511039200b401a8033006231cca858412839304b42b9807b025a0724288817106de31cc027804b009a3f243be810b0aea3baa1b7c07b025a07241b78171000e542c7d68a9f00be3f24775810b012e3f24b508494839301ec0e4836f801e4f0a0e4c12d0ae607243668517025a01ec04281710932123c1ba865b1f4e3f749e1804d060e15d41b78d048cb72a7cb50865b00b61254330c10b012d125641d946126762534ab584948cb73b8c32d805f12e50726096851100f631cc02581c90cca042c33085751dad19962ba8ee702123d8a330c5730a2231cc026871701021b340b8810b0cb619843788949129a54849ce94610b2e208404c857510b9072603d812d0a2231cc026804b0d9a05c441181c929ce15cc79641c982e204b42888c7300f6012c02686cd1046072441e883b26f64e7499d88610a4623a42b980810a2231cc02686cd1042012c042849903fa123c3328379153a4e141868457080a210c7c8827b02722f9a421c71710ba0204a7388bd0b964ef2332c0e30cc107262888c730096013436688230e2e025c04d805b039221742bf8661a9ce196e332865b0ca61984b564823801e07fc4a4894d26f64e74a308523012e026c02e81ab10423c04b4c81a11085208639b8a688efb07fc7cb8f190d9e4064378871f129225349ce9461279a026c6b38feb03565a6479f4737826a09ea394c6cd08971bdc38f44139f2e3c6437381bf068a0a641ea830a825b01ec209844b025a00b401a8033000e07f410180df068a531c7cb412da78635bc026800f02e2199432d86530cc20c8c394939d125a3e6c09681151eb11ca6394883d11f2025c08a94f31ee51ca610181ff00c2017c02d8fb11dde0dc4080444b9f9a01840fe8203089600b406c444b83fa080c06c86f502e207f4026844b1f21104e209807a889703741918728882705c40fe841300c21bd422593c301ba00b402683231f461ca649693d70a69112e37a817103fa112c9e180dd005a013c02683231f2e1b3c5d4444b8dea01840b8882129cd104e0b881fd20624f0c67f80dd005a013480383231f32539c1c9d3a1125904b60b896a281d700b49ef407b82e2001c04880c1001e016403d839300f203ac209812d1d5600bc04b9461129a531c24a412d82e202441c9807901d6001c03d8413025a01dc02c80c10dee112c4fa802f00623ab475c8e9f0e6e3b2c74d86c7252a1b2c75894931d99112e37b809100b203040b8809710764cecab5844b06b64f7c7e6444b82e21bdc06093df206104b6048805901823f547618fb720a200bc09644138122003c2098729089640a2394c54b0e511cde7618e9f1d563b4c2a5893a8e5315449cf9006882702440078b65089640a475c85510aa61d94209444b8a961514a639010872701ec4b480eb8eca001a03dc085012202040758307091e01ec24c837300b2003c0b880070ae6531c1c98fb71f1a3e9c755844b1f590e4e048805907263f748288fa31d964064225c55124e90e4e45c93f5012201640608393113e518404b844b06c633bc3518b9b0aa22f32351cfd50aa23f221c9c6fd28da0a8c1b7c3631dcd03ae048807b010201fc02c80c1010a05c41b7830b0ae64e7c0758fdd1f923e9c7738fd51d5a1544ad740eb82e203ac1c98efb1dea3b8caa18eea87270e4c41d94612676253424a89431282414224acfb71f7a539c7d640eb82e24e7c4fa844b01d615445a88fad1e7e298c4a18f19113e51846b340eb889627d47618f491f6e2e7480880b10a9e03aa225cef50aa23baa075c0eb207a20ec5318d671e490e4e04d942108950dbe1b78fd51d5a024403d8ee701023e9c02c8171072656bc2b98fdc872715449cf8fc886df024403d808102e20dbc2b996a086df123c048807b093202041b980c1170d05c600382bf0ed205c41c98495037e024404082bf0ed205c424a81bf01220e4c03c836e892b12547ea82df1f21125617282d71f3d0dbe0b886650cb60dbc2c041718ed205c415f80831ce63a1c0df82d91cd50dbe3948769057e125433083930e2221241b7873705ca0b5c8148ef51e923e7c284806102161b9c0df80911d86007c007802f01624fcc14b83d507ae3c943be812129fa0d4c077884f10a2208c47d86a31ada4e7c80847378ed2212415f8b651e723f347ea88ef05be1bd47c885350dce06fc480809101823ab4422800f005e025439b81af1e1d212642482e705ca3f12424c8491fa906fe02681be88973a8c0da8e9e840f063c0f9417182e201d403786650cb61d942c041bf8dce0d1414a4171857e05c405341bd808602a20dcc00f02e3010c048408983fe07f44019408806f4f94a784007800e003c0449015089605c47dd80371df201ec0378077205a) (ReplayFast.packedGroup 6 0x53c1ee4fc589ee23ec2538c649f7b129c75c882111de35e27ddc4a7104139be64e84a71cdd3ede6a0829d1b753ec631485c49f5b01bc03b81f09f4f06243324fa59ece3d8c9a64fa38fe60c6c24f4efb83f64cbc4588efb11b13dfe6c58c9d1efe1ccc71e4ebd8d223af27d0c1852a313e7e03780a69f3b12f424f83dd0516502a419c83311093e6e07d94369f3318a42c4944885db023c38e82ec86c311e41b083f89f2f13641154f9581fa53ba7c6c20107564d2a78ec0f91e393e16145814f07c53e0e2f5862e9d27039426c8e929eff0314735964f1ef322b443c4f73851650327b6d42b001e509a7aec79707c1184670186109eb303746f88c8d085e03148844f51888e10bc6104f4d830e19927a4cc0b1e87111c8844f3f897e50b279cc445088e2ffa79bc4cd099e32fa798d67d04653cb62238c0e9e5305bc0ea4f25853a10ac93b4f21987605dc5fa4f1d81e600aa78ccc211bf205b46654f1587be0f8402882948e5b156c3964611862e12f49b4837928ca0d2413480b300f2320c13f828b0c224d2c35a8f0f875600aa783c4bd26964d741d686c49e032d8c7084efb86ca0fcc1124ef9837e0f9277ac2ab01f20dda779c391071e33ea777c3751dc20de276cd31d1db20872775d35d2ac2127a773c389071e353a761c4cd1d853b8e0b4829b07f93b8603c949a9db3012c06d4ed7843a4c7402594269da73694692838722b63b366928da51bca58f4765c29d070e47ba763c0b928564d5a761c4cb1b393af6072822a9d7332544108e329d6b255444743cd897a0f32758d33109ed3ab602793a69d570e441c48d089d53424c8f78e9f80e60ad21b3c47906cd0f361a483cd093d3a6e0ac821e92831a044a04e5f8e66397a74cc8191b913a4e347822a9d1f133c1154e8b81ca05ac1124e8789ce127a73fce531cf7206470d4b63897e2d8a73bc1771ce71a3c1144e6f904238f2735c67d2cbd398e1c88389071e350c6de8d8b04fe0c5c9934e5f81920cd272dc3350ace23844574e578eaa1d643624e05897e4c72701c4bd051a366618b83489b1f0324b394d7f8eae1d6c3624d7b89b24f226bbc2d7253135d601e93dc82af1a040ab43ff8a860ffa4b3c05f12cd314637b8c508edb017c3b64d6f8cd658420bec04102f9100612084009adb01846b64d678b12576a6abc2512d05355612f967e9aa71a3cb464d478062359a67fc4bf2bc131ce25595c298c700bc8e04be7897a577a5f2c03d23b92df616c8b7c87a70b7c1e94be180be48ea4afc03f12bd2f360329540874f09941d3496f895e25ba411c4b310452ea603a8cf4973b01b49824b9b8dd65a2a5bcc54f29112da601f90f096cb12c4b074b638d0256925a9c5eb27692d4603f955e953f0b34a8f48bd8972086a332c69711790f463738664824b0f440924a6980aa563a531c0812779297e02a943c93f3138cb3249f5ac3e0cc24b7c67b2d1125a633d94ed2d1125869cf950b068d250e10e968101b5250698e821d0166051a0abc1bf0dce0a5c0ab821e926313040a9879507c12496154943491f712941c784f691df19dcb2f48218cf6208245ec4e901fe08da45cc19b2a692186962822890bb12041a4484d84564ff408e48498d1e05b4114484389ca5392420c18709ce1052417d33316ad209e249848304fe0d22411c67d041d2086063820e8efb185c70143eb89960e0418884f708fe0fac1b24665809a0d1414c43ff806a1b3437a83ff013220f441d937b27aa148c302835087ff1bd401a86cd0c3e184ca94852287fb0ffc23983fc857b0af4119447d88fa11ec492453988e211bc4924125824a1dd228fc05f2ad51256038812303b60692247c20104061252200c239048a2dba0dcc6cd0a9a25ca0d0c223194505c622f8302800f068400381b900ea4f0c0484083814a029c0f6830480f710649c2400780f6020c0038e73034205c40fe87691d0e4f0c06e8e67005a013419185730aea39ac4968e8f1cb6223c1ae810d0801068603d800703fe20840d080832a16147c41741a1837220840d08171000e126424782af27861994048807300de0dcc413877d0a723f323bec07100e6208c7d88eb91ee63d0c37b877c904f01bc0ff8b6316ae3b72411c07100e6208c6318f5d06b22e92411c6f503fe2d5c2a189f91f5a1df479f4821834201ec0b88fd51d0e40a40dc93c30cca3dfc0488ec300e601bc0388fb71dea3d24381877d8162088c99141c980da0722351c06d12dd1a7602086d927a519969e180c08cb7007c9fd441384ae092c5f0436f847e2f920e4c70329d101ee03d81a18ed2001a096c6d92b3d03ae0758b5302662da2075c139026a2d2a061c8f5108a026a03dc08502e2001c24c81fd091e01ec075950b0d4604b42a5855116a2401c9e1800f005a012c026869d1e323e5c80c857506f21b3c775805b02160d745b381a10126030c41e883b1f5a4e744308717277a4e1413d93bb0b960fa4097817b1e7d06860d581af108104b6075807b000e542c351817120224f0c2a7903d0a8a40a401a8499091e003c025865b104e3c9482885751dea0de402d812d0126030c41d8fb710c21c5c9de93852776172c1f494ab1e9104b60d581af03423d22075c171025a3f541b78fb7039240a433284130e0603aa332d3c300f51256133804d0055072603d836f025a3edc7ea817100be)) (q (ReplayFast.packedGroup 6 0x9f444988f3269e1e54021804f212647f4a0386352401399e0998e1088db14843a2904d074e06f42288c8308da1482641cde51a4a36947668ed31d96039415a8ccf030b0614a9146118c22496493d90c88c2342c416982df248511b618b8fbc85bb04cc10641bda09a14843f782dd08da18440de8c83269a3e947b48e6705c23ce46924c8385ba11b430881bd209a320c7f091fb07223fd45ff4c839a4a30948328de4837b0c5c0de875780de01cc1b94611a09a0e9c5788af50a420b743f7846d0e8a1844a328c830ead2f1e3b0949b06e511b616e904d091613a4272846d1d523f848fd8391178d3aa68268d25184a37947548cce88db0b74272848b209a148425e83a706f634946f28c7f08da0f7c70580c7086644241a287fe88db386c6f2878f08661e9c8fd921b0f6e1c1c38a9213059a47c20c5c18b2c010b768268eab08da0b748fd83a71e710f3e24983cf069111b68268eab23f611b4701cf391a4a1124612446da09a3aac8fd8e0309ce132429083a706f634946d28e1b199e31fc0728ebd1102221442d8859116a382c41080c708da3bea701ce03074e3f82701ceab1a4a36946f28e031d953aae7558d25070e36929c0c7452b690f363f784bd079a0d2432983d710094d3e25e8e270ffe0f5ca0850b1a14a0b1c858504da09a4dfc290534b826657b2826c0ad0a4212343a28fbd897a3ef43ff4feb897a1e4c3a387fe9fab1d143b54ea9811605ac21891c31fd64252290cfd5209a3aa427085208caf195c9a4c0d301794cc62598820a6471d741bb5275a4ea220a98ccf9b2a453e7625993489d533f54290904d1f3a137c056845b08b24b1490b838726320a6c7ee8ea8a6333e740568459209a137c96293191d96485a98cc80b1bfd1cb6aff872d0d89148670d880b1f3906f625e81bd0a414c163d28df8a58b202c6a145218a42028a94cc3a908294a56046862703ad49d643681d6a09b41347ce880b1cfd48ee1c3829d216125e64bc87f8a42f202c6de5207a19a1fdc86551dd81b20d1a8e0c23300ee4cca8c9c4bd02aa035410b5151814606f40228216a1e347bc8ad8363240d3f667b18e7905c63a227d1c64b0c9e16027b1ce751f8e0b9c7eb4ec79f8e3ea41678e74817302e4a15834c97cf0a74219927696b71ee48aa42dd97ce12f427c8da515ea34941c38f6723f63d8c70183a9093e0b7420c8715057201e4b31915b01ca333a16ed1fb1c060ea403e82b90e16480c16e82e723c2424c1458b5b1fd5380e14d82b71d521c2c173920297cf12f427c8da515e22bd4701827f06060c147638de50752105c20a8be707ba1c1c7ec80710ee21b74022802b0d8a080c7d14ec7897a13e46d28e0304fe0c141818ec7184a10d48fd91f106b20d6c8ae92170ec601bc498901580860292763c4bd09f23694701827f060a0c0c57a80a1013e43c46678ec701ca456c8ac915d06b60fb48b391510ec63f6480a50f195e22bd44134e03897a13e457a8d25070e3b2c7b391fb1ec647bc6f282cf0752105484980711fd60604701506981ca4562437c85910dd419604584312129418638387b6a0bb0044080505990464c7c08b41d38966074c9a44feb897a01c47f580a2a0ab061c82a8840904f1a5c11988272665415620c8715057201e41174feb85163faa0d2c0710349411621a8c249f3b3f5470c904508b611642268c3f1a82022c82a84e11f3941567ea904d1c3141460218346a09b12f427f4f9d9b763edc1c38ea88183001c0608f078e5e320a701c4bd093e3e740a7940a90d7244443547579c061d5c3ad8d7f0fe23c1a822cfd5015a3862820c4e3265540f689690c7020645e281cc3171cdd380e3a18e02a06b02ac8494e6f89d239ba818c607269d40b60b48236a053221407288b506c940964098e52a03f05ac1fd501982d208ca80ad40b06914046046862703b13a6e3408e9aa01b1a449e3500780fa53fa7fecc71270a0ad403e85f89ff3022c0468d2e9feb3f8469780ab011a42527f7c8191b753f564098fd48d3f031c34f4feb808a0f727f0cfe1088610b468e4fe1984210ac5ff4fdd8116023c6144e8b987e36ec6748e8b1bf93f661d5812307b93ede7db8dfc9fa322b4442465b894a196a7e6c31709821d144028fbd87ae0d2277dc117059e0d92737c75d2721398e24583ab0e773e6c9994739a9da082234fc73b0d3e1ce254cc69314c528763d1874b101124c613f834a874f204c1d3482782fe3e6a32dc3dd093e09bc18783308c8f0c7c39643a7874e052c40c8c6b1ca5190650e964e84574cbc0728efb0c8208aa2c3d35302cd161614283dc874f20642c28fd108a20e9c7318c9d1b1603141c780dd220d16163f78e52874f3f441d483e910320ed47e6865b1faa13044988c9d1b7a362c7248e3d03f2129c7de84cd018a0c4433b896910e621e443b84450fca1f64456891306620cd413786d307ba04ac2d085a70c8e16142c3804111b20e9cab7465b90323f347e883a9097a3f543f787450ffe209c3c787930cb63cdc64e8e6f1a86129c42d844515313f5640c8e529cc74d34003872f1cc63d8a32dc1ff030e2104273849f08321c5418d865b05713f466ff881909963f4464e8d8b1c7a10bc253838f12d13f462658e53193a39bc3a2842f094e216c4728e6309ed3f361c48eab1dce36ec413c4c104fe1d14a0888271f93) (q (ReplayFast.packedGroup 6 0x382c4b7887910b23ae29f8d3ad06f64fbe0de80dca7cf006400780daa7c3009400b80d69f930a147e453dd8d221374114534f89821e5433f880498b7137462d4f519ea24d3a73fc4bf1cfd4ed602383dc9cff052c73f96329c4b4ed4313861f1c494ed661b861b18514eb66419045896a568c1154f519ea241129c8c42d11f54e2e06e85ed22114d3e7a88de4a64712d4a0052c5ac5e08aa8a8ce950fee3a32832c4cb09ed416607f93229ff330941c78c0a9fc33bcc7ca8d689fbb05bc0b58ce49f7b038c1bb4197832e58027cac38d1a493de6135826906e914867ca85209eb3156c09d4f49abe60fda7a1c2ad06ed3ae6b308e069cf71ebc4044bc78fe6522a0c8c197032200aa290c3772cf20ac40154231978e0de2115c1bd04621484115844f08a239ea745c06f014939ee81a8fdd1ff22ffa115c22b037a08c42908ecb01ba17b48834979818a441a2f6d3dd18ca031c6bc422b845612d4641422b990608ac0de82310a42116c22c8e8b09c625e473d864b23824ccc07185ed01923ae471d45ed856a17b4838910522a23edc82c938a9cf708747a18e7b1fc13d0e2f680ab20e13a2e118845908b606f42908f4312f23e940648311269e3ae47a44e7b90163ef2115c22b190739ec9c8422b817e509411545ed88ce4b147bc422b837a08c429084211e86320ca0f8f37275a129447d88e3265e17b4745831104564ed2641c231074e11746414f43837a08c4290845b08b23e944bc846706223d0c2588f5920c91486290845906d1390630f8e40a7bf04cc87e53dd818a50ca73dc80b1cf5161625f81550b091cee34b93530e754f4699788b1044a0d940b493cf8536105279fc7951e7d4f3637383dea793220c9e1c86d03a939fe13293e107b917b665f8dbd181e40346ce426587ba1bac1f04231837a02b41328e7f1c4e1cbc1188e1b1b7a362c1d384cd1882111c47d88e51152593c0648e3c846339fc40980ad1b4a06f46b48af115ea0994b06878f1c4e1b8c39786830fde0da425f81fd2cee382c0648e572786333c34b8c6b06f64db4b408943028a509c00c80b70462503c33385ed0b014f0e18884db01ca3af444088851152216445a8333022e0d941378085058a0a6c69287210611398e34b8e62a74712fc0aa83e3009a085a73fc0ad1cfe02b440593909fdf241c48885650c8a1672743c3a91d0d3b9e7f78ebc86d33b9c1b48da4a723409470c50299cbe382a7fac12b18d53fbe443847e9f8b032439983329ef3022c6a045638c3a14642ce86450ac53d660728ff50456399c42a808b022d3d0e7fa8ce91ca6350475e80e51e853d266748e8b1f6e40a27a1c08b07493ae64058e3c88cf4e8c61f43a5a7fa045a132c1bd04ca02b463f83a717d6319406e8c8d01923d0a1b4c389070635a2132c3a5015a0da42608265121a1ffc3978eb908cd0e9605681bd01ba0e9275cc4af018a0e0c1888eb91e5b3de419a436986d24e42754c077033d23be18883308cb7138c9af4265815a09942eccc7f10263272233c1bd01ba35a46bc83a7018e3d221d2c1bd1b4a353c1d380c51e5a4422132c3690f2a13043f780ad037a0ed47548fef018a0e0c2ec8467278613347ac83a904ca3f147b4910922ba0e94472943b09ce22a4025865a84cb4f0c06284af03f24f244778265088e31029e4c447186d4f0e06284af03f2309470d8e1104ca0b72233cea9070612bc07180e508ce13349de93f11eb312bc7a889691eb14ef64098cea88cf30942338e11199e187c16e86972a4621dc999816910da139c0ea84351bc9176606284af0f2a07e41da83a71c363844477887304ca246407180e5199e1a5c9a196672a46379470a81690f4e160c302868d0bb13fbe0de8d691eff204c6c54ea99b4a0fae4098dbc874b44248ae942b001e50ea1b4c0ad037a4eb47f78ea91cfe031425781f9076a4f0c132c4db0fda0c441c1887310f2216c99288b111b2216445688e506d20d941328117066a0cc43a7874d00be0b14369803304f6222c99d82a5074a0fac579893c9d5302b40de8fef1d52394c7bf8e1a9d5302b40de93ad1fde03949de80e30d2e4ccc27383831d524f0e73593a590263862754c4af274a216c4728ea928314ef66678ce9276b203c6754fef9fde36929d6cd691b12203c6c553a5874e507a72fc4b116ca510472f52c5a746022c96253a3901631029d0c7130f6d4e4664d938b901632729a7c4d309b637fa93dc697268508ae997822b1d7a37fa75cc4af11de3ae2858c7a90b0618140bb85d8a0cb202c675504d9ef20cc24bccd891016362a43ec87d12f13fd626c84db19d53f866c480c519353ef664e80c51b153e9690b8dba8b83192c2e04f398cbe19442e04efb90e6136c9978ebc9da721e40628ecd862222b41984e67a58a3502290c52107060e1c67d45219a120e346a741bd8a421d1471385210e8a148473385210e8a06f429087930f1e09fc25e893106925044135831b002e010cb3a8721060e4fcc3b54ea99ea23b0c27b4e67897a1ffa430c7a90b0611b6347886088cf30947338c7e85bb19dc16e43cda856003ca0641bd9d5211b40de904d0a421fbc1e6872f000e55421e6cea9062e11b40de904d0a420f3427284669d9731ac1ec960c9d5314843a28521097a1ffc8268eab037a11b4902852106460ed41ec83d7233647841a5803d0da6) (ReplayFast.packedGroup 6 0x12fc0fe935d1e1e127a5e2c35d06b247d25d1c6170c422f125cbcba3172e3d746794ba39a92340c1c68ba299470d741ac9290970b33bc5c24b7b86c64af25bbc6b30d4e1e5a5b9cb73194e0e241c88ca296e72ddc5bd838516e5329e65e8387194d5b06950928306b64b623bec6210ef948ee26995d89ebb0dfc1c18b8a9c6b19bc336866b1c6930d6a0a8c35048a09745bd4c098c16302261acb4d04962d5232ec65d0b012e4e047923a84cb0f843b882651eb92e1e30b8c34970b2e145c9838b170d33be1c78389072233bab5fc6870ba92e161c0838517092e5e1c3837f172d04de274813686bf13640fd835ead7b1a3c0bb822cad771afc356879cad7313442678ceaad6f108427e56b58a7617f2b59c67f278a20023b0c2b30ec20ddaab6c7892ad9407e80f839f2b6a233a1fbc4d72b850d7e99788cd11b208941af83f6ad630e7cada56af848e3312b31d44529ea085ab03d6070785161e0fe8586abfb12e4afe4f21829a087a78ccf211e31161e3418586abb71354aed55518dd61e629d9d3b32aa2377a9d9c7852cc5359e3408d66881b4ecc20656ad813222349e956ab8d02087282ec06f20ba02927eec09f28553aa6b4f8ea89e433f747904ff99ff2347468a84231a495aa606a8149042d5a9e505825315e15a9688390930206456ab51d571052e1b9c3ff56a183c208ca0d2cf8303495a7e010801b02015a6663a82531b915a5eaa496270ff944be88f907505a644bab4ad2570fc24962b49cc9b04a638623bcc77907654fbe26a93ee81fb03f41bb56918cfe4df2abac4ab2ae95806635813f2c0259a2b47c2711a4955d633b957486cf0a7421983672bb13a7e15a8e9f00fa07bab46c7a71a395a2e0fc81fb18995a262549314a87b0604a1e5683ad06094c1238c4cad0731fc11d8ccea0331a5c80c4f318d2a3cc2b3fc77f0ff959ce072884c823b215408e4ebd89b63af2a72c13129c9598e3c18dd8ac735524b1387feac6302fc9b6562584e24782b0fd109288a478ab08c39f2ad9583e25184a51ab15806b408f1c8ccb066c332536ba6d65692af9c681027557869f3901486ab0d541fb41859f36061401547778e261ddaaefc1352bd9570eae1900cabb7220c468901eab87220c46887a7203d570626a84dd1bfd56d618884a9105156be25c9424a03f0e7c213901eab4b12b43fc559f884e0f1aac9c0110042058aac7c4c728495636262849eab0f0aa422b8840ab030a0c1a5556f827246a2a01c0bf280555b62558fe1283155ae011801d02014f3e23c839d279e0d92ab0c575241d557e21383faaaa31e24723554d89a65632794c6131e51551625581f91182232446c93250c7631caaa1c131095607e4a9a83c30c7651f2aa0d36f18e554d6255813127f631caa95c04b02b91dee3bd858f076554a63a28eb90ffd5226a9494891b9154a621d84291bc954861d88416aa3f0e7c1e25519818e442273dc2a909ca4da24c0c4d71cf61ebc0b78980a60b1e9c982550f8042004c06c54fd80420362a77c42707850f263bf83c89cf71a3473d54eb8af21daaa74c7ef0cfe1624314857b0be9539609a8c94a9bb21d4a0c54d78502028418654cf84ce09a41824fe182723f82a65c04301b14d862719360a98b138caf254bf899613446ff54bd82da075245fd639117d52ae02682989dc719947719058a94f19fc40054a3a6de0822a4ac8131bc1524e26f95fc8f031e043c386a4a9231e241e3548b8e121b12a44c42f1b89520e21d84f6a9031204999547f8ee259b43db547d918a22faa3ac4bb09f951ce1db8330a8935124421545381c60dcaa24c49312494f0e9e18876a75b1de49d654418096543aa1ec3af124950ee22980ac905b202c6f04137919a2364187866501fe05a41b9829b07ed04be0978137105911fe192847ea8531b9ca14543785620dcaa19c04d285b1b8414b5429808e0a5a0e9c13103a5508609c964aa83f230c1e25419895619dc09c820ca81f01140ae4e7789aa39daa04c6a70f31500e187834c836701540d953fb90ee23141e153f1808a006c0ae53ef82ee1a3c1fd95f304514eb600983b2a7171b743cc4ff99ff2371421b8de49ff310942158dc89fc34dbc1e34f838026006c051487d8cfa12cc43e88229d730d341a483a7809a55c2115c023002a03620dec1bd275a13041d3868304563ae427283a90fde07f424f831d12852f1e02880e08bdb013402583dc874f08ac9d695cd1d7206f406e85ed074e113c7f09106874f06f411593ad1d720e9c2f680dd121a573427283a92716380c49282a9220e105c7fc84f11c22187c7c1910e874f08ac9d695cd074e06f475c845127e22bc457a84e50752130406e938b1d461f8c5e387d90f9a444488a93ef222d3ae611582351d714fbe3839674a08b3dfc9828dfe9eff1e9c3d48e4e9d733ae482293ad27de4db40de85ed220e3fe47bf8d69199e31fc6f28e1b1c1640349fad48d12dd4fc66b480c518fd4fbe75c90451ea24eb49f78c6b02562d8c0de93f11d9647ea9f8cff927e23dfe1c78f7ea7e33d446678de51c3638449f8900d0c3e4f229f8cccf184a05ac6f252c5a2221f848874eb9a75a06f41bd93f1258a0e9c6b48c7f018a3ae422e9109037a35a406293f50fb244529fac1bd1ad203146f28e1b0f4e445c9d6878f0f6e1c1c3f191109d7306f46b480c51a4a)))) (q (q (ReplayFast.packedGroup 6 0x4c6a465cfc7296e3cec3e88fe90fce3f4ca8685eb1f9e5be43dc41c985f60bfc3f788eb03923f5c7e387dd1fc61bac3e88fe90fce3f4c9ed8fcb11961b342c985230b7200fc78941c9928e23ac17d82f105fe0afc24884972e263fdc7dc8da9205601b40e487a328f224ec1f7809d082e40fc7a5889f03c623fc9fc85cb092a3c9c7fb8489092213e47c084ef038630720e4c2ff05e20afc17d89472e2623ac6d4902b26ca07247dc536585fe416c6d4902b05e23ee415f87f106b6414ca3d83e926c95c663f987f104ce143c37686c49b530bfc1788fb905f61fcc24d8663093a196424886510cbe099c288972520265c6482d87772a1a1bac141903f0b7e415c2ca946b00763b14a2e83731dee0d646d4571985fe0bc417d85111fee1fcc3f88491092e099c3d184172e321b1437587c720ad5cae1ac857f1ded5c667dc83ef093612443879718ae4b14447dc8ff70fe6126c33187f1093a19642488651092e099c37687770d8a416c20b870f07de5c661ba905306b6365ab89c7f30cc6127432c865104ce5c4c28887290dda1ddcb8c4729ae4a3eac3948fecae4b14443f986630fe2127432c865104ce5c943bb86c50e1e5cac3e89020ae57539cb94c7d120d95c9e82f94e7202d5c9637386eb2e4a1bdc3ee8fc0ae4b25c43ee9062ae275c4c3f18ff11f5615e40338ee8ae471bd437b8fb2ae433eacb8fc7d11f855c66b8c971d8fce1f3c8025719ae323fcc80293db0f864002b8cc7dd2e325c6e3e8904aae334f6c3e8906eae275c4c7f8903329ce1f743f39009206e4f6c8135713ae261f8c7ff57138dea539c38f86cb2e26515c7d75713a8ae5c4ab8bc2af1ff55c561579042ae273eac7e087e727b63ed2b88d7111de23b943638efcae234f5499d8a9f1f7e52847d9570fa056404c2a28e88ae1b1b34365901cae171c0c1608bcd267b4cf434e54df80e60bd4053513fa9be0e5289ec32b27a544ee89d85430a8e44f289dd13b0a9a44fab84c073008e0bc40535707a7a6537c1cd57058972085ab81c7050e220c1ab80ca630ad604eab7fc25310415bf61198b56a79305ac9e3842727915beea608a9d29ea13949c484690831521e01a86d10a4509f601e86d704f930060db948697f31dfc2c98bf902c21e2c10a880518015ab619582d72d590e9e1eb83a6a8c700d417386f528c654722e4c071008a1722b7cc3e92909225e036835b28da225c1ca54e3805e0b2ca7156f780be0b2c04b53f98e064fe253cc561007629e4a5652cd808256f2869d2d3259a153c86954dda9ba13da868d0d10a82434ab7ac54524cd5aae25c96aaade73e7c2c05373a6e61492b78d2f10fee4bb2b77c20b2ddb248434d56eb89761ffab74c66b0d0e57b4a7d869a9e63138c79856e798e6523442456e590222dc2b71c4ab04195af626e822c8e5b1cb42a8854b2555419e15b82b50d4e419a149c2910526003c353949aa1631a3c85843ff80c20ffab52c2432d4958ee26a96bca87b115ca1e4d57897250c23afc4ab1aad191e3af8646890f1264003872f090e0d329ffc04127fd27d625489f492d312bc4b4518f80fe58ea8bcc4d71b2927168bc89ed04a227128bcc23f048a2702604c6251811328e5bd9173231e0d6c8bc4b7b99462dec93c4b1d895e083a580cb1d160618045804b1d8c12185458e551b84d2546a1d5c14107555b86344868b0d0e339ab6ec6890d162e0ab68d203212615448fe56a5899e21227cbc0e51f2d4af634985f48cbb195432e50f78e2e1b12841d6a5257a41f408890f4a07b40f4b6e9083022243da396d2af0a8a4ad218dc6c506361cb2864d6cf218b436cb6890e2a1874324861854321895b7e353853eadbb041c0859076adb70e0c6b543df891612041ef40218042004c06d56d384ce5b4a7b9c4bd06923dcc1a64fd98d0620127b1cfd91ec53a6e25f8e9aadb309444c556d7a126480c16991ee9d0f07fc74356d58e8a4d3a7eccfd905c20b947fb56c78a2a1afc35a87b70be53e161ad96c69d6b3ad439a43cf897a0a2c7c283cf07b95b3eb6792eb0a8a4be2b69c26b06915b462a190dead9f152c2a892e0ad9b204470456cb8dce1d221d5c58f07555b26341936d0166250ab63c6fd116d476e6408e0d018e2f0a5b0c16f0f52476a5a6c6710cda19ac6444401900610044018b4d04a22d82200c401047e2d2a66fc60b0c2e337ab62cb83048a2d7ab61c4d91b3d0f3e25e83cea67f12bc1c58968a5bf182c30b8e448d731aac35c4da19b4242e416090a89b430b5c16592468827099c2094c45818e3112691c52b002a1b12682cd0513360e044ca4d05871e0e245304c8f8d5e1af43a44bef8dce4cfa1d5c3ab25bd2eee33786710cda323a008c011001e04022d5c5b10b552e965f78ba507220e1c6d04ba597760e145d24bef971a34141c48d22882709a4181436f88260dbc2098bef04a2311a209c25d08250dbe122836eacb71b942934ead8dca3ab295ec10b020e41c25c3c625170d4a6603a8047014d47d643f82289ebb03240628c48970f182c5c34f0f808e3e7a6aac14f02823e6a5b5cb6b1aaa0b1c16f90b89aab42a4169924696d749ac87182c525192d566aa850316d609445aa4e0f8c16185c7074d03875605040944cf380ee01e494c4cefacb2596c12b824b16c132f616191e0972f162409d856b0be92e165c28b96994f) (q (ReplayFast.packedGroup 6 0x1c145f04da38fe61fc458586c497c3515c7ff4b0b8fde1c06585880b161917c63f987f104ce14442f88ff70dc2522a2f8cfab053e072473c85f1200a1c0428882bf0aa2368c3878fff2a3a251c99d8be10aea3ba26d1c7f30fe2099c36282871b4517c63f885f10e261ed26d1c7f10fde1f0caa890009b3715849ec4d958b6a1e5a5bcc5731d21178e2a885e295c7017c28887f30fe2099cb8c86c50dd62de457187bf0bce1fc432c865f0f6e17da5bccd950fe23d2c82d901320ae06ec3df80350132179c41e903f26f62de26cac7f11b2a416c80987bf0a9e179c81f4d958fe2154c2a89021201e35762f387be9a93152c2a8900895c316dc793429f83920c2c390829e913b366c3d28d9e853f099c24b8491082a072418586e1053e1fcc3f897190d8a196432f85110bfa125c2488415113a2b545708b039d2e40ec2a2902095c32a6c1f783f51e792b567388fb30a8a3eba54dcae10f4a2b5244ec6590cbe14442fe8497092210545688b03161a1ebc8028fc307da3d5a24ac4951d0a409c2a2900e892b125473e8549201112562a0854f1d010a7e3f8906083930afc3f88491092e0bc417d81c9053e227420a8a9b2742125424b8491082a196432f85f50f7130067f985471fe112560238489092e543460086ed0d524f6c2db83e10532543460085b727b65c8c24b8491082a126c24487b90b963524b8b872f092935263ee8fc11e5e512c7aa4cef9f563ffc4b6946c98035c8c24b8491082a30042a18f411f5e3fb43f887ef0fba1edc3dc901d0d4e172c3cb944b0b723c6a600d723092e124420a87f10fde3fc47d98f450f72172ca258f1f0fba1edc81b86a70b721e5a571c7dd20dd08f6677968317022efc11e8b6e95370bec14f88cb8fc61f24802489d808e2e5417d889d29b60a7c465889d05f6536cb8e829e913b0bc417d81c9053e011c44e8b95092e124420b849b0912235c3768a9b1fe23f3c7d9903b07de0abca5a84f91eea40bc1a68ebb09de0cb46ae4a9b8a8e232eb8d8ff2913b227446b971911963f3c2a38fd291af235c2a18547201d235e813854d2011232e353870d1196126c24883750912150c2a38fb51fe6411c807835b055e52d4b8a84f91efa0d3476084ef065a3522465cf131fe122760238b94892b52d41a6429f83920bec17882ff057e3fdc7dc8fd7053e40ac0368703092a232c1f483ef20b62274386905328da227c47f95990f7122763f89719113a1efa465cfd71fee122424887ef119613e47c084ef1bce202c6f448cb9f7240ac023849b0922125c20b88cb0f661c341ba90531fae0d6c7fb8489092213e47c084ef1b46183c5ca903e91971fc4b8c87b5113b404c2f58541207d125617f82f11f720a7c81582fb1fee0afc2488497082a3d2c49783ed113a235c7eb8ff70fe2122424887ef09f23e042778c011bce0ed43c2955120ad0a7e17f8fd705e23ee417d8495053e3ee47fb8f4b07da125c248841509362a6c2bf837511952a6e7dc8ff71e960fb424b8491082a126c571449585fe0bc47dc82fb1fee126c248849729b6416c20b83ef092a2a6c571c37311973f5c7fb84890922232a54dc49505fe0bc47dc82fb1fee536c82d83ef092e124420b8fd7093612242bf8375119713e47c084ef1b29125617f8fd705e23ee414fc35b1195072617f849503920a7c81541c9892a0bfc0e482f12a963ee214fc49505fe0afc0e4933b05f63fdc1788fb91fae2a6c7a587f10aea3bdc1ac8065179a0a7c04e86ef07d24c6c82d4a9b80d224bc1f6946d20560a7c465d72b20a512560e493d526760bec17882bf0922125c4658495082a2a6c37b8a9f15c63b6c034959728da3ba47ff8ff30b2215fc7f84edb8fe2196432f8f3d1db63bfc7ab85751e8a17d403687bf28da1c347a94eff9e8e0fbca3c936495c72a7c37b8ae31e7a3b6c77f8f5707de52149b2c2a11e8a0d6c2bf8f529dff54349898f4495c71bdcacb944d200a54349898ff0953712541788659092220beb7e8f5e892b0afc17882fb0392232cb89894926f620bc37786f7092a5c8a417c2bf05e20bec0e488cb26761fc44178a9b153e0a941f48ae31dfe1c4c98dc5f10f7d3bfe9ea82bf267651b415283e91dfe1fc498d87bf0e1a4c4c819531b8b9617ac29b8f138fce409a77fc7f11ffe1c343df85cb0be214dc7f84ae3857e072499d946d05f62b8c7748fff0afe552c7f84ae3857e072499d946d27aa027477f906d0afe4c4c81d4a9b905e0bc40e493d5153614d47d94a9b85e20bec7d594db2e3d125624b849105e20beca6d84170a22011c3f987f10ca2197c13397190d8a3ebc37582871f822da4786849503b6048c2f49552905f20bca6d82f105f60afc0e488cb008e099c4b680710912124427c8a9b09de02942488b5715c6209a417c2f105f620bc4b6971f00da365e3e8903a95373dd40368f5e92db3fc40368faa905f0bc417d8a9b105e124424b8417127625b449d8d971b5240126cbc93b07de1f9c825482f95360afc17882fb0392232c99d882f153e3bfc1f78ee8905f1964248882f1ebd2a6e17882fb057e0724465933b15365c8454f8eff0fa23ba254dc49709220bc417d841709363c4c54d8d969e270afc17882fb0392232c7898fc306b615fc8364f13892e124417882fb082e24ec6d4c7d10f9e3fca465d33b11963ea249dc5e903c6) (ReplayFast.packedGroup 6 0x544438b918f0aea414c7dc837d1dee0b3c1f783631a01030e7fb807b0fe2196424887ef092e3d2c0dd809b1f72105416783ed17f63484061905b0f8e1e9482b8d1b0dd651a43cb40c38fe21c4c6ae409ba9823c2c531407b8936124424b81c9053e0bcc177809b01861c5c531971903960a1c744854f00f640fa143ca630e2e126c24884970aa2153403d8e848397298c38b849b0922125c73e90130aa6403c03dd38d2776179c03d40c381360f4414f82f303923a0481585530aa2409c299900881370f4414f82ef05e6030c7f8902b01360a1c144409b839616cc14f82f307a2030c81582ef1fe214d415f86ff2066026ca7346ff8fe61fc49f98fcf1fe2122424884fb1541072e06183d11f9e072c29a42898fe21fbc3ee9551206d030e29a829f05de0bcc13386cb0dd60a2406143db80ba06ec2f14289851227847eb4289851204547c387dd1ed5030e133829f0d961bac17782f301863f5c144cfc70fba3f8a061c267053e1b2c143828905061bac38b85b30dfe14d417782f3057e030c1ed82bf053e0bcc177853504ce1b2c37586ff0b661c5c144828701861964248881fadfa3e021edc81f1e7a01741ed94e70ae63ffa40fc7dd1eaa207ca30894d29ce15cc83540c38ca2197c9dd85bf11ee00d47fb9057207e2254061946a91ef33bc80087db1fe522560d5942f17c116ce37f83d1053e0bbc179826720123fb480986cb0dd616ca37fc3d1053e0bbc17982670dda5c6436587151fe2365c81541cb822a3dd204dc94d28c2026c0e58f748d971fcc3f8851121ed16ce3ee901c87a30f4429ac1c9053e0bcc74482ef0fc639e2299c29f05de122424b85350d510f46298829f05de0bcc0e48489092e0f4429985492e1e1aa481f85358b6a16dc1f08a5e8a670a7c17983d100c214c429985b31202211429a802f2b2a3b122d9c5332e321bbca4f4533853e0bcc1e880610a62404c01a85330a6b0a7c1798fd705de3fdc4f085b28a67018441d93d50a66416c37f85348a67018422585cb0a650f4614f83d12e321c5436587dd0fce1f448258b7720dd1b2e14f83d12e321c5417788f720090f462a586f500c20a7c17782bf0faa0f447e38fed20021b2c142827f2a3a0f6e01a894d28c2025c088810b1d66509c77443d18faa0a7c15f83d107fe0f6c824889503763d543e8906f0bd6112a44ac54b00c2518a1edc061053e0afc3f887ef0dd61b2c1ed88950bc620f49bd87970b263bfa44ac3ff038e06ec7918f0316a61f4479946cb8fe21fbcaa843d18faa40741e881ab03a2071c0dd900f1e363d042dc889487a31f5480e8fcb0a961bd403082bf0a6a240447f8845129a0264631897100623adc80b8f1b07b60f42225c7f10e2a1ed214fc29f0d96112c57087d51f813d5e02894f68bf71fc4568444b8392112c36585fb0faa3a52568c7130bce1ed22fdcae1053d112e365844b15a2152c02f85fa9dff1b342a8948e9db71f6c8134ad18d960a7c17e8ae115a20154b8c94c70ed615cc3868ec1a06e1f0c81d4ad1853e2b84225933b128e1b2c37b82bf15a21544a8e4ad18faa4072225c05f0d960afc22585510a964e7c7e5900928da2b426f3c7c320d936a68048ad18ae6406a52fca5f1513015424d848915a1112e14f87f10fde2a2414f86cb273e2c2c225894d28c2379c01a8da92dee04547c34de780be0afc14f86cb273e2c2c4a3946d153e406c776857f2a9640226d4c7d50d95112eb8682bf08952c2e57087d51fc52b863f887ef151101de03b93a895130f5caa846cb95c20a7c17e81c91d123ee47eb82bf0007017c365902b0ae615d48298ef70dfa51b4085889f1512518400146cba8ae019c365905295c30a7c17e81c91d123ee402f8fd7057e4e7c809970f006a153c81f857320a60d6ca36889b113e2144a3085751dee042c99a81ab01e23d2c03f85e91f0252940e08f2681e303c47c04ad1ab2a531c1a649e1822a3e02365c5791ded17c6a6d970e8bcb02640e58f8086171fc43da87b70b960fa4365429f853e072418545b3a056072415f809701265c3c2a481c70d522b8481f429f8e42099c3708da30b6617c414f81c90fe61fc4b8c86c50bca278424a8ad10f9a40ea568c7f11b5127863f887ef15a21ed43db85eb031e27848134ad19f66124424b841720760fbc56845e58bca151458549e183a2279c40589e08d9754149fc45e5857e1fc47d787030f9a40843da87b70b9617ac1f48495290a17941a845b38d9617c414f81c904ce3a243708da31d02379cb8c85b29bcf39c4381806d1cea0afc24d8491092e1c1c38284171d2e0dd4748809d07de0d6c44f889d11fe56622d9cda31d0239c43f887cd1d2e16cc24a8da98bd61ed22d9c70300da0afc3f887b50b661eda6d1c7f30fe21444a454d958fe6198c24e86590ca2408480485110eed33be3f387dd20912f860e881c71e452dde37687f10fde3652365c7e30be307242f88fed2e321b2c7f88709061523de3f787c31b5240042da8b768d9717c47f69719039239e415f85310d963fdc38387051f8e40143548cef113e23fca4e8ff30b6a1f0480046cb8be23fb40e48e791f56017c15f854b2a025c6437787ef0e3e1b2c8008b770b6a1f847f945f19f5617c47f88be11fee1b340e48e790a8a1c0c02f82bf11ed2f860e48e790be23fc42a28fab057e099c3708fc71b46))) (q (ReplayFast.packedGroup 6 0x18a40d889d68dff002403d86590922107cb7e8f668df31f8c8004409853e03c40048ae10812415c83786f52e1a1a847e086f9128e1c7c1668fe28df31a847e0806d0dea1fc49ea85370b961ed4386906b0d8e3f8a204c29f01e210243ea905a8d431fc438a84070f6d1026204800901e21a843ea86eda0263c9c5b488eb27aa1bb438a93131f711bb63f887b50f6e172c20393f91f711a86078800900f60f441ea81eb0d4e119420380ab0faa3a247dc830b05963f5a204c29f0a62002403d87f10cb2197c807904b15c241243508f2307a21a9c3da84090f6d1a8629887f10cbe19649d58fb50bf723b45b445f19a6234ac3c58d108b67011c1ea81e71f06058a2c0d04905131bac14445179fae3fdc24484910fde13ec27885171a5114d6004807b0cb212447b1841f103d14ce12d869a8a2f34944068d26883f011ca2f429f853e145c20f43d180a256fa14fc0f107a22b8414f451795c21e8c465441f81e20f463e487c120ad0dce3b4800c851301ec3f887ef06da0a22078c0f100f600243f7828f010a0f44385870706e63b1c7f487c115c23f8a1b9c7070e160b2c1708fc31f561f045708fc0851f34cc4058d3081e31da414780f11d190a3e298807b0cc619643b38f0f0b010a2679c879681e339f436886e1001201ec3b38e751d2229e472c943301e254ec74b40f19cfa19443f7865f100e0dcc98b83d70b8e398474a91510b36392a004c07b001203c414486e1273e54ec581828f0f823a5457083738f9a39e2147c0f1273e0dcc144800900f61b84a9d8b030a8a0a3c3e0901c851f03c49cf83730512002403d86e10ece54ec581848909222b8427d828e87a301ecad5437381e24e7c004828900f61b84a9d8b030fe61fc43f782670ece40cc40383730e161b14a2c8769169240dc3fb902e86e703c49cf8009051201ec370953b16063a043b39033100e2b54819849b09220dd47e782cb295d0a3e2a2901b1f963fb440384f105c234a2144c28901e200249cf970e85130024078939f1a923a042a18e7c84c3200c2008c0516b9088e61a941516ba2efc1218b808343140c5aa8b5d177e093c5b740f1801201ec02380f1044650b40d981a12056235c055807300e23d147d9806f1de2198c32c8491092e07b41e88ff0834301ec11181b3008e50b424880f100de1964038823700e602ac130901303423d02130c49109360dcc2a185411fae3bdc7dc903f06b207b4130422380f6088c05541a18922126c1b98faf1dda3f2c7b88359059a0682111c0f100de196400f80090fe6198c3f8826704460a2481586e1051e1b12144c0f100e200247a280731f6601bc778807b0cc61964248849707a23fc40f6828887a308dc21082d107da10545c48ca501ca34043ae8580844703c4248807100e601ec3f784970446151c2a1841f0842105429985170912125c7a383d11e8114ce24484971f6a3ebc1e8c1e907a1145e1f682d11a3e202c690441f8912125c14481ed03d23fb41e8d3db07c10a2600486510cbe235c60086a90a021a82111c0f100de19640388073001201ec331828904460a3e38285808447124424d83730cb208dc77b8fd71f723d2c1ac826108b63e041118b7284c33d2c7dc8491092e09847fb42898922126c078806f00e60dcc00f807b0fe61fc413386c50dc20a347eb935f170903c6023807b014d002600481c901e10026144800b0012404c32c851104ce19443f98663093a1bb43bb905b00f606cc147903f07a21f1482b43d187ae0a7e3e68ff6851f0a24005800920261bb413386590a2219443f98663093a1ddc35485b520ae1f0482d42898012154c14486a90f92196428882670ca21fcc331849d0dda1ddc82585b50faa41ba144c7f1201e0a1c5689020850f1f443e18fed15c240720e5c7c320d503c6004939f1cf9002613387f10fe6144407886c50e1e19643288663093a1ddc36580090aa201ec24d8491039239c474b8e910a7615d41be8e5d06c639d41668d070f4a34320e4c07b253103c6004854d0aa201fe37586e70d9a141c2ba80f100b201fc04080751cca39c47428e8d1d2a397437b85731d221c9c1b181c90bf63a5a0e4c2630ede0fd435288a1054d03c635385750dd61b9c36685070a2e1224328865f0a7e15cc078804700a201341478e851d1a3a5472e8e911cc2171c10f8e592776179c37887270b3615840588e651d2e32246e98b0f00c61dbc09786a481e31a9c29f85750dd61b9c0788e851d2a179c3e18e9681e3144403d849b0cc612241338ba9015202f41a6802b07560a42004c00b00f60024061d2991d11002e13386e11b4500262a785070a2e01ec81f80c315c2415c36a81c900123d2c2fd905b29823ee41fa849b0cb212442b9857520a60df477b823706c632ec1118f80801317ec248849707d2107c53185750ae6172c77b800902123e02004d05304ce1b2c373904f0e4e17ec82d86f91dee01ec54e83531e962b8482b876f001224a442880f080133bdc03d8a9d06a63d2c02e84970012002c077885310ca05ec0d581af1e4e0f54b7d41c98bf6416c57090570ede1b54283807b00fe4eec2f495732a221bbc2ba8fb920a63bdc131805f06c607241f482a71132226c49f88510e4e413c0df8ec50206544a0e4c1e50cb2124499981a28187021403d849b0922125c7fb80c30be201fc9dd85e920b6) (q (ReplayFast.packedGroup 6 0x1fe00080c30ae61c64004807b0922125c7ff82e700fe4eec04d84151ea63efc68c83f115c5030e0008573208e1f9c7ff407f8e265ca2000c0050d921c64004807b0e4e1bc4000807f01862c2c7e58e751f8e3d8c283803503961c7c9bd894d28c20f6c79d82871fa61f6c474876d036a3f8a143c5e91a662934a6d8d2d127e1eac7f441b580f6099c375836d0369072e37887270d92002403d894912ba1c7c62882e71f5652c454e40c380ee3f3a03fc07703923f3a01dc0470e9601ec33186592de5000603d803b253200ec37880050d92002403d849b0922000473e82e50e3e251c99d807f06163eba03fc35b0a3d000601d80050d92002403d8a790186072c72c83a71d2a00049bd894929ce0a1c3e186a11d2d0006004807b16d239841e8807f28d61f0c0008e9712e64de473841cb80121b2453c872f00f60b94a73894926f6521c2c981cb074e2e3408a8f8700122da4782800900f61fbc1ea85f08397002403d849b09120d345cd8ecf16d23a741ea94f48187002438c8f6329ce251c4ad803b0de20014393807b01861d4c1a9835b153a39c2061c07b00120014a73803b171a042c4a3895b0de21c9c06141b58d963c32061c49b09221d4c2ba938d06b62a74772403b800a1d2c364872f00ee00248048a791d7600eca738949128e4dec0618e81290e072c2c9800900f612241d390370fb62da48138f1f03d60f547ab8bf91e8a06d47ba41cb80f612242488ff11eea13e427781151715030e00286c9001201ec67a806f00e65c4201dc07705c60b341728ff11f66072c740400580ee030c804902f1f9e1da481580051d0200ec17182cd1fe23ecc0e5d5070a023b0201dc07b037e3aec3b4902b1f9e1d9481980051d022fbc191800929ce252c45d969b1e1e3bc2002c07b037e3aec3b4902b1f9e00241728111000a539c3b29032800b1b3403d81bf1d7600ec0048949129a4dec423946105a2148c63180970646164c0d5800500ba03347a2820502662f1c78f40c3801201ec3f987f104ce144400581cb2026413c0df86e71d8a1b2c3628fd700763ee4377870f20a60d6c06182cb0222017cad696f6839715cc03d849b0922072c185807b050e3ea416992991ce90a1e03d82cd05ca4a6473841cb850e072c14682d120bd0a36004807b29ce25244a6937b28c20b44146803500763a345d48ec8851b0b44366800900f6148c146829505221a9c375906316d251ac795904307aa4eec7fd807f07b63d3a146c00900f61224328804700a201347468f2b043e3b24631813318a50a1e03b8267202e1b9c1438d948397144400487f30cc6127432c865104ce0a34147972729ce1b9c36587770e5241b457081ca851f0024a738fde851b14443f98663093a19643288267051a3f6c37387770f923fa2146c9472676099c146905f0dce1b2c7df8a9f0aea3bf2146c94926f61b34288800900f61fcc24d86630fe2127424486590ca21fbc133828f0e261ddcaff86eb051a0d348318ba91d1a523c2c985f0851f252c45d832300f6126c24887ef077e0dd41478fc306b63434685880f07290efe03d849b09220c2e9c68a9c851f126c2488375001601ec147835b100e3432168c7f30fde5b2a14fc7f716510a3e7dc87d50fc63f045708faa85131fbc14741b18f0634c2078c03b1b3501de03b87e1036201dc2ff80f1001201ec328865f20260a242df90570b2a34aa144c0770bfe0a220d8c0f10362404c03b85ff001219443f7865f051216fc82b8ded0fbe16543e28dcd1fee416c1ea86ec836306c403b85ff0a621fc432c865f0fb61f3c1448e9520de0b4c9d58fc0836301dc2ff828900ee17fc07886510cbe16fc0d8901320ae0a7c3ef8ff6853f165436a85ff0a62002432c87ef0cbe0a7c793895f11e2217c16885f51e96173ca6687851c850b46023807b2b1506c603b85ff0cbe19442df8047001201ec37a970d0362407418585911eaa562c0d882d100ed0c2e00488f926f6257c797829f05a31f9c800429f80f616ca0d8c7db00ef01dc3ea81b080ef0a7c078905b207e00243f88659092201dc35387b50bd6207a03bc29f01e2416c204903f202606c4004807b0fe61fc413382d100ee1c543628535149d01de7fb800900f6124424b8fb900ee3a2420f8f4b082a14d4ad9407780da00d4167830b0e1a414c3518ef700ee20ec2f24077a6764f54497948527f23d2c1f485cb03be01da168cff720261dfc03d87f30fe2122432884970cbe099c1f085c71e4e0a5c1df859b002e011c68986c51d121c541678fb88363102407881b1207e14d40d880f1081201ec28b41b1881206c436687e31fd906c6004807b0cb212441688949128e4dec9ea8581036240742258e95083e5bf47c3444b8dea35b20d8d3d5053e002403d82670dd606c422586f920411bfe0308031038e026237cd3d50fe61fc452786c50e2a4c4c7d7444b8dd600243f887ef0f2e164c291800129e50b462c086f50812002437c871f036301ec1b686eb0dea102414f80090fe21fbc0d890051fda3c5c01f87970b26148c47593d505a22d4c2258f3d0b9601ac29b42d18dea14c4004807b0922125c4b68fab0a6e0b4c2e58e790f72107c20a41b1801201ec32c849105ce0b4417181b11ce2107c41741b180f60db437580090fe61fc43f782670dfe3a5c7308b530e2a1e5c2258e650d8a) (ReplayFast.packedGroup 6 0xcacb854263872e0c141a2918d04c64a3400282d103964ae4983850f25d6005c012839b06460cb406d914087371c0c15f8bcd113622ec1ac970b072a49ac27882fb25a9098e28792eb05a20afc0e582f505e24b5495c926b09e2098c34e888f117612541cd43978a1e00142a182d103961bd41a2918707aa13bc16882bf0a1e4ab41ac8bcd113622ec1cb810d243d0f5600285430a1e072c168830525da1274933832b07a9127617d849c89df4a2417a849c892b04349174345a9d60c1600282d10396007c00b80250e5e001c27780a50ed2036ca6583050eca0c8c1a28745098613e428284950a864ae428b93530d0248bcaa384f515d2146457645178c964c7224ac50f092a4baa282c1cb004a532c2898515042a55da27cc00505a2072c28784f90a86125227cc2bf25d64ae4984926b231a1a741ae970b111e4a3445d82f5072a13c496a44ef85a2001415f81cb0d761ab400b850f0ed21d9427792b922824bac98484f925aa13c428287490646225c94682f124d64e1c44788bb0736044c9174505800a1bec00b801f0396029416882bf0e8a1414194926b2e124a34036835b116e0324aa38ae88a0b551c53844f9857e0beca6f926b251a13e491744ef802e072c00282d1057e1444287854322764ab497784ef05f6537c9339289243e13e6194806d02260aea277c50f093b1f8c96744958d5a1afc28787e30faa4b3c9a092f0860b144428788d7207d06d64e28b98800b072c28882d1000a4a2c17a92d305f21272002c51105a2072c00f8017000a4b4c052851106024be428786b503c2117422b81e70faa1f2497f93012d7606d49cd40058a22125416892b308421444934829b0a1e4b8415f8305000a13bc91440058db201043b3876925fa4bec1ad832b227e001224ec7e325f1125616881cb05fe0bec28892f90fc64b4a1ead2b90a864ab2168c017003e029c0e54263a4d60cac98341cb8a1e144413183e10d5a1ad439281cb0a1e144413183e1129e125400f8017057e1da43b3851705a2148c17e857d0a0a13c424e854500c24a24977870306b622dc08a83d4893b144494592fb25fa017c1ad86fd279651b2168c50f0a22098c1f085170ece1da415f81cb0066127417b850509e2149429885450db24bec97e827b06561c9c44784f911761fd41cd82d1022a10240de45318a1e144413183e1093a0bdc28285250a2e13c401987670ed20afc0e592ed25de1b4c195872704f6223c4aa88bb0e6a0e6c3fa811508120c2a24ec2630066143c28883e10a2e1d9c3b482bf039614c42a2806125124bb424e92ee8a63144428792e125164bec97e805f06564cf4a364525876a143c288826307c2145c3b387690396108427883bd077614942a282d125f64bf43fa872709f1149635686bf0a1e4bc48dd92ed0f3a16ec3cc832b2c7e4df42628a708a47072c13185110a1e5bd493445178396098c288850f255a151495945058396098c288850f25a61514967449d8da60cac6a5946c8397143c28882630a92072c3f290d28397098c2a4854f0a22143c1f0876725ce4aac3b4850f0a9214442a792e50e4e1ad435686bf0e4a0afc17b82fd0fae4a1c93292e900be0cac0e5889928d90f86b6785490aa6153c97142638a1e144435a86ad04c60f8439286210c4e1f944ee90d108be100e57a83d190262d0a131c44b0fea144428784950d6a1ab4282801f002e00941e890db21be100c3b487670e4a389c87290c721ce1b44393849d21aa13e4854857d2172098c4a894ad01b241da27cc6d100820cac75a8004893b1c9c28790db0da2144486f86ad0a0a0bdc17e90b92152098c19589510e690f86288850f07c2125e2a0854721b9112e204841f967a202c5a14409902e20445a444038a22143c86243e1a1b20f6e2a690e087ab1444287921f2452151484d43d18a22143c4a78e82877f04cc8d0436d86b242d216ac2d516690c2e4d981bd15890b56b4285112d8e066c52042d18d5a1afc3cc8701010a1444287854f21a61f6497f429f8b361492147c6d32d590a362019502851301cca6940938206024a143c05d006606ec16d809884c7256c99d86fb04c601b41ad893d28da0a9c3a882bf0f5a54ec87541cb8da6254c9ce873504ee1fd41da87988393017ca7193e500f506d62c485c12bad06c687190a905b2431a078c4b92b45030e39690c280ff12e44a0407b8da203c203bc077238a174491640778b9e17348e4403b8076467c2ca91a8807716642cb922480171b4c00240098082148a002c32b05aa4f4a000c00100f62a24534400383da02a2000c0770002000c002902b03923a22002c00b1d021d9c01d903280070004002807700121fcc3f886510fde197c1338003201240ac28386d10dc201fc98b8ae11e3e171c81b8b690b3623ac061829f0d89030e37787050e0e1c2c819903b1f661c9c3b78263127901fe03b8ff1001201ec144807705c23f3a001c00b0002002403d849b092201fc1858fd700063ee203fc00b1fae0b2c1df8fb8800301dc0008da9000201fc03b81b1036a3a047f880c31e2506c60d881b583922de20d8cae100ee3a0481b8edb0187002403d86590922107cb7e8f7480ff01dc03f80c315c21f5481b40c380ee1f8c7f8407f80020014004807b00fe2b842b9906b0fde030c7df82d318a225249bd81b1290d030ea6084071bcd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c3d48b348a2700041a4450f8a26143c28a85ad0b56148a351c6890d1629022f2c5e5131609244f645e5847e1792350c255130d198e12d96d88cb319c42dd465196022daa2f8d6ed2831179612a898c8ba31dfc24e45cf8c6a00122e6c4c5093a1d14b4896ba8b7709442dd45c1957629ac4b789fa8b7f0e341c38a648b771a6c490875e8b6721fc34d45998ce219b4504459589b259ca20fc683098e00944a143d18f322d8c3cb41b587a22bd40da8a0f083e16462d9936c8b0319dc3c493508a4b1a0c263830b1c4d127626287450ffd100e26295d486171d144a141c5a832579c2d041c191ca23ea0dac0ad038a08140148017036a05740f5849c836b100c056830b1556071456281c10d6a007c2c88adb272a0e7c0da845f0b02295c292829d2365164656281c10d6a1ab400f801708a6295c14b82b90a4a16048db91b3058246c22c0c6ad0d7e1e643ce84958cfe57e20dac0ad0842071456284ab038206d429283c6836b23144ba88c9264a277420181c5158a08140e08525092a06d47ce8c73167a19a4b1f44958806071456284ab0e5e1d1459e867d0ff1100e056842106162aac0e28ac5095608140fc81c10d5a00a400b8a8305320c44201845f08a6057456d839f09a6125429283c71182232446c93250c763c4419482108a4b143c28a877f0f0a1e2459e852316451256784947d0785100e356801705322a0c5558ac503821ad4014801f14ae0ae4138837f248646bc14e815d08aa2b6a185cb432b9a202c59e42578e8a36620e2c4b5076a26cc185824d04ae27720e0c40313ba04ac2c08a0f038204d45918c6b0389070600f84030382005c05189b313ba2b141858241146e410412c8af4838b160450789b302561ab435f850f0a2a1a042e38591037a1e620e0c40313ba04ac0e08a0f092a04c45628525083d07064d9840313ba04ac35686bf0a1e14540e281c1061606f409a8b230d0216542e341c5838a295c20189dd0256143c28a85990806277409586ad0d7e2b1418581c304b231ac5b18af5167a2c8c3cb84590f06435a2d9c017004a166c06d41c588062774095850f0a2a160450781c50b330ed409a8b230d0216642e3459b8e8a389a2ccc6ad0d7e165663587988b23100c4ee812b04b24c7425c8af4838b1604507840313ba26cc045812b158a0c2c12c824118d638145b18af5146e192c0e284e304662c8c59e86ad0d7e18bc3cb87832ce217ac56d90f30f4e2d0a2c0c9b308062774098824d0615071620189dd02561ab435f850f1646125409a8a0f0616071463590db0b361e5c8744535898e087a298c44d2ac9144635a86ad0a22143c38e872521de4bd42a293028a4b143c28a87950a4719fc2e345058596482a277c5452139100e277840289eb0e7c21487a927dd13be27784f5093913e6219829d250913d60568b3d0d6a1ab400f80170d7e07b422d845508be2b143cc8adb14ae526c14b878509e62d0c3db87a725960b5c87944f3a4be493416590ac89df127435a86ad003e005c35f84bb2b9a519c5558adb272a551cafb80ad14ae0a5c5a187b703da0a743d39281249e0b5c85f425793662b14185845b0476095a24ec005160d095ea188a36849f0ea422684df082906d60da825713ba093ca628af484af095c12894c513a91256591813313b90f569189211077a47921cdc25102665bba1a2c2550d350a8e151810f022a44c2151d0cb022641ea0e5ca4101ca2ac2002c0050396188431389dc8397072c1518017003e551c05342d189c64522151c2a3000a188457a42a385a200140e5851105460c041a285410a9a4ad427a922a868b144428783450a8e4aac27a921c868b4abc27a92208547001428882a3068a4a7c27a920e868b143c2a0929d09ea4832182c6d322790a8e27884f30a1e0a8c2a091fc854714448ff4263860202b204ec32910f9001600282d1057e072c287830504c60bfc17c8301013a0a8c967928325ae498c1cb834500da222c8c0933b28da0f52151c09d05a2072c13182ff060a001415f839b054649b43b394d124dd0a8e04e84f1000a0e6c03682a304c60c1416882bf0d7e143c3e68767092a4bb498586d9008251b444b889906460ca49ce914304f64f841da8e272715125613186b50ece00141cd809d05a2072c17f8305057e1afc287832b112e4c44277888b267612521cdc09d03960b4413182f905fe0c1415f801f0a1e00949449247251e1b44195839709e2223c4aa88bb072a0d4c3b3929116f61c9ca5691730e6a448408087f5102e532cad78c8285470b440e5826306020be415192830fb24a4a151c09d05a2072c131830105f20c1400282bf00da1c0c1cd8899179a1274151439b86020bfc15f939d0a1e1d9c277839b29a249b21cdd39d073613e497692cd25ad13e69ce839b0dae254c1958727072e5bc439a44efa5de49bc1cb930a893b001416882bf0d6a1afc24ad48507d21eda1eac57925b10e6e97883972619027616881cb04c60c0417c8005057e4a8493c806d0736222c99d93d5290a02741f492c124f21c0c03686b50d7e56643dd439b8a1e0b440e58263255a0bfc92b8041060a4aec368830125420afc356801f002e1afc34e812d04f256f413d8323236a44b495f83b5014a4f84713814d0f3d0e5e195869c854751b41518397013a5b042bc9180872f4c442bc9190868b) (ReplayFast.packedGroup 6 0x272449f89c91dba3b7c00a802709be4d7425c84b513e6057453381312299133e133827b14c20394110956b22ae3b7476f8421129629f4749888110b6133c53784df26ba12ec25c84b5150a27cc53383bb1f39133e682915a844f09ec2108929017e09a413682671286210450d8227082e137c2728a6f15162984ab5880f01ca45948ab8a8504f24db444789f312aa1a7a113c27b084209a413689431082286c4a58a7d0d1e1e8c4948227099e2984ab59068899f09a4210826d1082286c521826b09ca24944ad8169099e08a4443898306ea1d2c4048a8a844f007435b842104f6250c4a5853f04d209b4420892904d60fa44a784e528a61084136892904f6290c1f482691286210400e86b7129614fc4a7892502d229cc50d8a7d0d1e1e8c113888310622544a42860f0bb52546357801511324e744ad8951007209e434e8be52b7a488c8d2955d2471256e21080ad14dd254613384f123c1253e50d826714c255ac072916522c2455c6589484929709a4136818f1516105426f881314dd250e13d8929148627244a184df08824cac5334943939224fe2238a6e84f709ec133879f8f3e47a419492048f3f0cbc19691e084f724a43cf893f12860444210826904ce1da418191ef23c2480c4e3808d04f5250e133908f0652424a49fc015003a02923cfc0c50192281405f96332ca64db43cf893f12832b1c3c48b24927f02fcb29963301922adc3c58b10927b1e0c55e479f817e58cc35786c126da594c3cf826723d60ca490448ed871a23b2494c8f711f30e3447848f791da23c613491ef04ce478415f8015003a0b14053909291db09a41358391070e29bc53084e12bd523ae134826711d3478c8f882c123f5235e46b89f3018e29da46bc0c9018a2812465c26904ce32f48f748c9948603144f748b7873e557a44bc0c9018e319a44acbdd0f4e2eda43fc1bd179121960de8b8e90c3125c86c485f86f23de435d40d98032003c06c485d82ee10a43d484d52689214e3028860905f1fac33a88da8c8b19ec099820b0a3221e443b890b12261594322859e904f3f4419a45638ce6158a40fc697100f4ccc8e086ac90070314796966a8ff318042c1869b29f616821a1c31701a603dcb1a41c58cee04e40e2433d867a0d0c24f47e787e20fb494047e1a3ae0fbc8e747df859651b2002c0b3009600123ecd3330902087239bc46923f5198618b885d26d1002601e937b273a1cdc004409380b61982017c05b005e024a3e8c117263e083a1dfc251077d1f1e2c186870bad1f1634591f50d351efe0278ead274e1ba44024005800a4c3a03fc00500fd1eb60028f308f570014691431b800a0c6a3cbc0051aa91d460028ca68e930014b594191800a06420c2c00503091cb60028fa08e2f001498c470f800a5802290c0050a411b2e0028e568d8b001441346c3800a398a35fc0051f351aee0028f1c8d6b001477546ad800a2502351c0052bfd1a860028d7e8d0b0014b3e4151800a0542331c0052ced19460029674828f00140a345ed800a502a2f2c0052789059e0028166854b0014362402b800a00aa13dc6f700be0b6c019827b054a179421a80988bcb1b3cac1883c84f7017c36782db0066226444f939d28c209ec22080988b9f01442be4037806e501a2e6c32f19e1170603982f929a916fe00082d905ca39b22ddc2f50005166650c8a1f06fe286a2c8c6f502f11456085832b18bd057e083815e841704cc1054511800a0d341a480b3272d143e00284e5062e0ea49a68f8d0406121c2f6802b19e650da0afc2d90652057a199c2710665123e22084471a1d112e002848f0121107e009944e8813204440e8e0c87371da43ff42ddadae0b7484e82cb23e50b7617282cd21210b56273818708a255ea0dac9131211001600286cb0369005e07180168053137c01442c389c24da214ad1f9247e0d8c8b44025a2fe4a041b192c8802f2f148784005836a102400280170b221d14b7585cd096e50441eb80ac800b06d401285bf000a0b0c0da80250896001414a85990e1e0b543a8869b126a216cb2f89cb2d3a16ec1cd85c1121a29ea16ac1b50d0a1a2434586870d462c3416a81ff0a1e173a161c1b5102218944f342958cc61a844e041cb895e0b72014c44d2af500962c8844a803f13744244005aa8e1ad400f81cb000a08d415c4005839649ec35a86bf039627e43df80170d5a551c14a8515004a18ac0148005149d00a60da86b50d5a007c00b8725014e18ac32840258e1e072c3618017005207fc271873b004a551c0da86bb0d5a007c45e867f05861d24006871704aa280c05385108587264c12a89f0804b072c00b86ad2a8e0a544fc84e3036a1ad435f869726861efc00f8029002e009411a951b0a2a1e5c8f691f905860b1490d96a12141072e0da81cb083e10220e5c1b5039616fe4088a16839706d420481b50bca1eacae687510e5a19c42df897d1022072a3d5d547036a1e5e4088a5c8eef07ec3f684dd1dcd1dbe0f681e10bf11d4640889be8e5b204454747298da229e238cc36b05191c5e4d589b90e662662387c7ef0895144e24d85128e1b122427f470185ae0b0416c90ba8df3491492882cb214d1bbe271937e8ddb12d4a1246eb896e1b9ead495e48dab18641cd46cb903a204457f46c9871a09c488c45ab81ca0e0c8a94523ac1a16e463545159536)) (q (ReplayFast.packedGroup 6 0x117ca0289850f320efc09890ff23620ca48db40a3933e1abc1348015003a1b04133898f014609c40f68799077e5a5493882cd2499098e00a801d0602029a04ec26301390a8e37c90c1058a49da131c2bf0d6e1abc13482670e4a479a04ec4b9096a1abc360826704c60a8c4f78a4714b2290c3cc878501390a8e25c80ad054612e425a8015004e0c0422f9405082e267a04ed209013a47aa20bc6af0d821e641338417077e48248d491eb02620ca443e89de882f1a7c8d487d52345098e25c84b509da1abc1348015004e1b04133898f06060c1c0b894050f320a8c4cf826313090a8e50888171415098e1348267288e04c48cd9199234a017c3b18f85234d0416003935d020a098a0b8c26904ce05c2131c263054612e425a88ed002a008c06b88c90f690a8e25c80150046035c25a8c8f0546533c3608267222648548f4879f2716299c1de9238854712e425a8015004e099c22f9405222646943cf869e84c7323c9024105800e4d7425c80150046035c134801d04ce105c64782a32262496c93e810522f6098c96182c71192533c22f80a484c700541318f9e882f001c9ae84b9002a008c06b8c8f021a044c87c857904d2044c892826b06ea451c1ad8aa704aa27da209c78514210f7e00a801d004607f4048c0d701210f56560878516710efe4da8785133d0e9630c83be86130b5c16090bc84f312dc00a826b04ce008c8ee42278f5e22da109c77f078d036e1ad8808810b09a400a801d04da099c13c80db0efe084c1d28415010a0f8c0ed80a4810b09a413c826d074a0c241098085044e005400e8a6707aa210405243d587aa09a413595ea87ab28841368a9111d60c4426c8383022e4f4442a43a58612084c04280db0efe09e4113826709be139c27283df156a2b2451088eb1522299c1c783a51d790f460fe87ef098e4d72184c01d04f209a41368213002a029442080db06122e540c783d109ca176a1e8c2670efe0f54ab5841707a203945148a310c1228ca1e8ca97154a182455343098426005400e80a504ce09e406d826904da2104a1a956b082e105426f8227002a008c3c483090826039451283d11459105e8ae83bd22ad104e00a8023152a2a8c1e8c43b2c16035c884430989be1e1435a8af68427084c13c841281b709e4109822701b60f4426f84e709ca55ac24084170d6e1abc13482670ea25364184475184d2005400e8023014a086c3a84417aad6120420b86af04d2005400e86c100461e7420980a502961d4606b910521ea16d64659106882f55ac35780150d8209b4133802307ba1e6463580d72206442487a90fb077623aa1e8c0db04f2084c15f82270d5e09a400a826b0d8209b4133802307d2105c20a83d101ae3a9c88191051d46442497b87510b7216d487d910b025a222c99d948529b644323a8c227002a008c06d83d101ae09e488487e5221d0f46134827904da105c35786c10ea21fbc1e8475183fa1abc00a826b003a09b40118751093e131ca1c40db802a008c11380db222923ae51080e51521232e6828359152909e600a8023044e084c227845308ae036c13c46b590262d1213cc6af0d821ad49b68799222a09e436bca670f0a2a1213cc6af0d821e6488a86d70f0a09e457b47fb939e1e144ef46b5802a009c0ae90fb0d3e1b5c35a827913a51b5e13c8ab48d6b04c413c8a008d3f299c4e4813113e5084e10988f71485084e113826b04da1a7c1098ea71d461ad452584df093e12ec25a87b48d6b089c1098279871e441a109c69f04f2005401180d7042647ec1c786d71495084e00a802301ae07f434f82790d6e1abc135801d0d8209b413386d714960e3c7b391e1119623ac3fd84e50d6a1d441098a470776466a475c01504d6007401184e7030e1d444e38439148d232e134826d082a50d427387fb948a55ac99c8a188daf137cb0c469f84f20e3446588ea84f323e411386d71d463a9c13c86b70d5e1b041368a4509ca1ad434f84bb14962074529469f94b21fec226869e8ff7089c36b87b5948e296435786c10f321e1488a46d7802a008c06b87b50ff6131c47c86d68ff7005401180d711f21ed40fe82790d6e1abc360826d1496291427286b50fde296c4078a588f6b07f43578269002a09ac00e86c104da099c3da4279844e1abc134801504d60074360826d04ce008c1c1910701ae07f413c87b589be12e422a844d093e028c3f78f5b1ebe39a43cc82c51f0e291c1dbc78514b109e600a8023044e0e0c88380d703fa0c44210826b04da23c47b08f671eca292c25284cd11f6238c99788d904f2127c2738a5b1d7a286213cc26723c2084c25f919b076e291a113c92904f203241138a508daf296434fc8191495133e1c19338844f09e41138267099e114c8f1832923f5133e13c80c904f72b944098b1884f324a4521827908a629bc4098a8a84f3089c2678a6104f2139c50d956b01ca457213cc269044e47c413391e31ed23dac49486af04da0fa420b841526ba09e4445933b04f509e601c827904ea4f4c90a83b50dae1fec90c44cf84ce089c8f1826923e224a4521826d07d21394492841704f622649ce82790d3e485213dd48529b6483a113c929084209ec5218227099e139434fc26904d6533c3b18374899f09ec210826904da133c50d967109ce176e20b86b70d821ed2267c27b14c20884072956b099e) (q (ReplayFast.packedGroup 6 0x205455744138826282c50088151425104e1c1867b12f90fee46b8a6113e629dc537838926423eea135c26b04ce13143a2834e84f3008c1fd827900390fee25d86832bf23b62196c0c706590fd6713822a87df29bc40a8a8a87bf12ac41043d58b524fb21e8c7e3246d0efe3b28376877705a495e432d820a039441943098b0607120bec32902f905ce34593c682e30e0427b410182ee214a051c0c504110246992847e804f207476140258d0614d200ec0a3004a024427084df09c61adc00e80270d821edc0b88a8b147a2abc08081732bee067a0b9c26901b6116422d8a5b0612278a0b8c6c10122137c35b87b70146009427084e3099209a400e8027015a116422d819f02e216643488173148a271c3d3816b23a20d641ad932c82e709a413387a702e627340b591cd058247420b9c26906fe0a744e4816b23a105c60b887a702e50c2614e816b239d05ce134928123ae0a7450f816b139905c650c89c70f4e05ac8eb40db81b605c43f091d282e30fd43f3927681b74aa43f391d68147024426f830915bd009604884e109be1abc3608267014600943fa80db0f3205c45368ab3152629241bf827124bd05c606d809109c205c45648a8b155e0cb452d40db8122137c06d817115bd036e06d81719016009206dc0db012213845458aaf02030e0c4dd40db804a1fd4051809109be138c35b86af0d821edc3cc92cb04d249fc00e802707ea0fbc8ea92a708be067a012c0a30122138426f84e3099200740138025143628e45108a3d1446287c188839f09520cb450c9547033e270c21381010f4e036c46083c7025604c463589e881b71fb44bd88cd11b20fe432180da8203138c26f8a23084e28f43f6839f09921adc36087b70f4e3f9490591d711b206b496340258122138426f84e304d200741338023004a2b245458adf155e05cc1968a5b02e2117c08089bb01ca0e0c8b5916f22ee0fb48a983bb03b6453a196c26904ce0dfc14e8271248505ce04884e11516137c56f84e3003a009c0cf89e302d62abc00e8023020216ac4dd402581460244270802502e629841968aac82e70094013809109be0074271819f09c2008c08084c90d6e1b043db817314da268c4e88383076f0394120915a82e709a40b980e5076e0e0c53389c90482570a1dbd16f22fe0fd48a941738fda07ec4cf8995130a1e9c80f4025876e0244270801d0046138c08080a309be1abc360802514da268c1c180e522b645f411d879d117a27f2012c6c10122137c35b87b703f61a441db84e1003a008c27181010fda13242768269077e267c4ca87a708520e7cada897f119e20241fd95d907f21d2c0b98f8500490efe360809109be1adc3db83b709c2007401184e3020203941df8383070e551c52143bf8f4e45fa1dbc09109c2007401184e302022984548899b09be138454986b70d82099c3db87a7076e09c4aa38a44876f45b4930810d23d90cb626f84e115262a441cf84c9139a05ac213832d119e5742196c4df09c22a4c213839f0952230c1e3812b026231ac4fb430990222b5a082c68b04923e5a051c0a301221dfc2408105100219fc4088ac90f122caa082c77f15821e24a538b1e8147024436b8c8f09be0f5405180df90222d12051c6c10d6e1edc0518733001a1e1456487a71565028e3c28ab6813b202c59f40918e1a0054135801d04da008c04e84bb07a2024424f409d8d5e1b0404e8309015a0efc1ef84b50972028c3cc801504ce008c19683b70ff61fdc08240a3861202b41ef84b9096a0edc1df809d0d7a1adc35786c103da1e6406f80a30f56171206fc6af0d821e6406f432d81ae0cb21efc26b04da0f7c24f43bf950a205c53f43b7802a009c0f3815c820b099c5638a11167204c41288104865b0edc197832d24bd0ede88d832b22650c2604e84ff015a12e425a83b7077e1abc13486c104ce1e641848a5914861ccc52843bf877e105c22a86d70d6e1abc36082670fee104c56387890f821f541e08b250c521c943dd9272882f1fdc5638a110262277a1dfc015004e1b5c1df815d03d6104e13482670fee2b1c52c87d704e2368492b43bf84d2099c3fb8ac714b209c48d791ad059642221dbc6af002a009c36082bf02e250143cc84ed04ce0edc1df869f01bf005413380230826497c19680df2235104e00a8023065e0cac06f9132877f46a48d891b721161b4c195811500665c1a1dbc2670dae1fec3fb8ac7142204c40828413167104168cd832b232d028e4a0878512790276003935d020a028c25a809d133e02b422a8171077e0edc20b86d689430b34855441784e21adc134826b0d82099c3c28add082e0dfc556837509421edc5a287a7215d1286134826705960b9492487632495105e35b86af04d2099c3928610877f1abc360879902e209a413383bf14860c26279830924fe0b1486643bf8d5e1b043cc8171082e263a131c7010c21027604e80ad084212e425a84a104c6114c1df8ac113b20f545058b3915ae04c433e839f26d5098e36086af096a1e6425c8263096a176c30c899f0826105a30cc9ef04a2271a20bc26904ce105a209c7fb04a2104a2edc26904ce2b041ea8a53082f09c427940a3800e4d7408284b9096a028c05643bf877e094440b8a10877f205c4ef426393e629fc12889c881471abc00a80270d82099c01180d71312267c4ca82630146) (ReplayFast.packedGroup 6 0x342b094ad12ae23cca2c829f2481057e0398cf4819b20f49ce815e81370594850809b0b963e24531922d019a47b498b85872436482c03c82e103b645a20b2c09b0b961704a9392330b9201da04dc09b262e47b406682892141057e01892270ed2482c00682d7072d033601892270db21c2c3b4800d0ece48fc905872705ae0cac1cb888f12aa1cd43fb94592481026e0e8916902be428490d809b153a48b4066827481371c2c3b4800d243600c49138f891f16033413a922d01022a6453194c10b0e15ac27291ed055e153c91994a9013651642ef85ad2ab6120c24983af248205941de9117069e1732157c769001a016c01892270a2a482a13ad20b03b700c49138545006a024c41d93d52942190a0e8c15f2142486c01892271f1201e419d8587241648fc06691ed0aea1da4916800d0a8a018437d839727ae14da0afc0452a61056e17f80ee819b0b84905403180620334ae3923681df09dc8f640cfa39200148b440cd80622514018959b24821f6c91940b184ee47e2018c0312415020e3ea923680070afc171800280db4c4c8fc40558fc6486a018c2c100aa45a40189237235600f416c806d010625249ce86b1125a445c191804f284d020e850923705b218642a5859080db00e48fc923705b20124036939d129202c4916808324360bd47cf40b1a46e545c3ea924080db0b64358892d222e0c8ca2e4055a73e47b401c91f9006248dc16c91ab007a01541a9835d247e02c40068305273a252403690a102160332036c031246e4fac90d8083245a545c03640838dea05e42a38082819b00c491b939f23da0b648d5803d060a224ca30803923f2024c6a383d30aa647249168b51246502c69cf91ed007247e40189237235600f402a835d247e1c441a982d90dca542c88b81070d62224ca30852b001e012415c939521420c346a384052391015602a90a1021602c4006950b02be445a058c2d9060a0cac0ad405582be445c024803923f252d4a6f86e903b500c68d582af22d2482c067922d006247e401c82ba806354fc850810b0062016ca9e8055009e47b488b82d7065202c406680ef06a62a7417b921b03a22f944469334819b02c4018884f10a2211c9ce883f019a09d4098802e819f482c8d58bbd222e0e548fc939f019e47b21cac03905834e7c8f640038006486a157c2af057747b402ac0552a790abe8d5827723f2482c5de8575222e48b4067c329007a525c85082d70222018406782f724361bcc0e8c1d1038e48cc29691aa84ef00e490541db80da486a041d23327b601b63ee92408083076c8d5403980da428401c922d0082489ca9f92370d9e0b042b982af247e00341ad832b0e4e1a7c8b48a9f1132226c4a988bb0e6a20641ca404180821a7c8b44041808200e4916806d214201d4160826f0536019413b9117008615cc91f946d11324e74182800d0ed248dc04181b9246509de0328039245a0b0415d938680db01b49138033007248b413b851e8d5f25cc076406d80be00e491682c100da48dc357946d153e48fc2bf91688d5f00cc44c939d0d620c1488b950b00191a7e01c86198aea48b228fc57522d109de1ac8039245a0b0430c8305001a09dc3b4923684ef0b0437b85510a3e4cec13b461980be0aee445933b28da03b2036c039245a15d48b482c1177a445c03680ed8ae648fa036c6fd2b4d00e6160806d01da00e430c90a10a8a489c5de9117065204443b382bb247d1866076870300da0b0434f922700821abc44c939d0c311abea368bcd247e15e48b4469faa7e03b2321c767247d00e632180392141190e01980ed0582552c4458619860a0dca076d23701da48dc38182c104de0a6c2a585430a8e428491392330c32012404186b100de222c8b4933b1799186691b826f0536445c076854b0a86151c85092272466010c04180d927ce0d0434084c30b6e4c7213bc6cf28ed03b636787030582224201cc2c1007203b491b40398582019c8b4806f0072445c021954b11164ffc913950b2af2003418086d3060a0cac90d803d04ee46ac1de959b248100e61609457247e23f401c83050bb71d8c00645cf898e3f622dac4550f7116ae1eb957087f713941fd45998c021f1a19ec0010679040626a8100841719dc10545878002173a2c0c1390b010a7e01f829e892f152424b43278d160c9a2bec0010af914d602f87de85130bd41444513894e5bfa1e0c6dd287109f61e0827c873300041cc44898912144a290c0011f2513ce3f7858686cf134c1b3447f88e64f3a20bc1ff0e75104e34994e887f73de429043cf829e0f3a18dc6cb06350fd621a8f2887e712cca1043ef898a4e021dfc0c92cc10d862698360864f09246bd4325807235da185c4df2bf909eeb2c968284f311747e4426d84da1b0a135c4df26fd08aea858024810b131404240d78fde563200bc01721e2459c1ad915880471cbc7134015804600549b683f5098e1a0c18540858e8a5b4a00ac279002a5a9c12f9656802b09e400a8267004608ac12b80d704d6235c8838267002a008c06b88d722063a947508269220a02141f7838f06560c941938ae5159a280457d911310421a2426b8873265e23641df823507e6038cb5e8a2484d7005401180d715e2282c53f838f12f1095e2628256845708ac13c826b04f6235c13485b5220909ee135827907f609ec2098aa7152a)))) (q (q (ReplayFast.packedGroup 6 0x48b403a854d00d248ca006c00b246e015400592370062489c00185512142150c9168573247e01d42a692330d9a07b480a920b222e55648f695a10652223c45d969b0a3d002628b8232800700c491380032142016c920800926f600d4006807b222e01040059237057e0b9c16f921b074e47b201ac039245a00ec00592370062489c00190a1006a1b342b98037247e445c3f1921b24160b940888b7d104a47b402f805d23f255cc8e4405b8016020a01bc003214200dc020c031244e002c91b86cd007248b401d871f129a518400190a1006a15d4905809322d100ee00592370de203b201bc00b246e0afc01b4039a416002c91b86f50062489c00190a100124dec77f859305ca0ffc919951d0dea01844a3894d27aa51841a885e30b9606ac318403785be06fc8f64009a416252441e8031244e000c8508035001648dc17294e7012648fc8b4857f180e48b2001c031244e002c91b805b245a1bd4001800912925472004c031244e010401c91f900e6019ca6a91ab0006002c91b86cd26f62da49208037243607b42808bfd001247b2001c00b246e000c8f682d92415000e15f805b007247e4039800b246e00c4023920b05c6000c90d92330a02562c14480770b8a00ec2fc8e2280b700e48fc8073001648dc905804100b601a616c8003008e47b202dc03923f2016cb8491ec80b7010401c91f900e6019ca6a91ab153a530453185e92416016c88b80430b76486caad95ba80cf00e48fc800b246e0bd402a405b801648dc5be80ec808348cc020803923f20bd403c4041a41648cc02080392a5e47e2020c00b246e00c49138043008a011c88b91ab23da165c0be403f875e591a01cc00b246e00e4166920a8073482c01c922d007e019c8b4403f801648dc01892270d9a482c01c922d0d8e15e491f4039a41600fc01c9168807f00c4913800b246e1b3403286ae807301d413b91ed2416011c00592370dee00c491386cd0afe48fc4b994e706b601a44a4894723924dec99d82a107d224ec919895f0082029201bc3d10017002c8fc80ef0072016c01b90a10062489c370804728b648b401f9233012e46ac03681ed0a0202a4392924100de1c145b4916928e248fa036c037214200fc919959d239200e402d800b00da47e204bc037214200fc919959d239200e402d800b23f24c5c036d21b08360fb40368d18807f00dc850805b28b648b401c800b23f200c49138079262e140401f91aa80f31f9490d403f8bf6490201cc05b006e42840189227007248cc2a0922d007e4a648f6405b806e4284005815b23f100e600591f90072486c01f91ed00b601b6164920a80b7002c01b90a1008e3e7c3b3829523f2486cace91c907da106c1bb8d00807300dc1f390a0806f002c8fc8031244e016c90d80370a8a48b4905803923da1b846544037801647e42828031244e002c8fc8079012e46ac036805f006d025e02d921b001647e498b80ee812b233c45b406d801647e4282923f00f2016c90d800b23f2017c01f91ed262e46aca78883b267601b203cc00b23f203bc03c91c900b6486c00591f900be00c49138035262e0bf48d581af24160b2c04c883d10764dec99d8b690a6a490491f83a70ec6445c0e4800c80f3016c90d800b23f201e401f91ed0dc20bf49058535247e1c143924079a46652a4916800b297247e202dc00b23f2017c0189227006a0b3c03c805b113e518447f876d013248cc0dd91c92952025203cc031244e00d400591f90a8a153c9169233295215d48e4920b12ce45a202dc00b23f2017c167809700b648b42b98078806f00dc36885da812f016c916800b23f215fc91f806d8a6a482a02dc03f23da099c00591f9059e017c0189227006a24bc5ce948523920d4c1f4806d1202211402d8099012e46ac0d580510246026c35f8ea8813745a4085920a80db002c0364095a62648b203cd1f9247e0a54adb403f8162002e0189227007e0afc17c82f305ee42848f6920b243600d400585450a9e48b491994a90aea47248b481bb019a4cd2005c079235600c4913803f05e647b436c82f921420bdc90d920b057e09a404a922d00c20c9488b809b107a4e74005409b8062489c01a8093050e033a005c031244e00fc17991ed24160be4850803505ee486c0058372812b00fc17c90a105e647b40668031244e00fc17c90a1006a482c15f80930a3d01e60189227007e0be4850803505ee486c90582f323da0afc0e380951126518499a91690c32016e2a286fe807f482c03c91ed00b6057c06890a10062489c04d91ab007e042c8b48575245a1514030828f06e501e602d80d121423e2490581110216445c8b4804d00f215f204ac2db0259016e0af80d1214200c4913809b235600fc905816522d2016c0e888f5108a4cd404a82d70a8a47b4a2d922c83a3482c1b980d1214205948b4805b02be026c8d5870b0062489c7c486d128b2490414f8b691aea15842a291ed222e48b402680810af905960af80d1214200c4913809b235600fc7c48079067615d491f922d0a8a01843b4800d051e1ca48f69117009a15f20afc0d12142026c8d581c7035e486c9df91c881a3026c8d5870b1f120e648f6815f222e05948b48769001a482c1978031244e158401f80d11096224ca2c827d248105960af91170062489c7c4839923da1b64385809b23560cec905923f0ed2) (q (ReplayFast.packedGroup 6 0x237a0dac1ad0d0e076c283850d0a12142c3368c6b025605340a5936d017e15940da89051212242c55f8919118a14e423e96bf2c1a1dfc3e683c684fb076c2638683103a26a4a9c95f9268e4dd4ae695470256265c4d080bf1c4e519c4ce89910e5e59344d241db853e076c16781db06360a7a13ac0bf0192087c2618a8083b7076c14f82f90a0e142cb8280bf04ea2c5413e85690e662a0406a80d316820cacb20868d146a2b640fd8177054909f645e827d164109d640b829e83b70a7c17c87eb0a0e1434285812b029a052c19482f3017e08540ed868704ea2c4c2b2890511be07ecad78a2e84eb076c34384b905f21fac283850d0a12167c13a890f08de11ec48c96bf0b32141c17c850d0b3e245c41b9467036a2b4c55c83f12c95076e0ed868d16810ca618d82cf90360b3a179c14d02560a7c3f582f3162a2c4c343827503f656bc51542f38972052c0a6812b05f2141c286881716422b0c2cf878b122625d45b295a515021cbc179429f8a0e143428489b7162e2cec343866d065204ac0a68b270b3e06d44878911017e032448c8935150e175c34d84c302d2097c124821d15f20a7c51d4329967619b434385070a160ca4b828af904be1a6c49a89070aca032454384c3042d0ca659d866d0d0e141c28685090a1602fc2b28905120e246449a85d70d3605a412f824915f20ca451d42f98cde19e458a422f815208ba17ac2f505f22c821a7c7330ad209f6484891304f90cae054832885eb19ac3368b128047008c2b442e189d2020c11741db8a0e143428484b9117a4d1ca33931d16422b0c56c812b095a1e2c1cf81db121e245c48c88370bae17541f883c684eb141c286850b0cd60aea0d6c1ad13ca20444ed41ad835a05b413a89eb02de27fc273901884eb06b40b7816d04ea0b8440e8169144e2b3c273957e85c305b4170429f89c600720d6c275053e0abc0d682e1ab5e204451f41ad835a09d415782f50a0e0b84635832b2c1a2bac197c5230b7a487a195c5090a1a1a1c2eb892310e231ac09581d52d025834263850709e214bc8fe42e1903a2be4167c80d15f90abe4088a14853f142428686870bae248c438888903f60abc122822908ee0a7c334866d140e091411484c9048a2b9ca9c84b902565adc0ea4275835a2834590827516810a963f582e08433017c10c427596c62b0c1528ad904ea28d41578af309be4e0a13acb6315860a9456c82751676131c2738014854b1a3426b87af02de0a3c213839f2be909d634b8353025b12e4271812c835b14342848275054a1a341978a0d146a06b41a78b3b0cea26c41a8832b0c96096457984e3046605a42eb891f12060b3c5824353901e2bca1a8c34f167619d40fe868d0b26172c283850d0a120cac12c8af32a72138c095859f121e246417185d702d218b4a9b82332046395432a857a8657164c2e585070a1a0cac0de82e31586243c09a859e869f164c19dc4c70d061efc01280532b364e9c37285ce835b0cbc15285930b960cec1a782f90d1a1fb4283850d05c60a7c487859f035a487a1a7c5cb0b2618ba19dc5070c5a402a197c81105490cae3168f768653138c00e953885eb096c12e89a8854b09d450a82a505ea0c9640b8b408637206457942f594762cecad7881d15f10b6e14e83fc854b141c2868683098e2d0433582a5122a242c713872f1636141c28596310ad10a1e09a82da84eb143428581fb0d1e05b413a82871236248c418891111120bd41148477124e19ac17cc67316290bd62838245141a2cec635812b2c1a1dfc0ed41b58a0e143428581b485e726b4af242e38a1a142c3f6868d11bd0b8633c829e836b19cc2b281b50b3d09f6283850d04f90a7e2868509053d0b6e3c481da859f141c284808d0aa90b2634888de858314a4293800f2dbd0aeeabe859e857301d405242af8d1e09d495196a4855704fc05842a5ac0a4c72150c78903890a7e0b2891b0bad0a564858568850f1a3c0fd850d0a16181c4178286851f143428487af0bb90a260fd850d0a1619244448228850f246c13a42778cea09da13ec7830cea167213bc5070a1a142c3f5878325e6249a13ac50d0a1205b42eb4269811610f40ec4267896a4fda0edc5a30c72169a0e8c2830e460c320e4cc83103a071e6418817102238720dfc1bd17b506ee04581d710de047a0c8d34f0f2a3be20c2c31709060ebc1a4935b009a00aa0bec68100be171a0b3c4d3053a0e1c1b241658a16143446d415f885e10d42148c1682b7131cb64415190fe373a0a3c4c30439005600a881e800b0054002412d802a201a091c0150a1d03f600a851080ff005403f40ef802a1eb2076c0150635037e00a879681a300543a440cf802a13ca066c015032102c600a818481530054396409d802a1c5a04dc0150e1d026600a86ca812f00543624093802a105a042c0150d7d020e00a86ba80f700543564079802a1a8a03bc0150d4101b600a868480d300540a84067802a198a030c0150ca1017e00a814680bb00542f2405b802a059a01cc015054900ae00a802a806b1044400401d8c9608ca00ac039010a007400a803480ab1ea400140398072037c59c404184e20f2a01dc437267d00e640b809c806f0e7c4144035935e20744d3403194d201442e2400d855603f2005c40f0816127a001d20b001a002c91b8031244e000c2a890a10a86) (ReplayFast.packedGroup 6 0x55b2054c3971b0d0026274831709860e6400482e1010602a432b9332801305fc09f8008877b12ac107432d84920cb213bc72304ee5a1a1ccc4c32d510d3e3cd920885870b0c1a743978f4e35821cacf97291a59aa1b9cdb90f4e227214ac29519cd0d9671c87a71bdd0d5677d933086a7052406a970486a31fc49d7402380461e02097c023025d0d3e011892a8677008c35242c3804620aa146c4b52b4500e639780070db612dc9b1831727120b0c39f82f70e163b8401c87f105190cbe063824d0c3a1912195c08d023d0ca699088228233316c9fe8118864b19f463940158986005218dc4d3116d0be62ae934885eb0e7c91d40f99bf21ee47bf800280f703e403d42f38d02051a171c2bb1c9a202c72742cf871a5892164c24904b62fca15dc817055f204472842a582d61f1214fc0e509b2022c1c3884c852b1e9c6644185830a35341c68d06830b0e0c1c38cf880fb58f415a807d2a6d04a603c8184803b464c9a396330296193406980a9003a122c09480b085133b2c056422b9102220c41488d106a9076e5ec881117ad0676aed93c680630a44aa4803082cb598c8f04103898a149cb2d86e90ffd008e0ed82890206204458d802302ca58fc33f819d0455008e14481db0206008c11f86ef147d059601181030ce2141c285872f0e8a0592115c1031022076c14496eb2c7e1dfc33f8295165a579411580ad091a2b2c1eb9326833b040c408819c852b008c08186710a0e143458d8b2d151a1674af3896e851f12ec06842898512205c0814289820620445a3427d8cfe01743fe41db82062074081881115f9059654680cb12de0a5443c414d863a0332081cb410206008c4d8814d0cf62c520a6cb410fda008c0fc850d0a1609f446f816510e6246c0ed89db029a2cbc144823b146a2d04271869704664d0c0b4828f15b10a26285850d16821fb401181f904fa237c43981bd15860f7c58a414d8a1614345a087ed004607e413e88df10e6076c4ed8649111223744c1814d164216244fc8629146a137411d8ebd0512316cb2f8aa902d2038c54093890d2628742fb41db804609340de81da84fb2d0401186910d1a28d459789f913b609340de8ac318e604c443b886d08824044582414d8046141c2868677029a276c09989b1049a06f4561941910ee244c30f859e829b0534afb8ac2829b008c33b8b4103f21e2409c814d04fa243c51a82e313f22cba115c0230a1a0a820edcc731585053601185070a1a04e42d2402383b62d040ed82a503b60a7c4ed8a0d0046389c582860f0c362cbc5908d67029a08aa14fc1db0046189c582427d8a0e143496e81fb0a1a142c3f682c884ef0284a1e809f0055076e157881103b6067401142758a7a4af20edc023102e20440ed82752c16182c598427583b618846b38f990dd2053458494b50049076e31289e4835b013c297419d8c2e2cb2077c0b303e23eb4021802a8047008c40881da8047076c0d68023165e03bc13a89db033a2bcc4d88247146a599c18d8b3b18d65a0409f8084833b06b40ed8023165e03bc13a89db13f228d434881fb117a1fb40ce8b3b18d604ac13b419d84ea276c4fc8a350d2207ec0ce42758a0e142c1678b3b04ea2bcc15d8a81053e28d434a812d164219d44d8827d2e0a02fc1a78b1484fb19d4283850b025609f448a8b1512161ccc0648568857709d457994c5057509d613a82cf859e2bcc12c89b0859f001415dca35053f09044d842778a0e14342858b2105ea0aea077cb2f01de09dc16789db088e10d42208af3053e2b62167c68301de0b3c9a38ac2859f10ec21f8af32a8e295213bcb3b165e03bc18d8277146a07ec348819d13b610d456c8441053f4ca4561419d917a067213bc9f92ce2276c21a8ad881df03bc081c81315e503be0778a350d2207ec28384b90206276c45e819d16761a0c635936d04ee487c7568e2684ef141c0f587bf2419067613b8b20820703bc51a810316420a7c09a8ac3037a26c2081d41701de28d4095819d136207ec3f6869102ca220462d850b0a1a237c43481d9120a141c08185651629067609580ef146a1a4414f8b2102b22b0c9e48ad90d0207f4283850905f22cec3f786930276157402f819d0a7a575c2db921c854b202c59d429f8a0e14342c9829f05ea167a14fc69103f61fb4286850b121e0bd446f40ef8d2a03bc095881315e600144fc84e3167604b44ed8233164205a413e886b03a909f6283850d0cea167a077c0ef15e631ac13ac80f167503be34a85070a120b442719705016608cc077804f243e17a490e41db9682076c0d68325103a09d43408507168e2bf4b068005117a28fc4f28245065e54e213ac81d03b606b419285070a1a142c5a38afd165a5834002866b0efe28fc13a859d03f61a2c48788df0a0e31ac7bd89451edd001634a82d109c64db46358005046509d613a89e504b626f213ac9f9147e09244de41db80462cca0dac58f03260514a994023804606b61578a0c804706b40ed81b51362008cb0582f480472c54283802318d605240a6813f067609d40fd900b146a077c04e427585c62d02011c6830a0e142c482890f04fa09d4011427d8a0e1434095814d0b3e2c820dac1ad03b606d4635827d0d0e076c283850d0a1204ac0a4814d027e0bd419d8b130b3e243c48c85d702d2141c286850b013a28ac0fd82491ede))) (q (ReplayFast.packedGroup 6 0xdb6afc849d1faa3e8c36e836c8913204440b8d4486db14ec39242dd85fa0d220cac1950bf10b46b238084833f4f1c6cf40ed902e38fa061c5790ece040c25b80c328ce030c08180ed033e15cc3b280ad096e1794373419f81da040c06183650ae61d9405685c3096e116caf2908305ba12341a4804d2d4606cc16840ed8186551c08140d5902e204462140c38ece03b4055857301da040c25b80d5015a0d940cf82c90b8611943aa87590eca030c9cf83a7093a0b74168c4ef0b31030e1a494110926012c02783e500c216b4250859901860db4686880d1a15067e1b2908281db1d9c08184b72926035407680d90d2603041b285730ada1d9480a84890bba0a0c9cf80990b1a199c33482d1033e13bcb3d85f50ee217fc24e85c10a0116b62de85ad01860db61b685bf0b8a0d6484285432101171685b8543217516fe08585510a8a462a1b6c5bf06da41fa2dfc10b2312152c8c240ed820602b41b29083096e0beca0e834681ab1d9c07681032bf656bc06083650a0217242f880d50ae615b43b280ab091257cc22585290c6a17142d985bf011a43122f8c0ed018215b43b280ab091257cc225863520791726337866d102238fa076c1032b5e57ec28084b729261d6434980c10e960d942f88001050609fc07685730ada1634af985c90c6a1e8c2f945f182061d9437545c58b8a16cc2de45c98d1638d422585b30d3616f449985c912f61374404444b9022145a094c2b10252112c24f401380260a042b4457b862e12dc2bd412987620acc094413b8fde19fc09d45e98ce21b522f2c04708b61dbc14b85e38d564d9a0cac58d0f6d00fe0ca803e8bbf375c3d38dc28bbb0c1cb819394833f514406c819e8af74dc42bd8348838b17b424f81c50ef217da0cfd4fd033d176e18b84b72bc64dc22ebc3170eae029c02390508bab4e14a1185f88b9b036480a45c99b3e06746c944a1811612822e2c66f0cda30c22e1d3852c7a57bc15a8c71200d17062df85b38d1616cc08245bf9b5e20346d645bd9826203460845ad985630b22cccd33101a34c228ac5bf1d11128630887010942428a166d079059a41ca1ffc5890a29071632f877b093d040e5d381c9038a3fac24e878f0812100c33486530e8a389c486881d06ca026407683ff0a763e8c071877d02061664b2e8011079a1a6c498893312723e7c99788590b5a031c886910b20e2046c2a28ba48b3307140e4890d103a100c7f5849d0f1e0264076853b0efa3e8c204864b0e8a389c1b296cd1022320470991db0c8a309c0c485990e0e53aa0e2c81d0392100c33f849d0efe1d1471383650efa20446408e131b9638240e2863d0b7719c430a85f08b6f0e7c098959e8b5b31a40828c468b4f189461345a380ee0ffe18b84bd28ca0d247b9876b01b20a2c1ff43dd9e1e0f722cfc621179516667f5849d08061e3c32696b501d916463128c328b1f38dc0998c328afb1aa41a5452d898a19342c688010a5a4df22bdc04d2819156e33f855b0aba017403485c289df15ec2be854309dd15f69158551213115ee90e92210a96425a075c63502c22e8c8d080eb16da2d640988bae82bf15ec0af857c8b0f09fc993457f821642522bec447087630522bdc15f183a11046e0456987661acca4d45558c9a555a29cc7830b4114de26884db22f102f632780bc8a6b0114012452f81a6141e0c6850687a7034c1e9452d8e8e1e7228fc74526b5145e30b8625187113c633584f081af0ebc06b4515898619342c78147263a03540b14511862e0d1a0c9c48d238217b2041c69509d24ccc11981930105142e335866d19b113c63368e3686cb0d94278850b0a1e08fcb72450f90222e0a286c4332475142e1b284f104aa0924284c811189d141e0c1802a89e313c41b295fb0a020924282c811102e2f7a280c811102e33b2279c5ed093d13c640e84f1102e166c5e044f186ca097c12488170b3633421b2d4c506ca2dd2267c81117850d961b2825f0907096c17cc811184d06660da9193013a02140cc806d0bda0be21b2c36507320f46b32848b2cce062407a80b10556591a1b2c36507a211f612f825508ef204464043d196ea0d964fc83652dca09441b9c81116bd0d9612a825b052b20445f6418585c6102c25d8745093a061414a935b28020e9c12b42c989be579214ac1db052a061405482c9102238e46738db91a7e0e1c196418585c6102cafc867f0e8a02a41e884bb03b6524caf2848d069209fc16488111c724b7c0c242c99022326214ad4c5081506160c283450d1239146fd817f1bb9061649a885b07be20446ee40a985c6102c25d81db0d0611dc16488bd268e4dd463580bf025658fcb0694670e5e1b8c3ce87712b9a57e4aa38185052a02a41248ddb1b0a37e4b148d3c852b32ac6648cb52c52330a054c0f900060a540548373064e0d92164c2e3081612ecae982e30d06102cafc847702b657340ed847d0f720b2400182950152133c1b9447d81f230ec1208ce488f7204461e401b8036003c0b1447785c61a0c20587ef09c654e4b40809288df2e1c7208c3a81271a5cadc8092882f0aa422b9520882310e40988738881f127c3ba960c8817102c70a88131c9d102e40e83f087ff15f41bb43f19022385a1f6c8a90946133418894732b690f4e06a802a87a319c43368c8a872f1e848ce42e189ca58720bfc39f0852) (q (ReplayFast.packedGroup 6 0x69e061837501920724345866d102218f46c781a710b2243449c85170d3518f640e8d28834f11a4045863d212a069c8844375902220746b542a5800a5734152405f89c20174356875b0e420c1c1bb837500de517418e805f00490a9635a80c30cda195c35d86bd10220a9433146bd8d1619b418584891b1e216449c86250d351aee32b80c901ba02b4883838d0912114c408866a8caf204432b46b58d6a2dd235bc16121f51ad600284e126fe1412358c81117411abe27293f68d5b243414782b3055a1192352c2a92a4a210a081c00102051a8e33f83208d43204434fc81d19a516fe2df8c808d0b2074640463d887a510a318d5cd0a01188e4088c9e8c2309441228c4e8bd3113499145a18b422fc411f8be88b4309441228c488907204460940eb90223302002c48301d61bbc0024533969e09545f1400581d600142998401018602240ad85250d06389cb06936d016e1d0439e858f8fde1a4c16e87730cce147404c853b0cb914ce002825b10225b12195c251048a1422075c0d5000a096c282400581d6067c3368004833f20446d9400581d6120c09684bb018620445d68c130c463544064832b18de00147138cc10e5e1a2c2e085331b1e24cc686932f2926067a195c0c9097625bc105887910b636dc48589350cfe14cc9be863f2b9104b640b88111b7d03ae075866d01860cac24185a10706163c0968637102230cc66e8595011a38822d0c66d0b2320445e8458f8cda19c42b1c81119210cae4088d7c8417031c09985e9041618fc31e887910ee242c48985670c621682075c811018603ac6be8bd10d0a120c2c88311070614b466e80051922597c2f8887710b61cbc48989352c7e5bac34d867f0efe18f471b858f0b4103ae342881109060cac07583270c22158c5fb800517d9158e24188110d0a0cac07580c907060c9c2b180051c4e1cbc2e28cd68ac7120c408868501d6184419580c907060c9c18880c301ba313c31281ff0d2a158c25d87ef0b12243433f866718ee4df42ab84a90e5e396a308c32b07060c4406182050be20374397963f0cfe145c06485638c6a44b2075c48310221a14195869f16e200145c184d91c4e1d043978483000a5b745c1960d0d0607f45af87ef01d61a6c3e2893502d205ac48389111772158c01280bf067e159c13385b98aae0b722b1d60d0efe389c397868303fa16e45ea8563179516e63f785b90c211a7e065896f10f221dc42d890b122624d45af80eb0d3618fc31e85670e5e58fcb75867f0efe2f540998d6e8657030c60680c3174212ec312852d1972138c0028c670b661a7c3508d6506560e1c27d8cfd08b2356c639817f0cb221e46c1863f121619fcae5432b865635ca350c8b901c6046c1c3949319f91a7e42b85c110b61cbc105963f0cfe360a342c81101da204424186850186141406a86570a020e0c34f95af0c9d1a7e064896f10f221641958c788d0b20440618505064e195a33cd3291be518c63978630896325bc0658f2c877312c439987eb12de032c439887910fa236445683b88cd71a2c331864f27ea4f1a331c8171c01195e40b8d8c8ca3205c6f1464f902e327a324c1f910f6597a322c873283110c614e911e85b710c416d464389b61fb4b5840bb8cfe04ec2d580ba825b1a54002812d1c6918c63bf96ea8c5b032462246238c4a304a30ec61d018e032462c461d92c62d9a2d9c89716e2032c5d042878c3a0a1a009c00f002514b612485b285571624296429f84820a7a0a4c1490555064626081908bf71a1c2fd461983fa57ca2dbc4ab0b6d105e272841684cf137c133422789ae089a28fc4c50a3d061606181848c2b0c5c42146118d262e5a2fdc66b0ff117e630696e8844f05bc11345f789d2217a09ec03d027917c62578802824712f409143458ce20d1211cc2392dcd033e26380ce864313143a28804817702ec190451d898201844004483903a120c2f242a589aa0a92241c81d090614744088e0d0cda169c2d98ba68b7f25bc6b542a58c4a0a9228ec5bf099d0a1e28c82868a37147428d82c28bcb20446d345bf890659c42df8ba68b9313043c987fe8907207424144cf9022334a241c483099d16fe061881d0b7e20442de45bf902216fa2e2c6230b820caa2dfc0c3103a16fc20480c9039237a461385a7086a171406e910f2212118c48686348b8b0324713872f0b820cac70445c18cda215c42c89071272159c31f869a8b7f20446b545bdadb6369a05ed333091a02f43ec42b986ca0ae22d6c111212914d614c8051009a00921b2c0430a690b76349813b2b8904a69b68c6b27ce4e4a081c3170251001e0038f07090d030e08180c3092a16b2075c62516bd030e08180eb2bee030c08180eb096e519c1b285ad2bf620445ea8bb316e205fc5dc40eb820612dcaf280ad091a03acb0b85ad0e8a0b741a640eb8206030c1b285ad2bf603aa2d6c0c30a0913ce3bc84f28b571fcc7ac4599a73e25841a440c38206577406145158a2a39d22bcc81118dd0e9e15b95ef0e161daa1b6c63521350b763a2849d074e4c9a061c0c302060b741b284b709fe138c2cc80112bf60f342bc40c3820612dc27f82dd09c6030c1b2836d0b310b7608180ad096e13fc271848d01860d942cc84b70e8a0b747ea45998a02172440888171c6236fc31085b28af312dc3a2849d069a0d2c24685ab09f5) (ReplayFast.packedGroup 6 0xfe2157c4a909760c4426f949317fe0dfc138825d27062faa12ec0cb209a25ba122cc25102631020ddc4c5100a4d3c75c40d7862e139406b4159a1920f84430415782ae03240638be282af2d2c0658b4e81db0aec63940258c7220e200fc01f01da19bc4088e3f048a007c408832b01da19bc71f825d003e204419580ed0cde38fc27884c7000a38e430686390c6e19a466e816d055e37cc0ac8dd708121104400937d0806524c5e887910f1a35f469b815704e20e3414f81bb1b6602fca00925729660092157c4d50f5211b2076c01f102203b4122801f01da0cac12e801f0812204400f8cdd01da001471c82af1bae243471b81010cf10abe408801f01da0cac0028e3919ba05b434184031afa131c400877f0c1a1a1c254844109ea37cca4982af1a6d0976ac7840881db007c076424584ba091470686ef19b90cae195801f0812007c37780ec866f2ed40628d5e86570cac00f85a1081203b425d856306de0cdc48688111c6e04042988df286df204466e433782da18344088dd70ebe04c422093c281db2044076432b800a007c4088e38863710e425184f682e312942668170803f207400f42bb82624f0a128c15f08c6470a0d1c27106fe3b320c8c37f11dd05ce0b787af206103869bb903080bf09c414e91de80431d741fd401f81c2001400f802100be563c0b9825b16e905ceb3783750c4a389c397960d0d0607f43368811174e032434d85c1126a363c483863d0ace155c34b877300ce01842de85c51c110186156905880bf0014070801f0042583402f82450d3231ac35093b92706137c0d187b91022339c5b08ccc80bf0014b7080e10042204402f86a101c20dd400283f10c4a007c01080611b962434709960d0efe3fd42fd40618cda11040308e13026a1afc43586ac80c358343bf8e270e7a19b402e8441095205b434d87c504a224cc26c8271265e369c31e8d5301c6145a02fc0052dc2007c713873d2c1a131c33680a90c1a017c48680610c5e064434d8933127224dc997885910da1ad4195845929261c84a0087b902e60c6c3e983831981064648680a90a1e2f5408093291771017e002801f098e389c054860d2dc21d04b06866d05761a6c49a8939126e244442c886d0d6a017c317879d0ee20644a4981a316c2371c35f8df68323345c35f8d3a80bf001400f80a90c1a0aec33696e10d3624e442c893710da1ad449988cd265e389c3a08535098e1cf4b06805d0656524c02f831b198e33040c88ccc80bf389c39e960d098e017ca00432b8c1a32bc2968e771aa6343469080e30ec10aee002801f098e02a430696e12c1a1dfc336850f0d622ecc0b684a909ea11045dc949317220abe13882518d361f1449a8473283d008600280e1003e0084157825110221bbc64042af80420014070801f0cda204415d86870c1a0abc00286ef003d0aee37783f080430cac01042afadda16fa010c00501c2007c010860d102216cc06e8633221d05ce0b18d830202359201bc27122050086336802107e212ec4088d871932339c257896f019621cc43c8877265e22b446281731bf6524c69f84492652377413881312a6a0f2c23c877f066e1cbcb75401f83920aec306801f0d0e56bc01b42398c46203432740378392138ca708811055d007e15d860d0392195cb708501048a05b400f803716c618bc99486c0806f195c15d96e1003e204432884a90a020aec0b6824503f607249c180f10992137c09688490346198c18888811e6a00da00fc501048a072411c84b5003e14c4335401f848a203400f93f50c4508e6306866d04720abe32786590ca108e640684dd0c4608e42f4420b8a3246ea070c0e104161d1471382af04a2531423b42af800a0384157820b080619fc24e877f0e8a389ca6288111902384c09985f8855f53141f8420ba98a0722070c2af080619fc3a28e27000a2e1c317844f04160dbc350816d238e107c070881119020e94709420b880619fc002862f170e1d14713866d102218443618c4f19c6082c28746c38e8a389c308800502da0b24360c1a3238d113e1f887451c4e0084201867f170e5b8433695cd102232646738db909b21f1432c816b1bba4ca46fd42af800a0aba18dd3c72d862122157c1c9102e113c31180f1102e1404157816d0c1a091418d444f8a02205c157816d0c1a0724b70866d089d17a64088650889f09143e2865909b2137426a85e91c010c6e336812d09b21f120c8c16f0f520c6a0acc3a902b23a6c79f844f03211afe3c495de8d5f0c7435746bd898e210c28b831f01a105360a68e8682471fbc9a681230ca63f3200ac4e700291aee27380928d6b363c0458cb9089205b40eb40938fde1a0cb40809318d5033607a80cc8d5b183412294bc8bd3378c2f48dbe804309441228c4a800b008400284088c63517418345a7902230ca002c0051022008440b95cd1c7d100621a84a9073e04d4a484021800a08d40104041888212a402042a58dca1ba4b7540218042169c20082a48b4f205401082f90803001401095cd01a90a9640e8c26834f0e341994021800a008461a80f10801008601086a1000a00843184163902232e2010c2a50d6a1a2c061866d000a07241ba80c9034e20442d386831c4e58349b6815b2d0231ac39e80210a2e147402e81628b4f0dd406e8685220e597c1c7885b0b4e542228bc75b1e85))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c28284bb076a143c32781db063a07f4341960d1c4e1d0429282ed04390c76b6e831d10222dc45ea85bb17950c7628286510a1e193c0c281db03f6007c1b984bb0c52519c40880dd17a22dc45d0831d177212ac4b7831110e655342cf8ebe8c9f007c1b984bb28ce2044327465190222eb2327c4f5177119263408f20877b4c841de46438622192231fc35100cd10de2518437072213da17ac42505e918f625190648c77204462b4633902232ba300c8111a190e2e31b825d0c66058a12ec811199900ae2839649005500ee1c5803b04e211d412e45c9873e0c44138829d084a3e3c45f4445895209c422243098c020c22228c451075213042e487932799084e4618212858f109416346399022331a31bc811197209c46574445873e109422242c789b20b1a319c37f053a490a17cc81d05f118b64088d288a6b20447094497892e319a0b9c74502e50b4e1cf842505a50606138818085a713541694499895614d212ec4af04b9099e33a826686ab08ec1aa40bb893202ea000c14b0001179626985e48c4b19dc9a546238d1a55a2009c28b002500e63b180388897112c712460d89765002100c5cb0c19035e10080d68c2f157c6c8424b876a092a2f5c3b50bd5007e0d5801e8bef0124af845f5898a54a201ac7f1006905660ac8b568b8b57342af42738a7a09ca152c2a50a4d16ce18887768ab710fc138838d13e913a6371879885db02dc16e4181871a10fc17640e9830203a224bcc7704e2315a207c5890c52156c09d431d8b662f4204dc4e903fe1fbc63586830136131c09f8ed9063a103a1f1c4572c05093e3d287a918f9080eb38840a831707bca6485f7008e0f8a014c24f0052188c78a4001897e11740c580012ac5062e22e84bf075250f4101818b0b0a00aa23dc62d1eba32ca1f0c81119c5080e10186ae866f031c19b4101803e001430b80d5103a2434080932905f1040623d81010c210f6e2e2834482b343240ac83e1092e0f6a0cac1950be9185e1da82350c2d092e1b08617003e035400f824b0c2208fc14482948c471c54a64424b8c22092c17c46178bd60d842d0801f01aa243430893290203204461c8101184518464088bf6896312bc25845a1903a16822f5c5eb2bee183400f847a8c1b0014afb85ea872b158c408868b17a20e546be45fb9022198a2fcc383287d17ae20585eb0abe10240618375064e2dd22f5c81d06c2133a2f2c31106fe58822afc5e50bd657dc2e04471902236da107c85b0ac2157c107847111b517ae00f84828bcb20446c945c5924259aa2e0c81d0bc916fe35994088833207420c45bd90222eca1b0c81d06c21064271937f0bd116764088d5a8acb204463b45199022306a20cc8111b950d8620c881d0cb60d821b3c7a917710d865ba85bd0ce20954408856501860614b37860b03925b5424e84091c261dfc2c1869b126a244428c859c82cf2334458838708660d9c1b081668acb20442de86711ad659ac062887910b6242c49a81c9121a10247098617068a18fc2b285198a3238222dec65b03920dec23b426d9cbe1dfc1364419903a106437785a1803e0be220cc6ed03910d76305861719250d66305840a86af188430b8e2884db33fc9d1826c845707ec0b5822b044a0d641ab9622859b0e7c26995b52acd039e34887ed09b20c44254896f10e64cbc4bd88d927ba316c1ce83a3074205a420c87a310121d3c3a6835d01cd0b2e16682cb05ca448a103c629040d162e1e094390dc61daa278d62728de1daa169c1771e9258ea163c39f053a39dc0bb8f48858b0b14856927105a64932162c2c5058e0b7c85e42c5a52e0b1487644b5996e12d466244938cf654d220ac1ab09e10ebe246849308ae1052161c67f080509ce34985070bf906ee33f878d064105ce33f81ba82871a340b940e9875e050c2c540e7862212a4258825d18b61cc413980e901ce0b0a2c0c829119e1432236c61b1c0d038634682270f5e05bc07041d58952230cb16882881db1374997897b18b64f7407181692caa287423640258262075401280ec8a7334541cf8d1c8a6b04e43c495e90b0103e66de8dff053a350a02ac0f90a6a1ee402a8dfe804b009443445358f724c1400145318f1204e4a0c936f2c6d13c6309846e896b09c465643ed90b62c74104863b07d90abe21d82ae894b10e49aa831a88d711ac9f7446d89ca1a92233c4c70d06584c29a444fa1624a8cb1d4445ab0a04e49fd41f783de17ac0fb433b84e23472097c4e720a9008e097833b00460e8c1e2442b895655d43c48fe0883f55d4af38580857705040a7802a8543160c30282a0855f111468a42678b0614e2122c7a70a324b42094c67326a1022623382bb08ce0914157826101122d745fa81fb2b9a57ec0ad936d0d06303c2928e272c1a302c05f84d90622039405a80b70e821cf41c18267184204a462087a70b1e3c645ad42679c4e1cbcafd8c0b0fde12e426f8267093e310460c839d0fda5a221dcc31107710fc61c883f087f71c74047907887e310ac27b43a5890a0c7476c432b80ce4df2157c467048a0abc24e877f092a30dcafd8beb16ba02b416481bd08423084b088c18855f119c12295cd08ce0abc5fa82bb8dde0912157cc0b08ce091461782af183206f45ae42af981e13640fd82af184210a41cf8c410f4e1a44321897f1102233c4048c5b06c6) (q (ReplayFast.packedGroup 6 0x2dd400fc05f003e00a44868005051a0d84285824b08b60dec2f586870abe08042878cdf06de14240fc825507b60d1449a8163018e12743a283ef0efe4ca413f825d0c660e9c1f08387053a160c7f7820f24f900a600f800506c218e200fc05f003e2434146824b06f62d34002855f0bd60b1c00f828d0496116c02f837b000a157c10085eb121a12ec30580291fd612743a283ef0c561e3c99484fb04fe026424683a71ee6328a014c01f00be0a34125837b2dca08fc2c880050abe136410085eb0d161ac44b78873265e39dc1148169005220445dc402988b612ec22883a9292600a200fc01f000a1464068824900be001406a95cd08060614305855f0cd214b206ac0d10492017c25d800501aa03ac45e960d2b9a519ca3f855f00060c9c2ef40eb81aa034402f80050aca59ac439932f020a171206ac0050b39034600285bc80bf001402f83610a01017e282805f049257dc080405f800a17a202dc13f03fe1a5c04e814907a202dc093403584e2069c198872f08f20f24b754005806a168401a805b03fa00141da8b750392097c12486832c1a389c292960b26da1b8c3ce80b70ee61a5c267403580b6001402f824904b600d406a958f0c2100d6002805b0972519c10d805f049203c40fe83b501a21a0cb068e270a4a4db4afd9547043e1b8cb36879d067e0064a4d803509c603ac1c5863281a3001402d805f049256bc280405f80be007c1b9405f80b612e4a33821b01e207f41da85050ca21a0cb068e270a4a4db4afd95470efe1b8cb36879d2c4e006405a86b1293600d425484c909c620442878bb9172207ec2e4405b800a017c00f805b000a0ed4068819f0236047c12a832c833f0984a628532823f034402d83b50d62046eaf29547091a17d2068c005003e034412a8295000a034402d84bb28ce0954124832301ba0ed42b180c9102212ec62789f9286232643dc845f049e58e424b911c81a3007c1b9800500b612eca33832301ba12a4ae686510b225b9418880cb03f208fc28789f92862076c3dc845f10222ee41b38b91073e134c76a858080bf11f45ba405b800a141412a8238800b046c2d0811b000a016c1ba8185093a1d14201877f1c4e19fc40e821c80b7046c5ba800500be0ed419184090192047c060819f0d06131cb068e2708ce026c371872f0e7a0344b36879d00b6105c15b8357102a1df215bc11b05ce19b400283b50d3624d448382b70b72159a173c68b0d121a7a15bc66d08165b8434d8933265e204434f8e77103a37a2068ce270e7a131c32480d10a2e0ab43908630833f046c5ba805f023e030420480c90646001406e812d033e1d740069107071e1df409d840f0ade145a0cfc3590259055e707881525bd04b65ba815707b61a2c34482350d3d047e08d8b75081203242548323000a0ed40968271071a067cb068e2708ce1dfc39783330ed222ac45788a924b2231441a88e5077e047c17383c52d9a11cc21b419f82362dd4096840902ae59ac01d887910b20efcb66411b80be5734002c1c900be03c400281c92bba017a002c1c902360b8c002823905c627e432b85010d16141463c862107b5046e11c8bbb0a0a195cb35885b126a0bb463c405f903a046c0c2805f033e12743a284030efe389c33f821d902232041848e12833f017c0e44165884618f208dc05f0b82017c1ba84a9039208741c1831102ca389c00f84090e5e1d0433680c9064e0cd445788e1106a159c08d855701c60be440881c92c1a131c34181fd0fde0ed434f82dd0d2e548c10d812682cb017c2d0821d00be0dd40ab80c506220e0c338965f10e64cbc08285f10e5e0ef4071881103921a7cb348165103a37a40bf853482cb1a5c33f948126f9055e23b88150d0904b640e862c80bf017c0968157092a57ec24e81850efe15e4184847082af04b400f8483043a04b40ab83b500be067c25d95470c020e341388164833f04b400f84832a8e04b40ab819f0c3a037402f84bb076a58e401b860082af20446a8412d80be08741ae805f025a08740ab958f2a8e001400f82b682af12eca49801f01ba551c002829505ea07e4255815707be21cc1ca881118190e563dc838306223abc89a954d2836307a096c05f043a04b41aec4952bf257ec24e86690efe061434380c3298a0e5423d83df06ba14b4284447b90e6216c9978935020a337c34d43958ac60c244088e3683470e1c1c18ca0825b017c00f821d025a068c002958f056f0bd4308866d064e302429641a380be04b4713960d09760ed445e815b28ce59b415b8765002d04b600f821d025a0a5425582f507be031c40888791806068c60642f5803e169a096c0dd00be12ec1da9639043a519ca12812d08f618dc3198387223104b6082812d11020e1c1c1885b0c760f7c67b412d820a04b4441863b0ac6234433683270a5a31743e582f4865b204463342c78c1614b2096c32d0729017e096805f003e551c06a405f803e03541da859f09720b1ca62966328ce122432b85fb00fa017a2cfc2c7298a2eec10e84890472195c1c3827109563b4cb2f42c7803e0874244850101aa04140728881110a216c45a82c70cae59ac2f282392c8217ea163c4b7030a519c16385fa843f5114a7a821e85db1a1c304869a843b141410e82ed174d0c76188954c85db007c25d837313f250c4a3381db0b6a000c4088366843b) (ReplayFast.packedGroup 6 0x384424c8dc880f30014aa380c3037a09ec03c823f045e161c127c745039108be2468319045d08fe11f8079897a1174a6b83cf04f21c841d68078847f08fc246809684970014b494249800a32741298e1a848b0014675823b193908fea069356847300146b187af1b0908b61808460843f072400480a90056583471386e32c1607349b6868303fa0876292815b016e163a10dc0052779085e002846d1c21083e0028ef2840300146e487891c21079e0028d692d1e372202dc05b037300141b44195800a12d20c6c0052c1d06160028d691f2a2efa0c1c0051c22386c6f282451c1505c6002812d1c0d0566002843b292904fe3208170825b00144098e2e813700141578dc9087e349202dc005177e2e7c1c08baa80b300147038bc9071236aa015c05b2bba001402d8353001202a445e802b025a030c294859b0f364eccb208ffd0bc60a5c04d80590159026e00480a9014e061409f818303e10166a9d818d00b259044fc86930a7a09d40ca864d0eb254e404d81e702b1061626185ed07a60d1a096c0050056016c1a988bd018657ecb20879b276631c42f182972a7602b40f682c51ccd030eaa3805a8057016c1a980090152130c01580c3027e551c09683d30bda4dd42aa81dd2bc65452096c02b0012573c054402b825a016c00480a906a6130c0c281eb042e034c015848b09fd06a6002968d1a850616056805a825b016c00480a906a60064139864d2a7207ac05640c38732130c98e82170a5e155204dd23523ee48949049231037248f202dc59b03910026004805b2c5e00860e4837b00130014004805b034603c46e4400980b603c408d800500b6030c010800901364e92010c0c3025a131c0108813000a3794667885d11aa086c48e90b11c21008602d8c6b2d0204fc010412d800a4e92061c05b0186002404d81c88187001402d80af0186386c6758d8b08765ae4347824709ea23ec6ff88e311ce4cbc4528e8f01c61d74b2a8d43030238ba061c005015e016c0fe84c3062e386c7298ceb2c1a091c3a282570a3e13d475c828301a6030c6ff411f800a379427a8cce815f00145ee406f800a382c6b48383062209b202dc05b00de185c002837b1f4901be02d806f015e047c271935f02530014416411f823602be02d806f015e138c9af80050126377a057c05b015e0dec0e440af800a525407c406f80b6047c03788bd2bee00140948dd880df01bc0c28819015d01be002806f02520dec674812d17b5047eb20805b0236590400280f9023e068e0029494830b00140c2806f800a01bc45e8dd906f6391a037c00501f201bc08fc11f000a06f4123837b19d1047e1bd8bda80df00145d88dc5198a522403787a908d6047a0c2c185097e067c0d181bd048e086c67041a3800a2d8c5e9419f800a3c020c2c0051d3104a60028bb11b8a04a46624149800a35a45df838306221e0c81440f9800a38641bd8dc8815f00146678bbf02523792037c0052d5e2ec202dc00500b61fd403783b50b9607246ab88bd0b6a115422f879b2766058c03e929b101603e202dc005015e409402d806e815f0014037805b2b5e386202dc7ef0d0631acb05936d2d02016cb06406f8292001445e83b5015e1fd43cd93b30b96055cb2081850f7201540b1806e830b172c3dc8163259505d6002921680df04340898115232a452c03790f282c700148224157800a202c5ee4149815e046e3fa81c880df01bca1540af823602bc092c00507d5047e1c484cd048e3ac4749411b800a02bc26684a3023e2f6c67483890235047e0578125000a05242cd8cb719b6583471380c90efe1cbcb2788ab12260014b058c6b023e33820a4c389099a128c08d4125800a2dfc057411b848e3a4c99788e3290502be002811b015e04946dd811b015e04940028bdb19d2039400288bd1c8e59042278dfc824b12e49b68c6b2a8e57ec05f812b1c4e519c3978125000a34245d58d4f1b3a0e34b14412598d612e4a33960d024a1fbc0fe936d1c4e0cfc24f84c92a8e57ec9f382b5000a31ac09f84b928ce172c9b695fb27ce06a4713872f025602fcaa38149170232dc66581a32c5232b20a4d60d0efe57ec34184b91dae0ed4b4095470522519c0fd814901ca00142e593050f7245548b681770676358a0a4c005173e2edc5c784a90b9102be002811b1c32582c0028c6b02564db405f86830d1a1fb45778ccf1c162efc6d28e1103f6137407285830ce65834713852508061dfc39780af1ad212a41c18311262a0cd41d183a1114e22ac99788b111be244c11685f90ab216940ba874f0a3504b66fe812981ca113a08dc1270972519caa3811a824f001470d411f825604a208dc00517ba33ac6de80f91a8637fc07282d2820b00145ed4103abee046a080c79100ed03ae31791a081ab114ca2440d1898607f406840c3862e13941a88077018503461a1875d01870c5c272835126d20acc08180790691017e3a28321062e39ec75c40298882404200fc6190151001640e800506c200a400f84ce8053017c068890d0052007c00284090cda03541ba80c3093a1d142018feb02ae1e3c71386530a5a168c2af40d580be0354068802904920dec08040d5800a00a400f805f01a21024193855f121a04b406a881506ad0356014801f00be03442048005064e157c096890d0ef9034600f80050831017e00f81c88053))) (q (ReplayFast.packedGroup 6 0x129c20841c389960fc20dbd0030599065eb2d857c832b06f41e241938d22137493a8228831f0eb411d83668317065411d836704e20d4a0b3c33b2b5e0dd20acc33b04760dd20a9c235075901be1268131294601ba0a7cf83281d0536a0a856304860c220a4c14904d611920a4c4b90d064df439e88010dc607f4004936d043a02a2084c157020a0424097d5cd0b1d04262278109065a04bc1e295af08ee164421481fb015e17943f682cd02d602b422f8308825f055cafd81048213055c082936d017e31ac09586830b22113c1cf8425021257e41e2410989520c441bf82712c0e0cc207cc387070103ce02280432e09026e302850e80df0e7c09894ee80030004037842f00f3204c296406f821202240008159174e10840de8149075200240a584bf16c60dec054956304ca063c20d970903dd0006084842108e6158c000809b06de06f42198533075201bc11e8009029612fc73f9633271e4d1c1bd80a9007e0994326864b031e0f4c2fe807503dd01be1d4812f05aa061c9a196692ce221040cb865501e60dc438a836b1a060aec0c54001824e158c0848473084200042d683b500f205340a782ed02a601bc07c41538392158c03c83a306c20314093814d098203740a983ab2cce5994042848b04f1054e09385330f4e1ee424c846b0c1e4514486862a829f04242398127000216b411a814d8ac606f41da823d101603e2000c127021211cc210800102a601dc11e814c80ef139415481872b0e51241d783b101e6587413b8076829b00041b08563029a102425584790d2203b4439814e82a704242398563000205342048153021249ec239415385da0d8425581270ac608f423c8ebd1102216c0a7c82108d905360de8149a4f609ea000c21f018600040cf83b505da052407c4109884206ac2d385a3088e110420483a9024e158c0de8503282606dc0e181cf03fa161425f819f09ce59c424c846d0c4619cc48d891104ce57b4238877f0fde173c0a6892481df08f434b9343207201e42d2823f04ba05040a980ef029e0a7434b93432072059ca91962b03c245d408490be82cf0a7434b9343207258f494040ef847a1a5c9a1825d00f205042199039047e02c425e87a30f720eacb3381892cca0214071848b091a0a2c0b383e512d61dfc1a380ef0bfe1fa438e817082a701e40a0823d0d2e4d0c12e9039047e02c425e8e9f02a61ee41d596672cca07dc042848b2769054e27c814f8f4e09220a0c36f04a60cea058c14102a6053c0a595f7047a08d434b80df2cd202c404e81932cce58d40ee81df08161ee40b1860b00f208fc12e962b09f20d0419a83270c060cfa305c51b0b22158c302842f25b51826405852c8c030b9c40582d88bf715ac33345f986d217c640583428b9f173c263872b26d900160028f368bd70014a7245d9800a176229cc0050a710226002808880ab001402a41bf800a06fa0a8c00502a117a600288648bcb001444a45df800a29d22e4c0051ff1171600293b28b830014b5c45bd800a5a2a2ddc0052b8116e600294be8b5b0014a4445a7800a3d420dec005037916960028eaa8b47001470145a1800a3eda2cfc0051bf116760028b368b2300145db458f800a2eaa2c3c0051a9d160e0028cbe8af300146dd4567800a38ea2b2c0051935158e0028bbe8abf00145e74559800a36722abc00518f515560028dc48a7b00146f84535800a37aa299c0051bc914be0028dfc8a5b00146ff451b800a2f4a28cc0051c65143e0028c368a1700146fa4509800a3842282c0051b6914060028e4689b3001472444cf800a3612261c0051c5512d60028c968933001470a4497800a3932244c0051899120e0028cda88fb0014665447b800a331223cc005199d11de0028b8088e700146124471800a3862236c0051c1511ae0028e0688a700146ac4451800a3752227c005176110ee0028c18883300146ec4417800a376a204c0051b910fbe0028dde87d700146f043e1800a30821edc00518810f460028bea879f001461f43c9800a30a21e2c005173d0efe0028d62877b00146c443ad800a32da1d3c0051af10e8e0028d68874300146c04399800a2ffa1cac0051a290e2e0028d088703001467d4375800a32b21b9c0051a390dbe0028d2486d300146a04367800a31921b0c00518fd0d760028c9c86b300146424357800a32321a9c00518e90d460028c94868b00145b74343800a350a19fc0051a710cee0028c54866b001469a432d800a2e3a193c0051a5d0c260028b5c85f300146d842f5800a31b2176c0051b490b9e0028ce885bf001471642d9800a33aa16bc0051c790b4e0028e52858f00146de42c5800a362a15bc0051c5d0abe0028e1e852b00145e44291800a373a146c0051b55028e25780a285070a0c16c82df1ce90a0e74482d71fad09fe3a1958084e702cca65402588820092136c67b018e09343e8425fa3f616b4884423f800a36941298c6c845f030caa3822f047e025c240848d049f093ca06834c847f030caa3823f049109760028c7b04a6379212dc0052d3108fe14080792a8e030c11f96650902123412ac24f069108fe140840b03921d141a580bf058608fa117c00500f2551c06196672cd20154117848d27c508be002840b291207243a284c5069209bc117423f800a204c7088c7f083e3722117c0050392100c33f85d904a6) (q (ReplayFast.packedGroup 6 0x52ec0cd82b908c64352114c2b70f4e14d210bc211042b56bc0e44211ace2009a09bc32510ee21b409b819990160ada09bc1310051009e0138199008e022409b8211004e0554126832510ee23143c285b684231824013419990160d720bfc80b058904de0368129004f06641ab8155008e009c1268088804f06640368137004e159c2289671092a14f40bf8518804f06640aa823503e2009a105c617071210220f8c46d07120be2013c0472ce208d409b819900da114425580890ace11b429e8131093a009c1cf877f094904de0cc8155026e03141d34137833204dc1d341df8266106209bc047011212bc0fc819902aa01b42b3845102620b5c104887310f221dc42d88ad118a23940ef8137046a59c42368537045223ea09bc2d70fda12ec01a8335292614f41cf842709ae236409b831105f1077e16b87ed00da11440aa838f070611b417c86650c1a14f4210839f09ae04da0e7c0c701920d9a0ccc04701120554036819906a60fbc12683eb017640e4b3886170aaa136c0e78409094e144c216838929d9073e2629424817701b405d96710aa902ee0368353008e02240aa824d08a625bc42d88e507d6135c05d9391081102ee25d84e300da0fac26b8353008e02240aa824d08a625bc43988cd095e03743f687ef018e07e40ff80ad084206d446c839d093e02ec3d38ee28177114c1a9861701760e0c0b093df083106d618783111cde185a0ccc047011205540cc81b509560934410887710da073cb3881df046a07c20fdcd7107060a320f8c15501ba011c044824d0956208443980c703f21bbc29982ed07463a9418e40f9870603e20e7d67102aa011c04481b5049a12ac4108877118a06640e784710a6607be2e885b6839f05540238089036a0934255882110ee21b40e781df8a5e109c098824d20220b7a0e7c089049a12ac4108877118a125424e877f0b6e142c1978534836b06641b086ef0ac90666023808902aa01b42768259087208d4b38802703320bd41c493588333096406381cf071204920aac15502ae04120aacba7008e0c24036844f02aa0d1409884ab0976157c33d8199092a19fc1e2880101961dfc1088877118a16dcb1b859129260cb20ccc155068a01b42278047061204c40b081898612146c30f855f052a18d4152820a82ab56bc5d340fb8aca09341e740bd8fda1fac169409d8aae09341f0406d8dda08d45d380fb008e1a540ff81bd0a06037cb388199036a055402d809d010a01b4999855d017a1244044821504b2178433381270a1214cc2f7861f0f4e4b0207dcba7008e06f428180f598d6072206fcb630341036e00082d4808f27e4023817080af0dec10f4047842e27e47d380f52ce25994264848d0902599c3148189008e087c06f81fb00ae1aa40f8805b0576036c02881ef05fa5b4206dc0f513f2011c10f96710c523e9cb3284c9042e599c240848d01be015c0f882bb04ce000402d818d09ee239442d81df091603ec0c48695010a0a64b2386a70bc607ac15e80da83e3087c140824e80af27e47d380f50c5259c4b339665090212340f88217008e087c06f81fb050a09e412a821f0392037402b965b0ffd0aee10f825b076208fc124825d073e0d8428483a30fda0872142c9f91f4e03d431496712cce599424081f1042e011c10f80df03f6122c0c480852c8e09e60f581c907360c320fdd6650916599c07a8189014207a416840df800209942e1846103f6023c06f8f0f11d208fc5f3825c81bf4254859823f053a0972023c21713f23e9cb3881f12cca120424596670756037c1f281bd010a011c142804d0b8658cc0a0823f1726097210bc9f9174d07c6b3284812cce59c407a862903121a542ba821703e259b4a3f85fd0c9a163419541f1842e03d44ac96650902122cb33818913f20eac06f837b010a09e40f881ed07ae015c06e8199174d085e4fc81c883e30f740f740f593f20aecb3380f501f6085cb3881f107621024299839f070907c6b32848b2ce2599c0f882bb031227e40f9964708c2028404243858ac6087c1b08409000201a4284842b06e3031c2364217acce03ec07a89f90576087c1b8821700d259c4133421793f20dc415d821f06c21024b3381f10002062434a838504ce142427381392d42085c8dc4371acce0ea44fc82bb03eb087c2ec41f193f20aec10f8fa7031203d407d83712ce259940fa81f108c2132403483b105da158c093840906c214cc284822f0fda0e7c10e83a287630ec41298ba68763087c1d7c81306b90dc607d80f513f20aec10f81892ce207c4034837104cd0ea615d89f900023e9c0c48695174e0b541c2c5752bad0dfe10686770a310dc62ec89f9057603d407d8069174e00047d382d59026129c16383eb09b20e2426694dc85770aec0c4966701be07c215dd66707563e9c0c489f901f60214050804304ca58cc15d96710baa0b54176856306c214cc1b78199053a0e8c062911e85ab27e45d382530bb10aee4fc828b837a2e9a13bc51305ad099e20483610a6605fc28441df83be155a106c4a70a26083422881390a3109962d285630b1e0e14196424388da0be4792853c845311b422884230a79087625581f90622031446c88732ae907ee196836f06e60cec1ca833f0b4a0504a0c81f790ea18f20efc5130a7906660de819901df03bc28141dd861e0c4473782ec839f) (ReplayFast.packedGroup 6 0x1b420587b902de06da041c083087209640de81ab08c6056c8ae408384b206f4041406f80ba0254030801900de06ac281814c80df04cc0d58503037a01bc041c19508f501be0d58503037a10e40d5935880bb0254030801903560174281809102660e441c4815300de11f42ac808306e5054e0de847b04160e54041c08304ad01be2658745098a054c137806f09120cec17a80838502020c02a4153873e132c3a284c504ae0d240a982f482671d1426281ab0a0606f429983610812109c1cf813305da134c037826f0692054e187954503dd01be1cf84270956550ca01806e8267095c236826f092502460d58503037a06e40c4819d073e04cc1d18361095207e406281310122049a099c38f02a501762cd805d071e038640982c480bb06e40b380e12c1a389c02e847881c3389c39e86830a3a056c28b405d83721cf40c4816708ce0674152839f084e049c0d580e1130214243a5805d1dea118c1568132833b10241c7845283030254030801903021d1471381ab0a060154036821b08f1060604a8061003206020cac06d00a906060d58181075a11e423e9413085a0e3c0de9358830306ac03681810a0601520c0c18100a90626299838f077d06062058259021a31ac0938533074604ac3d781810812109c1cf82270952233c109960c830306ac5b187b9082a18bc9604167841e06120a6c0dd220e050e0e78179074d04ce181836501490256030818108e1018600c8061012a0b9a07dc0c70acd02760368496812b531404e86ed0a5e0b4c26b80bd077a0fbc213839f2b5e159409881f909c606ac02a87a70d2a08cc082828502d2075404a409d835656bc07d810480c300640d5809d00c224340de851b0b2211dcad78345015e04cc0a68195039621cc48c814300da076a0a6c1bd121a127405683d90311018600c809d00c257ec24e95f90efe19a40a694c5091211ecaa085b6829b0184afd95f90cd2125424e877f0032059c04e847d0a7a15542ab850b07be04c443b89132bda01b42cf4117875a56bc1b340bb88f656bc1a9406180c2006437781672b9a0532030c01902ce027425d81f9040a037403083ad08f611f42418f5d095e0f7cad18ea510e60c742c140618032059c04e80bb0aaa14f41ef8877122623144368131066e0efc10280dd00da167c08b877f0c4a010428583730cfe1e34b1f87b902c6019c89a802900c207ea08bc4bb100219fc20f850a817700640b3809d0176114c1d383df10e6233403682c5044e133a05dc4e3040a037400c8167013a06ac0bc819d08a225bc43c8859036a0e54045838d022e038c05d8697046e069483a41b588a225bc43b886d0976089409984190cfe58fc400872f0e7a017403081b50c2e0e0c258422587ea01b420b419d895e08140bc80dd097606ac1cf84270262082443b88c5078e1dfc400867f0d6d059e04e84bb0b22157c084844f068a0e7c2138131095619ecb718877118a0f1c3bf849d10020f1433f84010a35027625d809d284a11da04ec09d0356059c25d95a3049a50940a6c3ad091211ec23e84830b060c441c180c90952389cb068c6b073e109c397877f0256582204ec1ab02ce0534126809c82cf57eca628260813b02741448488813b0ed425d95a32b5e138c04e82f506ce03741ae8357265603243d3816700fa0a7405d87b9224d05363768476803306ac1108019029a06741208261051204220cec2512b9a0894348819d050e125433f963f0e5e0a2c29e85590aaa0efc75e8311070603242548826851710d4145419d8b22113c2f2819c850f0894ae68251015a1084143828b8d224f1c441886d02d60fdc94a8150850f14f42ac85550a163af44408911050e14d2128d5cd044a137434881ab121a06f428d85910b1e05ac9e38883110e23444c185e50c3e10d416d83fd101217a41ad84590c6a4a82112d5cd015e0904112816b0a59089629684d504a20af41124251886a220c4369295056d0536169852f020a09040de83f707dd006615c81c902d606ac110814d051600040d5825108c651440d182d10bb21494635801927250b460d5820502620e5a0d1c1a308110af605780e5058d0ae629688130a650a96036840a851b07e4251828c8533031c9b9414fa126053c8cd428d818a0fb2048c4d700de1fb40488208850b04c4062919b2882441a13cd56d074109560de83df0811093e281934304f5085e0de826684230844220843f073108461ca8449087507fe2df9458839b239442d85130acd064601d85668303204c169403b8002087c01d825b072a10241a9933f09a20faa01dc21f0002073401d833b04e20e3c0c08fc50aca087c00081cd00760cec13884a9019206440ff82f4830322ac4518001039a00ec10f833b03020d620ffc21f0002073401d833b04e20e3c25480c906660cc4397847503fe10dc47288c313ea1e241a8867f2cfd07fe11a827a80770e3c129803b12d213441a141cd8646087c06e80c906de0734ac4946f07f611aa0e6c21f01920c8c0f3818501ba44620bcc1790abe032c1a24179819203141ab40338dea152c0bc80330725066e37e94f882ab055417684db024d055626884cd058d01b603681ff042e04ec2ae85250421033e148878505bd01b610882170d060554ad7804701120004036869503fe18d422581712c1a389c046966d039a1d0406782dd0672)))) (q (q (ReplayFast.packedGroup 6 0x62c0a6406180660e541c08539066a12a4064803b0976016403094310c1a0d0c0ac83750b660e2a030c33b09760dcc29c839508425094215815906ea0cfc41084d50cfe21ccb1f8801265e23341a181a90e821e341fc8ebd18b6026414d8fbd071501660a480ac80af114401d8452806757dc0de837b01de06f41bd827b01ba050c019840b046a059c0a0825d047e0a7488f94c118e258ac89591350ba64402019c167028209ec12e8fa72cce08fcb1e843080630d441298508804706341b084ab08110076163828d0589001e00e801300ba008c22e845f043e09ec02b80070eba00340a6851f2a1e01a2003c05d00260074011805708be117410f827b029a008c22f801d00ba004c22e821f04f61d14003827f06960a0417d82fd210615d429584ef02e1001e02e800700261314191801d0046117c275805708ba087c13d80550d261fbc06c950f285601648498031240600cc140939f09e647f40018551045100ce9019093057e47841838033270a47fa02cc45d00dd015e22f845d043e09ec02a86930fde030402b84c500c20364a87806909d60164037c1ed03c202840e240698e8a13143ae8257062e0bbc07e837680b3117c22e821f04f6015403080d90e8a131434987ef09d650ac02c803100d207943b58403093a0aac2b9867f28fe17ca018c0c100aa117c22e821f0e420bdc3b3840f006101a606c80550d2601a42ee876a80d3543c06c80c100aa117c22e828105de4e7c27984ef28d215cc018c267002e00c2030c745098a030422f851f069a0d2c18c828105f60bf428390830aea104c02c819709dd015e060845f08ba087c21080dd0286015c0f6822d2589015e0c4819d073e0154841856f0276099c1c782790bb1008e00e801300ba02b40114047808e0e0c1df842908a5011e2ac84290c2d008e011805704f5008e00081bd043e0084262874523f6008c884825f069a041c9f4915c8047008c00081bd043e008402384eb23f613147b487ef01b250aca87915d0216425405094cb00b213cc2f680b70b3204ec0c183890061011e8fd875d04ae147c140940d06ee4574178857e806306f406d82f48043037401040238816002413d80548043050c884401d80260174010804708160024011824904ba08bc3d780dd0062073c030845d003901860108047081600241178031039e08d40dc823f01ba097412487af09ae1fb434b825b073e018421087b905763b44409867f06c20e8c2558311059a4c540b4872f046612049be40618042011c2058009045e00c40e780dd04ba09243d7801d80020072018c46d04a60d5a011c05d00260084023840b0012008c1d781bd0042011c01880390cee083443988cd037a00040b180db1dc601e201cc81309b100c601085b9037a19fc2018031033a114c00089690bbd00c633f8021008e100c2ef80790a26108c2dc887310b62334472816511f6016c16282391dc5008e02e81bd00260084023840b001214cc236840906c2049c1cf81f9095609543f684d710e6236401185090cfe100c0ee83a28047004c010805d008e102c0048593042d008625d9360803b1ee489c4013839200641e7954706d214bc00c83cf00ba10cc00e8013037e116c99182d30af216843d383870042008c03e8c712c56170c17391d902ee125a011c52f05a61e9c2bc81bf08b610cc27c87b913f20b9c072823b22e2159400894272c65008622d932301623a7c5f3401380ba00641e7801d06d214bc21983ef073e0b4c3d38021096e00ac2b2802309c20c5c07d842b0a0200c403080130692144401c874301b208c40598273281a01a4027806f0f7250e47d8406fa4e60b94857401380ba00641e7801d0a5e0b4c3d380210056008c2b2831701f60da4018806109c2004c02682970d4e1d74777401389c2121c9b885db067a00e4a1480130595018618b84e1096e1484030806f090e4dc42ed9135275a0cf2037c04d052e1aac2f18fe7093e543c1d940618a420c5c27084b70a223e44930950f0f7900c618b84e1096e09bc1a485110072543c06c8007046209cc141849f0ad2098a011c3ef004200ac2b284ab03f2007425b852f05a61e9c26b80bd073e0da42ce85790b420e1c2868581119e234c1878313062a216c46188a5004609bc1a3856701b2208415a823b17ce4a0417389f90b69008e255839f0866547c1e182eb05d21e1c38d8087004500861b483ef077a09c41c682d3003a14bc01084970062159425c88bd2cc61e6c2e2925e80630da41f783bd04e20e343d3839f0866031421585010c5200c492b969524c21f5c1e0925e80430da41f783bd04e20e3429782d30f4e172c00487b90aca49840629445226900761b4852f08e200841de801d07de087c2518565049607340e1401d88e206fc123824b003a0b9a010c061032206fc125802101390186191847106d214bc21982e7048e06fc1f7821f08c209c42b280c52c3d0176082801906122e9c08183092bee0f142af84bb0b22113c08484a9068a05e4aa3832d04e2111428d867f2c7e2004397877f2c36231c4569651025d00660308ba7012a018400c818100ba01bc34184030356020c2998479024e024420481bd01be067c30f8c6b2d021e9c0a2806d010a1ee4317919081230ed4299842708f20e8c0d5846301220bb407f9176812314cc09387a703560ed423184270fda) (q (ReplayFast.packedGroup 6 0x495c01980a70ed2010c022925b069644648d785610286165c30c8518814f020492c80750032495c05383012a9d020600c92570276494c2fb955480c7006492b87090e2649643e792608033018c0a490a503da006492c808124a6040c92a950d28a902060318149214a07b49288019010249620a4c01924b204b40a0925524a6256492f81510582179c0a441518a423e442d785a90ae217ea031c01924b214847c88151214a04b40a0925524a6018c8e5939927760f5435385710ad64ec42934063803249640a890a50282494c044894500c5054600c925902a2494c9ed87d524bd054600c925902064954a86926100321f2492c41498f864982040d3db0fba497a00cc019214a0f9c92880ad0001006600c9255020a494c5de911923c2043c0194063835e46ba00cc019248602049db92610f9a1f04928925f05ee56c200cc7090aea1d9c3b4925b24ba1c9ca5491cb22d6018c37e83630ea625944508065054e0afc1f494590032004a08bc131022d02ee04180ba828b1e6c84f40278a9e009a0a0c551004d04ee2a68026811f023c01341338c36009a097c627004d04b62a580268247152401341098a8e009a082c545004d040e2a1802681ff150401340fb8aa6009a02fc12300bd03be289825481db0c5c1d2406580ca066a073c1f901cd037e269822a81b71a4407640d582c2021c8a640cf8066088c0de40cd837a00ca065d5f7018300d40e44029840a050c01440bd810604c41268205028603740de81ab0d6d00a61268083026212ac104887710da00a401340b7871a0ef2057c1750af10266041824d026202bcb71887710da023404c81d90c2601b420a849505c502be334867d0cf657e42b340998882020a046c08d004d020e057824d037a08140d5808308f6138c04c83ef0976004c22894930cf60e54108808b00da1a5c1f584170c261e940598453095e597c1c6887704da21b4071902d03ad02ce24a849d010e0584317966d299246fa04cc24d037a04a2041c0af049a06f410283eb0132020c30b95dd08a639ac439932f27ba316c806816901c6155406a8395071a0532041c221037a020a04cc0af049a06f404c40af849a06f40d14099802609ac1f74085a7e2530a03bc0df0379017622b807680b30acc31f40158fea005400940378fea1aec00940358fea004c01a8033037a00dc9948222806f00cc0de8035006e5a0499481a0806f139c34b9333019a08ca01ac03724f600d201bc7f5002600cc0de837b265208f201ac7f5002500ce5d3805d09be00d42268033097e13f201acba7006e00cc25c9493015e202c08286832bf2137c01a40418b8e05f46304035829251d2013c12d08d6009c04c835900b20f241268294804f016404c83c901660a4415b804110e600d499788cd0a6a4034113802680830a5404c835901660a442558084806b0a5402c83c901320d640598291026221dc4368035096e0664a4982df064e12542258268806b0a5405982911ae200d419394930976321a01ac09906b2031443b88c510f222b402c83c9026212ac1c68041034e00d43fb82de81674ca40cc80128163543ca9540278986009c66a408590420aba02cc09906b202c402c8b57052a02140a880c5017a0b7c735887910ee22b446280cf0165016602c80b7017b1fd425d9467002502de271935f05220b7c06782af016202641ac80c516ca25d44bb88c5115a02ce2ad9547064d02c60158d7081330664096846b2b5e2d5c25c82df00261a0cafd9493013235c204ec96908ea12c204cc4bb02a20ed414a8323064e58541674095891e110c21e84088123068487d4087810e0f4421d81390a1d021e2f581df06a502160de803280c30da421f83ee806f0424019402b810a00ac25b9467298a00dc0308244806f531425b9467006d0216019802babee00aa041c47b06aa114203ec195006f00dc03cc06106b900de01b806f80c20b6201bc03700d314b4030c80b002500de2dd85bd006606f400987f5101604a40e4878509661fac019806105ae031c99883b910fa21cc43b82c50e5e553446284b7061e00da030c2c70eba00cc16b80c710fa1cbc39982c50af64e2201bc34904de586a019c15700262e9c01b9329006500de1648ba680672e9c1a280af1016041425d9493065a113c2af8033078a0374b1c80cb006d00ce019805d82ae0172019c061047a137c1308455006501865d3805982ae1bbc082403382ae51d40824019a4b61fdc92f40138032004c044402390260f6a009c01300ba001c01181030065013619d838705e900ce02e8013000e00cc011802b00ae013413283170be9015e02b8409094e0d4a02bc4a309560d82026c05d0026001c0118033005601342e4839506e60cd40a0833b06de07dc410404d800e017400980330b92008c0158745009a0d2c28f80570366419c23092a5253a1584121404d8b921d1426280d9009a095c1a482b50632532c23082a2809b131402696a280af118489440238066018402c821f0b92059c011805701ba050c03486c92b1251bc149912e80d30e8c1df83a706ce132c289825329d9016603080c1006601640a18069077e114c1d3842508a601641b384ab077e0e7c25d9425031e0eb4215882109ea0e8443984cf0cfe16ac99786290b120a3c162853b07764f72034c03300b2050c06e84bb2c7201841c69119284a) (ReplayFast.packedGroup 6 0xe8c75e83cb05da09bc12b404f8b8213dc472885b0346506401c403f8fea004c02b804d010e058401f919d08d2027c10d85c1009e033e28985de809f1fd4009887310b6239427b8389024a036c03a875d001a013a04fc4090a1211e409394190d2221cc99780db1f2e0bb204dc1c9043e027a004c09b0012072404fcc6b2b26149204dc23d013600f4204409b847a01340d182a1007102562e2862f01ae105404d846e80d700cc04f80ce806b00d4ad7806a806b025401a80cc812b56bc01980670112025401a8736811f09c41f74035806a00cc12c95af00d6022201ad5af011e56bc01a40bb83ce006201ac0352b5e02ec0c281e7288a006205dc59b042900d601a81c680db01b402640b3811a090484940798d2e093c019406d8262020a026c5d900f209ac070404781c20884074833b00664ca493d83d1008e013403684b506ba1e9430980b2809b00cc0a180dd0175011e0269039008d03a6a4984bb01c30d74405856481b3020c1a940d78f36021c0b091bc816f004c1b482c9016d02ee01980bb011641d47c1940f2b1243f43648116817317141a740ad874600ec23640a7806609ec0a6408fa6da0722014c029011101d6093838f0589019e11a85a4800b000c03a80f1000a019c03e408181f20e2c1c6858680eb019c00987f50006036405640679ba2000a023c367071a0cea002c0031ba2029c001800500ce0e3404780130fea000c0028067071a044c0868115117a12e406580472c8a17c2033c02b0b0e5734003c17f07790016001802b0101000e0538067019a001c10f820b0b4a01d4095800306c204e4284807d05da033410f836108f2115c103840b1d26220442d80ef08d9000e03a812b014e019c066821f000e169410580030712001417a8583027214140618457040e07cc20581691ce6220442d851303e101d603380070b4a016c00180a700ea0e2405c80c382ea004a05cc1c900ce001c2d28457014e000c02d8075071200049088133080619fc2824075819a087c23c836105da039403a8471002613143a2933708ae000405c915c80eb0bb47ce8873265e3af40934067814e019a003c0cd043e01f40038001019a087c00180e900ea4cdc22b81c9009e008203ac00702ce0c5c0b981c8800f000405380cd043e015c061800708f2085c28482010812506409c887310ee23141e5826f0392049c12b80db02cd001e03a80d71032001a03ac39100e9035e1c78003266e50f40e480e1009f0c5c02786148187033410f800306c20e3c1c883670676206418b80130aca210c99b80d7009f13143a280fc807b0d8415085088007000c01e804f018622f4089810d022a004c3fa80f12bee011e06c802b014e17143cd8047015e435c8c191371fba03e206cc02b08be03e405740c38056029c0c7838d011f551c0ac404f9ba2000a01ec0031ba2000c05680130fea00f431480cd000607b422f8065011e17c201ec003007a115402a403d815a000e06180a70006027c066803d000203d422b80130fea013c03286290816206408f840880cb17140a240638236004a027c003007a029c04f80cd043e030c00080f508ae004c088810b01b2013c17b82fd0ed21d9c1a58661079a005c0ba404f80c6040c032804f2819040e8b0812d22c5036608580a7013e033410f803d020615d484191630282457ca5a83410d4e18a406c853e8207000c01e80a7013e030c00080f508ae004c17b85750ece005c1bb817481eb074484a825f02164574a5a920d020a5582061c003007a029c04f80cd00b6000407a88190186004a07ac0a7013e03340ce805b043e11e41b080f5024e01f431480db0c8a142207ac001019a0154061c45705525a1c12f83030e4652aa050c0dd0286420c8388575221a018c08287210ed2442c32393c104fa072204fc27b00d7032c10f4003814e000c033c06704f6052c10f4003800600f40b380cd00d6028404f839108121e1435184708143427c047809f86de01d6409834280d70004066821f000600f4035909f2432023c0f5833f072a55bc19d406b84020e4419f87890729000e1328167062e033400185f50f35000e314840b0b6209940b384030eba03342c580030f4a01d201ec1e9007a019e05380f504f500f601e816704ca033410f81c9098a175c272807c807b029c01e840b001208f400080c2807b072400085cb057e07b40f181e9014e06ac3fa8c6b047a470c8ce800702420fa401f809f0f66179c3d8920f00d6019c0bd921510c6219c9ce889f290a47c417891e3007a0c1204fc0a1013e0f8c20d805b05e213143a285ed0691030e0f681e9233a078c8e181210356102c08180030ba6030c531841b00a9040e3158593057e1074907810324260bfc8f1813d2a5a4862081c103241a4f6c90c813d273e478a061c1ed0002483a053c235014e00ac13280c3045e0424205967100f904262e5927b00a903ee09282ec814f08d402d84e326fe029c1c180ae814f08d402d85870103551c07c4075824e0e441a1406580ca4884082922a80cb04b40a0921c80c744340969110805f55d49b783f28033006492b8063214a03ec0918027025e496492a9253177a15d43b39499223245ac92e82bf005e1f9441d925126760bdc032924280c7006492b806324aa042492c80ff2a7e494a031c52101024964a9f925300c615ac03a853f0032))) (q (ReplayFast.packedGroup 6 0x1400c87f50036013445e80b88037001c00b80190fea00cc0158005040a050c19480e301ca02bc3ae807d2b221214a334019806600ac06580050026590c22a84df2c820fbc2b3859d05a60ef402681cf01ba0f7c073912910e615e406d8060802f00cc00380050442002400580cd043e029c006c2c30391002e019827b00d6008a003c033000e002c0068081015602cc044400d8016001c01980890482005c00680ae802f02ac0198089011a1fd400980172bf6006200bc26521250036019800b01560224120800d06860e1c0198089011a424a006c00b00660224348829f10160da2005c03301120904046800b001a005c185801980660b240a180dd20e1005e003803301120904066808d00261fd400b80d9003202ba00bc0130066022412080cd025200cc044808d000e002c00b8013003312b43f58089088201a4072824102d60e7c00c835f023900661cf842701bd005e18580c2801b001c110905d0066002c0448241019a00342e695e1202a0c2cafd807100e6015405780170b960ffc072856d04ea3b7c00f8634801b001c110905d0066022412080cd001a013400c80e5015e09ac03e40198112036487a80d50286031c09b84950acd0036b5580f32e0a006c052400b800e00cc044824104420024005905d001a03ec072801921ea016c0f880c705e6013200cc3b70065003600382210016417401980890482023405f85cd2bc2034c01280e5003a456a005c00700660224120808d0016003405f801901a6424c00e80258a4a02ba00ec0e5071204640934019800e00cc0448241011a06e4849400d80121a04019808904820234734800726da051c05781b901ca007483e868f0ade007a005c0cd011200cc026806d210e02c483880c703e2424a003c03301120904066808d0eba001c02680d900da002c0068019004a421c05080b11cf641c4009815f018e074c0b5853c804b00cc044806d009a530c80a90fb0286031c28f82d70ace203c23640198066022406680d9009a04dca1d8012801700cc044800700da0904066804d011a02ac84380b120e2050c063851f05ae202c2b340078eba00cc0448241019a023401284e10052034418580ab000e0acc158800b06f259e424d80190ed21c9471386df0dba00bc31a844b0b8a43a2017c1fd0d0205f4b80865c8033002c0148089004a12e4068830b015600cc12080cd000e0ac4159875d2802101c202801909c21d741bc831f093659e405581fd0066022404684f10ed600bc340828f04325c0435c84e92a161974020402f8c6a112c0d8401989c20de424d80330482033410880ab011a0d0c097819302da02a4a7f856b003e0db2005c089004a12e401480d1061602ac0198241019a084400381fd011a0884071857501ee15dc1b5802f00321454206871900161834846967b02da0b8a00cc2b1056612e427081fd0ed21c9427d8e270dbe1b7438c865f1d2a05f42e240078eba00cc12080cd011a0ddc07184f1005e12843b48e27000e07fc1c69207011e0062017c34307020cd406481188053009401980890482004c3fa84e10eba03340198089011a5864232800d0052019407980a480531384340807f01da0de2012c06300121a04076875d00660224120808d01a20b840b390348047087c111401d811a09042ca4015802a56bc0238033003a49ec014401d85920056019802300020074012812704b200541628075039200bc39782d70192027409f804d058e00d4263807b0d7900be0e480250066005403a82c5003a049c12c80cd07d606ac7138285009900560e4802f004600c400a804c806300740198025024e096406683eb02aa0b1c1c4831b11ca216c13b402f804a049c011881905a619fc19081bb098a040402f4025803a06ac01984e70062013428180832ce2102c34686130f4a4064012401d8066008c0e4890d0cfe100c00e802f00ce5a5c40980ba805f00740e480230cfe100c48681a3102611cc017845700ba0554176807907460c440198023005e013406281f9095200143f680371166216c45495b528e6028a01bc3a3004600cc017804d000a061c3f684e72cd2038c23f846d0cf6190a00ec1c90066008c33f8403121a00041ed8127058a01d4017804d049200dc02e8155003a070201bc0330cfe100c162890d00760b5a017cb63043d007600e83ea804700dc017927b00461fd4b388094806f4ca4004402fab5e0022011c0330012008c01782c9077900be00495af008e590c04480990179008e00495af008e031400493292b5e011c273967126fe125c280841f07dd002606081a3005e008c0318009006e00f4101402f8012018c273802f0342024c0e44023805e00cc01182590111008e01780230072018c01780c1001204d401b81612ce2102c30380ea806f0024018c037039100be060821f005e01f401780c1043e00240d18031007a0a92018c0c10066001410f8057005e00c40008155009a13dc472885b0a260dfa018cf4d001100be0608033043e00240188249005e087c03c402f8066087c01f804d04a6096c009825d0b920e7c1b8802e807f1fb4019821f009a094c12d822f074601e412e84d7073e08d410e82ec8013002403580cc8013072404d8057047a0134004840b00661fd40098001007e001402784090a1211e40938201013e04e4a0c836f10e621dc298932f118a) (q (ReplayFast.packedGroup 4 0x24044801d001601b40008469001a0574231969f0eba39ec050400f800600640048089003a002c0368085001b02348438e8b2336453408385cd21f5002600485930006022400e800b009a00640008469001a00b400782bf00da023484382fb0602405402491972346466c048919f0d9e0a649c3400d805a0afc025804500a601440469071212e423c06380c50db24dcc34e400180060224036801d001600048ce800d008a023484a400d80020074005800300320224036919d02ba013400e800b0002543ca8c85de800703040018001001a004c00591fb08ae018a009c01b002a004c40581268037087c00d800d0006000403e845723f5007600a8062801b00740068008803b02b4001821f009a007c23080150016015c000801d09ee239442d80ce803f087c056801b0002008200ec5c1002a16e200dc25904a607d4044401980ee002200bc4b90fea13fc26f801280231fd40098033001606f410f859b26da1a0c26381fd02b63b6400880b50eba1394713805906f9004602d800926da1a0c263800b27ce200429181ad26da40549009093004e47f2003c2210066001c00280170056032c00c823b009a22f4b2080130fea1e6c2e280f1015e03948be8f6d0aea0044b829133256e14a408792b1219a03fc0f492be803300cc00380170196) (ReplayFast.packedGroup 3 0x198001000600140038dd100f90016000800505920022002c00b000a000404095cd016e17e41c6817e80170004a1d80098006001c03e4005800e02240368003037a03640268285029e022c1c04003800a001c026823b048a01bc000826b000500160008007009a0934044802b000a00544fc84e302c61ee400480970086050c89a4009809a0934044800113f20054015800502c61ee4867810f01ba44d2003c007000256bc00b86008007202c17340018392000400e80108003000c00e800b003202240368009001a003c00080b12105000600780030032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40225 : (runProg 6 (evenMask 217) (s40225,get4 s40225 0) p40225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h60 h64 h80 h88 h103 h104 h120 h124 h127
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u103 Z2059 103) 104) 120)
  have u100 := (R u120 (R u104 (R u103 Z2062 103) 104) 120)
  have u112 := (R u120 (R u104 (R u103 Z2064 103) 104) 120)
  have u72 := (R u120 (R u104 (R u103 Z2066 103) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40225 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3207 u128 128),Z6524,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4146,(R (R Z7427 u80 80) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1388,Z4950,Z1388,Z1388⟩,⟨Z2243,(R Z5707 u127 127),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z130 65),Z3462,Z6739,(R u65 Z130 65)⟩,⟨Z921,(R Z4351 u112 112),(R Z7576 u88 88),Z921⟩,⟨(R u93 Z1484 93),(R Z5147 u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2362 109),Z5996,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3651,(R Z6920 u88 88),(R Z347 u72 72)⟩,⟨Z1035,(R Z4564 u100 100),Z7780,Z1035⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5328,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2590 49),Z6170,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,Z3883,Z7121,Z541⟩,⟨Z1203,(R (R Z4779 u72 72) u112 112),Z1203,Z1203⟩,⟨(R u103 Z2029 103),(R Z5489 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u60 Z2950 60),(R Z6328 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z6564,(R u65 Z28 65)⟩,⟨Z724,Z4202,(R Z7447 u80 80),Z724⟩,⟨Z1413,(R Z4997 u112 112),Z1413,Z1413⟩,⟨(R u60 Z2259 60),(R (R (R Z5760 u100 100) u102 102) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z181,Z3506,(R Z6791 u80 80),Z181⟩,⟨Z958,(R Z4388 u102 102),(R Z7636 u88 88),Z958⟩,⟨Z1500,Z5193,Z1500,Z1500⟩,⟨(R u49 Z2497 49),(R Z6041 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3722,Z6964,(R u1 Z408 1)⟩,⟨Z1091,(R Z4655 u112 112),Z1091,Z1091⟩,⟨Z1735,(R Z5362 u127 127),Z1735,Z1735⟩,⟨(R u120 Z2661 120),Z6206,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z560,(R Z3999 u72 72),(R Z7195 u80 80),Z560⟩,⟨(R u29 Z1260 29),(R (R Z4812 u72 72) u127 127),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2159,(R Z5532 u100 100),Z2159,Z2159⟩,⟨(R Z2998 u124 124),Z6382,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3355,Z6634,(R u1 Z45 1)⟩,⟨Z782,(R Z4252 u127 127),(R Z7486 u80 80),Z782⟩,⟨(R u60 Z1429 60),(R (R Z5050 u112 112) u127 127),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2304 45),(R Z5838 u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z249,Z3563,(R Z6818 u88 88),Z249⟩,⟨Z990,(R Z4450 u112 112),(R Z7671 u88 88),Z990⟩,⟨(R u93 Z1533 93),(R Z5234 u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6076,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z488,Z3769,Z7016,Z488⟩,⟨Z1138,(R (R Z4707 u112 112) u127 127),Z1138,Z1138⟩,⟨Z1820,(R Z5410 u112 112),Z1820,Z1820⟩,⟨(R u120 Z2771 120),Z6256,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z576,Z4052,Z7285,Z576⟩,⟨Z1327,(R Z4857 u72 72),Z1327,Z1327⟩,⟨Z2184,Z5587,Z2184,Z2184⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6440,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,Z6678,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4314,(R Z7510 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1461 u124 124),(R Z5093 u102 102),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2324 109),Z5964,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3613,Z6850,(R (R Z299 u72 72) u102 102)⟩,⟨Z1006,(R Z4512 u127 127),Z7734,Z1006⟩,⟨(R u93 Z1581 93),(R Z5293 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z508,Z3823,(R Z7073 u80 80),Z508⟩,⟨Z1161,(R Z4751 u72 72),Z1161,Z1161⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R u103 Z2832 103),(R (R Z6301 u80 80) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z599,Z4116,(R (R Z7399 u80 80) u88 88),Z599⟩,⟨Z1356,Z4904,Z1356,Z1356⟩,⟨Z2219,(R (R Z5646 u112 112) u127 127),Z2219,Z2219⟩,⟨(R u64 (R u60 Z3069 60) 64),(R Z6482 u88 88),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3237,Z6536,(R u1 Z13 1)⟩,⟨Z692,(R Z4156 u102 102),(R (R Z7431 u80 80) u88 88),Z692⟩,⟨Z1396,Z4960,Z1396,Z1396⟩,⟨Z2247,(R (R Z5716 u100 100) u127 127),Z2247,Z2247⟩⟩,⟨⟨Z150,Z3467,Z6750,Z150⟩,⟨Z925,Z4364,Z7590,Z925⟩,⟨(R u93 Z1488 93),(R Z5158 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),Z6008,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z358,Z3674,(R Z6935 u80 80),Z358⟩,⟨Z1039,(R Z4583 u100 100),Z7819,Z1039⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6179,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,(R Z3978 u72 72),Z7131,Z545⟩,⟨Z1209,(R Z4787 u72 72),Z1209,Z1209⟩,⟨(R u109 Z2110 109),(R Z5501 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2962 60),(R Z6342 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3323,Z6578,(R u65 Z32 65)⟩,⟨Z747,(R Z4214 u100 100),(R Z7454 u80 80),Z747⟩,⟨(R u60 Z1417 60),(R (R Z5016 u100 100) u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2272,(R (R Z5773 u100 100) u127 127),Z2272,Z2272⟩⟩,⟨⟨(R Z191 u100 100),Z3528,Z6799,(R Z191 u100 100)⟩,⟨Z967,(R Z4403 u112 112),(R Z7641 u88 88),Z967⟩,⟨(R u29 Z1505 29),(R Z5198 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6046,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z455,Z3737,(R Z6971 u88 88),Z455⟩,⟨Z1107,Z4668,Z1107,Z1107⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5372 u127 127),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2708 113),Z6214,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z564,(R Z4007 u72 72),(R Z7199 u80 80),Z564⟩,⟨(R u93 Z1281 93),(R Z4820 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2164,(R Z5544 u100 100),Z2164,Z2164⟩,⟨(R u60 Z3009 60),(R Z6404 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3375,Z6644,(R u65 Z65 65)⟩,⟨Z786,Z4266,Z7495,Z786⟩,⟨(R u60 Z1433 60),(R Z5064 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2312 45),(R (R Z5846 u112 112) u127 127),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3569,(R Z6823 u88 88),Z263⟩,⟨Z994,(R Z4466 u127 127),(R Z7683 u88 88),Z994⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6084,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z496,Z3794,Z7029,Z496⟩,⟨(R Z1143 u88 88),(R Z4732 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1827,Z5420,Z1827,Z1827⟩,⟨(R Z2785 u102 102),Z6270,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z580,Z4062,(R Z7305 u80 80),Z580⟩,⟨Z1332,(R (R (R Z4863 u72 72) u100 100) u112 112),Z1332,Z1332⟩,⟨Z2188,(R Z5603 u112 112),Z2188,Z2188⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6454 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3432,Z6690,(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4319,Z7532,(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1465 u124 124),Z5104,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2329,(R Z5972 u80 80),Z2329,Z2329⟩⟩,⟨⟨Z317,Z3620,Z6866,Z317⟩,⟨Z1010,(R Z4520 u102 102),Z7738,Z1010⟩,⟨(R u93 Z1593 93),(R Z5305 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6128,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3854,(R Z7080 u80 80),Z512⟩,⟨Z1172,(R Z4755 u72 72),Z1172,Z1172⟩,⟨Z1949,(R Z5459 u112 112),Z1949,Z1949⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6306 u80 80),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z606,Z4122,(R Z7406 u80 80),Z606⟩,⟨Z1360,(R Z4912 u102 102),Z1360,Z1360⟩,⟨Z2224,(R Z5662 u127 127),Z2224,Z2224⟩,⟨(R u60 Z3076 60),(R Z6488 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3270 60) 64),Z6546,(R u65 Z20 65)⟩,⟨Z696,Z4182,(R Z7437 u80 80),Z696⟩,⟨Z1404,Z4977,Z1404,Z1404⟩,⟨Z2251,(R Z5733 u112 112),Z2251,Z2251⟩⟩,⟨⟨Z161,Z3493,(R Z6780 u80 80),Z161⟩,⟨Z930,Z4370,Z7614,Z930⟩,⟨(R u93 Z1492 93),(R (R Z5164 u102 102) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6016,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z365,Z3708,(R Z6940 u80 80),Z365⟩,⟨(R u29 Z1044 29),(R Z4594 u102 102),Z7828,(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5342 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6187 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z550,(R Z3987 u72 72),Z7156,Z550⟩,⟨Z1218,(R (R Z4798 u72 72) u127 127),Z1218,Z1218⟩,⟨Z2133,(R Z5516 u112 112),Z2133,Z2133⟩,⟨Z2989,(R Z6354 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z6586,(R u1 Z37 1)⟩,⟨(R Z772 u80 80),Z4230,(R Z7471 u80 80),(R Z772 u80 80)⟩,⟨Z1421,(R Z5027 u102 102),Z1421,Z1421⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5788 u100 100) u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3536,(R Z6806 u88 88),(R u1 Z195 1)⟩,⟨Z979,(R Z4420 u127 127),(R Z7649 u88 88),Z979⟩,⟨(R u29 Z1509 29),Z5208,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6058,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z471,Z3756,(R Z6977 u88 88),Z471⟩,⟨Z1116,Z4687,Z1116,Z1116⟩,⟨Z1765,(R Z5380 u100 100),Z1765,Z1765⟩,⟨Z2753,Z6226,Z2753,Z2753⟩⟩,⟨⟨Z568,(R (R Z4031 u72 72) u112 112),Z7212,Z568⟩,⟨(R u93 Z1293 93),(R (R Z4833 u72 72) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R (R Z5554 u102 102) u112 112),Z2174,Z2174⟩,⟨Z3041,Z6414,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z6658,(R u65 Z69 65)⟩,⟨Z790,(R Z4278 u102 102),(R Z7501 u88 88),Z790⟩,⟨Z1442,Z5073,Z1442,Z1442⟩,⟨(R u109 Z2316 109),(R Z5862 u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z270,Z3575,Z6829,Z270⟩,⟨Z998,(R Z4476 u100 100),Z7695,Z998⟩,⟨(R u29 Z1557 29),Z5266,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6093,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z500,Z3810,(R Z7053 u80 80),Z500⟩,⟨(R Z1147 u88 88),(R Z4737 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1834,(R Z5430 u127 127),Z1834,Z1834⟩,⟨(R Z2809 u56 56),Z6278,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z585,Z4074,Z7330,Z585⟩,⟨Z1343,(R (R (R Z4875 u72 72) u102 102) u127 127),Z1343,Z1343⟩,⟨Z2199,(R (R Z5616 u100 100) u127 127),Z2199,Z2199⟩,⟨(R u60 Z3061 60),(R Z6466 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R Z6716 u80 80),(R u65 Z116 65)⟩,⟨Z894,Z4328,Z7554,Z894⟩,⟨(R u29 Z1472 29),(R Z5117 u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2333 45),Z5980,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3637,Z6876,(R Z325 u39 39)⟩,⟨Z1018,(R Z4534 u112 112),Z7751,Z1018⟩,⟨(R u64 Z1624 64),Z5314,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2576 49),Z6136,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z524,Z3868,Z7096,Z524⟩,⟨Z1193,(R (R Z4767 u72 72) u127 127),Z1193,Z1193⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5468 u100 100) u112 112),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2921 113),(R Z6312 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4128,(R Z7412 u80 80),(R Z613 u80 80)⟩,⟨Z1370,(R Z4928 u102 102),Z1370,Z1370⟩,⟨Z2235,(R (R Z5675 u102 102) u112 112),Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6500,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 (R u60 Z3277 60) 64),Z6554,(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z4190,(R Z7441 u80 80),(R Z719 u80 80)⟩,⟨Z1409,(R Z4986 u112 112),Z1409,Z1409⟩,⟨Z2255,(R Z5745 u112 112),Z2255,Z2255⟩⟩,⟨⟨Z165,Z3500,(R Z6784 u80 80),Z165⟩,⟨Z934,(R Z4384 u100 100),Z7625,Z934⟩,⟨(R u93 Z1496 93),(R Z5182 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u64 Z2454 64),Z6030,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R Z375 u40 40),Z3716,(R Z6947 u88 88),(R Z375 u40 40)⟩,⟨(R u93 Z1076 93),(R (R Z4618 u102 102) u127 127),Z7846,(R u93 Z1076 93)⟩,⟨Z1723,(R Z5353 u100 100),Z1723,Z1723⟩,⟨Z2628,Z6194,Z2628,Z2628⟩⟩,⟨⟨Z556,(R Z3992 u72 72),(R Z7189 u80 80),Z556⟩,⟨(R Z1226 u56 56),(R (R Z4803 u72 72) u100 100),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2152,(R Z5523 u102 102),Z2152,Z2152⟩,⟨(R Z2994 u124 124),Z6366,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3341,Z6594,(R u1 Z41 1)⟩,⟨Z778,Z4246,(R Z7480 u80 80),Z778⟩,⟨Z1425,(R Z5041 u127 127),Z1425,Z1425⟩,⟨(R u45 Z2298 45),(R (R Z5806 u102 102) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3546,Z6811,(R u65 Z232 65)⟩,⟨Z985,(R Z4435 u102 102),(R Z7667 u88 88),Z985⟩,⟨(R u93 Z1529 93),(R Z5221 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6066,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z478,Z3761,Z6990,Z478⟩,⟨Z1121,(R Z4702 u112 112),Z1121,Z1121⟩,⟨(R Z1791 u39 39),(R Z5398 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2758 u56 56),(R Z6246 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z572,(R Z4044 u72 72),Z7241,Z572⟩,⟨Z1316,(R (R Z4848 u72 72) u127 127),Z1316,Z1316⟩,⟨Z2178,(R Z5576 u127 127),Z2178,Z2178⟩,⟨(R (R Z3048 u124 124) u127 127),Z6428,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3395,Z6666,Z88⟩,⟨Z794,Z4306,(R Z7506 u88 88),Z794⟩,⟨Z1450,Z5088,Z1450,Z1450⟩,⟨(R u109 Z2320 109),Z5956,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3589,Z6839,(R (R Z295 u72 72) u102 102)⟩,⟨Z1002,(R Z4495 u112 112),Z7714,Z1002⟩,⟨(R u29 Z1567 29),(R Z5278 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6106,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z504,Z3817,(R Z7069 u80 80),Z504⟩,⟨Z1154,(R Z4744 u72 72),Z1154,Z1154⟩,⟨(R u45 Z1879 45),(R Z5438 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6294 u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨Z591,(R Z4102 u112 112),Z7351,Z591⟩,⟨Z1349,(R (R Z4893 u72 72) u127 127),Z1349,Z1349⟩,⟨Z2212,(R Z5633 u112 112),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6474 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z6725,(R u65 Z126 65)⟩,⟨Z906,(R Z4336 u102 102),(R Z7571 u88 88),Z906⟩,⟨(R u29 Z1477 29),(R Z5128 u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5988,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z343,Z3644,Z6896,Z343⟩,⟨Z1025,Z4547,Z7776,Z1025⟩,⟨(R (R Z1653 u80 80) u88 88),Z5321,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z534,Z3879,(R Z7111 u88 88),Z534⟩,⟨(R Z1198 u88 88),(R Z4772 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5476 u102 102) u112 112),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u113 Z2934 113),(R Z6322 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4136,(R Z7421 u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1382,Z4939,Z1382,Z1382⟩,⟨Z2239,(R Z5693 u112 112),Z2239,Z2239⟩,⟨Z3183,Z6514,Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3208 u128 128),Z6525,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4152 u100 100),(R (R Z7428 u80 80) u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1391,(R Z4951 u127 127),Z1391,Z1391⟩,⟨Z2244,(R Z5710 u100 100),Z2244,Z2244⟩⟩,⟨⟨Z139,Z3463,Z6741,Z139⟩,⟨Z922,(R Z4352 u112 112),Z7581,Z922⟩,⟨(R u93 Z1485 93),(R Z5150 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6002,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z354,Z3656,(R Z6932 u80 80),Z354⟩,⟨(R Z1036 u88 88),(R Z4568 u100 100),Z7785,(R Z1036 u88 88)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5329,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2591 49),Z6172,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,Z3885,Z7125,Z542⟩,⟨Z1204,(R (R Z4783 u72 72) u127 127),Z1204,Z1204⟩,⟨(R u45 Z2084 45),(R Z5493 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2958 60),(R Z6330 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z6573,(R u65 Z29 65)⟩,⟨Z729,Z4206,(R Z7448 u80 80),Z729⟩,⟨Z1414,(R Z5001 u127 127),Z1414,Z1414⟩,⟨Z2260,(R Z5768 u100 100),Z2260,Z2260⟩⟩,⟨⟨(R Z188 u72 72),Z3510,Z6793,(R Z188 u72 72)⟩,⟨Z959,Z4394,(R Z7637 u88 88),Z959⟩,⟨(R u29 Z1501 29),Z5194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2498 49),(R Z6042 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3724,Z6965,(R u65 Z434 65)⟩,⟨Z1095,(R Z4656 u112 112),Z1095,Z1095⟩,⟨Z1736,(R Z5363 u100 100),Z1736,Z1736⟩,⟨(R u120 Z2667 120),Z6208,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z561,(R Z4002 u72 72),(R Z7196 u80 80),Z561⟩,⟨(R u29 Z1261 29),(R Z4815 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2160,Z5536,Z2160,Z2160⟩,⟨Z2999,Z6386,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3357,Z6636,(R u65 Z62 65)⟩,⟨Z783,Z4254,(R Z7489 u88 88),Z783⟩,⟨Z1430,(R Z5056 u127 127),Z1430,Z1430⟩,⟨(R u45 Z2305 45),Z5841,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z256,Z3564,(R Z6819 u88 88),Z256⟩,⟨Z991,(R Z4451 u112 112),(R Z7673 u88 88),Z991⟩,⟨(R u93 Z1534 93),Z5241,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2520 113),Z6078,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z489,Z3773,Z7017,Z489⟩,⟨Z1139,(R (R Z4708 u112 112) u127 127),Z1139,Z1139⟩,⟨Z1821,(R (R Z5411 u112 112) u127 127),Z1821,Z1821⟩,⟨(R u120 Z2773 120),Z6258,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z577,Z4054,(R Z7296 u80 80),Z577⟩,⟨Z1328,(R (R Z4858 u72 72) u127 127),Z1328,Z1328⟩,⟨Z2185,(R Z5589 u102 102),Z2185,Z2185⟩,⟨(R u60 Z3054 60),Z6444,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3424,Z6680,(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4315,Z7515,(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1462 u124 124),Z5096,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2325 109),Z5966,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z300,Z3614,Z6863,Z300⟩,⟨Z1007,(R Z4516 u100 100),Z7735,Z1007⟩,⟨(R u93 Z1582 93),(R Z5297 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z6118,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z509,Z3824,(R Z7076 u80 80),Z509⟩,⟨Z1167,(R Z4752 u72 72),Z1167,Z1167⟩,⟨(R Z1945 u40 40),(R Z5449 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2867 120),(R (R Z6302 u80 80) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z600,(R Z4118 u127 127),(R Z7400 u80 80),Z600⟩,⟨Z1357,Z4906,Z1357,Z1357⟩,⟨Z2220,(R Z5652 u127 127),Z2220,Z2220⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6484 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u60 Z3265 60) 64),Z6541,(R u1 Z15 1)⟩,⟨Z693,(R Z4170 u112 112),(R (R Z7432 u80 80) u88 88),Z693⟩,⟨Z1400,(R Z4961 u112 112),Z1400,Z1400⟩,⟨(R u60 Z2248 60),(R (R Z5720 u102 102) u112 112),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z158,Z3488,Z6761,Z158⟩,⟨Z926,(R Z4366 u127 127),Z7598,Z926⟩,⟨(R u93 Z1489 93),(R Z5159 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6010,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z359,Z3675,(R Z6936 u80 80),Z359⟩,⟨(R Z1040 u88 88),(R Z4584 u100 100),Z7823,(R Z1040 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5338,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,(R Z3980 u72 72),Z7139,Z546⟩,⟨Z1212,(R Z4788 u72 72),Z1212,Z1212⟩,⟨(R u109 Z2116 109),(R (R Z5502 u112 112) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2965,(R Z6344 u80 80),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z6580,(R u65 Z34 65)⟩,⟨Z748,(R Z4219 u102 102),(R Z7455 u80 80),Z748⟩,⟨Z1418,(R Z5019 u100 100),Z1418,Z1418⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R Z5774 u100 100) u112 112),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3530,Z6800,(R (R Z192 u72 72) u100 100)⟩,⟨Z968,(R Z4404 u112 112),(R Z7643 u88 88),Z968⟩,⟨(R u29 Z1506 29),Z5202,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6050,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z459,Z3738,(R Z6973 u88 88),Z459⟩,⟨Z1108,(R Z4670 u127 127),Z1108,Z1108⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5375 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2714 113),Z6216,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z565,(R (R Z4016 u72 72) u102 102),(R Z7200 u80 80),Z565⟩,⟨(R u93 Z1286 93),(R (R Z4821 u72 72) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2165,(R (R Z5546 u100 100) u112 112),Z2165,Z2165⟩,⟨Z3011,Z6408,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,Z6648,(R u65 Z66 65)⟩,⟨Z787,Z4270,Z7496,Z787⟩,⟨Z1434,Z5067,Z1434,Z1434⟩,⟨(R u109 Z2313 109),(R Z5852 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z267,Z3570,(R Z6824 u88 88),Z267⟩,⟨Z995,(R Z4467 u127 127),(R Z7685 u88 88),Z995⟩,⟨(R u29 Z1554 29),(R Z5253 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),Z6086,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z497,Z3795,Z7034,Z497⟩,⟨(R Z1144 u88 88),(R Z4733 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1828,(R Z5422 u102 102),Z1828,Z1828⟩,⟨Z2787,Z6272,Z2787,Z2787⟩⟩,⟨⟨Z582,Z4064,(R Z7308 u88 88),Z582⟩,⟨Z1333,(R (R (R Z4867 u72 72) u100 100) u127 127),Z1333,Z1333⟩,⟨Z2189,(R Z5607 u127 127),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6456 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,Z6692,(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4320,Z7546,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1469 29),(R Z5105 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z5974,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z321,Z3632,Z6867,Z321⟩,⟨Z1011,Z4527,Z7748,Z1011⟩,⟨(R Z1604 u127 127),(R (R Z5306 u112 112) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2557 113),Z6130,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z3858,(R Z7083 u88 88),Z518⟩,⟨Z1186,(R Z4757 u72 72),Z1186,Z1186⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z5463 u127 127),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6308 u80 80),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z607,Z4123,(R Z7408 u80 80),Z607⟩,⟨Z1362,(R Z4916 u112 112),Z1362,Z1362⟩,⟨Z2225,(R (R Z5667 u100 100) u112 112),Z2225,Z2225⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6494,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3271 60) 64),Z6548,(R u65 Z21 65)⟩,⟨Z714,(R Z4186 u127 127),(R Z7438 u80 80),Z714⟩,⟨Z1406,(R Z4978 u127 127),Z1406,Z1406⟩,⟨(R u60 Z2252 60),(R Z5737 u127 127),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z162,Z3495,(R (R Z6781 u80 80) u88 88),Z162⟩,⟨Z931,Z4374,Z7615,Z931⟩,⟨(R u93 Z1493 93),Z5172,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6018,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z367,Z3710,(R Z6941 u80 80),Z367⟩,⟨(R u29 Z1056 29),(R Z4595 u102 102),Z7830,(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5345,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6188 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z551,(R Z3988 u72 72),Z7165,Z551⟩,⟨Z1222,(R Z4799 u72 72),Z1222,Z1222⟩,⟨Z2136,(R Z5520 u127 127),Z2136,Z2136⟩,⟨Z2990,(R Z6356 u88 88),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,Z6588,(R u1 Z38 1)⟩,⟨(R Z773 u80 80),(R Z4234 u112 112),(R Z7472 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z5028 u102 102) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R Z5797 u102 102) u112 112),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3538,Z6807,(R u65 Z221 65)⟩,⟨Z980,Z4422,(R Z7653 u88 88),Z980⟩,⟨(R u29 Z1510 29),(R Z5213 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6060,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z472,Z3758,(R Z6979 u88 88),Z472⟩,⟨Z1118,(R Z4691 u127 127),Z1118,Z1118⟩,⟨(R Z1787 u39 39),(R (R Z5381 u100 100) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2754,Z6228,Z2754,Z2754⟩⟩,⟨⟨Z569,(R (R Z4032 u72 72) u112 112),Z7224,Z569⟩,⟨Z1304,(R (R Z4837 u72 72) u127 127),Z1304,Z1304⟩,⟨Z2175,(R (R Z5558 u102 102) u127 127),Z2175,Z2175⟩,⟨Z3045,Z6416,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3386,Z6660,(R u65 Z70 65)⟩,⟨Z791,(R Z4294 u112 112),(R Z7502 u88 88),Z791⟩,⟨Z1444,(R Z5078 u100 100),Z1444,Z1444⟩,⟨(R u109 Z2317 109),(R (R Z5868 u112 112) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3577,Z6830,Z281⟩,⟨Z999,(R Z4479 u102 102),Z7698,Z999⟩,⟨(R u29 Z1564 29),(R Z5267 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6094,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z501,Z3811,(R Z7056 u88 88),Z501⟩,⟨Z1148,(R Z4738 u72 72),Z1148,Z1148⟩,⟨Z1838,(R Z5434 u102 102),Z1838,Z1838⟩,⟨(R (R Z2810 u39 39) u56 56),Z6280,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z586,Z4078,(R Z7332 u88 88),Z586⟩,⟨Z1344,(R (R Z4884 u72 72) u112 112),Z1344,Z1344⟩,⟨Z2209,(R Z5618 u102 102),Z2209,Z2209⟩,⟨(R u60 Z3062 60),(R Z6468 u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,Z6718,(R u65 Z117 65)⟩,⟨Z900,(R Z4330 u100 100),Z7555,Z900⟩,⟨(R u29 Z1473 29),Z5120,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z5982 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z340,Z3639,Z6881,Z340⟩,⟨Z1019,(R Z4535 u112 112),Z7752,Z1019⟩,⟨(R u64 Z1625 64),Z5316,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u49 Z2577 49),Z6142,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z529,Z3875,Z7100,Z529⟩,⟨(R Z1195 u88 88),(R Z4768 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5472 u100 100) u127 127),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2927 113),(R Z6314 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4130,(R Z7417 u80 80),(R Z614 u80 80)⟩,⟨Z1374,Z4931,Z1374,Z1374⟩,⟨Z2236,(R (R Z5679 u102 102) u127 127),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6508,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3280 64),Z6556,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4194,(R Z7442 u80 80),(R Z720 u80 80)⟩,⟨Z1410,(R Z4990 u127 127),Z1410,Z1410⟩,⟨(R u60 Z2256 60),(R (R Z5746 u112 112) u127 127),(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z166,Z3501,(R Z6786 u80 80),Z166⟩,⟨Z936,(R Z4385 u102 102),Z7630,Z936⟩,⟨(R u93 Z1497 93),(R Z5185 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2457 u40 40),Z6034,(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨(R Z377 u40 40),Z3718,Z6956,(R Z377 u40 40)⟩,⟨(R u93 Z1077 93),(R (R Z4619 u102 102) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,Z5357,Z1729,Z1729⟩,⟨(R u60 Z2637 60),Z6196,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z557,(R Z3994 u72 72),(R (R Z7190 u80 80) u88 88),Z557⟩,⟨(R Z1227 u56 56),(R (R Z4804 u72 72) u102 102),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2156,Z5526,Z2156,Z2156⟩,⟨(R Z2995 u124 124),Z6368,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z6596,(R u1 Z42 1)⟩,⟨Z779,Z4247,(R Z7481 u80 80),Z779⟩,⟨(R u60 Z1426 60),(R Z5042 u112 112),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2300 45),(R (R Z5809 u102 102) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,Z6812,(R u65 Z239 65)⟩,⟨Z986,(R Z4436 u102 102),(R Z7668 u88 88),Z986⟩,⟨(R u93 Z1530 93),Z5223,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z6068,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z481,Z3763,Z6992,Z481⟩,⟨Z1127,(R Z4703 u112 112),Z1127,Z1127⟩,⟨(R u103 Z1808 103),(R Z5402 u127 127),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2760 u56 56),(R Z6248 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z573,(R (R Z4046 u72 72) u127 127),Z7250,Z573⟩,⟨Z1321,(R (R Z4849 u72 72) u100 100),Z1321,Z1321⟩,⟨Z2181,(R Z5579 u112 112),Z2181,Z2181⟩,⟨(R Z3049 u124 124),Z6430,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3397,Z6668,(R u1 Z89 1)⟩,⟨Z795,(R Z4310 u127 127),(R Z7507 u88 88),Z795⟩,⟨Z1451,Z5089,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z5958,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3591,Z6841,(R (R Z296 u72 72) u102 102)⟩,⟨Z1003,(R Z4496 u112 112),Z7716,Z1003⟩,⟨(R u29 Z1568 29),(R (R Z5280 u102 102) u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),Z6108,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z505,Z3818,(R (R Z7070 u80 80) u88 88),Z505⟩,⟨Z1155,(R Z4745 u72 72),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5442 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2820 120),(R Z6296 u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z593,(R Z4103 u112 112),Z7381,Z593⟩,⟨Z1353,(R (R Z4896 u72 72) u112 112),Z1353,Z1353⟩,⟨Z2214,(R Z5638 u112 112),Z2214,Z2214⟩,⟨(R u60 Z3066 60),(R Z6476 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,Z6726,(R u65 Z127 65)⟩,⟨Z907,Z4344,(R Z7572 u88 88),Z907⟩,⟨(R u29 Z1478 29),(R Z5133 u112 112),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2338 45),Z5990,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z344 103),Z3645,(R Z6902 u80 80),(R u103 Z344 103)⟩,⟨Z1029,(R Z4550 u127 127),Z7777,Z1029⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5322 u112 112),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2587 49),Z6154,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,Z3880,(R Z7113 u88 88),Z536⟩,⟨(R Z1199 u88 88),(R Z4773 u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5479 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),(R Z6323 u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4140,(R (R Z7423 u80 80) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1383,Z4940,Z1383,Z1383⟩,⟨Z2240,(R Z5697 u127 127),Z2240,Z2240⟩,⟨Z3202,Z6516,Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3209,Z6528,(R u1 Z8 1)⟩,⟨Z671,(R Z4154 u102 102),(R (R Z7429 u80 80) u88 88),Z671⟩,⟨Z1394,(R Z4956 u100 100),Z1394,Z1394⟩,⟨(R u60 Z2245 60),(R Z5711 u100 100),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z141,Z3464,Z6742,Z141⟩,⟨Z923,Z4362,Z7586,Z923⟩,⟨(R u93 Z1486 93),(R (R Z5152 u100 100) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,Z6004,Z2382,Z2382⟩⟩,⟨⟨Z355,Z3671,(R Z6933 u80 80),Z355⟩,⟨(R Z1037 u88 88),(R (R Z4571 u100 100) u112 112),Z7789,(R Z1037 u88 88)⟩,⟨Z1659,(R Z5330 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2602 113),(R Z6176 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,(R Z3974 u72 72),Z7128,Z543⟩,⟨Z1206,(R Z4784 u72 72),Z1206,Z1206⟩,⟨(R u45 Z2089 45),(R Z5494 u112 112),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2959 60),(R Z6334 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,Z6574,(R u65 Z30 65)⟩,⟨Z745,Z4210,(R Z7450 u80 80),Z745⟩,⟨Z1415,(R Z5007 u112 112),Z1415,Z1415⟩,⟨(R u60 Z2261 60),(R (R Z5769 u100 100) u112 112),(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3512,(R Z6794 u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨Z960,Z4398,(R Z7638 u88 88),Z960⟩,⟨(R u29 Z1502 29),Z5196,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z6043 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,Z6966,(R u65 Z440 65)⟩,⟨Z1096,Z4666,Z1096,Z1096⟩,⟨Z1737,(R Z5368 u112 112),Z1737,Z1737⟩,⟨(R (R Z2678 u100 100) u124 124),Z6210,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z562,(R Z4003 u72 72),(R Z7197 u80 80),Z562⟩,⟨(R u29 Z1267 29),(R (R Z4816 u72 72) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,(R Z5537 u112 112),Z2161,Z2161⟩,⟨(R u60 Z3005 60),Z6394,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z6638,(R u65 Z63 65)⟩,⟨Z784,Z4258,Z7490,Z784⟩,⟨(R u60 Z1431 60),Z5058,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),(R Z5842 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3566,(R Z6820 u88 88),Z261⟩,⟨Z992,(R Z4452 u112 112),(R Z7676 u88 88),Z992⟩,⟨(R u93 Z1535 93),(R Z5242 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),Z6080,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z491,Z3774,Z7020,Z491⟩,⟨Z1140,(R Z4730 u127 127),Z1140,Z1140⟩,⟨Z1822,(R Z5417 u127 127),Z1822,Z1822⟩,⟨(R u120 Z2775 120),Z6260,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z578,Z4056,(R Z7298 u80 80),Z578⟩,⟨Z1329,(R (R Z4861 u72 72) u100 100),Z1329,Z1329⟩,⟨Z2186,(R Z5593 u112 112),Z2186,Z2186⟩,⟨(R u60 Z3055 60),(R Z6450 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3427,Z6682,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4316,Z7522,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1463 u124 124),(R Z5097 u112 112),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2326 109),Z5968,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z308,Z3615,Z6864,Z308⟩,⟨Z1008,(R Z4518 u102 102),Z7736,Z1008⟩,⟨(R u93 Z1590 93),(R Z5298 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2554 113),Z6120,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z510,Z3825,(R Z7077 u80 80),Z510⟩,⟨Z1169,(R Z4753 u72 72),Z1169,Z1169⟩,⟨(R Z1946 u40 40),(R Z5453 u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (R Z6303 u80 80) u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z601,(R Z4119 u127 127),(R Z7404 u80 80),Z601⟩,⟨Z1358,Z4910,Z1358,Z1358⟩,⟨Z2222,(R Z5658 u112 112),Z2222,Z2222⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6485 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3267 64),Z6542,(R u1 Z18 1)⟩,⟨Z694,(R Z4171 u112 112),(R Z7434 u80 80),Z694⟩,⟨Z1401,(R Z4965 u127 127),Z1401,Z1401⟩,⟨Z2249,(R (R Z5724 u102 102) u127 127),Z2249,Z2249⟩⟩,⟨⟨Z159,Z3489,Z6768,Z159⟩,⟨Z927,(R Z4367 u127 127),Z7612,Z927⟩,⟨(R u93 Z1490 93),(R (R Z5160 u102 102) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6012,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z361,Z3677,(R Z6937 u80 80),Z361⟩,⟨(R Z1041 u88 88),(R (R Z4588 u100 100) u127 127),Z7824,(R Z1041 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5339 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6184,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,(R Z3984 u72 72),Z7152,Z547⟩,⟨Z1213,(R (R Z4789 u72 72) u100 100),Z1213,Z1213⟩,⟨(R u109 Z2121 109),(R Z5508 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2978,Z6350,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z6582,Z35⟩,⟨Z750,Z4226,(R Z7459 u80 80),Z750⟩,⟨Z1419,(R (R Z5020 u100 100) u127 127),Z1419,Z1419⟩,⟨(R (R Z2290 u100 100) u112 112),(R (R Z5781 u100 100) u112 112),(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3531,Z6803,(R (R Z193 u72 72) u100 100)⟩,⟨Z969,Z4414,(R Z7645 u88 88),Z969⟩,⟨(R u29 Z1507 29),(R Z5203 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),(R Z6054 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z460,Z3739,(R Z6975 u88 88),Z460⟩,⟨Z1111,(R Z4671 u127 127),Z1111,Z1111⟩,⟨(R Z1762 u100 100),(R Z5376 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2731,Z6218,Z2731,Z2731⟩⟩,⟨⟨Z566,(R Z4025 u72 72),Z7202,Z566⟩,⟨(R u93 Z1287 93),(R (R Z4825 u72 72) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,(R Z5549 u100 100),Z2166,Z2166⟩,⟨Z3012,Z6410,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z6654,(R u65 Z67 65)⟩,⟨Z788,(R Z4273 u100 100),Z7498,Z788⟩,⟨Z1440,(R Z5068 u112 112),Z1440,Z1440⟩,⟨(R u109 Z2314 109),(R Z5855 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z268,Z3572,(R Z6826 u88 88),Z268⟩,⟨Z996,Z4470,Z7688,Z996⟩,⟨(R u29 Z1555 29),(R Z5257 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),Z6090,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z498,Z3799,(R Z7038 u80 80),Z498⟩,⟨(R Z1145 u88 88),(R Z4734 u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1832,Z5425,Z1832,Z1832⟩,⟨Z2802,Z6274,Z2802,Z2802⟩⟩,⟨⟨Z583,Z4066,Z7318,Z583⟩,⟨Z1335,(R (R Z4869 u72 72) u102 102),Z1335,Z1335⟩,⟨Z2197,(R Z5610 u100 100),Z2197,Z2197⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6458 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,Z6696,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4322,Z7547,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1470 29),(R Z5110 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z5976,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3633,Z6871,(R Z322 u39 39)⟩,⟨Z1015,Z4528,Z7749,Z1015⟩,⟨Z1606,(R Z5312 u127 127),Z1606,Z1606⟩,⟨(R u113 Z2558 113),Z6132,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z3861,Z7093,Z519⟩,⟨Z1187,(R Z4761 u72 72),Z1187,Z1187⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5464 u100 100) u102 102),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2893,(R Z6310 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z611,Z4124,(R Z7409 u80 80),Z611⟩,⟨Z1368,(R Z4920 u127 127),Z1368,Z1368⟩,⟨Z2230,(R (R Z5671 u100 100) u127 127),Z2230,Z2230⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6496,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3274 64),Z6550,(R u65 Z22 65)⟩,⟨Z715,(R Z4187 u127 127),(R Z7439 u80 80),Z715⟩,⟨Z1407,Z4979,Z1407,Z1407⟩,⟨Z2253,(R Z5738 u112 112),Z2253,Z2253⟩⟩,⟨⟨Z163,Z3496,(R Z6782 u80 80),Z163⟩,⟨Z932,Z4378,Z7616,Z932⟩,⟨(R u93 Z1494 93),(R Z5173 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2421 109),Z6020,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z370,Z3712,(R Z6943 u80 80),Z370⟩,⟨(R u29 Z1057 29),(R (R Z4603 u102 102) u112 112),Z7835,(R u29 Z1057 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5347 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6190,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z554,(R Z3990 u72 72),Z7170,Z554⟩,⟨(R Z1223 u56 56),(R Z4800 u72 72),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2150,Z5521,Z2150,Z2150⟩,⟨Z2991,Z6358,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z6590,(R u1 Z39 1)⟩,⟨(R Z774 u80 80),(R Z4235 u112 112),(R Z7476 u80 80),(R Z774 u80 80)⟩,⟨(R u60 Z1423 60),Z5036,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z5800 u102 102),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,Z6808,(R u65 Z226 65)⟩,⟨Z983,Z4426,(R Z7654 u88 88),Z983⟩,⟨(R u93 Z1527 93),Z5216,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),Z6062,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z475,Z3759,(R Z6980 u88 88),Z475⟩,⟨Z1119,(R Z4692 u127 127),Z1119,Z1119⟩,⟨(R Z1788 u39 39),(R (R Z5385 u102 102) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2756 u56 56),(R Z6235 u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z570,(R Z4042 u72 72),(R Z7231 u88 88),Z570⟩,⟨Z1307,(R (R Z4840 u72 72) u102 102),Z1307,Z1307⟩,⟨Z2176,(R Z5567 u112 112),Z2176,Z2176⟩,⟨(R (R Z3046 u124 124) u127 127),Z6424,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3392,Z6662,(R u65 Z71 65)⟩,⟨Z792,(R Z4295 u112 112),(R Z7503 u88 88),Z792⟩,⟨Z1445,(R Z5083 u112 112),Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z5926,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z290,Z3578,Z6832,Z290⟩,⟨Z1000,Z4492,Z7712,Z1000⟩,⟨(R u29 Z1565 29),(R (R Z5272 u100 100) u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6095,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z502,Z3813,Z7066,Z502⟩,⟨Z1149,(R Z4740 u72 72),Z1149,Z1149⟩,⟨(R Z1840 u40 40),Z5436,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6284,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z588,Z4080,(R Z7340 u88 88),Z588⟩,⟨Z1347,(R (R Z4888 u72 72) u127 127),Z1347,Z1347⟩,⟨Z2210,(R (R Z5620 u102 102) u112 112),Z2210,Z2210⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6470 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R Z6719 u88 88),(R u65 Z118 65)⟩,⟨Z904,(R Z4333 u102 102),Z7559,Z904⟩,⟨(R u29 Z1474 29),(R Z5122 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),(R Z5984 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3641,(R Z6886 u80 80),(R u103 Z341 103)⟩,⟨Z1023,(R Z4536 u112 112),Z7757,Z1023⟩,⟨(R u64 Z1626 64),(R Z5317 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2578 49),Z6146,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z530,Z3876,Z7105,Z530⟩,⟨(R Z1196 u88 88),(R Z4769 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5474 u102 102),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2928 113),(R Z6316 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4132,(R Z7419 u80 80),(R Z616 u80 80)⟩,⟨Z1380,(R Z4932 u112 112),Z1380,Z1380⟩,⟨Z2237,(R Z5688 u112 112),Z2237,Z2237⟩,⟨Z3158,Z6510,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 (R u60 Z3283 60) 64),Z6560,(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4196,(R Z7444 u80 80),(R Z721 u80 80)⟩,⟨Z1411,Z4991,Z1411,Z1411⟩,⟨Z2257,(R Z5752 u127 127),Z2257,Z2257⟩⟩,⟨⟨Z167,Z3503,(R Z6787 u80 80),Z167⟩,⟨Z941,(R Z4386 u102 102),(R Z7633 u88 88),Z941⟩,⟨(R u93 Z1498 93),(R (R Z5186 u112 112) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2490 49),Z6036,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z378 u40 40),Z3719,Z6957,(R Z378 u40 40)⟩,⟨(R u93 Z1082 93),Z4652,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1730,(R Z5358 u112 112),Z1730,Z1730⟩,⟨(R u60 Z2648 60),Z6198,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z558,(R Z3995 u72 72),(R Z7191 u80 80),Z558⟩,⟨Z1254,(R Z4807 u72 72),Z1254,Z1254⟩,⟨Z2157,(R Z5527 u112 112),Z2157,Z2157⟩,⟨(R Z2996 u124 124),Z6374,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3352,Z6630,(R u1 Z43 1)⟩,⟨Z780,(R Z4250 u127 127),(R Z7483 u80 80),Z780⟩,⟨Z1427,(R Z5046 u127 127),Z1427,Z1427⟩,⟨(R u45 Z2302 45),(R (R (R Z5810 u102 102) u112 112) u127 127),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z244,Z3550,Z6815,Z244⟩,⟨Z988,Z4442,(R Z7669 u88 88),Z988⟩,⟨(R u93 Z1531 93),Z5224,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),Z6074,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z483,Z3765,Z6994,Z483⟩,⟨Z1128,(R Z4704 u112 112),Z1128,Z1128⟩,⟨(R u103 Z1809 103),(R Z5403 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u120 Z2762 120),Z6252,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z574,(R (R Z4047 u72 72) u127 127),Z7275,Z574⟩,⟨Z1322,(R Z4853 u72 72),Z1322,Z1322⟩,⟨Z2182,(R (R Z5580 u112 112) u127 127),Z2182,Z2182⟩,⟨(R (R Z3050 u124 124) u127 127),Z6434,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,Z6674,(R u1 Z90 1)⟩,⟨Z796,(R Z4312 u127 127),(R Z7508 u88 88),Z796⟩,⟨Z1453,Z5090,Z1453,Z1453⟩,⟨(R u109 Z2322 109),Z5960,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3593,Z6842,(R (R Z297 u72 72) u102 102)⟩,⟨Z1004,Z4506,Z7725,Z1004⟩,⟨(R u29 Z1569 29),(R (R Z5284 u102 102) u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R Z6110 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z506,Z3820,(R Z7071 u80 80),Z506⟩,⟨Z1158,(R (R Z4746 u72 72) u112 112),Z1158,Z1158⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5443,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6298 u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨Z594,(R Z4104 u112 112),Z7390,Z594⟩,⟨Z1354,(R (R (R Z4897 u72 72) u112 112) u127 127),Z1354,Z1354⟩,⟨Z2215,(R Z5642 u127 127),Z2215,Z2215⟩,⟨(R u60 Z3067 60),(R Z6478 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R Z6733 u80 80),(R u65 Z128 65)⟩,⟨Z908,Z4346,(R Z7573 u88 88),Z908⟩,⟨(R u29 Z1479 29),(R Z5137 u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2339 45),Z5992,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u103 Z345 103),Z3647,(R Z6905 u88 88),(R u103 Z345 103)⟩,⟨Z1030,(R Z4551 u127 127),Z7778,Z1030⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5326 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2588 49),Z6156,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z537,Z3881,(R Z7115 u88 88),Z537⟩,⟨Z1200,(R (R Z4774 u72 72) u100 100),Z1200,Z1200⟩,⟨(R u103 Z2021 103),(R (R Z5480 u102 102) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2942,(R Z6324 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4142,(R (R Z7424 u80 80) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1384,(R Z4942 u100 100),Z1384,Z1384⟩,⟨Z2241,(R Z5700 u112 112),Z2241,Z2241⟩,⟨(R Z3205 u128 128),Z6518,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3216 64),Z6534,(R u1 Z9 1)⟩,⟨Z682,(R Z4155 u102 102),(R (R Z7430 u80 80) u88 88),Z682⟩,⟨Z1395,(R Z4957 u102 102),Z1395,Z1395⟩,⟨Z2246,(R (R Z5712 u100 100) u112 112),Z2246,Z2246⟩⟩,⟨⟨Z147,Z3465,(R Z6749 u80 80),Z147⟩,⟨Z924,Z4363,Z7588,Z924⟩,⟨(R u93 Z1487 93),(R (R Z5156 u100 100) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6006,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z356,Z3672,(R (R Z6934 u80 80) u88 88),Z356⟩,⟨(R Z1038 u88 88),(R (R Z4572 u100 100) u112 112),Z7818,(R Z1038 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5334,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6178,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,(R Z3976 u72 72),Z7130,Z544⟩,⟨Z1207,(R Z4785 u72 72),Z1207,Z1207⟩,⟨(R u45 Z2090 45),(R Z5498 u127 127),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z2961 60),(R Z6340 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,Z6576,(R u65 Z31 65)⟩,⟨Z746,Z4211,(R Z7451 u80 80),Z746⟩,⟨Z1416,(R Z5011 u127 127),Z1416,Z1416⟩,⟨(R u60 Z2262 60),(R Z5772 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3527,Z6795,(R (R Z190 u72 72) u100 100)⟩,⟨Z962,(R Z4402 u112 112),(R Z7640 u88 88),Z962⟩,⟨(R u29 Z1503 29),Z5197,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),(R Z6044 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,Z6969,(R u65 Z447 65)⟩,⟨Z1106,Z4667,Z1106,Z1106⟩,⟨(R (R Z1759 u100 100) u102 102),Z5371,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2682 49),Z6212,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z563,(R Z4006 u72 72),(R Z7198 u80 80),Z563⟩,⟨Z1278,(R (R Z4817 u72 72) u102 102),Z1278,Z1278⟩,⟨Z2162,(R Z5541 u127 127),Z2162,Z2162⟩,⟨(R u60 Z3006 60),(R Z6402 u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3373,Z6640,(R u65 Z64 65)⟩,⟨Z785,Z4262,Z7494,Z785⟩,⟨(R u60 Z1432 60),Z5062,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2307 45),(R Z5845 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z262,Z3568,(R Z6822 u88 88),Z262⟩,⟨Z993,Z4462,(R Z7680 u88 88),Z993⟩,⟨(R u93 Z1536 93),(R Z5246 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2522,Z6082,Z2522,Z2522⟩⟩,⟨⟨Z492,Z3793,Z7027,Z492⟩,⟨(R Z1142 u88 88),(R Z4731 u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1826,Z5418,Z1826,Z1826⟩,⟨Z2778,Z6268,Z2778,Z2778⟩⟩,⟨⟨Z579,Z4058,(R Z7300 u80 80),Z579⟩,⟨Z1330,(R (R Z4862 u72 72) u100 100),Z1330,Z1330⟩,⟨Z2187,(R Z5597 u127 127),Z2187,Z2187⟩,⟨(R u60 Z3056 60),(R Z6452 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3428,Z6684,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4318,Z7524,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1464 u124 124),(R Z5101 u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2328 109),(R Z5970 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z314,Z3617,Z6865,Z314⟩,⟨Z1009,(R Z4519 u102 102),Z7737,Z1009⟩,⟨(R u93 Z1591 93),(R Z5302 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2555 113),(R Z6122 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z511,Z3830,(R Z7078 u80 80),Z511⟩,⟨Z1170,(R Z4754 u72 72),Z1170,Z1170⟩,⟨(R Z1948 u40 40),(R Z5455 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2872 104) 120),(R (R Z6304 u80 80) u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z605,(R Z4120 u127 127),(R Z7405 u80 80),Z605⟩,⟨Z1359,(R Z4911 u100 100),Z1359,Z1359⟩,⟨Z2223,Z5661,Z2223,Z2223⟩,⟨(R u60 Z3072 60),(R Z6486 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3268 64),Z6544,(R u65 Z19 65)⟩,⟨Z695,(R Z4172 u112 112),(R Z7435 u80 80),Z695⟩,⟨Z1403,(R Z4974 u112 112),Z1403,Z1403⟩,⟨(R u60 Z2250 60),Z5732,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z160,Z3491,(R Z6779 u80 80),Z160⟩,⟨Z929,(R Z4368 u127 127),Z7613,Z929⟩,⟨(R u93 Z1491 93),(R Z5163 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6014,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z364,Z3707,(R Z6939 u80 80),Z364⟩,⟨Z1042,(R Z4593 u102 102),Z7825,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5341,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6186 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,(R Z3986 u72 72),Z7154,Z548⟩,⟨Z1215,(R (R Z4794 u72 72) u112 112),Z1215,Z1215⟩,⟨(R u109 Z2122 109),(R Z5512 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2979,Z6351,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z6584,(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z4227,(R Z7468 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1420 60),(R (R Z5024 u102 102) u112 112),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R (R Z5782 u100 100) u112 112) u127 127),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨Z194,Z3533,Z6804,Z194⟩,⟨Z971,(R Z4418 u127 127),(R Z7646 u88 88),Z971⟩,⟨(R u29 Z1508 29),(R Z5207 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),(R Z6055 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z465,Z3741,(R Z6976 u88 88),Z465⟩,⟨Z1114,(R Z4675 u112 112),Z1114,Z1114⟩,⟨(R Z1763 u102 102),(R (R Z5377 u100 100) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2734,Z6224,Z2734,Z2734⟩⟩,⟨⟨Z567,(R (R Z4030 u72 72) u112 112),(R Z7203 u88 88),Z567⟩,⟨(R u93 Z1292 93),(R Z4831 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,(R (R Z5550 u100 100) u127 127),Z2173,Z2173⟩,⟨Z3018,Z6412,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z6656,(R u65 Z68 65)⟩,⟨Z789,(R Z4276 u100 100),Z7499,Z789⟩,⟨Z1441,(R Z5072 u127 127),Z1441,Z1441⟩,⟨(R u109 Z2315 109),(R (R Z5856 u112 112) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z269,Z3574,(R Z6827 u88 88),Z269⟩,⟨Z997,Z4471,Z7690,Z997⟩,⟨(R u29 Z1556 29),(R Z5263 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),Z6092,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z499,Z3800,(R Z7041 u88 88),Z499⟩,⟨Z1146,(R Z4736 u72 72),Z1146,Z1146⟩,⟨Z1833,(R Z5426 u112 112),Z1833,Z1833⟩,⟨Z2805,Z6276,Z2805,Z2805⟩⟩,⟨⟨Z584,Z4070,(R Z7320 u88 88),Z584⟩,⟨Z1342,(R (R (R Z4871 u72 72) u102 102) u112 112),Z1342,Z1342⟩,⟨Z2198,(R (R Z5612 u100 100) u112 112),Z2198,Z2198⟩,⟨(R u60 Z3060 60),(R Z6460 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3436,Z6704,(R u65 Z115 65)⟩,⟨Z883,Z4326,Z7548,Z883⟩,⟨(R u29 Z1471 29),(R Z5114 u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5978,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3635,Z6872,(R Z323 u39 39)⟩,⟨Z1017,(R Z4533 u112 112),Z7750,Z1017⟩,⟨Z1623,Z5313,Z1623,Z1623⟩,⟨Z2575,Z6134,Z2575,Z2575⟩⟩,⟨⟨Z522,Z3866,(R Z7095 u88 88),Z522⟩,⟨Z1192,(R (R Z4763 u72 72) u112 112),Z1192,Z1192⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5466 u100 100),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u49 Z2895 49),(R Z6311 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4126,(R (R Z7411 u80 80) u88 88),(R Z612 u80 80)⟩,⟨Z1369,Z4926,Z1369,Z1369⟩,⟨Z2231,(R Z5674 u102 102),Z2231,Z2231⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6498,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3276 60) 64),Z6552,(R u65 Z23 65)⟩,⟨(R Z718 u80 80),(R Z4188 u127 127),(R Z7440 u80 80),(R Z718 u80 80)⟩,⟨Z1408,Z4980,Z1408,Z1408⟩,⟨(R u60 Z2254 60),(R Z5742 u127 127),(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z164,Z3498,(R Z6783 u80 80),Z164⟩,⟨Z933,(R Z4382 u100 100),Z7620,Z933⟩,⟨(R u93 Z1495 93),(R Z5178 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6024,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z374,Z3715,(R Z6944 u80 80),Z374⟩,⟨(R u93 Z1070 93),(R Z4615 u102 102),Z7844,(R u93 Z1070 93)⟩,⟨Z1712,(R Z5351 u127 127),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6192,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z555,(R Z3991 u72 72),(R Z7188 u80 80),Z555⟩,⟨(R Z1224 u56 56),(R Z4802 u72 72),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2151,(R Z5522 u100 100),Z2151,Z2151⟩,⟨(R Z2993 u124 124),Z6362,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z6592,(R u1 Z40 1)⟩,⟨Z776,(R Z4236 u112 112),(R Z7477 u80 80),Z776⟩,⟨Z1424,(R Z5037 u112 112),Z1424,Z1424⟩,⟨(R u45 Z2297 45),(R (R Z5801 u102 102) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3545,Z6809,(R u65 Z227 65)⟩,⟨Z984,(R Z4434 u102 102),(R Z7657 u88 88),Z984⟩,⟨(R u93 Z1528 93),(R Z5217 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6064,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z476,Z3760,Z6989,Z476⟩,⟨Z1120,(R Z4701 u112 112),Z1120,Z1120⟩,⟨Z1789,(R (R Z5389 u102 102) u127 127),Z1789,Z1789⟩,⟨(R Z2757 u56 56),Z6238,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z571,(R Z4043 u72 72),(R Z7235 u88 88),Z571⟩,⟨Z1315,(R (R Z4844 u72 72) u112 112),Z1315,Z1315⟩,⟨Z2177,(R Z5571 u127 127),Z2177,Z2177⟩,⟨(R (R Z3047 u124 124) u127 127),Z6426,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3393,Z6664,Z87⟩,⟨Z793,(R Z4296 u112 112),(R Z7505 u88 88),Z793⟩,⟨Z1447,(R Z5087 u127 127),Z1447,Z1447⟩,⟨(R u109 Z2319 109),Z5954,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3585,Z6836,(R Z294 u72 72)⟩,⟨Z1001,(R Z4494 u112 112),Z7713,Z1001⟩,⟨(R u29 Z1566 29),(R (R Z5276 u100 100) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),Z6102,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z503,Z3816,(R Z7068 u80 80),Z503⟩,⟨Z1151,(R (R Z4741 u72 72) u100 100),Z1151,Z1151⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨(R u120 Z2817 120),Z6288,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z590,(R Z4084 u100 100),(R Z7341 u88 88),Z590⟩,⟨Z1348,(R (R Z4889 u72 72) u112 112),Z1348,Z1348⟩,⟨Z2211,(R (R Z5624 u102 102) u127 127),Z2211,Z2211⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6472 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3454,Z6724,(R u65 Z125 65)⟩,⟨Z905,(R Z4334 u102 102),(R Z7567 u88 88),Z905⟩,⟨(R u29 Z1476 29),(R Z5126 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z5986,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z342 103),Z3642,Z6894,(R u103 Z342 103)⟩,⟨Z1024,Z4546,Z7761,Z1024⟩,⟨Z1627,(R Z5318 u102 102),Z1627,Z1627⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z3877,(R Z7107 u88 88),Z531⟩,⟨(R Z1197 u88 88),(R Z4770 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5475 u102 102),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u113 Z2933 113),(R Z6321 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4134,(R Z7420 u80 80),(R Z617 u80 80)⟩,⟨Z1381,(R Z4936 u127 127),Z1381,Z1381⟩,⟨Z2238,(R Z5692 u127 127),Z2238,Z2238⟩,⟨(R u64 Z3169 64),Z6512,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,Z6562,(R u65 Z27 65)⟩,⟨Z722,Z4198,(R Z7446 u80 80),Z722⟩,⟨Z1412,Z4996,Z1412,Z1412⟩,⟨(R u60 Z2258 60),(R (R (R Z5756 u100 100) u102 102) u112 112),(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z175,Z3505,(R Z6790 u80 80),Z175⟩,⟨Z957,(R Z4387 u102 102),(R Z7634 u88 88),Z957⟩,⟨(R u93 Z1499 93),(R Z5192 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2491 49),Z6038,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z379 u40 40),Z3721,(R Z6959 u88 88),(R Z379 u40 40)⟩,⟨(R u93 Z1083 93),(R Z4654 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1734,Z5361,Z1734,Z1734⟩,⟨(R Z2651 u56 56),Z6200,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z559,(R Z3998 u72 72),(R Z7192 u80 80),Z559⟩,⟨(R u29 Z1255 29),(R (R Z4808 u72 72) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2158,(R Z5531 u127 127),Z2158,Z2158⟩,⟨Z2997,Z6378,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z6632,(R u1 Z44 1)⟩,⟨Z781,(R Z4251 u127 127),(R Z7484 u80 80),Z781⟩,⟨(R u60 Z1428 60),(R Z5049 u112 112),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2303 45),(R (R Z5816 u102 102) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z247,Z3553,Z6816,Z247⟩,⟨Z989,Z4443,(R Z7670 u88 88),Z989⟩,⟨(R u93 Z1532 93),(R Z5230 u112 112),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),Z6075,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z486,Z3767,Z7002,Z486⟩,⟨Z1131,(R (R Z4706 u112 112) u127 127),Z1131,Z1131⟩,⟨(R Z1815 u100 100),(R Z5407 u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2764 120),Z6254,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z575,(R (R Z4048 u72 72) u127 127),Z7276,Z575⟩,⟨Z1323,(R (R Z4854 u72 72) u112 112),Z1323,Z1323⟩,⟨Z2183,(R Z5586 u127 127),Z2183,Z2183⟩,⟨(R Z3051 u127 127),Z6436,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,Z6676,(R u1 Z91 1)⟩,⟨Z797,Z4313,(R Z7509 u88 88),Z797⟩,⟨Z1456,(R Z5092 u100 100),Z1456,Z1456⟩,⟨(R u109 Z2323 109),Z5962,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3595,Z6849,(R Z298 u102 102)⟩,⟨Z1005,(R Z4510 u127 127),Z7730,Z1005⟩,⟨(R u93 Z1580 93),Z5292,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2551 113),(R Z6112 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z507,Z3821,(R Z7072 u80 80),Z507⟩,⟨Z1160,(R (R Z4750 u72 72) u127 127),Z1160,Z1160⟩,⟨Z1930,(R Z5445 u102 102),Z1930,Z1930⟩,⟨(R u103 Z2829 103),(R Z6300 u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z595,Z4114,(R Z7398 u80 80),Z595⟩,⟨Z1355,(R (R Z4903 u72 72) u127 127),Z1355,Z1355⟩,⟨Z2217,(R Z5645 u112 112),Z2217,Z2217⟩,⟨(R u60 Z3068 60),(R Z6480 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,Z6738,(R u65 Z129 65)⟩,⟨Z920,(R Z4350 u112 112),(R Z7575 u88 88),Z920⟩,⟨(R u29 Z1483 29),(R Z5143 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z5994,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3649,Z6914,(R u103 Z346 103)⟩,⟨Z1031,(R Z4552 u127 127),Z7779,Z1031⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5327,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2589 49),Z6164,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,Z3882,(R Z7116 u88 88),Z539⟩,⟨Z1202,(R Z4778 u72 72),Z1202,Z1202⟩,⟨(R u103 Z2022 103),Z5488,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2946,(R Z6326 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4143,(R (R Z7425 u80 80) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1385,(R Z4947 u112 112),Z1385,Z1385⟩,⟨Z2242,(R (R Z5701 u112 112) u127 127),Z2242,Z2242⟩,⟨(R Z3206 u128 128),Z6520,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40225 ok40225)
