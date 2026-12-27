import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
private def s38545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 10551960965571011592206) (lf 954873083104755784) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 7527055302971760164908) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 639585919246123016) (lf 16980353229) (lf 16980353229))) (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 3825541159) (lf 6715389541134645952528) (lf 3825541159) (lf 3825541159)) (node (lf 40136939708425) (lf 7896107282434980642868) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8707836057283482812428) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 954842291477176336) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468967) (lf 7527046286976412385308) (lf 7449468967) (lf 7449468967)) (node (lf 8707854107422429315212) (lf 891797947766325260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1153055655092715542) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 918826693899681832) (lf 12147925125) (lf 12147925125)) (node (lf 93696104703966975552176150) (lf 7527082316872943042590) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 140748629696550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249001663) (lf 972878681964478520) (lf 17249001663) (lf 17249001663)))) (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 963886879429279828) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 8560117987306438590472) (lf 17248821469) (lf 17248821469))) (node (node (lf 9731907719) (lf 3342701) (lf 9731907719) (lf 9731907719)) (node (lf 92919941079177) (lf 7379508356586416799760) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 9298113876334496874550) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108013067185733798) (lf 140747018469390) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 10671497359) (lf 878297595318222876) (lf 10671497359) (lf 10671497359)) (node (lf 368681) (lf 7822230220953321111580) (lf 368681) (lf 368681)) (node (lf 1728595) (lf 85221681266702) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 972867685371740196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10671546515) (lf 954857689941966892) (lf 10671546515) (lf 10671546515)) (node (lf 3825655861) (lf 7896161313535881281566) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 1044942876092203076) (lf 6510288983) (lf 6510288983)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 6420169578360718196752) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 7527082325669036064814) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8560262102494514708488) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 7822338300747308433424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044945627757707400) (lf 9298122895628379537484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792233005) (lf 882786896194338836) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957263) (lf 1134992876326379548) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864371) (lf 7896161312436369653788) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 738675561106538518) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 9002839861568947552294) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1777815) (lf 918841538044854318) (lf 1777815) (lf 1777815)) (node (lf 516123) (lf 7379481348182792060968) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 129752774836304) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 9076861042636729712710) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 7822131135164449013776) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736542807803314182) (lf 7896125293534955274286) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693637) (lf 747674509326467084) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 711647910458277904) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 7822131141761518780444) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 85221278613512) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 7231952421693516349462) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 963859941058854942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 7379472335485979164702) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 1044925283906158628) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693417238545760312) (lf 7969876246530466807864) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 253979) (lf 963869282075697204) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 7896107275837910876200) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 134150821412974) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 1153055660595642472) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3326247) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 1008916278633300040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 666607517010395144) (lf 6510338135) (lf 6510338135))) (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 7895981161854204739600) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 7896125296833490157620) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 747675608838094862) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 963849490866397200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015105872015) (lf 9297933718055750565916) (lf 105015105872015) (lf 105015105872015)) (node (lf 13557612686) (lf 1062934733606715404) (lf 13557612686) (lf 13557612686)) (node (lf 16443662515) (lf 8560036937906308562980) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670533) (lf 783720904101576748) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 9297969747952281223198) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 1044936279022436408) (lf 135804116164807) (lf 135804116164807)) (node (lf 2097342) (lf 9076861034940148318264) (lf 2097342) (lf 2097342)))) (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 1135023665269669972) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 9298059827641410191404) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645))) (node (node (lf 9731907717) (lf 3260783) (lf 9731907717) (lf 9731907717)) (node (lf 128104447402121) (lf 8264952072126085890064) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 7896125307828606435400) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257833) (lf 675621313334919188) (lf 15638257833) (lf 15638257833))) (node (node (lf 11745222795) (lf 819740898585133084) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 7379517370382741323804) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 85221681512462) (lf 16309199059) (lf 16309199059)) (node (lf 134705544077493) (lf 1098968476817162276) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282224791) (lf 1008900880973979692) (lf 12282224791) (lf 12282224791)) (node (lf 3825655849) (lf 9298122870339612098590) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 1107993270875504708) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 7526974222785304559632) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907571875973) (lf 9297969756748374245422) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892515) (lf 1153049057083326472) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 7896161305839299887120) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 9298167937122211463254) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 1062930883168305172) (lf 15906726093) (lf 15906726093))) (node (node (lf 5435957257) (lf 783713201077731358) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864341) (lf 9298122869240100470812) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530437) (lf 1044920335768289302) (lf 119311307530437) (lf 119311307530437)) (node (lf 1112522164304265398) (lf 1062940778772955174) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1220745) (lf 1008901984982138926) (lf 1220745) (lf 1220745)) (node (lf 94905178124558540946620442) (lf 8264925063722461151272) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778323) (lf 1044953871208480856) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 1098997064119550032) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 2617319431) (lf 2617319431)) (node (lf 100617059360903) (lf 6346436645261274316816) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503794375) (lf 8265096203806836424750) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 878296495001272336) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739076749) (lf 6346436651858344083484) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 85221278859272) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 201218077835366) (lf 8560117995003019984918) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 46731190509573) (lf 1134996726899245086) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 8264916051025648255006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 1107975678689460260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14020088513050675347516) (lf 9002893914660080746552) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1269899) (lf 1135006070465912884) (lf 1269899) (lf 1269899)) (node (lf 1024061) (lf 7896125290236420390952) (lf 1024061) (lf 1024061)) (node (lf 8389369941) (lf 5239505895649074839560) (lf 8389369941) (lf 8389369941)) (lf 3522845)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 1843359) (lf 963882476215304227) (lf 1843359) (lf 1843359)) (node (lf 4228243487) (lf 7822230229749414133804) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018385) (lf 6789149491433807593480) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 22541129293831) (lf 3211625) (lf 22541129293831) (lf 22541129293831)) (node (lf 7046766629) (lf 6715398548333900709904) (lf 7046766629) (lf 7046766629)) (node (lf 57729796874309) (lf 9298113875234985246772) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 7969822180245194080270) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 1134986279256612880) (lf 1171471) (lf 1171471)) (node (lf 104465350082702) (lf 7527055294175667142684) (lf 104465350082702) (lf 104465350082702)) (node (lf 53331750395977) (lf 140747891376140) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 7305739405685070168100) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 810742495423397932) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 7822320294045380313118) (lf 135801968320663) (lf 135801968320663)) (node (lf 972895731106496662) (lf 140749837393976) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2105569) (lf 7969885260326791331908) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 88253503491431971867082756) (lf 1135024764781297750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 8560181037701221892104) (lf 843843) (lf 843843))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 128105521160329) (lf 7822239221555506102288) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 9298113886230101524552) (lf 119310502125705) (lf 119310502125705)) (node (lf 1049465172316979368) (lf 7969741118750436147220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745353871) (lf 954852741669879836) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 9297978754052024352796) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 882790749048438804) (lf 16309182611) (lf 16309182611)) (node (lf 1103514964915290292) (lf 9003056033251550101540) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14429905047) (lf 810743593928343587) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 7379472340983537303592) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 108862053679174) (lf 119311441764553) (lf 119311441764553)) (node (lf 3383707) (lf 1044943972181082182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 9297861653864642740240) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 7896026214343152943150) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990819) (lf 639588118269378572) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9298122862643030704144) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 698139315229851656) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 9003056024455457079316) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731940489) (lf 819744752982736926) (lf 9731940489) (lf 9731940489)) (node (lf 101716973740197) (lf 6715371534432717832222) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704470319253) (lf 828752501791981604) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986683961) (lf 972868786359828518) (lf 7986683961) (lf 7986683961))) (node (node (lf 14563844233) (lf 819754099167117364) (lf 14563844233) (lf 14563844233)) (node (lf 1548443) (lf 8264952085320225423400) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 140751984877656) (lf 1810643) (lf 1810643)) (node (lf 3277077) (lf 1108015258624950352) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 7379454313390888255504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 9298167915131978907694) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 7969876222341210996748) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 810737552788455440) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 7527028272577902870556) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 112713566560397) (lf 140747891343368) (lf 112713566560397) (lf 112713566560397)) (node (lf 201218077802542) (lf 7969885235038023893014) (lf 201218077802542) (lf 201218077802542))) (node (node (lf 10182981059645083369476) (lf 878296496611885096) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 7379481342685233922078) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 882796796832153638) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 8560181064089500958776) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663780156267462668) (lf 954863187500105782) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 8265096200508301541416) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 7305541231908302716936) (lf 8389369885) (lf 8389369885)) (lf 3522847)))) (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 123155906789520) (lf 1008918473160097859) (lf 123155906789520) (lf 123155906789520)) (node (lf 12819226783) (lf 7379517379178834346028) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 7231952413996934955016) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 7895990169053459496976) (lf 3825541129) (lf 3825541129)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 8560181040999756775438) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448974183116652550) (lf 774708756574732316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3154485265) (lf 9297942725255005323292) (lf 3154485265) (lf 3154485265)) (node (lf 1513262256791060552) (lf 747682759824424974) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329169461) (lf 9002839860469435924516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 7822338308443889827870) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 107762542051396) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 1044942872669454404) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3195205) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 1135030264486920288) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 74774173319176) (lf 1892581) (lf 1892581))) (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 7527172381168909221904) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595131529) (lf 7896161338824648720460) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 828743700665794580) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973581) (lf 1008895937198424092) (lf 1140973581) (lf 1140973581)) (node (lf 16308920467) (lf 7822338307344378200092) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1062934734143586324) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986667575) (lf 7305739406784581795878) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 900815587818102830) (lf 10134659209) (lf 10134659209)) (node (lf 499763) (lf 8264916056523206393896) (lf 499763) (lf 499763)) (node (lf 14564384969) (lf 108862053924934) (lf 14564384969) (lf 14564384969)) (node (lf 3260681) (lf 9002983994349209714758) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 6641539514444890226704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670170696942895236) (lf 7896107279136445759534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 675616915288408076) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964941) (lf 6420178592157042720796) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921925) (lf 747682759421771784) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484301) (lf 7969732112650693017622) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 918823944785068062) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025317) (lf 9297915704756752678942) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 90170356006948) (lf 119311307415701) (lf 119311307415701)) (node (lf 7047159865) (lf 140748629327910) (lf 7047159865) (lf 7047159865))) (node (node (lf 14564139145) (lf 918833285130903604) (lf 14564139145) (lf 14564139145)) (node (lf 1466539) (lf 7822239234749645635624) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 1108013062084804712) (lf 1728667) (lf 1728667)) (node (lf 3227927) (lf 9003074076237361938520) (lf 3227927) (lf 3227927)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 2751782949) (lf 8264898028930557345808) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 7896026217641687826484) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 1044912086343876620) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 900799095143424016) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 6420241642551826022428) (lf 3154468903) (lf 3154468903)) (node (lf 1062970472097464516) (lf 738675560435449868) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1933544) (lf 9002983967960930648086) (lf 1933544) (lf 1933544))) (node (node (lf 117110136283283) (lf 819747495654899752) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 1044926383417786406) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153060609204256956) (lf 1062950674377605176) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 103914386137229) (lf 1008906378532118582) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 9298167911833444024360) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 9002641686692668473352) (lf 15101304989) (lf 15101304989)) (lf 3260709))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 10551960982613777399830) (lf 954873077803057219) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1135011022027194524) (lf 7822203208151649861676) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832738461) (lf 7969633025762309292040) (lf 14832738461) (lf 14832738461))) (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 2751782921) (lf 7379472327789397770256) (lf 2751782921) (lf 2751782921)) (node (lf 48933703852103) (lf 8265042163909842763828) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986815079) (lf 9076861010750892507148) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 954852740864573456) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468943) (lf 7822194192156302082076) (lf 7449468943) (lf 7449468943)) (node (lf 1062970472097415308) (lf 85221547048972) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986913395) (lf 6789149506826970382372) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 1008898681950724136) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 7822230222052832739358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 882806692436803640) (lf 119311441748167) (lf 119311441748167)) (node (lf 2097398) (lf 9002983986652628320312) (lf 2097398) (lf 2097398)))) (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 963886874261880899) (lf 417827) (lf 417827)) (node (lf 581699) (lf 7527172396562072010796) (lf 581699) (lf 581699)) (node (lf 17248821465) (lf 9002839845076273135624) (lf 17248821465) (lf 17248821465))) (node (node (lf 11342520455) (lf 3162479) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402149) (lf 7527082309176361648144) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 9298122883533751631926) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 8560262105793049591822) (lf 1908841) (lf 1908841))) (node (node (lf 11745239183) (lf 810737553593761820) (lf 11745239183) (lf 11745239183)) (node (lf 368657) (lf 7896017197248293535772) (lf 368657) (lf 368657)) (node (lf 5839167571) (lf 972862741193359374) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461525) (lf 1044925280483409956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159251) (lf 963864889196724268) (lf 12282159251) (lf 12282159251)) (node (lf 3825655861) (lf 8265096195010743402526) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 1062957274601717828) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 8707836088069808390212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 6641530507245635469328) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 7822230230848925761582) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 9002983960264349253640) (lf 1925351) (lf 1925351))) (node (node (lf 5033287691) (lf 3539321) (lf 5033287691) (lf 5033287691)) (node (lf 11745468587) (lf 7896125277042280857616) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 9298167931624653324364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 7969885233938512265236) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140957193) (lf 774708756708950046) (lf 1140957193) (lf 1140957193)) (node (lf 29140480991253) (lf 8265096193911231774748) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 747682760361295894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 7969885243834116915238) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416376969) (lf 954858784151683107) (lf 12416376969) (lf 12416376969)) (node (lf 1007679) (lf 7527055300772736909352) (lf 1007679) (lf 1007679)) (node (lf 1008925627905638600) (lf 10402775120) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244301) (lf 1153055658313941062) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3539285) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 7895918111459421437968) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 8265060175009817395246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 7231952416195958210572) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 756694357259911184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7895918118056491204636) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 972862740790706184) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 7305739397988488773654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 963857187447791646) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 7527046288075924013086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 1062939682415673380) (lf 134704470204565) (lf 134704470204565)) (node (lf 1024123) (lf 8560172056890246201400) (lf 1024123) (lf 1024123))) (node (node (lf 1286299) (lf 1008905283517022260) (lf 1286299) (lf 1286299)) (node (lf 499765) (lf 8265042157312772997160) (lf 499765) (lf 499765)) (node (lf 6510321741) (lf 135250333057134) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 1108015258624966764) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 1302685) (lf 1008916274136809539) (lf 1302685) (lf 1302685)) (node (lf 516127) (lf 6715425585324827770924) (lf 516127) (lf 516127)) (node (lf 6510338079) (lf 675614716265152520) (lf 6510338079) (lf 6510338079))) (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 8264916043329066860560) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 8265060178308352278580) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 1153012773601722382) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582794) (lf 1008895936393117712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 6641611578635998052380) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1654926) (lf 85221547294732) (lf 1654926) (lf 1654926)) (node (lf 16577880275) (lf 747687705479266340) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 878297596391964716) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 7527091324072197799966) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 1062950677531951160) (lf 118211661586583) (lf 118211661586583)) (node (lf 2015422) (lf 1098979471933685816) (lf 2015422) (lf 2015422)))) (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 1135023662652096579) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 7822338316140471222316) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 1153029265873731592) (lf 827459) (lf 827459))) (node (node (lf 92918464454789) (lf 3285391) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 9297969740255699828752) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 8265060189303468556360) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 7969669061156398088212) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 900805692213452828) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691421747) (lf 7527091322972686172188) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 738675560972320788) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980628) (lf 1107975676206120996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429708439) (lf 1008913530458210348) (lf 14429708439) (lf 14429708439)) (node (lf 466997) (lf 9298167906335885885470) (lf 466997) (lf 466997)) (node (lf 6510288969) (lf 140750642249755) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 9076861041537218084932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 7822122127965194256400) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 7379517380278345973806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 9076861008551869251592) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 15772016811) (lf 8265096187314162008080) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 129752774959212) (lf 1679563) (lf 1679563)) (node (lf 15906726061) (lf 1098959680724140052) (lf 15906726061) (lf 15906726061))) (node (node (lf 79724190736521) (lf 810734797835231262) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 1062934734277804054) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986913337) (lf 91266847735846) (lf 7986913337) (lf 7986913337))) (node (node (lf 1515669) (lf 1008901980485607470) (lf 1515669) (lf 1515669)) (node (lf 1564861) (lf 9297942731852075089960) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 1062968269717995608) (lf 1007711) (lf 1007711)) (node (lf 3326223) (lf 140751984590928) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 127005875364007) (lf 6420223621556246741008) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512007) (lf 9298113871936450363438) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 9002839847275296391180) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 6420223628153316507676) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 1098963530357309448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648378493627318318) (lf 9002839852772854530070) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46732801187861) (lf 1134993975838007326) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 9297933719155262193694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 140748495478820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 14020088513050675216444) (lf 9076680890955053170744) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1286173) (lf 900819991971561526) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 8265060171711282511912) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (lf 3359007)))) (node (node (node (node (lf 286731) (lf 3309873) (lf 286731) (lf 286731)) (node (lf 1286289) (lf 963882481382768716) (lf 1286289) (lf 1286289)) (node (lf 12819292335) (lf 7896017206044386557996) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 747672310303211528) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 40133315338247) (lf 3260777) (lf 40133315338247) (lf 40133315338247)) (node (lf 31338833158153) (lf 7379481334988652527632) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 8265105214304626065460) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 882783597659455502) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 734173611149213724) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465350049934) (lf 7822203199355556839452) (lf 104465350049934) (lf 104465350049934)) (node (lf 44535388905489) (lf 698139315632504846) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566549) (lf 828752496758816804) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650327059) (lf 819749693805658147) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 7896107270340352737310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108004270019068054) (lf 891820483057057819) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17249050849) (lf 9002902928456405270596) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1135024762163740739) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 7896161321232462676012) (lf 46734412161093) (lf 46734412161093)) (node (lf 876611) (lf 1153030365385375752) (lf 876611) (lf 876611))) (node (node (lf 110512261111941) (lf 3309941) (lf 110512261111941) (lf 110512261111941)) (node (lf 828755251310133384) (lf 7896026197850478526480) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595147913) (lf 8265105225299742343240) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8560036929110215540756) (lf 1925227) (lf 1925227))) (node (node (lf 6420178585566483398790) (lf 954848888547205148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 7822320292945868685340) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 85222083919892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298262528114529304756) (lf 9076861023945032040484) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639145) (lf 7527046293573482151976) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 972886381565771846) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 1098987168514834502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 6198817656675055681552) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 8264961095818015064110) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7969633027961332547596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3539325) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020251173) (lf 9298167898639304491024) (lf 3020251173) (lf 3020251173)) (node (lf 1663115) (lf 666607519896076296) (lf 1663115) (lf 1663115)) (node (lf 16980484325) (lf 9076861015148939018260) (lf 16980484325) (lf 16980484325))) (node (node (lf 79724123619464) (lf 819741998096760862) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702591025331) (lf 7527028273677414498334) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237829) (lf 882795697320525860) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852597337) (lf 1044926380397887526) (lf 7852597337) (lf 7852597337))) (node (node (lf 1515657) (lf 819754092724666420) (lf 1515657) (lf 1515657)) (node (lf 1564851) (lf 9297969753449839362088) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1062977065811017832) (lf 1810635) (lf 1810635)) (node (lf 3293461) (lf 1108019656671526992) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 7527028265980833103888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430036103) (lf 7379517383576880857140) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 8560172032700990390284) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 810727102260609040) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709974640019669132) (lf 7822176177757792567324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 140746616168456) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919785) (lf 8560181045397803286550) (lf 17248919785) (lf 17248919785))) (node (node (lf 12147925139) (lf 783718705078321192) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 7527055295275178770462) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 891803996086911014) (lf 65426915254343) (lf 65426915254343)) (node (lf 141304224719069) (lf 9002902921859335503928) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537312397) (lf 954863182198366262) (lf 10537312397) (lf 10537312397)) (node (lf 8389107757) (lf 9298113868637915480104) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 630578719991365640) (lf 15101305045) (lf 15101305045)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1008918479804039244) (lf 1335331) (lf 1335331)) (node (lf 1564847) (lf 7822239236948668891180) (lf 1564847) (lf 1564847)) (node (lf 1585320401457315920) (lf 7305739390291907379208) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9740205152082650513412) (lf 3195245) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7046897705) (lf 8264925050528321617936) (lf 7046897705) (lf 7046897705)) (node (lf 57730333810761) (lf 7822338321638029361206) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 972855590743834638) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387275) (lf 774704902311346204) (lf 96216999387275) (lf 96216999387275)) (node (lf 385065) (lf 6715425576528734748700) (lf 385065) (lf 385065)) (node (lf 1513254010118275088) (lf 828747553117241358) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 112434676543674628493180980) (lf 882795692287361060) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10256632915856606773254) (lf 900827139401121836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 972885277557686299) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 1062957271447371844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 5829873768000938803216) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 1098953083654373384) (lf 1925349) (lf 1925349))) (node (node (lf 13490266249) (lf 3408249) (lf 13490266249) (lf 13490266249)) (node (lf 1044936279962468488) (lf 7822320286348798918672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 8265096220299510841420) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 7969822183543728963604) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 1008892084880957468) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 85222084165652) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798700558169410289718) (lf 828753596270444582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12416376981) (lf 900827139535339566) (lf 12416376981) (lf 12416376981)) (node (lf 499739) (lf 9297933724652820332584) (lf 499739) (lf 499739)) (node (lf 123709622493385) (lf 140750776918086) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1153040265150922822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 6715326490739862650896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 8265042160611307880494) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 6789140486433576091660) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 702640711203520528) (lf 42333143965709) (lf 42333143965709)) (node (lf 3020201997) (lf 6641539521041959993372) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710789) (lf 828747552714588168) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484269) (lf 6789149499130388987926) (lf 16980484269) (lf 16980484269))) (node (node (lf 10134659219) (lf 918821190502998046) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 6420241643651337650206) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 90168208523300) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862825528) (lf 1153055656166457382) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 972878684649324680) (lf 954862087988478004) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1466523) (lf 7896026211044618059816) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 129752774852716) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 9076861052532334362712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174565) (lf 9297915697060171284496) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 8264961099116549947444) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 1062926485121794060) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 900809545336029200) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468879) (lf 6641602571436743295004) (lf 3154468879) (lf 3154468879)) (node (lf 990904631520952460) (lf 747682759690207244) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2097388) (lf 9076770944255903072278) (lf 2097388) (lf 2097388))) (node (node (lf 10537312389) (lf 900812289282998307) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 9297942726354516951070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1062940781927301158) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609204125884) (lf 1098979471933440056) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8117414155484147122316) (lf 1008913531129298998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1152998479547695112) (lf 14832804045) (lf 14832804045)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 10551960982613777399822) (lf 963880282359513160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 8559928836122088685576) (lf 16980353181) (lf 16980353181))) (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 7046766631) (lf 7527046280379342618640) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 9298059832039456702516) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 6125057700878335901710) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 954842291477438480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 7895981168451274506268) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 972862741059141644) (lf 13624729743) (lf 13624729743)) (node (lf 16577896691) (lf 747687703466000420) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670933) (lf 1134999476013858856) (lf 14295670933) (lf 14295670933)) (node (lf 101717107957927) (lf 7896017198347805163550) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 101165472284728) (lf 135804250415303) (lf 135804250415303)) (node (lf 17181884606) (lf 9003056044246666379320) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 1008922875703066708) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 7822320301741961707564) (lf 614467) (lf 614467)) (node (lf 140752589652184) (lf 882780299124572168) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 13490004103) (lf 3211631) (lf 13490004103) (lf 13490004103)) (node (lf 101716168335497) (lf 7822230214356251344912) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527523827993837576) (lf 9298167919530025418806) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 9076861011850404134926) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 96217938911371) (lf 810733699330375708) (lf 96217938911371) (lf 96217938911371)) (node (lf 335889) (lf 8264952078723155656732) (lf 335889) (lf 335889)) (node (lf 5839151123) (lf 1044920335231418382) (lf 5839151123) (lf 5839151123)) (node (lf 139104664461493) (lf 1062939679261327396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429642899) (lf 963864884029186092) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 9298113863140357341214) (lf 3825655849) (lf 3825655849)) (node (lf 53332287332425) (lf 107762542297156) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 9002983993249698086980) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 6715317483540607893520) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 7896017207143898185774) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1153040260990173192) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 8265060158517142978576) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258696) (lf 9298122900026426048596) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13429788191944845393964) (lf 8560181044298291658772) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 44531361882121) (lf 774706001822973982) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 9298113862040845713436) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 882790749182656534) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 8560181054193896308774) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563860617) (lf 954858784151855150) (lf 14563860617) (lf 14563860617)) (node (lf 417835) (lf 7822203205952626606120) (lf 417835) (lf 417835)) (node (lf 778333) (lf 135250333057104) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 1044953867785797712) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 127005338443943) (lf 8264852992934283558928) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 9298077843139431333934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564549) (lf 828739302619283468) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 8264852999531353325596) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1044920334828765192) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 828744800177422358) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465171) (lf 1008895937332641822) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 7822194193255813709854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 90170356252708) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 8707746009480191049784) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 1008905279020490804) (lf 1302683) (lf 1302683)) (node (lf 499757) (lf 9298059825442386935848) (lf 499757) (lf 499757)) (node (lf 8389402717) (lf 17181139054) (lf 8389402717) (lf 8389402717)) (node (lf 3473693) (lf 9076897092324469669996) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 10671595665) (lf 1135017065582231619) (lf 10671595665) (lf 10671595665)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 738665111048454152) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3825541157) (lf 9297933711458680799248) (lf 3825541157) (lf 3825541157)) (node (lf 57729259986953) (lf 9298077846437966217268) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 7231952417295469838350) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 1008885487811190800) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 104465350082726) (lf 6715398554930970476572) (lf 104465350082726) (lf 104465350082726)) (node (lf 1622158) (lf 1098963530625744908) (lf 1622158) (lf 1622158)) (node (lf 16577880243) (lf 9002758795676143108132) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136283269) (lf 810742494416699427) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 8264961087021922041886) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 101165472530488) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105597) (lf 9076897063737167347768) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 1008923975214694486) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7896125292435443646508) (lf 1663171) (lf 1663171)) (node (lf 827427) (lf 891787498379329544) (lf 827427) (lf 827427))) (node (node (lf 110510650499205) (lf 3309935) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 7379517363785671557136) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 9298077857433082495048) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241449) (lf 738671708118220820) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 918823944650850332) (lf 10671480967) (lf 10671480967)) (node (lf 92487031301390908245950482) (lf 7896026204447548293148) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 747682760227078164) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513980596) (lf 140748494864420) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 1135001675037114412) (lf 12282159239) (lf 12282159239)) (node (lf 466985) (lf 6420241649148895789096) (lf 466985) (lf 466985)) (node (lf 12691792317210438565960) (lf 140750642962500) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3514795) (lf 1153055658179723332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 7895909104260166680592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7527091332868290822190) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925283) (lf 1153055654153191432) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 15771984011) (lf 9298113855443775946768) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 698134917183275016) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8560262109091584475156) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956877) (lf 810737553727979550) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 6346436652957855711262) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 85222218383382) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986815065) (lf 8560262118987189125158) (lf 7986815065) (lf 7986815065))) (node (node (lf 1777813) (lf 1135002774548742190) (lf 1777813) (lf 1777813)) (node (lf 1548467) (lf 6715425583125804515368) (lf 1548467) (lf 1548467)) (node (lf 778267) (lf 118757658574936) (lf 778267) (lf 778267)) (node (lf 3178773) (lf 1099005860212703312) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 1543626759) (lf 1543626759)) (node (lf 6715398561535624495238) (lf 6641584550441164013584) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023060679) (lf 8265105211006091182126) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 1153022669072302092) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 783705504496336912) (lf 112710479093899) (lf 112710479093899)) (node (lf 1062952877763674276) (lf 6641584557038233780252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 1098953084124430344) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493627318318) (lf 9076626829067826954262) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10182836931262867980292) (lf 774711505823563816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424645268) (lf 6641611579735509680158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 140748495216676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020088513050138345532) (lf 1153029269094957112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10478164998020038606868) (lf 900819985864613942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 9298077839840896450600) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933)) (lf 3408159)))) (node (node (node (node (lf 548875) (lf 3195187) (lf 548875) (lf 548875)) (node (lf 1843357) (lf 963882476215304259) (lf 1843357) (lf 1843357)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 7969741112153366380552) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9740061023700435124228) (lf 3309929) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999397) (lf 7527055287578597376016) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745221) (lf 9298167918430513791028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 891790796914212878) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780147877691534) (lf 7895990175650529263644) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395921) (lf 698140415144149006) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566517) (lf 8560118002699601379364) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836371475) (lf 819749701120606252) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270018969750) (lf 891820488761327684) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1135030262339436640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 42336097181701) (lf 8265096202707324796972) (lf 42336097181701) (lf 42336097181701)) (node (lf 942147) (lf 972852292208951304) (lf 942147) (lf 942147))) (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (node (lf 1044936279962468516) (lf 8264961079325340647440) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906181) (lf 9298122893429356281928) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7231952420594004721684) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 963859940924637212) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 972858891627593748) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 1153055656032239652) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026205551422750854) (lf 819750794189783086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622761) (lf 7822194198753371848744) (lf 12416622761) (lf 12416622761)) (node (lf 123709622509769) (lf 1044943975603830854) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 140750776565830) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 6346391609265000529936) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 9297978763947629002798) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8559928838321111941132) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 3383707) (lf 24740957888523) (lf 24740957888523)) (node (lf 3020251149) (lf 6198817663272125448220) (lf 3020251149) (lf 3020251149)) (node (lf 15772246155) (lf 698140414741495816) (lf 15772246155) (lf 15772246155)) (node (lf 15906676941) (lf 1153055654958497812) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 900809546275553310) (lf 1204243) (lf 1204243)) (node (lf 134702859493557) (lf 7895963155152276619294) (lf 134702859493557) (lf 134702859493557)) (node (lf 134705007239381) (lf 891802896575283236) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852597305) (lf 9003056034351061729318) (lf 7852597305) (lf 7852597305))) (node (node (lf 1777801) (lf 900818886352986164) (lf 1777801) (lf 1777801)) (node (lf 1564843) (lf 7379517376979811090472) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 127553751597160) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 140753863868496) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 7822176171160722800656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 7527091336166825705524) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 891789697402585100) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 819744752043212816) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 8264898035527627112476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 698139315498287116) (lf 121509793800333) (lf 121509793800333)) (node (lf 17181802728) (lf 8560262110191096102934) (lf 17181802728) (lf 17181802728))) (node (node (lf 14295408787) (lf 810740302842593320) (lf 14295408787) (lf 14295408787)) (node (lf 65424767508519) (lf 7822203200455068467230) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 91269867634726) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719037) (lf 972878680488017976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684861581) (lf 963870381587324982) (lf 12684861581) (lf 12684861581)) (node (lf 8389107741) (lf 8265105207707556298792) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 7969624018563054534664) (lf 15101305037) (lf 15101305037)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 1135019267223158860) (lf 303139) (lf 303139)) (node (lf 1564831) (lf 7896026213243641315372) (lf 1564831) (lf 1564831)) (node (lf 1585320401323098192) (lf 828737103596027912) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9740205152083120300038) (lf 3244397) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7046766601) (lf 9297942718657935556624) (lf 7046766601) (lf 7046766601)) (node (lf 48933703852041) (lf 8265060179407863906358) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1044913185855504398) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 9731956875) (lf 9731956875)) (node (lf 3154452497) (lf 7379508363183486566428) (lf 3154452497) (lf 3154452497)) (node (lf 1513262256791060496) (lf 882790748645785614) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104664576213) (lf 891802891542118436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10256777031044682629126) (lf 918828892922937388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 8265060166213724373022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 972885282054144068) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 1098986069003206724) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 6198808649475800924176) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 9298167914032467279916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1107960283043332104) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1044936279962452104) (lf 8265042144118633463824) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258756) (lf 9298113888429124780108) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 129758144315562) (lf 8560117993903508357140) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 1140973577) (lf 1008913529384468508) (lf 1140973577) (lf 1140973577)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1107970730417373204) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880279) (lf 7969822193439333613606) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237129) (lf 918829986595848227) (lf 1237129) (lf 1237129)) (node (lf 1007677) (lf 6641611585233067819048) (lf 1007677) (lf 1007677)) (node (lf 15101272277) (lf 118757658394704) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 9003056051943247773766) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 7379409277394614468624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 9298059828740921819182) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 738667310071709708) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 878287698908119056) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234853) (lf 7379409283991684235292) (lf 7315234853) (lf 7315234853)) (node (lf 42336231399437) (lf 882790748243132424) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 7969741119849947774998) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161191059) (lf 954852741804097566) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 6641602572536254922782) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206597) (lf 972867689868099620) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693418338862694456) (lf 7305793459875714990136) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1269787) (lf 954862082686738484) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 8264961092519480180776) (lf 1400987) (lf 1400987)) (node (lf 120960373571738) (lf 1099008061853302892) (lf 120960373571738) (lf 120960373571738)) (node (lf 3293463) (lf 1153055659521900632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 9297978767246163886132) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 1098955282677628940) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 900799095143686160) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 6715389547731715719196) (lf 7449468971) (lf 7449468971)) (node (lf 1062962225558880396) (lf 828747552983023628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2097384) (lf 9003056025554968707094) (lf 2097384) (lf 2097384))) (node (node (lf 12147990677) (lf 900812289283219496) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 6715425577628246376478) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103366625961301253300994070) (lf 91269867880486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060608667254972) (lf 8560262128882793775160) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1302559) (lf 1135007169977540662) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 6715398563727063498796) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 7231763262812585050120) (lf 16980353237) (lf 16980353237)) (lf 3326245))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 548869) (lf 548869)) (node (lf 10671546511) (lf 963880277192015939) (lf 10671546511) (lf 10671546511)) (node (lf 516151) (lf 8264925065921484406828) (lf 516151) (lf 516151)) (node (lf 9298167940976408625308) (lf 1152999579059339272) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 7822194185559232315408) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 7822338320538517733428) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 738668409583337486) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 963859940119330832) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 8264916049926136627228) (lf 96218744414351) (lf 96218744414351)) (node (lf 1654982) (lf 1044920335097200652) (lf 1654982) (lf 1654982)) (node (lf 16443662547) (lf 7969741127546529169444) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626117) (lf 1134999473396146216) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 8264952079822667284510) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 972878684984377400) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181884606) (lf 9003074058645175894072) (lf 17181884606) (lf 17181884606)))) (node (node (node (lf 1138823) (lf 3522875) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 1008922871206674499) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 8265042159511796252716) (lf 680003) (lf 680003)) (node (lf 843877) (lf 7969876220142187741192) (lf 843877) (lf 843877))) (node (node (lf 110512261111943) (lf 3244399) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160359) (lf 7896017190651223769104) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 7822338331533634011208) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257865) (lf 140747018715150) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671480971) (lf 819744752848519196) (lf 10671480971) (lf 10671480971)) (node (lf 1369119578441187344) (lf 9297969746852769595420) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 90167336108068) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546503) (lf 1008900885470511148) (lf 10671546503) (lf 10671546503)) (node (lf 466999) (lf 8265105202209998159902) (lf 466999) (lf 466999)) (node (lf 6510288981) (lf 1098986071620747332) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1153040265016705092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436549) (lf 7379400270195359711248) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 8264952088618760306734) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 9003056017858387312648) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 15772000427) (lf 9298077826646756917264) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296242312) (lf 9298167936022699835476) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16980484331) (lf 972858889278717972) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957261) (lf 783715955963707422) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864357) (lf 8265105201110486532124) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 85222218137622) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 972868784883367974) (lf 16577650871) (lf 16577650871))) (node (node (lf 14564139159) (lf 963865983540813870) (lf 14564139159) (lf 14564139159)) (node (lf 1007667) (lf 7895990182247599030312) (lf 1007667) (lf 1007667)) (node (lf 761939) (lf 17181139024) (lf 761939) (lf 761939)) (node (lf 3211535) (lf 1062968266563715152) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 1543577607) (lf 1543577607)) (node (lf 100616656707719) (lf 9297870661063897497616) (lf 100616656707719) (lf 100616656707719)) (node (lf 14430052551) (lf 7896161322331974303790) (lf 14430052551) (lf 14430052551)) (node (lf 7852564517) (lf 7969822179145682452492) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 774698305241579536) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 9297870667660967264284) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 1062934733338279944) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298226494919463764140) (lf 7969822184643240591382) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 29139004465157) (lf 1008893184392585246) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 7895981169550786134046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 1098968479434702884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347548) (lf 882806689416904760) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 1269907) (lf 1269907)) (node (lf 499741) (lf 7822338313941447966760) (lf 499741) (lf 499741)) (node (lf 6510321693) (lf 140753998143606) (lf 6510321693) (lf 6510321693)) (lf 3490077)))) (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 1302673) (lf 954875276826345539) (lf 1302673) (lf 1302673)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 7969732104954111623176) (lf 1843297) (lf 1843297))) (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 2751766537) (lf 6641611572038928285712) (lf 2751766537) (lf 2751766537)) (node (lf 48933703852101) (lf 8265096207105371308084) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 828740402130911246) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 1134996725959720976) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 96218677297294) (lf 7379481341585722294300) (lf 96218677297294) (lf 96218677297294)) (node (lf 13557612686) (lf 1107970729880502284) (lf 13557612686) (lf 13557612686)) (node (lf 1108019665060905138) (lf 7231952429390097743908) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 7822230220957683957892) (lf 810742501865848876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 9297978755151535980574) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 140749837656120) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249050849) (lf 1153055657374416952) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 1008923970718318659) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8265060173910305767468) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 7969885227341442498568) (lf 876647) (lf 876647))) (node (node (lf 11342520453) (lf 3342703) (lf 11342520453) (lf 11342520453)) (node (lf 128104447385737) (lf 7527091316375616405520) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 8265096218100487585864) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638012073) (lf 747678907372978196) (lf 15638012073) (lf 15638012073))) (node (node (lf 11745222791) (lf 918820090991370268) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 828747553519894548) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513849524) (lf 8560262117887677497380) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429642887) (lf 1135001672419401772) (lf 14429642887) (lf 14429642887)) (node (lf 101717107974313) (lf 6641602578033813061672) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 140750642700356) (lf 123709622509781) (lf 123709622509781)) (node (lf 3547567) (lf 972886377069412422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 8264843985735028801552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311429) (lf 7822239238048180518958) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 7231763265011608305676) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3441021) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 8265105194513416765456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 698136016694919176) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 9002983966861419020308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956873) (lf 810734798842003486) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 6420223629252828135454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 747687708499165220) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986815033) (lf 8707836071577133973542) (lf 7986815033) (lf 7986815033))) (node (node (lf 12416360585) (lf 1135002771931029550) (lf 12416360585) (lf 12416360585)) (node (lf 1548459) (lf 7822230227550390878248) (lf 1548459) (lf 1548459)) (node (lf 104576584825608356753915930) (lf 140751985139800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195157) (lf 140753058463824) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 6715371526736136437776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 118210990497927) (lf 9298122879135705120814) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 882782498147827724) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 810727101253836816) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 7379454319987958022172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886871749) (lf 1107970729612066824) (lf 130305886871749) (lf 130305886871749)) (node (lf 201218077835310) (lf 882787995705966614) (lf 201218077835310) (lf 201218077835310))) (node (node (lf 10182981046450943836164) (lf 774711499381112872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 6715398556030482104350) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 828753601303609382) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 114852565098911132447113276) (lf 7969885253729721565240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606860) (lf 918834384642531382) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107765) (lf 7896161319033439420456) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 7231754255613330292744) (lf 6241755165) (lf 6241755165)) (lf 3440927)))) (node (node (node (node (lf 286739) (lf 3391797) (lf 286739) (lf 286739)) (node (lf 1843345) (lf 1008918477656555596) (lf 1843345) (lf 1843345)) (node (lf 1564855) (lf 9297969755648862617644) (lf 1564855) (lf 1564855)) (node (lf 1585320401457348696) (lf 8560036922513145774088) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9740205138888510980100) (lf 3342697) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 57727112224777) (lf 7822203192758487072784) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 8265042165009354391606) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 7969885230639977381902) (lf 15638257863) (lf 15638257863))) (node (node (lf 81604190059559036492267526) (lf 756694358065217564) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 385069) (lf 8264925057125391384604) (lf 385069) (lf 385069)) (node (lf 53331750363153) (lf 738675560569667598) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852433461) (lf 8707691955289546227748) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832446984211) (lf 900814494413422636) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925142) (lf 9298059819944828796958) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 891820486613844036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 972885277557784644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3178821) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1135030259721961539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926090784102505085681668) (lf 9298113870836938735660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1044909887320621064) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13490069641) (lf 3277175) (lf 13490069641) (lf 13490069641)) (node (lf 1044928033423917192) (lf 9297978747454954586128) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 9298167929425630068808) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 7305739396888977145876) (lf 15906726091) (lf 15906726091))) (node (node (lf 9346855575561) (lf 963856087936163868) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 9298059818845317169180) (lf 16308953267) (lf 16308953267)) (node (lf 51133264076821) (lf 1044920335634071572) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023543) (lf 7231952430489609371686) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 900815587817930787) (lf 1237141) (lf 1237141)) (node (lf 101717040857256) (lf 7895981175048344272936) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101272279) (lf 1062958374113345606) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 8560262136579375169606) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 6420178585559972954128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 7527172397661583638574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 666609716033650700) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 98966985793588) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315234859) (lf 6346391615862070296604) (lf 7315234859) (lf 7315234859)) (node (lf 1679437) (lf 738675560167014408) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 738672807629848598) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 900806791725080606) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 90165322481691) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852466233) (lf 9076861025044543668262) (lf 7852466233) (lf 7852466233))) (node (node (lf 1777849) (lf 918833290969448500) (lf 1777849) (lf 1777849)) (node (lf 1564827) (lf 7527091329569755938856) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 1099005862830047336) (lf 1728715) (lf 1728715)) (node (lf 3211543) (lf 9003056061838852423768) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 7895963147455695224848) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 7822239241346715402292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 972854491232206860) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 819734301515366416) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 9297915703657241051164) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 698140415009931276) (lf 130305886822541) (lf 130305886822541)) (node (lf 17181802728) (lf 8707836062781040951318) (lf 17181802728) (lf 17181802728))) (node (node (lf 99516339626131) (lf 810740296400142376) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 7895990176750040891422) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 972868789379727398) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153060609204256988) (lf 1044936275599687736) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14832345229) (lf 1008906383028650038) (lf 14832345229) (lf 14832345229)) (node (lf 12685058221) (lf 9298122875837170237480) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 8559919828922833928200) (lf 16980386013) (lf 16980386013)) (lf 3227941)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 1135019264605519939) (lf 319523) (lf 319523)) (node (lf 175926021685304) (lf 8264961094718503436332) (lf 175926021685304) (lf 175926021685304)) (node (lf 15101305049) (lf 7969822176946659196936) (lf 15101305049) (lf 15101305049))) (node (node (lf 9740205152083120300036) (lf 3309933) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 101716168335525) (lf 6715425569931664982032) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 78072708202510) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 783712101566103580) (lf 9731956871) (lf 9731956871)) (node (lf 385041) (lf 7527082315773431414812) (lf 385041) (lf 385041)) (node (lf 12396644407632368042000) (lf 891797947900542990) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104664576181) (lf 8560181053094384680996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10256777044238822162438) (lf 918841537910636588) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1515577) (lf 9298077834343338311710) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 972885279906660420) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 140750642348100) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 6346382602065745772560) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 6715425586424339398702) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 140746615816200) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 9298059812248247402512) (lf 1400875) (lf 1400875)) (node (lf 972888033719779464) (lf 8265105227498765598796) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 9002839851673342902292) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 1134996726765027356) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 9298077833243826683932) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 140747891441684) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247))) (node (node (lf 1515671) (lf 918829992434565166) (lf 1515671) (lf 1515671)) (node (lf 516147) (lf 6715398561528040243240) (lf 516147) (lf 516147)) (node (lf 14564368585) (lf 127553751547984) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 1153049061244076102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 7526983229984559317008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664485213765386246) (lf 7822338317239982850094) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852630117) (lf 9002749775282748817420) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 734173610343907344) (lf 42334217805837) (lf 42334217805837)) (node (lf 7315234829) (lf 7526983236581629083676) (lf 7315234829) (lf 7315234829)) (node (lf 59928551710733) (lf 891797947497889800) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 8560036930209727168534) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161207443) (lf 954849988058832926) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 6715389548831227346974) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510330671253) (lf 972867687720615972) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693418338057388088) (lf 882806687403638840) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 237595) (lf 963869287243235380) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 9297978760649094119464) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 1108015261108060268) (lf 1810525) (lf 1810525)) (node (lf 3375389) (lf 9076861061328427384936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 6641602564839673528336) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 7822320306140008218676) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 140746884251660) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 918823943845543952) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154436111) (lf 7379472334386467536924) (lf 3154436111) (lf 3154436111)) (node (lf 1062970472097464460) (lf 882790748511567884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181802728) (lf 9076861016248450646038) (lf 17181802728) (lf 17181802728))) (node (node (lf 14295474325) (lf 900827139132686376) (lf 14295474325) (lf 14295474325)) (node (lf 93696104730989123407855638) (lf 7379508364282998194206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1098969578946330662) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1139544861982818492) (lf 8707836081472738623544) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10551816850382935736334) (lf 918844280247222339) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 7305550239107557474312) (lf 14832803997) (lf 14832803997)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p38545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdbc1bb9035054e3c4a8b9c697085612bc23b85871dae019c2b8819f02ae45ae0e68eaca1af3c8c78e90d722d63c8a8aac05d22a945b639885350aae45b28b8c21f0d2609728b7c69920f145b621d8f1aa2d745ac3458f26a2d7459485b5169919a21fc30a51678d6a1baa8b2c037007e00ec7568f1b0ab210a43379155896a1162865c21f06e6432c04e50d79e3a01ac79091551e26459478282270d320a9c139838921ad45968ad8f1ca2c70bfc12d515580d6108c3a88757013a3cac79487bd0f761a54382882910f62134403915f1e0a458c1c891551dad458e21187490ae24586793868b08c5457e211821f0d260974231836f0ae21d228aecf1d1e4201ac86bcf2b21ae455a8adc06b013a45663de8829109a43428abc4230d1e15cc23151558aea117a8a9c1d51e41454679081d71e25453e00e802b0cf2155c22c513ba276026a8a6c8c50f66026a8a5c09b08421ed43de88c7105220e4426843b08c614d42b885c2a29320a4426514782ae3ab28a2c87b100d450e45786eca283433c850888ea27f00ec0db8eaca27b0c0412d45398842199429c843aa2771ef4414884d219d44e61a48170a26f108c22f5135826a04f474390df09e2141a899c4231092117a857c42b095a42ba898c5b3225f149c2c9512d82463a1a895c7050cf2194a894c1c91d59449e29d843aa24b447488fd11f033d222e214888aa24707cc86f5121807a00e472e419d8846118c0ce911fa20e212288ec68f0af2118a88dc8950136446643d87ba87371a6c03f847687330e641e9839aa22f19b4358511580da030400d5099843a4262889c72b06661cba888c8b50f91443e2c38476a21b096c885d0c90135442610f815706e609740cf8805220f22ac3ed436d847e06341b4c36d079a0da2882c4670b1d40d60459034a20705fc2ff8568a203106c3c450ff87d20f8c1f28c168e6b132c284472f8e6a18f439750fd8a1a141c0668132a1f719f4128454f8a9e177287cc0c5020943de382872ca1eb1c1433c872ca1e7104c1c950efa1de43d48798fc4a1eb43bc7bb50f38eae3f32878c829112d08ce10e804305c208ca877d0ef1f921d547ba50ef8eb21d4c7bd50ed818a04ca875c0c5021143a63828730a1cf089c872c69d04e9438e21485f30bea116a413c3c9106a209a40fc8bf103d438617682f5058a041a86fc0c5020d43760f481e3020d436e294870ea1b308a41628034a1af42d404e50b780d642da86ac37504b9434e0148652a1a31a4c867c42308c1433619783dea1970974864c8330f65431e8638aab0e262a92863c7150e2e2b32862c2250ca5430e04c87f58fea430646387b4902322d440850bf8d4a096c85ec833111d42ee462880ca173428442b50b78846118404c90b5908623143d950b38a8642c64678861917e2182857c05308b142b6329870b0bb942ae00d87f3118a1e52854c21d205608da465cffd083d1ea62f890a911961ea443f8616a15317c43b350a787ce107a45ec8cf0eba1eae3d588bca14b17943b350a3884210e2850c8c51085427e2ea85db09f5427610e82328ed31d8c3b447678ec61d9a84dc4210cb6124421c47078e0e177284cc3450cba011c11a50978586032c09950958e4e1dea849c1ab0411043e20e87888217042c00f810ea12317ec21f84faa11f1d1c3c3508d8e461c74329508b87e61b043b65089910a221c41850878bc2169430950858afe40b43f750838c021df2840c77b0efa1c143398652a0ff0894028867b06b20aac127479b80361e6c3cc507d88361e2a83dc66f08a541e61138387054e09ca83bc65d04651f4e20b87848f471e8c3e950758d361ff2839c58508ed41c62a6855d0bb941be3078218a0db1a64139506b81960c1c0995069866e0f7a833c5fb09fd4196214822500be00d2831c5270bb9418633a84f308a5417e33a84f308b541762fd85dca0b7231c3e748a3918a228a694cd290bb9416633e805f08ad415e43d883ea0ab231c3fa47fd8e0a1d223d3c7a70ff9033e0f480ce90df22ac43750538bea414626584faa08f090c01a47eba08e1faa3d8c7eb0f6221f430c504f84ea1a743c5504d8d3a09ca825c22704e941260988310a08f235443e418382ea060c01a504582620b0c18850438bf6159a820c2270d3e09d281fc5f509f51f0e45a87c28fa31f440b8503d8f221e34661503b91561f4244ec8b5113940e6382872aa06f231c41c50358d3e09ca819c87d10cb235443250318fc221fa817cff310fd40b63d58868a05720fc43d87faa05318042805027903222fc3f150259072231c44850238e2a0fbc3b5502185860c3280fc7ad11a140561f69014a03b0f6418a501b845208ac1ef501985860bc280bc3ff0dca1dfa7fcc7631ff140563b185f10e2a1daa809c4071ff540467ff841ea01f20b43f0c8cd0fc1403611c83f705d5205e4668816a01710b421785dca013058c3888568a00f0cbc801500587d20f9c59b500385860fdc1ef500183be17c40f64fff9fe620b27fec409080e312a7fdc32b06fd3fe62f8876a911719e422c4833918a1ffa3d7c7af10651e5e3cb888b0c6d3fde0ad80349feb149c2b44ff3919a232a7f8c82b1fdf23543f54fed81a20bc23f3c3f705d91eb63d687e69fd7077c2f383e703d918760f0860b0816080a30dc61d0b8a186a7f4c6bd07ba17727f3c4d10a0d) (ReplayFast.packedGroup 6 0x164a8a6c649006944fe035809d1e5646c478291b51dae44fc8a651b588460de488e9171228b4514425514d813a3cac035914d0d1d46c604e8f2b044e01ac6ac813d02863a1c72e80c50d1e210c46287b3236200dc01f803b1e363ab421491b3a24600d427a84f102ba17728d8c06b01351a3e34790cea35b13dc22b51a98286397401f803b1e363ab427b9122813b462404e515989ea13c42ee409da2b23c7421586951ab2050c72e809d007e00ec78d8ead0956448c23b84f509e2460e2c485dc813b027478280692306026a8acc09d1e0a01a48d68f2122b201a48d48f13235f072c04d803b1d5946a603491aea26744cc8d451af813644ce0029133227e3b5a899c06906e615d40cf87db115644ca8d6c09d1e0a01a48ac9165013546ae8d4803b218146a603491a7a1a245368a68842a34b150479451a180aa3ab204ecf25013a468478e51a39072464a8d0d0731e42089c34a8d59027a050c7438e5d22c23c6c01f9193107e20e443d88c7115a1ed404d80671dae0e4413a82f71e4e1ad43775193807e10840a18e5d087210ec26b853b22463ab28b0c66f09564522839c42b0d2a12bc839409d844e3c9434a842300d60274138827306de0e4476b9193013600148b28f210aea067c3ed88ab109245828c9c2f70f7a20a44578f270d6a1a2c376514b8d16433a891c055026a04f48918e86813b01ac21181351ab204f40a18e871cba031404e8f210d5a1abc8a48f1b007e026c3da88c7107210e421d84d70a763ab40f98055020d452606282270852016422b8459006a13d427887cb8a5617722a8d14908bd02767968d590d5a1abc04e8f1b22ca01ac3118f270d16452a04ec42900b2115c22c84f509e215242ee40139e46004c04e9197013a09dc32a82270d3209cc358836f0f963cac14c8f1320f23b5c2a891919e364576330915c8aa312d42558f210aa23c723e5c699044e027413b87caa2bb4624792515780d6455a04ed1890139435e1c6838f07bd23e631390b68cbf435c794409d8caa18b43138f250cbe19847948f1b085223e434b919f095611dc8ae8f2123223cac04e806923263c1204ec09d0f7621ec4039193230e3c128c9c2a70ea23c4a8c8c697085212ac23b8f251ab216342c48ed700ce02743de8829115e45ec8c08f04a2f71c142148227225613442ee86fb0aba45ea8aec5710956467c214855722aa161c2c2845920f63ab476b8f2b00b2132c033809d02ae13fc3d98601118a1cbc3ea83b5033e0ddc78948f98c563c74035915f0d2a3cac8ae916501321ef4414884d11f1457e0358f250cc23c6c32f8f290caa18ac31391911e42027c3de8829109a455c79590d78e0a18ac31387bd0f7620a443d884d100e118c8af85710aea435c782519180d610a48b284b50aae026422c907b0f7a008c02c8829109a118c2b885c30bea13fc266912b1e5623e688e835f83823b5a009cf2300260d7a35dc06711f1154634791908027462400941f9844e09ca009d1972326004c2a88f2b04ee467c78d8f210d2e10ac792822704e609c414c836f08263c4c83c83851dae15dc0fc455184ee467c78d803f1e4246847828069050e3c4c35d8550a3431a5c13b82270f971f2c139519f8d2e12ac896c66f0d6107e60338d59084200fc04b87b50f66231c46288390faa14e421c843b033e3ca427385350a76055472e8ead00aa0d6c01a818f018e07e41ef47cb87121f2a47cc03f0a721aee35d80968f970a647894013a3261a5c2158f2504ee12bc23b86b1222e161c2c286410cde3ca476b8f2b1e361c0c0338421002609c48cb401385ee3c9c35a86890dda229445788c7105222343e58637002623e408c912ca33b000c08c519b8dda21ec45651939e3a0a648c98f12a333158c1ad8730a32709dc8c9919785063c128c8c06b084615d48c88462a32b01ac8ac8096a32701ac21182270d3241e41398ed706de0e24795911d0af246464218849118a22ac3d987db012e00140cf518f8f7621ec4039186a1ab1a4486a409f813a000404f518d871209ca1afcf2323120d7a8aac42922a945b6382916ca2d715048b5518b8e0a1dc439551898de63cb286bc74907223b5a1afcf2321ae0d7c7828069013a460e3dd887b100e460a8c3c25b230b0c04793518380d2087c793868d2279460679386b506021bba2a8c421007e10ec29c853b0aa23ca41ad8eaca2ff0bfc743517d8b1a3b5a8bcc21f22ef09748bac68d1e4d0d7e8ba8f210d2e089c1af8f1320f20a9c76b827300ce0dbc1c4809d1e561ecc2bb88c50faa067c0ab90c183963ab21afc22706be41048ba8f210d2e10ac3a887571e563ca433687050ca61dd616586e989a21af235dd0c11071154601f843b0a7214d4794866d21d10d7e1b791751e42089c34b842b0ea21d5c7968f2b1e520e441c6838f0cda1c1476b865300ce02743da87bd0f66231c41488c5107222bc3ea86e90c620d7c0cf857122f211dc01f917686bf1c146ac815502ae3ab48be85510b12177435d83df06be1dd439645518e0a10ac26885dd0aa214ca374c6b30dd145f62b0917b8ee61caa374c6e91e4d45e634b842b0ae2167423b843b22ef12ac78d51758d2e10ac25784770b0e161476b8f2b00ce02743dd87b310f6231440387d522e63c1410f869106f209728b9c697085612bc23b85851e56161c76b822722e6)) (q (ReplayFast.packedGroup 6 0x201c22f8f0501063a1c09e81cd03e9117e1b9917083eb018c76b842304ee38348b2809b0f7a20a4426911d1e561eec43d88070f6a231c3e788391e2600a40158ead02ae07d40b8853508be09dc03185710b86084410b8a5d03322ab48b882671e0907d634a916508460cf41a48f290cda1c148b6872d0ca61b1c8af40139e46004c70681f503a606f434b84b31dae156c790856f0d6219b4896456f9dae1a5c21584b308ee07241548f0500e63c4c13b85711d5a45d4884455b9e261a5c21584b308ee15c48398f2b03a23ab41ba84bba22e41b21bac27705523c140398691221107d60098e0d1e460dd40e981bd1e263c742ad80bb1dae15bc25d8f210aea01d425c8f1b084607d4894456f86de0dcc2b741f5a2ba07d22adc55b22c144b6789910d8eae3ca22adcf13026a156c05e804f1d5a014c78d802300ea108c0ea8f210aea4434782869305024422886c69904e61ac41b7865503e9156e03a912c86eb004c7068f230ab60dd23a0c22720691ace05a8aac8ab7156c35981c31e251ace34b842b096611dc2ad858d1e56443c886455b83a63c4c76b8697085612cc23b91911e0a0dcc039855b04ee02d447d8aad073241cc3a08f210eae3ca4336865322f21acc8a1c8091e4e20a4346830122854646789869709660aa4358866d1e5241b48b9c7571e4141b67948f1320e61d2c795456f9e0a089c836456b8ad617442b743759e46004c70681d306e9454e34a87fca28b070c76b501d85be3c92423c69300ee087c21180c105fe44543d287a10f3220a443d88c7109a201c3e3846304be066408b483f8852116221cd14508c50dd678e84390caa20fc1ba84b9232120de08c9111108d0dd678986b10d321a547828f2b06ea20dc2ad483fa2a6458221cd1611e263c74211819100ea454c21c8f050d260dcc2ad84bb1e4215d4231884b10f6201c14091708ab73c4c2ad83ad14e1156e7828f13029e3a1c14082ff17aa2f048798413203910e678e915300ea156c72e8f130846089c34c868f04e63c6c1b78439097645cc79044398d1e3c6c0228699044e09c417b84230d6219ac79284e7087220fc43d881305be0eb4193515380ea3c4c896c42304ee0aa4782821f0d260dcc896825c8ab73c4c78e855b22a60a047825153a2c23c742ad915309763c8434c8277044e09cc1b7868f1e36108c03a91738aea07d4894515384ee01340a880bc8ab73c4c2ad915322c306f476b50bba1761ffa41bc1c5106e3c8479587570d2a445c79451539e0a1a4c03b8f1308460dcc8b8912d901220a442684630aea454a2adc22705521a64139855b1dae0e447958837838a4432347c699055218b625c912c8ab701d434c82a9044e09cc1b7804d0846054405e81d5039212e47908ead1e3615d40fac0490a76055c21d819f106e024646287d480273c8c009855b03ea024431682770d1d18b68cb862d0c4e1f2c7828069231e026a3e5c2a70d1f467c8c8455b9e260a648b9809103ea35642ad806900ca3c147438227018a14143e591908ab702440fa855b1dae465c3138629026a026c3de8829115e04f4743820721da0bdc3768f268ab702440fa855b1e42465c033809b0f6a1eec463887b10721f3c40391351e0a1a3c89dc7511e5544d6316862722670dcc12e468f827a3a1c0fa91970d2e10ac04886550c5604d46ac822722c23c6c33086651e4a3ca438286530d1e3ab429d8157086e05bc0b884d703d60cf408586cf0e591a3e09e8e87026a01540f991230da243e22add1970d2e10ac32a84af20e6443c23b86b11e563b5c2b8827700ce0ddc04d87b3118a1f548c4819f1e4a1d2c0ab86611e523ab478d855b22a9197e2eb858e861310a402c91ac83eb3c740fa827700d60a641418f131e0a089c34c827307121a3c79541f59e3a024432a808f1ab204f40a18e871cba44ec32f8f1323563c141138699054e09c413986b106120c1c1c284bf03ea0f7a32fc0911e3a04f474381431cba44ec7908655011e35643a88f2b0d2a44cc78282270cbe09c413986b1060e435c25f81f583ea016489a465f8d323c8403586551ab21abc8a48f1b007e199432f809aa27701ac31391652275466e265850aa1ab087c86a5197a36e44828bec37506e645f47955193837e3b5a048c09122e7050c72e513f8d6a1b0a04ec0d302d9024604e8091232d442e0ab819e81231a64113809d04ee09cc1b78091053204f47898e8720f20e240628ed71e561a3c78e842b03ae3c848c98577106e23143ea819f02aa055c8d080348d1f1a64113827704e23c9c34482f723121a3c792884b0d6a466a04ec09d1e5644fc78e8697221601a40338f051dae41e48878f13221b1d447904ff780aa3fda885c09d1e5645cc782910d224246e476b910b0d22087c12e8375037e3c4a886d1b1227e3c748db809d1e5645cc7828691043e04d48dd8ed7040e43b417b910ca21f1a5c215910ea37746dc8dcc691043e0de4885825ca2e744fc78e81431cba45cc8dbc42b1ab200dc01f803b1e363ab433784ab2347115c22c84f509e2153a8b9d1732361443e257910ea2e744fc78e81431cba089c6ac80c50a0a1f2c78d809b227e3c743da9173118e468c79047cb885619bc02c84ab08ae116427a87cb006946c609e8e86a2e71ecc46287d522e5464e062869708563c848c98f1b00b212ac01a84770a5e) (q (ReplayFast.packedGroup 6 0x97225dc0e100223c8c34b801308f2070a13ac0111e26383479180e1002609d4794874b1e5641cc79084971e360acc8cf427581c2004c23c8f230d2e004433681c385661ac2008c0e1002611e4791869701163c4c00882a90d6219b479491731e46004c23c80e10d2e12ea008cf131c1a00447068f2122763c84070842b1e46004c24b8f1b08f2356434b808b08ee1624886866f044e45ec89586b70d9217742ae907a80233c8c070808b1e2641cc79580110cda0e32008c01308f23c8c07086971e260a64045910f1dae019c8398f2b06ee465c21584770ae2070c743813d012a1ecc46287c50faa067c008811906063c9a0e1c01308f23c8c07086971e26022c88790731e5610ac23b85831ab214142ee838d044e070c83e82748387155479687732226105c1cb40e18386018c78e84231e460384706807b00fa01e476b8f051d0e087c349862d0d2a3c9c79583050af20de4477462d80263c8c0708e0d0fa20ac478e862d1e3611f40ec8f208fa33c740e180e11c1a01f4782869300f63b5c03184231e463c4c140845f101220a442687d10d2a24023e8c1c300c63c740708e0d00f63b5c03e8f051e260a0422f8809105222bc03c8e8705fe1a4c051801308f23c8c358866b1e4a459c793455b8de61f42070cf1d0026122c79081d701c107d6463889a81c33c4c0098f1d09163c840e1806303ea021c0418ed70ab6038479548efa22a097a0e2c4cb0bb9070e78e842300263c8c0e281d71e42122c23e88ef1c1a3c6c78282b10c5a01dc34986950386073c7958ed71d5a15cc0ab8379033e1f6c455884908c944b608c9129918a1f12892c2df0cc2139c89f4799a1760c9a0e2cf1d0f32071288ac8091052213423241c580263c8478981c51e0a122c706916105021a4c03b8575221244a23ccc7991e3943063768809105222ba80ec66f203907460e88eac92033cac2bc84648f3307143cc81f59e0a3c4c03b801308f23c8c047848105663c6c33786b10d2a3cac2ad835e838b23bc79081f500d601d470681c51dad23be0098f23091611f4706868f1e3507d60e081f51e461a641138f131dae23bc795855b1c1a0aa4138827308260e5c1ec831091df3b5c0fa80e10f33075470640e19d0e3c8c34c82271e26108c0098479011e12048b28299027a3c6c04a84290cde1ed446387990f821f3c860845920f6455402c84d71d5a39740a981570182445407180e112020b7c0b58f2511de1b24895836883eb07040fa501d8ab24552411c8d510460f220facf230d323c4c00984791dae07d4795855b1c1a0aa488b838c8f7318dc00bc017033d156e1bb8579002611e4791848122ca0a6478d84290cde156c22c915500b23ab472e81570286067c04a86bb8fb622ac3dc455b8aae0e363a58f2883eb3c8c34c82271e26004c23c81f505521a3c358827104e6445c78d866b060e0e347948f250d76013c0268ead06d23974177855b0692139c16f8c0f182217ec28146bb9e4619ac7928f290c7e3c4c00984791ab202f40a5811b03a2397417780351d5a0da416f81610ab60d242958c1083eb3b5c7918699044e3c4c00984791c1a12048b282991e3610a433786b103ea02543da87bb0f66231c43d88c50f9e204c3ea90c108b2455400f80591cba1aec1b7827505ee462480e83268d773b5c75681571e263c8c34c801308f2067c0cd857103fa170c35d8f2906d2085c1a48a9f04c204ca860c5350ab2155c7568f2902ae44e20facd590286452472e4013802607d40428e8700fe38340458f0500c60a0c09e809f0f7621ec40391750add10e610f813d05fe027c864825683eb004c79181f503a610e2836c15714bb14ec024817088733c8c21c8012907b0fdc1b547d19e4e1ad4792456f843e0a0c8b1443983ea06fc21c8f0503ea018c76b81d71c1a3c7434984231e4215d42318843118a1ecc0e58ead00760a0c04d455b8cde19b48d28f1a887307d4031808701063a1c7068f1d027a3b5c70681d71e4215d4860803b087107d678e81f500fa01ec0318f050d263c4c76b842303aa3c842ba8463109621ec403828108bd10e621c80968aa3189c86744398f7a20a4426913683eb383478e806303ea021c78281b71e260a1c756803b234d07d67068f131e3a018c76b81f50aa2156c7908575087215bc7824439884610e22b7c56f1c19156e789806322ca12d42dc85bf1e3629748b28f130846018c34c81cd1d5a055c2ad8f2b0af20ddc892455b9d5a3c4c83686bb107a3ca445583490a821f422a8cf1d03ea3b5c78980630ab63c747068f210aea0a6421185508ab7018c7898e0d1dae156c78286990846459425a85b90b7e025c78d87b50f7a231c4148839109a447479581cd20db3ab435d8f290cca150421d46bb8cda1c14398872b0e920cbc1fd836283eb3b5c7068f131e3a108c03181f50d7641b479085750ade3c1421cc287087141b6789806322ca15bc52ecf05050e026c864845e8d773b5c031855b1e0a1a6452e8f210d6219bc3368f1b0d763ca252ec0631dae156c78286990846459488b80971e521ed446388390d6219543378f1b22d610ea2adc2870d26432a0faced71c1a3c4c211806304ee07d479085750ab615bc78284398d2610e422f456f810646c22adc57504ee108c0318551813e15443de41f584ee3b5c7068f1300c6459404d87bb10f6) (ReplayFast.packedGroup 6 0x4dc04c4461810e089c1c890e481c319cc8c540118d0a433a006ce0d01c200343dc8461000a0a742b880111e3a1f14782853f094246bc0028687043e0a748c744618f723834070800d000a1a8c15b9193000a128414e806709ea027c25d809b08c23ab227ac57100223c740458005053a12843de882909ea410417b88af112e001479386810dd618a435244f58f760012230c4f5007e3c6a22cc06709761aec8854011800a1284211868500d60044231400d9c1a038423087b908b200323e5c2270fb5003629f800509420a743e28f050d0e1f2c40487ff1052231444b800c8f970014343821f053a461a3e2c005044e40d43ddc3890f7511663dc84610856001470680e10b321a8c15b808b0d3e11dc2638459232512ee01d809a88b3022c11380050942019c3e28ead08b212ea3e2c067000a128414e803b013611663de882908b21eee3a68f2a88b322bc22c47b9800a03843ac8f128af304a401a44bb80ba10ac002829d013e026c09e91211d0e031401a815d09750d7e10f913c81c33c840eb800508c23c8478987d11c1a001407084991e3611e42308f211e2610ac002835f08ee1a6c3e7435f800a453c3aa8f2881c3383479080e108c21f64756835f22a114fe0348843044e3c121afcf21000a1f44790835f000a1f3c01d8005053a019c04d87b3118a1f543e287bd1052225c3da88c71072055c22e8f211ab6355c39b869b0f721f2c7828e87044e40d42bc808b04e204f41b784a905ee067c0cd8f1b0c1a108432d843b0232148c29f80c30af6173c43488bf10e91ee60028687053a1ef43dd882910f6225c40387cb0f71210e03480671e0a3b5c3edc387206915be343856e8fb3073479047d18b0a1f3e3a78f2a8f970214215800508ee12a478d8f270f93196c34086a48f7315bc74347738a8a45a442f446188c23c72381c7050cf24662316c69d23191186706806b000a12343428423002211822bcc227000a1a8c6ac897f0eaa1d3c7948f2b1e5a1c1434e86f90f2219cc2e186530a96155435b85dc89eb017421482271ab204f40a18e871cba020c06291b2897735640a18e5d22b2448a22cc227000a0e2487282f71e4e1a0437843758f7a43c435240e1800a1a8c00bc1d70579004e87887bc802300142468685053a212c421887b118a2254006c7b30136027c8d48f250cae1a92002c011000a38348a2801308f200440028e0d01c201fc79182b1039e3ab41ba8f2102ae003403986970d6219ac792919f1e3610ac23b8571002e067c1b79181114a231c1db87cf067a41b200bc0e11e461a5c0098479000a383400882b1001a1ac43358f250fb622ac4549180800b0034141800d00d2087c79180e10d2e10ac0098479000a3b5c044838d08ee465c8878f2b0b163c8434884971e3615e427a827304b50016002836f001a01a479180e10d2e10ac00984791ab20de479580171e42125c78d866f0c5a0074042845908ae3a1c2fd813d05fe1c0c8c1842b0e921ff438584bb0ad11c0e27884ef1cba4484792868f812a0b7c31bc7bb064e21ec409462d9e4603840098005001a0de479580171e42125c78d8069043e1a5c215847908ee465c2c4857909ea02543dd887b100e45d412d44f59e4619bc070842b002611e46ac84f48af346140064017801a01a410f8f2301c241cc0428e87002e3c9c17f868d04b5156e044910e84e71ffc46287b3012900160098f23000a19bc78d849706ea3c82002c00d00d2087c79180e10d2e10ac00984791ab209cc795869104ba1ffc46287b306ea3c8424b8f1b000a3b5c0448477232e162c04a84f5827a050c7438e5d0a0a01642ee84f508ad001600984971e36003410f80690d22097440288ab0fb61ffc46287b301c210ac23c8d590aee067c0028157012a3ab40a1805d234639722a7c55f0a9d0dd60eb801084e7004c23c8f2301c21a5c0068069043e0e3476b855b1e42125c78d8273010a3a1c17f82570ffe200c40288c5116a22ac3d987c90fb60dd2139c01308f203847918697071a3b5c006821f04e61f6c455880522ed156e0068069043e03847919073002e02148bf8256871b10ac044858d08ed0dd600984971e36003403480e104e60214743813d05fe467404a42739e46038434b842b002611e46ac84770ae216240cf84bb228d005e3ff88c50f6600340348f2301c241cc8b280851d0e04f404a400d9e0a0dd470680111e46038434b801308f20a9c88b8f290116089c13983891e561c0c1b7827105ee10ac23b857120f23b5c34786b10f963c6c33584211e4e3c9434486b50dda229445388c7116a22343ec8637001a005a1bac0e101163c8c34b801120f23b5c033801308f20a9c88b8f29044e09cc1c48f2b0e060dbc13882f7085611dc2b8919f0d621f2c78d866b08423c9c79286890d6a1bb445288a7118e22d444687d90f7109d6039910883a317ec2b4401183a23c4c790910d03a23c84789913b1e4619b479680111e0a03847918697002611e4215827500fe11dc2c68ed700e61ac413b8f1322fa45e42ad914283a33c8c070827500fe41cc7958f13071a3c8c070827500fe443c76b90731e561a5c0098479085611dc2b88f13222e0dd40e844bb80ba116422b855f038909d670680e104ea022404284bb1e4619ac7928f131dae004478283731d0e0a1c0348f27043e1a3418286b52182)))) (q (q (ReplayFast.packedGroup 6 0x8c41b487f90cf240ec41f853502e1458603c80d1017a014c0288fab1e660bbc16d915f17620a3489d515f891e3f428aed15d1f8212cc37c515d9fb63bfc05d884708ba15d42ca8a7722ba45447ef515d81a212e47d58fd109fa138c561515185360a447c48f3320fe1d4c7f24847828e3f423d0c7a11dfe3f6c0e48ed302ae01040e48ed32276029405d80b108f204e4060806d1bbe454479987591fbe12cc8ab8fc1108e3d5a8abc6990ce245560fc8271049e2234126506d8cfa093a3d0d14503a6010477f8157027203040368fdb1f12454479980510f4202f403f807d1f823d5c140906c8f433e2477f827705420abc7ab83991fbe0dcc34387a0a2a30104068822d043a0a3416d834505de239c855d0ab0461452e33e824ca29301441245147a03a3eaa8a2c1c91da5450e81d87f8a283014c25c80bca0db1a4c0e981bd03923e2477f906d1da5424e0de8efe8dd71a1c8a19141029602f47938891111e40dc41990931f8212c47ed87bb1da6073c0dc8f890dd63bfa8a1c04d2283401c741513f9fb6074c89ec7591f113fe63438ff8a277074c7c451398d0e0a2c12d450388f2127c4588fde897701a414584ba89fb13f42e98502918b1a4c03b8301118910de0248436a26b1a7c0918270a2671b7437c5007a00e3c9242cc5310e1a05820cdc1570335154602284e30aa1215e30b88378f3e21fa2a8c51b10b2215c81b90a10aa101c60388f23060620da895c32f06c5449e34e8270a2470cdc86d511d8596194a88ac31107b20b2401a81612223175c285510f8bb61422886c56308b544260d18034a1f73c94271883a88bf0a0422f50f189c2426a41dc83b0a3510de29d8436a1cb132c27c50d1882e0f7a865c1d5097942fe33a845a8dd701cc37550bd902a1f7a84cc5f30acd3fe67fc8f28a1274284789508f82f20582792c0451e491996332843a8f8f20cc12e45598ab220fa08cc7c70231422e17f825a8f3b1e7408c507b80a641e63378456a0ef1a543584539809214e2836c57504e941ae42491072215418628584cb0192041a82fc53b1e594166154807d01793c0e1138034917f22fc78a82851e05413e31390a28f3b44443ce4bd58ace175c27d483b90b620ea359c37305121acc5ea504d8d260a0413a50418cea210a81ac5631115409603f88b0a047133c06750179aaa17723d0c21f11ee09743d08806a027138c85145518aa2428a803d0251e4d3fe685e8f269e5b3c9c32d8049112240dc21d4f2b89a6142a794c06f05fe1a1c12d4f278cb61a92792c4e3213523164628f129e1319d422b48d58e1e194a466c5d70a11231e269803481cb039401a48c5909a202412d48bf85360a0478448b7a076006a45ac69f08ed22c634b8476822b04543cd48478272211a44bc4ad112d10e61418438833b01d40ce4287850e432a3ffc6870ffd217e32b885e9157089c827456f80ca15ba443c07322692216214912a90f701dc8da48798846447222fc07708bd21de10e907690eb1d8c84541ed83be07b20ffc1e103fd08160f082048edf1d8c3b74237843a08da118c21d046108d610e823483df077c0f741f183be07c221bc421086d10f6210843c90e70e84809420383c2080a100c1e10401097e10f825e84af087c12b44638846118a12dc21f04b5096610f8258906b1d8c811476b8ec61daa232c42308c91db63b1876c8f7712543dd4821906a20823f8c8350fe11fa641a87e89017221c4054829910e22123d2c8290f491ef641487bc8f4321ec3d0484b90f6212a3eec87b0fb921564588854909f22c44274819917e20623cfc8cd0f3d0f2646683c890a72334429481591aa205240dc8d5103521c645588b690b722d442d432d918e0cb2160c8c705811f0646387c08f2b23143ca45cf90f2173a412c8750b9d205643885ce901721dc2e7479f90e6173a1e4c82507910cb640a832c8583202c160401b8f3e006a3cec79d00351e563ca801a8f431e8400d47a58f4a006a791c07122953c8603b91709e3b122c8ab4f1b844a43ea119c66304653c4e03b90d09e0b07948494ed7852a4262756c42920c13a1e214905e9cbb10a483d4e0d810641aa0b0c1e702c10b3e11482ce84e3089c138426f844e09ba0fdc1e303f509461128250849f0894127424b844a092a126c225049909b6113826c88ab10a422a445b8852116a23bc42b08ed0cee115833a8a6710bc2994249844a0922104c1e50411356e1fa8ff888af10a422b44538852114a1c8c08707210e3634d838c9ab3021c8b74d57882e423a4bfc08b20812406214905891df180480b48a987b20f541ca48a78a4e163a452c1a1006918a631486ec87170a943e542f587161ff2177c2ef079e0bd244dc5d30a15225e029842b0cf242bc22b855d0a9a07123ddc0490f751ffe14287fe873712c4215858507350c2633a8308911b104c803486980fa0a9431648099052202242fc29b0d491bae14486ea9087132c27f47ff843e0c0485f4005800a074c00640058ffe001478987591e410e461138391209920e68a086a48fff075400647db8bae165a3ecc22707121a7413747d58996141a316c2270c591f462a1887f0f9f233442f47c58cf2462c3b8853521ea0cf40b847bb8842196c89347b98d3a0e243fe4305843e0c1412d443b884210ea12ec21f04b91bae10f8687226514fe1fd83de89eb) (q (ReplayFast.packedGroup 6 0x1ecc04888330f6a087c375837302ae18c412b811503353bfe1a282308cfb19f477f50ab851e199c1a580950fea08d2377c05b0ddd424e151824ea06b19f402f91549fef219c2bd4559895215627f2c65d13d53f8e33e805f08b53f7e416841e9fb720441934fd1859e0f7a7e0c64b0c761cc2359c65d0d021acc4f544f58072019427a4fab80d20d7a7c4c29f0f953d5e0a1809e9e67161c25488b49dff017c41f4ed380721a040a2837586ea0262741c5830bb9392e85582349073135c851400180021be22afc6a50a07225488c809e80e31a0441c40038cd20672000c0711c9600040a48fd0800300047e090931fc600047e08fdf000623147ab40038a063eac7f180011f821a2c0388e4b00063f7c6ef80830abe3ccc01e90b68abf017c8ab455380ba40d2281cfe300023f0434580711c963f7c01f90b68003000c7ef80711c96377c0428fd10a06000403380691dfe3d5c2ad8fdb093a027c3da87b7228e40dc82a885b1f56154c799915700ae454474145539fa201c4725855b1fb6127411380850856458c7c48e831da603147fb45039fc6000c7e880850d2e3f7c0388e4b1bbe157c769803b012a1ecc3db8833012220441af8f571fca11e4281849d092615c47ed8fab0ab6160c3378eff22d2055c0cf855306de20fc825805900be0bdc7418f3322cb0b6c1934fe59fc63f7c0388e4b0abe3b4c01d80950f6620cc1af8f570f6e216c3da9055206e000c7e880851bbe451c7d591511d063e24799805722ad3e260388e4b00761a5c3348235033a01241a58fdb1f123f9425782a7222d451e3db885b0f6a41547e880851bbe19bc25588b10a0a146c26b8e5d120244f48318f3300b215747418fe50cce27aa2afc0031fa202140388e4b1bbe451c8b28037007a00fc01c8f331f563a0c33884ab107e2404458855f09e2418a8a3c0711c96127424991471fb545967f180031fa202142158fdf00e2392c04c87b50f661edc81b88331022216c1af8f57044e45b474180c500aa459401a815b1dfd45b68b6805b00ba3ccc8b18faaa2db45b428d51578546455a8b6c4d709c63eac8b5c66f227945960c88fe31fbe0d7c7ab822700063f4404286970856031402a9165209609c401a82a3066a0a9c0f9839707960f54176851b09ae04328b4c5050bb90d7e346835ea2cb01540018fdf05ee0c9c16881f3029a43e2896c51b1d4b216c3db400380063a92377c2ad0ce20d5c127400380e2392c09e8fdf1fc61bbc001803f00763eac769901d1fb644b43d9809f093a3f42896c0711c9604f4181806522591bc61a391648ddf3f8c7ef830300e2392c09e806522d21ecc451862f8dde18bc378516980e2025472551678cd2428a8b2c6670469458e3349012a2c31a2c01c8145216d45760c28366a287133435e513b865e0e5a855d14302e141fe34b84ab222d3f7e0388e4b20fe44ec7ef916122ba3a0c02b90aaa2c311e413b80711c960a0c1478f571e661a648afc6710d61457689d8fdf006e01c4725828305320a3c0a18f571f123ccc6ac805f1dfe3eac03380970f6e216c7e8915180e2392c0a1914589c6146a89fc697095e1ac289ec4ab08ad44ee038829d1c95433e34f8270a0b31a2c0358039028a4164867507f80e2392c83f90ab851e3cca849c0711c96121c7e8507f80e2392c8498f8920fe0a0c7ab509380e20a64725507f9fc63f4413b80711c96377c0a4829d1fbe19c48ab824f00c6022c04183571f823a94769848700763c8c82cd0b5012d1efe3df80e2a077138c27e8bb293d7010c16d909c809301241a282348dd701cc1b9825c8a7319ec127407183aa01c4375415587ee4062038c15500e214e4799896f8ce212cc34b86b0908f06147fa47a1834a05820aac5391e660abc7ef8fdb055644f2038cfc11fb601c42418fd080e305543d08fc102aa04d40a88e83018201c47f148058ce209323d0c14f1d491bae89f8fde8d67415444886a48a7305540a7909302aa0544752806d043a08b40aa8e8305de010c16d80c103923b4c0ab80b503a63e24146834512de42aa183c5fb1085073e42087a70469067629d843a82ab06f477f86b31d0601340aa8ea500da06747e0807f227e3f7c2599059116202f47ab857104ee0ac417f8f8906e6095c4029107221645120cec15508ba14320aac6b31d06013477f8fdb00f2055405e8479060e3d5c03986eb1f8215d43498463108a213481b880908be3e240e78ed302ae06740fe90ed05ee096c13c91511e663f7c83f84b91fca14e47d546eb88f201e425684b31f563f7c7e882850dd50c1e03c86b31d0601340aa80c5044e0c1c7e0842b0d3e1d0401a827108260cd40e98396860f01e40aa8fe30d663a0c02680bd08f2031477f8fdb1bbe01d42ba868b08c6211481b87a11fbe12e48ab86991f563ccc13886690096428c18384d70212437c1fe82ec8f431a8c37c415581763f6c3598e83227601e40268277018a3bfc6ef839f0eb21d5c7ef8fe505523d5c1cc807306e61e844028807220e212c7f1868d1fa21fe47e0842b116215c40cf889702aa3eac01a915f13d51fe62ba848308c51e8612b83011fc51ace77f8fdb0f423a948ae9161108e1fe415582a1055e3e247ab83991fbe1acc24d8fd08ff3211c8b0827701a23ccc177804305b62a0c8af8fab2276014c0e4839f1e663b4c0ab834514fe) (ReplayFast.packedGroup 6 0x342c6748d3b09ce0b7c58089bb047e303c0b58c2b0ace075c1d58d8c93772ecc141829d124335f46ea885f8d3209c2038c5d50bb607a40f390650a0223a4028803707a20f7417886b510be26ec67f8ccd0cc2248467d82710d3e1a646808d07090201ac14e807092430a0c49049bb85be26ec2738661224a300444f830120ae428c7698cd9092635d2769c2710d321be24ddc2df19ba262c6b882710d3e1a646ca8da100d6123432b829d1da636624c5c30105062eb242fc05b00a207a40f39065006e09dc11f898b05be26ec66e814310be35c4860c3010d1a01a485dc3272176096a42fc27703d2079c832829f0546360c6d086811382217c009c0131ead270624f8d9893770b7c0f184e70cc244946008b01181e227c1809057214610f40b58d2d19a20a8c24c8d36931709dc35a805103d2079c832803719fe33344908cfb053e0a8c67e8d0709321a0442f8d03112240dc878492186021a3403490c104b523a61e883dd05e2176c0f383d70baa07a44748225045a419492d80350a0210ac4c5892105be446c6858cff1a0233ec929830d0602341c15786af199a12044dd4921885617542ed850107ba078c1eb8d091bb6368c6db925d061a35ec18089c101be248292ec68b008a09dc15082a319ce374c0a184811e0701ac4cfc09900263c9a4c5c3d107ba0bc447481e903ce17542ed90650a02267c4c583d107ba0bc42ea85db03d2079c47490650a02267c1128035045a0f5c88d830d1e064972474c3d107ba0bc40f383d703d2497c928899f11d20c3411380350852495c214898b9a12368c4b8c4e31b8123a6928899f03ce07a40f2898b24ba3c0c6ed8d6306020c0c0218d7b1a4e089c0998035026a191c47482711ba609dc4b84f039316267c2ed81e703d213946e18507060210ac7818d74a4c700d4930c42b0a1d49764c581e703d23424685830119f6089c01a842924ad494692e92511a11497e2ed85d509fd497616d82df1ac534a6694830305fe35f2694c5db0baa176468c83011a51496e0f381e9049a089431f8034a4b3102c20f499f83ce07a44ce899f0069495e92b84e509c233fa92bcd0309ce366292ad25504f20a3c66c52559a9e0a0c66b5171895a12ac15b499b8d0a42da4b8c4291b4619a416d8045085636dc4b882a919ce12048b848e991d210ac6db84291b4611fc1488877133625c43fd80b92232339c0358098a2e301ac8b8511b8c7e10ac214911b05be267c27384e51b31446e67f8d0119f21984126827705420a8c6668d07007e1264035868522361a92929cd0b1a12195c1e883dd05e2079c1eb81e919f60c34180898b05ba33e41129065006a33fc2158d0100ee11fc3ff498b83ce07a44c589890069494616e8cf8a12b17f41fd9094a49f0d64125524d81be07ba925c26107660aea924c185076a076a923c6c90daa194a922ca970b4a2a4a217c42f08561642921c6750ce61592920c5e520221db291fc81f105d48f61148227061548ee22184c6a473149c2d88566a41f0d84907523785920c4291ac429085a13e2919c6d30d8e194a918c71f0e4a194a917c6450c721cc2916c26121e60f64186522b8bce4872818c5e7243a40c430b5229a0621862913c6790aa620fc912c0ff03f5488e2eb8592a44308143f5c7eb0c2d487e2d992048fb71f6c287521d87e203640f7521b84c20c3a90cc11f08e614321ccc2670731485e37386f8a42b10043bd51e38c0a478a909d11306c548460be8368a41f19ec12843138766099c159430f86260f54187520d82460c42905c08508ed48263c89100a3df1d1c8f7520787560e9c639520582fe159a454c26111520c328d1c3ab2345480e3d785cea403105c3a4426f8d3a09ba8ffc5e5106947f62978160a3f711cc39a51f9809e02f28fbc5d10b2547d6041826ca3e71d0428651f1871a22d41ca51ef83620e5a067c4d3019d47b633b824ca343058c8d051eb9d06143a1adc35b0e5947a62c28476a3cf0e3428651e58cf619dc3bf51e388021df243ac5ed10e90f161e282d306994786091850aa3bf21842a351dd89a6047406751db84d243ca8ecc73f0e8a475e36b86cb0ca547561f787190ed5474e20b8788a35f0ffc8d751c981e647228e8c2c3024647328e7c2c3239b106c18851cb84720d8a8e4c0e70069471e11c82b2a38b0cbc1b351c38cea20fa8e0c80b11a146fe2eb84fea37b094c1be51bb903e1fba8d7c5f7235d46e633c8456a36f25fc28651b588360c340418310a36714ac0b048638fd2218a8d8c7af118546be3c99198a35b0fd42f886bf0ed946ae0be8366a3531dc417651a784720d928d2c5270b21468e38b875ca3431c441b3425584aa0df28cec7130e2a31fa8ccc6db0ef9465e46888290c25464e36e80fb05e146463838730a31f034435f82f0a31b17242a1518b87b20bb28c4c5e90e261daa8c3c7131ab5461643085428a97152c2ee47e58fca13a20f8c16b03e11f9642a87e4a30319ec125517f80b609228bec1910e6e0e5a8bdc261061545e6338824aa16b01a42458693013642d423149eb8cd227aa8bbc67100a20932812c4b3204945d602487f5013d45ce0a4809e8a7f1cc4395832f0a7d45c64f58143218545be01e814321863f928b6c68722af197435246658a8219928a8c7b3106615ba8a3c7bd013d1bae01d84970339066e02b824c822b))) (q (ReplayFast.packedGroup 6 0x156c1258dcb067a297228ec1430a3a198404c8dcb1a9601ac2ad8db6896b0a3c4f587fb22323d5c224c4931b8107d6684803700be014c02e92511ac6339c69c828f0286112425a851d1b9619846a581f51ba63d5c04a848d00d236dc7998d7a83eb00dc3308d4b0ab607d46db466180ce025228ecf57093a370225acd09051e1ed43d990551066428484e8fe51dfe189c32a86671ba6362c6ee851d1b9612d46db907f054e35ec034835f1bb514762ed85d50aae13fc22944b580d6122c78e8bb108c6377c1d9857122a511260298ce70286017c6b1828f006e1124223851d0f6a1ecc82a90a1213a08c47f28667067a374c6ee84ab096a36dc6e58f1d0e621c146ef451d88f2027a1bac28f046f3f943fd91191ead07d6035809480e30f6c2ec862d06e900264748023004a0f441ee82f10bb60f5c2ea83db0bb23fa4038830d001209dc0fa828f053a0a6433082371aca375428e8d8c8cc30f6c2ec8cf91a0e33f428ec6710d3218b428e42378baa176c47485d91fd20f741eb8071061a002413b81f5051e0a7414c82370a020c441e882f10286495c16f8123150914763298375a49e1c3a11bc023004a0f6c2ec805f19f235846a886990cde18b4329870f222e41fc23c8d5520b200120fac00904ee0f741eb8071061a17542ed85d91fd223a4011802507b607d411b84310a3a0a441468ce519b61a64337862d0ca61c3c83f8506846f07d466682df07a20f7417883d700e20c442ed85d50a02337427381230f862a120fac3dd07ae01c4188814f11d2014492885d50bb6014c28083d107ba0bc41eb8071061a00240fa81e30bb208dc28e8cff05220a346d08d8310d235640ec8da91a8a36742c98577160a30b406d8a88846f0f741eb807111d2014492885d50bb6014c280804f00120c3417b803707a20bc411b8cf909ce2a140a38004846f09dc14692570cc21ad40f18b010d86226444f88a11146415c3d386ed087a08dc33f868902d607e469783891a7907d66748701051a074c6c6400987ba01c417b88e9006e0f44178800903ea0dd428e82dd0cc642743fb889d0d1e33a40298da48d1f147433182dd0d6a1b0c3e1805324ad0dd61e883dd05e20bdc0fa85db0baa10c428083750d1e1f0e66687c1828e3382347c5d50bb610c4280805124a21a3c67c470199d201446b243758cc200dc16e909d0fee22741ba8d0b19d21a3e27380af17650dd633084310d6a494a0fac03706ea07d4666805300a233fc9288cf90cc20c9c84e8233a0aa203a0fac2df064e203c0fa9055224a08cc28ec51d00be014c66b451d99ba01446a943758bb617546858ce905be014c2808da509ce2ecc0558a84801301c417b88e9006e002492883750cc642743fb881101c60c9a004c07111d20024071c1490286340a004c1e903ce419417b80370012038c347851c81c707a40f3906501c60262004c1e903ce4194004809f01c71ed43db903710220c9c16f8cff0cc2495c85140098012038c28e46c59376369228eccff0926340a071c2df064e203c3e0925701c50dd601b925119f2050c193880f10261f0488c80950012038c272800480e323a41e883dd05e201c492887c310be1c044908cd70286262c1ba90c11a9d0dd6038885f1242262c3808cd702860f441ee82f111d21f0c35a9251006e176c2ea81e506ea412c4c887b50f6e07d4408885b22360c9c20484ff000a139428d851d16c61b1424e85e51da7182c91049919eae050c01b85db0baa176423c809500d6019c80b8d41036222d21bac67f0d3e1a646aa8d6100d6195c24683749317335c13b9255053a09c434c8d609243217c038892104ee4954147829104e21a6467249218cc61c0442f83d107ba0bc447480710f861ad492882330fee227436184e519c21c041e883dd05e223a403887c30d6a494433182330fee227436184e510221fec0a18327060235d492b814311d200dc2ed850712fe248423c84ab0d6636fa490d119116a06c43cbc09500ce351a380c85f07a20f7417888e900e21f0c92885d50bb617647f4803719f23334331828f213a1fcc41989210e023eac67d47018d6a33e43318037051e42743fb889d0d86415444887f30122262c6838699054e412c92b8cfd19f20874011802507a20f6c02e866f19ea0d8c32983450e0226443cb86890e7e343a4c5c6810d4a11e424c848d094233fc6808d0500ba3ccc45a897f19ea33dc2b8836f00ce442a490c3d107ba0bc44c58ed319f5217e1e883dd05e223a403887c324a2248467c90f104ee0a4413c8d0710be33ea878c66300a61ad401b925d213924862ea85db11d2014c28083d107ba0bc403887c30d6a494449090f10cc608cc92ec7f7113a494e92b86c2a2370c0c09c8326a1e3014c0f481e51aa6139c6008bb3060602ac0998d169243014c13b89211aa6139c60083011da6353a490c27700a60a4413c892109ce368442f8d709243300418e80a915091f0e92885db0baa342c6b290f10f8633a402985011b4a139c5d9829104f224823e1cd0b006e0a3c11987f70ff61f0c88c8d0b0286446c68550f18cc6342c01b827704661fdc3fd87c32232415c878805319d2050c88dcdc309ca038c0048094a1e3342c01b8da509ce428c4dd80af19d126ee2498dc280e323a41e883dd05e2176c0f381e30baa17640f4906500a2016c28080711b4a) (q (ReplayFast.packedGroup 6 0x1a7c377838d03b51bbe1eb878a8d3f176415387cb20ee164a347c3d720e61e2a314c3d707b641cc2ad839687171bcc6b542318de633c2021c3dd03ce0f5c0f4868f046233346708cd9028e0e2c34f830d19d20c0434686ef20ca335c02182db064e203c4069055114618a484e46ef99b2338466685db07ae17541ed84fb19ba123c2718ce320e6156c677839d19aa0de4626469f871608c466c8ccd0d1e0f740f383d107ae07a41868ce906021a7c83284ab05d6335c16d8bfe8d3f338466685db0baa13ec66e84e317861abc62b438b846233646708ccd0d1e002433585db07ba079c1eb85d50bb207a413b828124aa336c83286ef227e13ec66e8cd10ace338c271853b061a33a41808c5e84630024347866b03ce07a4071823104ee0a0c14c925519f635d46b7906500721bbc89f86c31ae234b46bb84e3086e21040df87bd1a86019c04b423181c608c467d80690d3e0e2c344870087171a7c1188cfb00d2038c0f381e920ca0e2c380cd0b0d8b0264864835e8d3f08c467d8d0301c6079c0f4849319fe41941c582731a1508c6071868f001219ac0f381e900721a7c23c86c520ca1c046ba8d4f093a0b6c6bb901d0ab634b46a180670cc242ac3da8d7f20aa155c1188453067a1b64397470181c61a7c347803900d21c046e1849d1b9a41cc2ad80951bc635343d9869106f21f1a380c03901c609ca362c03901c61b1413986c28ddb45946a946c39aea124c6b8427380d209cc1af469f81c61a7c01c86c300d202643d987b71066216c1af8dc3228a3692361cd751ae2138c896809e8d6b40ac8b1469f81c61a3c215800907ba079c1e881e920ca12ac175869f00d21ad234fc69f0d6b1bcc6c0469f807202643db885b0f6620cc3da905503d2079c83281e3043e0d7c6b282db046226644cb8aff006a017469d81650f36035c28d8dc28d1f002c6838ce51b7e35e46ea80690506050c01c81e703d20c041af8803100e204488c832701320b6c2498d6120ca3682344c039007e33fa33fc7b520aa0dd46d64587851e0a646a8438b807a00e467c4375851e27aa00bc05b241d002e00581e703d2005c83282f585ea12644e042f599c2124466e401780161a8c17a8ccd19d2335c67082db05223f94242849b028e1fdc66f8ce310220c9c17b830119b21a7c00b827085eb128414e8499093e12340718d991b7a340c8908dc3000a36c416d8fe50fee1fec4089119064e0c046ba8f330f2d06ee06f8a7c81ab1ed404a40139b9a1f246ce400b85ea0a74071867f0072004c005899b053a176c2ea85d90715002e01c80e3053a079c0f490650016266c6ca400b8072002c6d886851e05004e17a81bb0cfe0a740f381e9002636f406a8d5d20ca3674005c00b1e49035614e86b31b99004e17a867f053a1a8c1ee83d106ea004c1758d65000a1a048038d53095200e40f181cd0382075c7ab8d2b1a820af43d9806702ae25f44bd8bb115de03543ca40138d46002417a867f0dfa038c01c829d03ce07a483286891b4a1a0400986a50cb2369c2c38d4500ce19843d9883306be35c400481e903ce41943478da90e9e075c6c1468f8b0a03842df88b48b0f079c1eb83db03ca071c2c381b51b0647c43a785bf01c236a2344c29d00261f2487d8dc28cff0a7433f8cf90cba147488c88950d4a1a04685467f853a079c0f4906519fe147488c88950f92342a1c5d0170d6636e217ac2f519ba33341c58ce08aa3176c28344b580ee1ffa1c5cf2509c6051c41d435b85223f9217acccd03ce07a417a42378b0a1ee20ddc1e703d206ec11b8ccd19ba0bd68328cd705221acc6744237853a166400481e703d21d643a9874d06b6419417a82371a1a359c3598de085eb0a746878d690d66378a11bc1e903ce419414e823701c234446b586b3071508de0f481e720ca0a7417a8d11046e35aa17ac5630e0a07a40f390650cea0a741e883db0ee21cb41b184b505ea147604f8f570292340a17ac6810bb617542ec87b52232416c44a86a50cba33e40028d2b007245843e2901702ae1a6c6a0858d05e912d614e8d0b046e35921adc5d50bb2360c6d38dad06b636a20ddc599001210c43ac87530e9a12d414e81ba896b17542ec8cdb19d633c4677835b8ce60384382877106b6159a0ddc0090eb212d40dd903711221f248b98dc2896b00fc3a687530cb61ed488c9037112a10ec3e485351bc637940708de083770a7401f87bb037633f47928d8483773d5c67a81bb0136019c67b438b81c237920fac14f026502b612182ea80e3190c373400b90821ef47ab400991d20f441ee82f10bb617540048d0903ea14046d1800b19ce01449288071071602b46e08449828e138c542438b9b6e3704271847b184501c600488e90016339c0288d6307a20f7417881f51b46342403892511b8202bc81d40718bb209e414682911af6362c6e9838b10d240940ec8592801700241e883dd05e223a40fa8da31a1200dc0118025096a358c02d800b1ba60a7424c8ddb0d02401c6e0400b9b4612d46b180710892002a038c6710bb60f7413b8283053235ec6c5869900e21af4329400b9b4612d46b18d39028614743da87b3206e416c419800b0cfe36dc2a88dc08cff19c434b867f095e41cc358800105460ab46bd90d51b1519fe69c8da31b9625c421b400b8ce2002c035806900ce36dc6bd8d4b0546) (ReplayFast.packedGroup 6 0x20c00541179ac60dd46d184f50f72339c13e811689eb1ee467380d109e9045e3dc8ce700d219bc01c81450bb6175406884ff01321ecc85087c3022e115a3e1c4ab1e2636da1bac7b919ce00e41ba47b98002349c06887b88003000467381110bb60344284807f00111ef63208456800304442ed80d10002002c348c08b0a1100066bd828301a2000427ac5db0baa13fc243849f092636dc6e98da30cde44f408bc01d00110006060813b00ca35ec0008d4b007213d43d982ff022d00066bd803900ca1ef43e084f50f6a1ecc81b90a11e2636dc348883304ba0dbc00046918c4e1a1c3488dd31bbe0e3425590131b451f06243849f093a36dc6e9855b1b9500063d990a100ca079c0f28f131b6e02240da858d000243540df8d8a8f7b0a0c6bd4117843e44a4419825b04ae045c31881930f291ee603c80088f330bd44cf8d98846736e46a68d7d04663732380c5f107ea1db2376cff1083d1ace04590ce8aeb078c28ec1e504311126141829d1af10d6e08f8152854b35ec6a58db71b1637043498487050d038e059800b00c600741ee83d1199a0a94667808301c60d6c1788ce705be33641ee83d719d20c34180844904ee07d21adc23101c507d6180879906bd038e00582a5199e020c66c8ccd0166038c1808ce881c7333c0418ce501c60aec66780e3010633641428063010a337c349825b100620440fa8ce7100241541ad8cd70cee007428e82d1076a094228ecccf010633641428063010a337c34990ba81c7020c66c828500c6021466f869304b6200c40881f519ce00740718326896322dc0b84449900a49545d642a582221e5a0fac2df064d038e16882db23da335a059c0b303ea038c66642338aea42d20fac0b302861f02059c00b00f601f403f807903ea075405982330aea074c0e482a50272346c68c904d1a250a9667e8cfb209a33d2119cd010272347a0faccf702723452059cd050272348a005c00b03ea089c3d381e703c61ef42588277054a0a8428e80b319f2341c6858cff19fa012c32e84910f92224481b9055087608d476b8535067a33d4027818e8167002c0fa82270f4e1ef42588277054a0a8428e83d107ba0bac2ed85d509f6141c0a382a1044e1e9c2ed81e703c607a40f2842b006a02ac05987010a1604cc17b8233089212443dc451d9a0636646e18dbf1b0a0014359849508fe36f46d8839b0e9e3712258c7bd0bb6175400581f5044e1e9c27d83dd03ce0f440f181e90a3a12c46818dbf0aa210ac867803505ee0144175800505220d6c5748bb30fee036c7ed44b1801607d411385db03ce07a425880510f8512c600581f50f7a14742ed85d5044e1e9c27d83dd07a20f5c17587c5006e013c2a890cf05ee0c4425881470466048c22442339b42354c3e386ed04660d6a258cd0719fe124425847c79b420a446a947c58bb6079c0f487c3806a1bc621585068a3b0b44378851d0f851bc6028925a8a3b089c3d386f10a3a124468387b985b6358228ec2270f4e1bc40f381e90a3a1ee42158035006e013c258814705b6138c6b0883b213512c60f18cf91a0e342c67a866905221a0479687c90a7622446829055096208d40b58aee8f7b176c00581f5001219ac15486990f7a141a3e1cd0305b60012378c6f119fd1ef625986b083eb002c1ee83d703d207943cb830d03e91ee62ed85d50bb2340416d90168f4f079c0f4842900a600d23cbc5db0a151c0655c8a4701be2a0a378c2db1aa51bbe1ee83d703d207942bbc30d0265147622e85508a37048c0a94437876a0aca1c4c0990f6a40dc47c90a280870f5c379878880171544005800907ba079c1e881e90856010c1138035006e10dc6838ce51b7e038c377867520ca01741758d611a6e0a3c16d851b09ae1bc43808dc90a3a1ed43db905510223bfc1938d8905ee25fc1b78387071235246ec857708b11c0625488b50b66114a378c4d703d2079c2158227006a017469b90651ac20f441ed8479093a144445a84531b92155c2d78dd706d60d2c60a451b9a0e07a40f390651ac20b6c147842b044e00d402e8d3701c636fc01b851b093a37247998d490cc21ed482a8eff0d69146e68381e903ce41946b082db051e10ac113803500ba34dc0718dbf006e146c6a4851d0f6a415477f81bf1b111bbe00584371b7e33940718d0703d2079c2158043044e00d401b8da10926138c377851b1a911bbe0f481e70856089c01a80371a0e36fc1ba8d6109c6124c0718f891b120a6438046b583ae36221bac4930d6a0dd221bc043086e0a9c31686ee8d3f1bcc6e3467f8de636b228dc0670a363a9404b443780121bcc34f843719e236b42498dc68b0f161c6ce84931b79161e24b849d1b3110de34f81e903ce10ac0218227006a00242c384af0de21bcc6888d8f1b9e0a6428e87b50cfe40dc6e38dad1ad6138c02d84371a7d1bc611880088b0f002411885db0a160794021800903c617542c382a3219e1d0437981230c52189410c4587808622d434f81e903ce10ac1138035006e00241ee83d105d601840db858701c6176c28585d90f4e1e5c67c8cf719fa33fc033866901361ed481b905508761bc429a8d0d039a164c0708d108f2f0b6c3cb47a787ae0f6c541812312fe1d1c1cb47978b0e038c0028d5309c61c06896851c8d3f002433581e903ce10ac0218227006a12ac02e88b50d1e))))) (q (q (q (ReplayFast.packedGroup 6 0xdd401c80570a0610c404f87b5206e156201dc7c91b85004e2a88039008600ec224805900aa015c25e81490abe196c28187c91e4e359469d868322ea378c6c685630f9219943dd8de1046e004a2afcd530cba3694340855e8ac7451c420455980861f243dd8d650ab2010c00945598cb6010c8ba8666897b0524021809f0072112402b80590086446444a84bd0ab2446444a804304ad15660219119112a45b225ecd531a9e196c34386a4889300ec2a8842b0072010c00081e703d20dd425e84d709ee05242ac856301321ed43d990371066426c6a98d71044a15bc01a80850891158e0f381e900c601a401a82251a9d156601c803b097a05242a8842b06ea023c021822d056e158c04c80650ab202622b1c00109ee135c02187b5223240dc44a909b22da35c22acc1e703d2018c03480351a32053447144bd8aa210ac1ba803b0072010c0f181e9021a43741688135097a21dc3fd9119013201a4032814d1a3112f686e8135000207a40f1810d05d20b4421583750086353c03481f51ac900ee2a8842b0072023c00081e303d200dc01f803d00760dd42ac867509ee0c2422d810d09520ba46ae84bd1a5515666a98d310cee0c9c174825106ae0aea28fc4d70ac612d627b8d988893078c0f48d1d1a2e13dc174810c850f00dc85b4233a2a2026201cc0430016112428f80830ab200e467d8d731afa45846ba40398086002c28f80830892156431b808100c602cc34382330d1200e401d8d0119ee189c6858cf5096a0a1c32c8cfd0e063432119c00b00c602cc02180990f6620cc89c83010016018c02186870166020c0408d4d04660a1c333c1d71b1918de00580630166341c6bc8dd500721b12313cd0719ee33ec687848d10f5158e32d90a28ab3156424684871b7d15666da849f1b61147e8878449801602143cb42579af235f43e48d708087000413b804304ae112428f83270016022c13b804304ae147c193800b0892020c887451f853a0a3c6b042578086095c13b80e319ca0c9c1488cd6864f015c19344bd8ac61d4c6b34439897a10e467244f58e8e0e7225ec4bd1af209f46b044bd85160a5c6a7443999b209fc66b43278cee0ba412642578086095a169c1510142002a12bc257054b0074026800a84af0a940e98d8904ee095c1408d78854b074c13b825705360a146b7425783ce07a4113807d0f4e00d4005842b02a2075425e80bc83bb052c00541d98c9a00d2000c0011b8104fe333834b1c95045e53f80df154500261ee83d103c607a4083810b00ae0bb2000c1170002342400483dd07a20bb40a88114822f339c0ee81171a4e019409f80091ac600f40008d0903b2016423c8487093e12746db8dd31b9619bc2ac883f1a72155c8558ddc83bb07a40008d0903b201640f183dd00120f44176810d09ae358c14781171a4e019409f803d0852332c0ee83d701321ed43d987b720aa20cc408885b054a36dc28f83751af60c2c794908b05fe374c3138257064e12ac11a832b07ca101c1698b0f1046179c3ef81ee86eb079c0f48227011600d2152c0091ac600f414781171a4e04fc03280990f6642847918dda83b300246b18da30cd2012c2ea85db09f2045c69380011a12078c0f481d9026a0dd4673849300ca0a9404c81450f6a0b4481b810d00aa34e48ba86eb1b16075c6e5437587ba0f440f181e9009a0bb408642a580120a3c6b141d98012000468483dd07a2065e1768114828b19a402590c32139045e00480011a120f741e882ed029a04562ed81e30baa07a4085810500b213e2004c0011a12176c0f385d503d2089402b80091af6045408b9065006a368c27c842b21ba36dc09a81450296339c01f9194828b000468481e900ae176c0f38117044a498a08bc1170bb6142403c8ce7001235ec08b8db7022a0524141915a822f018c08a80091af6000468480570bb6078c2ea81e900fe02146738d27027e045c6d184f9007e043416882ff050618dc04c41178112352c0428d2700fe339c0318115001235ec1ee83d703ca045c18582ff05062d3c5e0846f178e066421c41179a4e04fc6a58115001235ec0008d0900ae09dc08b8dd30d0e0a1c6c582ff0ade200c403881122320c9c04c82d100763c6c1ab8d38822f352c6938d7b07ba0f5c1ed84ab055a0c2c6c5839305fe0dcc6254115801235ec08b8063028a339c243849f092612743e08db71ba6368c6e58d4b010a40746938d39027e00ec0cb8277055a198408a8d8a832f19c489f4145822e11e40008d0900ae0f441ed807f1b6e121423d84831ba6368c6e582af0ce240748a7824f03b20d9a08bc0011a12015c11281e703d2419401a842b1b4611ec6db40098bb600240418690801300046848057044a176c0f381e9006a10ac28480011a1207a402b85d50bb6079c83284f9029a4372000c0d10002349c27a83750f72339c14181170f72339c0a280011a4e03443e28dd3001200e403480990f66428441987b504a6087c2ed85d501a213fc0f181e5010a02046db8d4b054a108c3498f2108c60ab40cc819716a62b5406b879a8f8b1ee46738145007201a404c87b5206e045c0008d270bb6175406884ff03ce07a43518f251b4641944808fe3010a1f0e2df84c4822f1ee46738d63022e374c24f82970f8635ec034916e8f87000469380d10106002208bc0011a4e034408b83759af6) (ReplayFast.packedGroup 6 0x8c604190e6828b051428541dd8dca420a0e7c7b10409071e06d81ee833b466c2658145a1da021428340e388361e1204fc41d0411026627784f30bb9024e14f862c81230e0c1df838080d301a489c406380ba4432021c5fb0996418a01dc07d0d3a40d201cc1e703d208ca015c69b23d1000600087968007125482f4001800600ec000808519be00ac671808319b2010c6708483118a33a2000c0630dde00ec0018ce90056338c07180430002176c670850708560dd401b805900aa015c66e8cd119ae123c29d8669087640dc44887c90071018e001803b029a038a01fc07903b900ee169803b001601fc01f403b854a0262015c1d50002000c021802b08f215442548cdd095e339432d842b00760dd401b80e300aa334402b8cd7012233ac67486810f923cb4448853520aa08d419e872f0ee21bf201dc4a919ba12bc672865b08f233643438ff91e4e333c4478833010a3364343847903ce079467487ff060201cc12c846719aa0dbc0da403984623392015c0030056038c0a68796805700ac00180e300020c242a8803905ea339201cc0e3007619ac071801d00aa015c458907319de335c668855b19aa176c1e883db19c2142c377803919b618a41b18377068a2a7c28b85b718f500ae00180e30aa210ac00083d107b6024c672866b0ab633543cb8085029a41cc3778cef06ea00e4015805519b618a466b8cd106c6018a049c0030002038c1848cdd0aa210ac021809306ea027c66c814d1ff2333a049c09311221f24674409f8006038c04cc03b0001024e82a805500ae334466b8ed703ae336a048c6650696073a024c04b0cd2427201fc5db00f2143a01dc1e303d2041436e81068007176c28385db0006002c042850a801b021437740038856000c1ba8797010a0032015c2a3064d004e01590d28007154400e800b0bb6000c129850b001b05343774003801a000400181490d3d000e006801d0016015c009803f0122016401b80430076024c04c809f0f6a40dc82a80491b06000c6a84049803a002c02c805700020e2c0218001009219fa04ccd9d1aba361c3349174809319a402440938bb2175400e800b00b201542b3804307ba078c1eb82a70e821acc188913514ea28f40b583b114d900ee009801d0016015c02a8d2b00b234c433480370086176c0f1809f0f6a40dc82a9167213a135c168803b0215024600e868e80c70d141bb8c72807f004c006801d0016015c02a8059006e010c2ed81e31ae234b46a786691aea052404f87b5206e41540ce843b046a35dc0b584af148e00ee0a6850a8027003400e800b00ae015402c801300761b0c006801d0016015c02a8059006e000433580430926161c69980050ab600e43348d471b0a19843fa80488077124c000866b008635d46998093092611e445885710b0e0014839855b0cd237146a381570072361402483770fe602440cf4039854e44fa009c01d001601646b8801302923662009c01d0016015c02c8d5300aa34c40068479006e010c2c388b10ae21a5c839855b1b523514033866102ae42ac3d98da70122445c0cf82a706ee360a006c08f000200e4006847906120bd40068039000211e41848da1092636fa006c04307ba0f5c0f481e5001a05146bc81c71b6a004c00e803b026a04f42bb8d2480771a4c1434013801a05146bc80690072004c6d0803f011e010c000803b00c602646b087b50cee0c9c1748251206e0aec1ab83591a6e19946eb41c7801a05146bc80690072004c6d0803f008600040f181e9038e0074042803b00c6349404c8d610f6a1ecc17490371066043484584d7209d071e215800d0072079c0f481c71ac208ce11280570069071e01c8145001a35e402180690026368401f803b01321ed481b866900c6015469b819d22ea1ad46e44145801a00e40098da100860514215837500aa015c69b8d610cd200ec8ba82331b12019c6a481c7013e37243da90370dd508ce0068039002636840a2842b06ea015c6b0866900aa34dc01f8043013245d43da8d89206e06740eb8dc8828b004c6d0803f008600040f181e91b6a01ac0a28d6105d2015c086803b09ae0e220a2c06b0026368403180551a6e00ec334806b007e010c000809922ea1ed43d98d89206e4154850843b0cca067411a85351bae372419e86730e621c146ec8879038e3522031c0131b4219a401f804303c607a401d8099028a1ed416890371072043201dc1491b7d004e021800103ce078c0f4842900b213dc08690dd05d204d46b0803d002635e41138375006a36d40318083013234943d990a11e463752009c03d026a01a404c87b310660d7c6ea400d8072023c00081e303d2004c01d8037007e00f425a810d05d2003201dc0390aa2004c01d842b04660dd402c8d9884671544009803b0466010c0f381e9046e41940028dc31aea197422442379ae208dc0348d1d027a026469482568467010c031808b046500ee0098551008600ec25e8063046702146ba8d21027a08ca25ec03b0cb610c40098043046e34a425e806504ae04f404c42578f66446441988952272095a25ecd191b86112603487fe846f023c3778dc3026a1a046ba80690f3100ee0098551007208dc09a842b06ea015c021800103c600ec448903720aa147c08582d110ee001211bc0390aa210ac1ba80550086140c11b87c91a7508de02185510856)) (q (ReplayFast.packedGroup 6 0x34043294d118e221daa687c43f2471343639585ff2015342e3fb88a299ff0fdc20b832f03c605f437583df06c608e412282e303f617fc39586450e7e0e541cb8ce7810e09c23e0c72b06cd05de0bb818700690246053825919fe1f044e0907d0e6e106c685809099b7078c26586031572141a048c3e9064625f460f86af01760aec1d38253083e267c41585bf103649240c8809093171e5c66d47c1911e106c191820b1a1625f460f86af017633c41d382bb1316267c34e84d70f821c146734d0b8586408434e87f7160934267f881fe9a0f0e9c5ee4cff814e096467f887912f934160d48558913f17ec44f48798d5e21e2681c43f09f9340635586f899ff0cbc20d82c3200640842ea80010166089c83e86bf00121e5c91a91430cfd339e20d89a7135630bc673924713d6450a67ec40908162de267dc1270069118623088ab19f3020c04f4cf7874e2e324f5c3d9079e0f744f54cf587b20f3c1b24125824a00d2678c24101760af2677c173006910b6216926099d70ccc3874ce986ca0d9c02d824c99cf269c4d5865299bf17b42f88b3c99bb106c8224cdb85860fdc810831102aa0bb411380c50106002411c824322aa400c3238cd9866200d266bc1a70411335686584c0999706dc10447bb8bf610fc3dd856484670fcc2f882330f65029e12c80a71995334630181fa999f0c9c1b5467f8e8a19fa666c26302560c3a665c3b512f931ce385874896a7175c2834b05861a26441884aef8d361d2255cd07d0bba1a6c38585890e9104562ea85db022a13fa52ec41b0e8a1cfc4f54a3d80b2131a4f5d01b223a0f7a18ac32907b20df412983149383102c2038b8c93770c7c1918c0692e310244b8498b87d2307c617840713163f7a4cfc3e9183e30d42039011050d266e041862c9323020c0fc497d864a25f24c5cff30fc221d40e38b0692fb0c8c5dc48e98cce0daa408c41723b21e2a053c8110dba1b5c36586bf07ee0e7c37888e9014e142c28685d70ba6119c234897d07a6105c4c587830ffa08640e581fb05d20daa4c5c40507a60fa43c0841f105a3fcc3b4876d0e2217b43878a170ca525f635f800107ee1e2c80d91d706661c141ef82e510b3072c1b540a791d2029c37e91010d5e228a053c1110dba1b5c36586bf07d20e7c37980a7080a107c415882d1fde3fcc42c876c814f1bc400083f70f16406c4be8239097a262c0538083056d262e84b90ed201925f64519021025e18b2474c41d11d204c44bdc3b5114525c62038c5292430ccc1ef48d5830a0daa462c63d0c721d22179c2f306d521662e285ed040a2e72408c09307ee1bec37c86ab0d4e1bc4462881107a60f543c082ed05e208941ac81450bae134446a48118de20fdc3c58219037e072c0e981d703c6204480d835107b20b1c32987050e1621641b5910304863f8c86c846b097d23e61ef901b058e194a462c3f703ca107480d83510f160f6416282c70ca62314474c1bf0411231638283f7025a06fc0e58859208e0daa378c42d0de10d461fb8350916f0914177409387ee106c1619021236a0bb4049878a916b016422d48a3864a0c7c5e448a180fa09b244fc43f09f1227606582ce913316c48d2489184860bba3e5c43f0f950d46176835107bd223e20e878a90f7062c0fd481187ee180c08181fb06ae0bba12ccc9504b220ec35f83e90dba322c2f6876d11a61ebc408841b204221ec447467f8e7e194a12ccc95102220ec20d83e90586408443d888f105a1f847f99189191e19fc6458803087e13f459280d104b119fe1619021038e2c941fe901905da03f433f86f890f70eb41d3887a911f107c203832510f731ec1308bd090f3098405d82ba90ef02ec2634869858e450a42fc4072021216e3d7841e90770c8c60a48398b7e4812409c6af0df1204618f8c46901f1834102480d88160812401c3fd02060bc23ffc41507bd1fe611c82a506c51fde35787a68f9716fc2b547c983321f1e30682028f8b0fdc11c82a506d51f0621f85bf0f711eee2eb84f88f7306142b547b784820af23d9c5f124391ec6333824d00a2131a179c3d905e51e9e05d879984720af23cbc3f7048a0a8616182ec80770a8401d4273850609ca1f5c3e924810f161f583c48abf19e42af45038996140a381c41723dd0c4e05183128ddf149c90f46eb87f246aa362c3f7234d12ee25084ba8d87011c77f46b580ea1fe234fc08b22690cb6111832c85830884160469187e2189a347c3f504b11a262fa88428d0717a48ea467f8ce2424a031c67900c5199e02f914a8ccb181490a465d855e45da32dc4b920f5196604588b48c6f017c78d462983c610043bf86df0d9a177429686528c4f17bc92645878bde107c807924c8aef06240fd456f87ea17c43f08ff303da46846ad456384c243ca2afc4530c06489a2adc5eb2439071e2f781c68ab3106409882088a3f141c2ee869b0b1211da281d04109f513ce16183fd05d603f4075803504c60acc03c830e897b12d43298333200512d6132902089630d8c37982a488931074090878b23ce027a21dc6090bce185a214c5f50c490e2e842820287130f541c1c3cb05d90e0628585d30c490dd6060804109610bd6209917a85a706a420a8392854b0f641e682a384720bb214fc3f723160d92143c3e9231109662f881ee84af16dc312423783de08ce3f488d30ed9) (q (ReplayFast.packedGroup 6 0xa3645f828d05220a3c710428d851a22fa7f8c05700aa0d8a7f2c78d021d3f6e0f9832706d1066e0f9819a9fa3009c00e81089a7308fc69c4fab87f61c9c2fe877e9f131a9c23484c08a0317ec28085d70ad923a61fc818b11d215b22bfc5c70afd3cce16480ed20453cb6338866d06d13ca62338d649e4b04c41874f23a3e60c3a321c64b0c861d22790c5b10a4e3c7621f9042904320844614f1b848e0da2789c69d0e913c0e16480ce9dff08a4113830c9bc715e46f14ed787f221ec0c5819a9d4b0d8c6eb824c9c971aa437c426584ca0c3a6f2cde121f1378e187923704d200d26f0c05500ae0da26efc5fb20c5377604f858d0a19147e28f888e9a7f14bc2ee418787f2061c69f4ddb86ce375c6ecc7070e55286e50b8a1b0069066e6eb819b06c5375e1b1867b06cd1ffe19787fe9bab0d9433b8ce89ba70ad415e807d2095373e19383629b9b180436c877e99af060466b43078d7e0c1a6e5c17912e1371e02c90f89b8b132c447838d0a0d370e7ff8d5a9b8317ec27c47b3865e1c0a053c0a70f65361e3f48d869b7322741ef40cd819a13447e84db7847248426dac6db054136c6807841e9b5b08e41da829e9b531ce4291838b8c1a0e2a6d3d0ed003a437a6d2c4670b21368e0d691da9b43116c7f1805905d535a61fb82431ad1367612282ec853b0fd40e3429985320a741418f3e89b7136c2a14d9987ea40026cac4690a19363e8eb8d8d8dd2194a697c3f71a5d362e83e869d1609362619783929ae303446b8423787ea17c411b4d8791a61dba6c2c1bd056508264b88208913322643a44d818e560d926bfc6a90ca535f634a878a9af7425c87682f09af3119c2834d7786c635d61ec82ea9ae71cac1b548c780f202f400f81328ac31cac32985612015069e4b882090a16069c4634d718f5a1a3a698c3f51a6135be03e91269ad701f40fc47978dae1e5a6b4c0fd05d521ee2ff887a9a9f105c6a747db8bda13943b64087810e1f6a6b3c1030c06210a6b2c8cd0b21358e137897f04da021c2ca4d618bf63fd26aec41d08c1056e198815b06c535661758d5587b20daa6a9c5ed1aa30fa43b54d4f8e8e1e2a6a6c69b0ca5352e36491429a1b06141b444f384720bba151c6dd05dd0246151809109e6343251cc469097d13ce880832506461e3451a8a3917f230f420d83b50472347c2794b5396a61642686c2a3012226ec6868d498db6351e3c691e29a8b119c25f4d43a01642026a0c69d061934fe11f836299af08fc1b449ab88360c3434e888e914b335c04f900b114925ee39b907c88c31184447451da33e13f2151c97b054602444d5851d0f1a22361918c3c8a3b04d428e888c9a1b0c7c63842a3812234341518ca5199b1e3488042a3854625ee09a8ccc8547101c686809112f60f9c1d3841f105620b47f787e1038e0a8c3c6903d187a48742e2893d175634f61028d3b8222466a151c2c3064a1e341fb8cc317f21b741514d3983020d8a69bc6d9210534ce1f381c69a1b04d44d58ccd821e08624d5c091063e1e34638497b8f1a2d2a316c0590acd024604883b512fa02441da897b058646d420d862d20f925ee4bd8090933f06fc04f462d8c5a40824c5c1110c7f119c2864315835e11bc2ca4091931605f41fc863f0eca024419786eb06c619ec0f1907d0e7e343452e40918c7e02444c5820b138205f41fc83e9026a106c4be907d19b61cdc1918c1f185e0e9c2f6841f133e20ac41685ff10363fcc0fd876b0e221bac1b690eb0629262e31f8135131626ac197826105a608624d5c63f1316024409a8323160e086460f8407134e26ac20d83e9199a0e9c4cf841f105a3fcc6ad871106da27ec0928d17a46e00d24fdc185066206824c5c09112f924f6098919a8ed308ac66c45598586106c0718b050d3a40822a8c1ab0ab112f62738f5e812304d43b2833d012218fc49e83f702fa33ec0f183e9026a106c2a8898b20361afc36586d704162704192876911a61ebc20f8d07097a0e9c4fd47698eda1da42f68bea927b04d43b2833d012218fc16183e90836473c68f9021044e0c942a88d33127a234420389c10f5a27ec5ee8d17024a04048064551883640841978703111a19642a8493d8836408411382c307ee0fa469988d111a61eb43d7841f1a0e08e480682ed01a21afc36586d70d1e000449e84bc9a67106c81091cf026a0b0c1fb907d0d3a2c1411c8769201a0bb40c086dd21bd34c67f987e107ee17c42b7868f0eda0f648c74d2f82fa33ea696c2c707bd34960d388a499ff01e405e476987ee08e43b44cfb82063342451c1c906d118fe4dd88a30eca18fc67f8d248c7f0fdc20b832f03ca223c0d4901b0e8a1cfc04f8cf904721b141b18173030206144b8863f0e55228e45189ba834306848d94971825a33ea451c3f712e20fa418f88a318a608e41d3841f105a3fcc1438c69030a1da61b18369054a1c4435f87689a5708e415a4d29912e159a693c5b30a4e440a692c1350431147e8cd84cb025a147a691c5f10ed9348620882048af304bc2bc4d1f83ce0cc48014d1d8be20fd405381ec82570ccc38286c4824b04ac0924d1b848606041b44d0b822610444074cf985a606a467c827084b347d48db40a7a03e356a048c0911376024412c80a71a1534662e981fa9a0f0eb46834d17965e071c64e4d15a1da00748754d13a3ae) (ReplayFast.packedGroup 6 0x1be41b585911afa1ff284bd0f10d36021484b8d7b1242475a6c0c6510c8236026c5d17303fe3fbc415841f07ca0fa45dd831b181100961098024976f0a1c1f4901084ab1abc15b8fe3098d00960128781083610141e987f504160fe43c6817d04aa34540fd85d322ee044428380850266007c8bd863d0c961b9c5db91631b16073c8d08bb5063e191a8d0c317064649128b1ced31d4b3a945ad831f14a93a9618b832314ad2ede37c91771af21abc752839f22ea46545db841f175a458a8cac82b105a3fbc7f9918b231f182c102518b8b423e028bdc5d10f8206fc0eb83b503a6164c6b9863908ee1aac37c8e87098d073e305840b039d362e6c583230b4e29828b0c0b11c3d3e065d0828717510df6203837c9c3f10bc28284c4804b084c012431d881604be37682048197104476940258f160fe40f1901b0fea082c0be80cb07b20cc41998025025e0c744cdc6f10af10c7630782551a2a07ec2e9842f13360c7470f924506462ffc2d48c029c3f0c5c18f8bb49b172d842d48b64863b1e348bb823102220c748bb81f514ae33461918b5a863b0c740fa831717630e9c5af499b8b861614283464f880e2dba139c3ad1761011679e8f811ec2399c70f8045028609ca18ecf3d06023e02097c3f904161fd40be80cb07b20ccc3c5878d076a266c18682551a2a07ec2e9812f085e0c745d692448c8f145c28a8c56863b10bc18b831c885f35e45778506863b2ec418e8bb484ab0674668412f822204ba123c40d04a904be8bb9174804b1e2c00f8025003a04cc1868d8b0d3a0ed411f80af22c20af2065c17d0f160fe40f1901b0fea1e341ef916f01960ed40e981bf03ae091c8bd8cdb025e43ac0fd85d102c200d43278647085e1d228bdd17b0c960b3a123c78d07f21e2c0be916f076a082c0f183df0196044400e824702652ed62d38a8697632ec42d48bb4a2ef17942f185e1197944262d58b96976f0f9420f90230646102c52d4b938c1618245c985a91741091e3c5820b07f21e34123805706d60384382872b11d319b437c424787f2078c012878b22de0e7c1ef81fb0ba6177c283869b048e27ac39e88e9221245dc19185a1176d45de2d08a76a2130c845a6860b081608147f7882b083e0c948b24b4d8b422d9a53ec5a7173123a647481f5169a07d41918a5291d30c840fa832514a9091e123836b0cf201823fac20b07f2078c197841707be406c3c5873f0e8a45dc43d85ff20161fd44748d2d14f923a628581e30bfe402c1fc8417065e0f7c43d80c70f16406c2eb84d10cfe0b3c394921b11d11fd619783df018e406c0a687f507620e4c7f88081221145de20b878b0f1a45da8bdc2cf0c7635ca8bbc32f07f205f41d8916e9ae709346b9517583ea45ce7488b4f062e2d32748c31b06422d6a0fac60b08164882032ce911f02387c79e8065050607d28b7c3670e0a1f028b6c20712e2459e19891b28f83375c3e04a7d87f2078c0c5887b0bfe0b8c805836b0e52194a535c8290c3529a65348a7d064229aa5d6c323063e0c945d6516587ca458e1f48a8c8d831b041f551618f1a1ab437986530e5613446aa86bca2b71abc72e4be18b4216ac5f051478c1215ea874ca9d050e2a5a534c317063629a2865c4cb01f6419a864c5fd0efa0f2c3c4457f8afe20d2861c5fd211a1dea691c3f50fc23fcc3478d2301a2430a6c3c7171b0d12ee0bf81fa80d301a486484baa15b115c2b5509da13a432c64a509d8e2a451a706c5ff0ddd1fd670690d68137026c3fa909c802743c400986528f0f402c8564031a1d21e1a009c013006204ca8aac3cb0ef5454e1da823f015e0aca19dc70d067545461959007881e401a0f8c3ed0bd607c28a7c1df03c22b923d2c1a30f49452e1fe8cfa8aef17fc1fe80fd0aed451e3898c8ea28b0cac6c3513f87c60d3a89ec473011944e61f4876ca26b016487543c5902e0f141e4512d8a5a17721bdc2f906f544a634d90aca24b098479248038dba200a890c3ef0edd374e31c86771ba541fe1d5907e83bb0ffc0ee511d8656101c811923f06f9446e1ff83dea21b19e439850fb847a0ad287cc6ad1afd361e1f68d868a7f19e429f4d879b0e40d2878c02f005204ca86ec4170f15435639c859d0eb9434e434867ea19f43d42b450cb8e2e331a861c6bf05dd430633f878aa1771d1c89850b7832244c285ac3a1204542ae1d583a718f5428e19b8394a143098420990209cff14c40b04dfb9cfe051c0a48dfa9d433a8409e8e3e9cff39fc0a18e3ea1370ce41ef402d805a008408350938b72422e23384c4a10b17f429385b322d2164283fd011202941ee81a901f0d0541b611d80af0579419611282270569361e0b58d86a0bf01340835059866a0e5a82bc3ab083d415636c877685b30b64411504f8d5e1bfa826c1a9013d411e30086d9108541162ce91a2a0830bd41ec856286930fd41a4430781a20c1a3d2c3350ac5059e39b91bc82cb05940b387a4849f19dc127503d8222473a127c051049d40ee33882eea06f3c742eb909093231a644c8503587da17ac0b581eca05720b4811c407083d4076161901c8f93103c3e440a78e2a029a80ecd8b2041405e137878aa0271f840f6500180be41b21a4c7e11fe640041a48d5aa00f0664306837f2376080a7fcc66d0e59361e813834e917f17c41fa8d870d1d0a460178023020d)))) (q (q (ReplayFast.packedGroup 6 0xfac53d4d2595222a74689c40707d5191e192831f178a2f2c32387131f9123a637780930262223c096812703ca183c009878d0c0e1bc447487430e7a06ac67c85071fce175c2c881d7039a33ec79686f901c219dc1b44cfb8ca61cac112836899f316248b448e9883a11844478643118a1b9c37c8d7d0d621d2432883330e16454c01a8d25114705cc0b046ef911e10740f280930de2004c30786ef07ee406c45184670e861cf47f38d12914710740f283f72036223c3c686070de2190c46288971146075c1fb8207039a45bc19891131a360822451c3f70f1a223c462841d040e228c3a48d7d22c2116c66a48a386661c1445182e9039245ba451c1d3039612fc7f1836a912f141489446ef8dde119c3facd790bae1ea60d585b90b211bbe0498131111e190c3c688c50dce148637c86af14d10ba625f81db0302116a049c013012641ba148c08101063622049c4170f161d1439f832f0de2004c0f280930216437c14883f71a5a015412191d70cfe23a41b5409383ca105c3c587450e7e0cbc378809307ee34b480d91d70cfe40ec37c40938262105c3c58745065e353c3788207076233e46c48227012619647f3867f0d5a090437c82bd01c2228a049c4170026183c1d881310f161d141978cf903ca1cdc6a7878d0c0e02ec35782bd0df23f8c35f80e1098e33542cc845d22d2148404982e9062e28fc5438a89151a12c638986090f510ba68db8a99119221948a34233952a0c5c542409386460c7c6018c0101262be4604871301b639f2049c515162230041198c6480f3075c2b340258bca178c5cf40138426004c01287f5041601e4049415b8bca3542049d19b07f221ec0c5850b0a1a175c26980930212473c4bf815b1a5608e4258415b81260fe443d818b03c6056c2d991d50df20ba42bcc2e706c60f4c874415b8bfe0fe443d818b03c6440c2b38729233e225c22b86f903b6119c23582e902b606d2049c5ff07f221ec0f180591fe21bbc1e983d921d101e601280130fea1e341fc81d7076a0e7c8cd81e30bfe402c43d818b0a1614342eb84d32206159c394872100b2467c22b81090df2365423386bf05ce475c874840507d6243c19289848027078c01285ff07f221ec3fa820b0f1a053400991ab07f221ec0a681e30bfe402c0c584cb19f615dc03c841b1a3e406c2bc4079822243b403c8083200643c42cc809299f7132c89a90eb1a2a16cc7f8841b20fa0f641998d410e91004e1fc8025041621ec0a685ff03161fd40f181d70026476a55cc90106b215aa049d1630bca178c563832517d9004e1fc818b19f615dc0e981d710f605342ff81e3157246ac7f385d72206159c394872108ae131437986a70126004a8edd13523572ae428351358bae132c89a85669573141455c8144a1d31e2c4908aee9fb7145c6564025842600926b4d01b19b333641ef4d2b876a34aa287c30f1ad20ed43a0402582fa00941fc878d0a1e0ed48d5823921d135a620d907d1ad20c42287c0250a1e3f6c8e7850d23b60c7c19285a71789476e8dd8467237b169c2d58abaa37716842d38ac88a1f05f4012919b0fea0fe4534907d061e1a743a0850f03f146ae8cd83f90a16174c26981fb175a04227edc17d07f21e348d58fdb04720ed4874d21106c60a9436b91129fb700948d591cf0f1a1fd410591bd239e05f48cd917707f2142c28682590ba607ec7ed86f923aa45ec30581f50c2e3d4443f8ff3237643a41f4832523122f127edc3f90dae0ba49098fdaa3ab1a5c25786b1222e19c490851bd8f1a466c8bb91bca377475418f91baa3ab43a41928bcaa37b074c0eb825922f6182c0fa86171ea221fc7f990e91a3304f40a08e348a1f143c7e88d18a36f43a41918c03050e30227a8c30305fe3d428d5c17d004a466c3fa83f90f1a142c28685d309a607ec0848bad23560ed479151ab92fe454c53451a78ec21d7c388873706d646861e9878a975b3fc46f091130ce623a2534cbad14d1360632286390e551d9e112822b1b01009601287671acf1b746b3501d8ba6141a801c08100f2076a3cbc5a717491d9e01287f503c61e343b3841b203a400c3cb823922260ed4908476784261d9a84bcc650a2231726bdc3ad06360fac5bd4d6987b245ba3b3c20b02fa1e348bb80250222425c2028781234e16643b3850721fa175c04080790106165c87881db22f60e7c0e7860b040a3fbc415841f07d246ac8db4767a34e009484b83d51ad21e0420283d3041605f43c6917702220fe42828085028a35ec0fd900d0d7e1bcc74385d122f6182c10287ed1fde3fcc43e861922ee468437587110ece46ac54e91bb863629ea8dbc5a115a146ae18f851518c946862cc81bf03a6164c26391a0a34f425c202820b0f1a45dc01281111da6469c87e8079010643c48bd51a782221e348bb9097080a3b4c01283d5041614140a2900d22f5425e10587f5212e102c327c4090c9d458e0fa917aa1e308e421b50978f1a078c1fc87f5004a082c0be86f10f16425c28385d721fa02042e981fb21e20ccc1ec807922ee458c2cc81db0b220d441da86f31c3e46865f0831b064a49128b1c3d90416078c1fc86f10f16425c87e80790fea08c4088878d1da6458c8e3917ba2f60c7c1928b4ea2c70e7c1a883b50d7e458c8bdca570636294a8b1c3eb064a2d62878c78b07be45bc17382e303ae) (q (ReplayFast.packedGroup 6 0x534323435d8d5a40e435486f1065e0ebc230873f0d8a141c7f38cfb0bb6033433f835d0963089c15942558126057408f812301720ed4258841704aa1e2a258c6af057a0aec7f18f8920950956049815d0d5e1be435f80010172047408f81230de21e343c082551fce43ac15e82b7075e439a12ac09302ba1abc37c80e1024602e412a85990d7e000409081110c1e004c3c6860722ee119c138832f075e1b1489a81f522c612c434883170fd22dec5ba88d3050d12c65b38b6b09622d928b1cad922c30c5c56b513583ea449e5b1831716e509563578255098e13144bf8fe3075e0af27d7cfaf1f8a123471a511395ba144456f510384b2449c86e464b8a0a192a875c2250cee0b94373509b88c209c266cc65f0a0d31ce3288057021a00d41fb82e321351c2e011810c8c973a0c2e14271a2d21a6c67c8c7282bb024c13886f90c96057c35f8001023a047c09181210de2004c3c6860f029a053c0ae85071fce175c66c86e707ee158412c870b03ae07042e187670b2e1cf43a191d699b3190433b867321a200d4198817302c206fc1b4470b81261e3400981210246047c08e82710c9605340a7815d0a0e175c7f386f90d7e000408886f10dce0fdc2b090eb0c8a1924350872b0f020b9417583d90e150b961fb82e504863362875c3f702be1afc000878d22ee21641ea84050f020bac2c7822523ae33ac388835919d22e4c6ed81cf040a1fb47f98d511af735ec5f04ddb8f2e368617483ea99d307d4174804490b30fdc3c5901b2072475c199892105ca1c2e42c8cf48ac3105c80d881082bb183c37c815f0d7e000408886070de214148b486470f160f4c1e583d5080a33a40ae415f8cea114a0aec6bf02ba11dc297815f0c8219dc2b0415f9b42089432682eb0dcd05768bb864508e214cc0ae815f03b60e7c38583eb22122f840e78d7b8636425a385d17703ea35ec3854da188ee14b48eb872b1baa0e7c8b988a519ab182c097464b812609c4009860f0c9522d633a88b48e170fac5ac464b8df2048c3c68607029e192c7f38cd5098a3f8c33a81cd03ae1b9c1b483f72425192e37c86bf00021e3428286b308ce45a4385878b07a60f2c1ea8ce9098e19d422d8da100421b9c325853299d307340eb8dda84e3024c009878d0de609c467450e187a60f2c1b550d3809e33ba824c1a50b2d402e415882d1fde3fcc102918a853f378414f810c99d3397408e811f02460484088860f0c0e1bc40a6814f0016402c28385d719d2190433890d1006a0cc40b98f2d037e0582674d1770d6219146be872b07a60f2c1ea840505e233a41cf81bf03ae1644824500b8d2e22c48b486b10a5e19043388561a1a200d2138c6f301261e3400986a70d56158413842e9875a0e9c5a842718a0e175c7f38123023e0474090811122ee1bc40a6814f21a60bbc138859922e909c628385d71fce09c48bb86f1097e116c01080230ca6402c87081b505d20e7c8ba88a522e6102c8ca841ea1c31cf4882500b882e0ec480550d3a2ee08947f18653097e0ccc2cc81cd0382058401a824322e9428e20b900b8e7e428a2b0c4670a0a024c091811f0d4e09c435586f30242044430780130f1a181c8bb86f1029a002c8b4900b05de1c2c3c583d307960f5420286e922ea4654452841f073e0d8c1b287670e0e1582385c7810e1610bc29983b103463622868c18100c1402e307860722ee089480588050042016c29983330e0e1c2c3c583cb080a0d9c1cf9049a2ea4654452841ea0170fdc17883d5058e44a43c55003856e0ebc455499f933e1d02452c3e707ca0fa4584405180fe014405e40938126183c009878d2336181c4528218933f353c32c47eb8c161fac10148a58a16134c2ed850d083a223c4cf8ccb013e1a6c0d4858d0e9219441998705114a45bc1b4824319ae0f3c8248a689aab014467f4d41865e4342695c8c52071349610381da8517145c2888a7284fb09f4145827f052e3852145ce0f05163c1a13ecf2f1c8209f47a6489787ee016402e82f28127004c049906e88c3353c20b84770e8a1e2a1cdc3d9079e0daa049c0930996141c3c6888f0d360e6c233873d08c244cc36e85210e5636b4358452187ee091433682ed053e0f6442c44618026107404984cb0a0e223c1cd81311a9e118439e84670d36049c378852122a60ed408288770df2419492348778de61ab441f84fc8a4304c4534439b8126132c283888f0d3610740f280850de211dc474839b07ee1b7480d86ef21a604043a490e912e20ccc38282e302e60daa1cdc0930996141c042888f0d3611dc098841d03ca1bc4009878d112e11843a4870b0a421bcc04c8a6910ee0e6c0eb82ba9a03074c1b4489791d2223c34d873f0762225a474c6d51a01225e197872b1bca1bbc923822705a51bbe37c84fd0d5e467a049c013012641ba323c0850d36002c67c8476801b00348b440938c1e004c3c686070de2079420e888f11d20fdc80d80930e861cf467c91d71fce1be432986710cda438417782ed00aa3552049c41d03ca23a41fb901b0dde024c098812d024e223c30780130f1a181c3788643118a225c28385d7083a07941fb901b111e1e34103864702561be40708d1b006a228e19888a2825723146be874902561ac2323c8c5073e0ed483b86f90d7e038430785c30c8e46ec1928be08c8f191c692831b0812) (ReplayFast.packedGroup 6 0x17ec2c2873d030a349455c83530aba0d543de916c86ab008c228865314d21b2c44b4353830a27ec0f2856b0e520d4c1aa82552036042c86881a6886f04b4378888f083a35f435886410e5219bc21b85070bae174c2b6818d1b9510de83987b88127024c022442f830a159a139c3f70ac109561fb88f8812704b409891030de2223c20e8207030a024c05881d322da36243288649085e141444c40938b7e061410386f1111e076c1d88093098e387c223865122d9024e35380650a0e22642eb85d30e4215a2032c467233e1ff42b540558f9e150a022c093008a466c08f84cb23c2141c02a812b029a053c0329153076a21dc15d4065812601148cd814d023e132c283805508c247843c6801302ba048408886f1053e1afc36e86d500ca45d42cc8255114a10dc23b92470a5a1cf4675878b0b261c4420281911bb607fc3f68fef1fe620ac852841f04e60c5c1908bca886f191434d872b0f160f4c1e58dd480cb1b74265850702ba466c08886f1073e06fc0eb917504aa22940328471248e14b439e859280cb11dc5c9869b0f161014032429f8a3a1be2032d00b083d015604980450996141c234878d002605748cd811d023e4784378814d029e23a437786f30d9201541da82bd0576419411f897f006a194c1978173034639fa02ad19b0996141c0a686ef0d921b7408f800b11d2053c234812102224784378869f00aa01948ba8599098e1ec491d8e8704e21e2c1e983cb1bb20d920aec5e50bce17845a240658dba132c283919b0396075c26387b124763a1c138878b07a60f2c1b587071ae50156197841707620e5439f8d89036e33ea022c09300261e34022815d00ca142c269850d0de202d40a980cd044e022c02a84610256106c90683cf0a1d096625e8f7884ab16ac2d38a008113105c23083b101123622032c09302ba011428584d309a2176c2eb850d0de21e34032807f04b21be4054825507ee01fc3c681d3037a072421b87670f1600d41e9816084ab1b9c32086770ce6095212cc07f0d2e1ac432086710cda09568698d0080cb01140ae80930a1a267c18784490a16134c26885db0bae1bc409a80130f1a054c12c86f90d7e0c9c14f83f70ac210dc3c583d3080a01940e681d706c501961fb830f22ee0194257828d06c606dc12a44af873e12bc1f5831b0b563172257c1bf04ab164c5f0406584fa0fdc168830f04aa0194174860b03ea185c7a8887f15d6348c5e54255873e072c0df83eb06d6164c5f98bdf0e22095486a8bf6886f1b5c3c687810d36216214fc6f90d7e03448bb86e7021a19cc6f0839f114a45cc305840b083e0fac41688310fc220a40f78619166e144459f425981a245dc35186f30d2e1ac4338866d0a420a7c086839f03ae06fc00e88b124461cdc12c88a522e6102c20f882d0fc207bc2d585a7166509668ba8f510ebe230441486170c163a445a7415d8126011428584d10f1a057405c86af02a61be445a84c703ae1e9c67886e682bb05743c583cb07a6024c05b80450a1a054c12c84af039a075c6e786f884b3024c05b804502a6096437c88b5098d096604980b7008a054c0ae878b082e10141ea83cb07a61434235907d2206223c233850b09a6175c3c686f1026a004c35186f304b216842d38c6706362fba1aec3e707d216845a44259a2ee095412c82d105da090c112803500aa05840c881bf0fd60ba40324259821a015c0c08bad073e469a12ac8bb11823fcc41486170c1618247c0415d8f02024c05b80450a1a11ac28584d309a2176c37880130f1a054c107815d095e07340eb86f901c243ac1b4415d81a21cdc286846708d6365428584d309a2176c8bb86f102ba3c8c12c8749118a1944199870518e601541b4836b073e0f841fb86e70df21a8c12a85a10b4e2d045d08c331972102c2c34255a2ea3d443af88bb11821f8441481ef0c2e182c56c415d876205740db8055044e36220aec32f0e7e45bc67d83f70d5628f4086405580aa33ba095c46112fd03368a990f10219011612a815d0126047408f860f00261e3430386f1019a1e2c1e983cb07ae01142e1864b076a34e428387670bae412401a40458126053c066878b082e10141e582550126057408e811f0246048408886f100261e34307812b0a0e3f9c2eb858f008a1bcc1da8dd3057a08e43734045a2ee1be48ad86a90d5a412c1da8767238e0acc329823f19d60434388804514fa2e4c4528627039e081428887ed1fe62d343b58c2882570f5c08f81230c0e45a44bf812b0de60ed415d412b87aa0f2c37c86e90d521ab4458852d0ca60ed43b340cd84aa024c0ae811f02461bc43078781019a170c05a83b51a9e16143a1873d11563f9c15d82b30d5a4312066c78104aa024c0ae811d023e048c30780130f1a181c37880cd0d7e1bcc000909b1fce43ac0a79003057903360a786f90d5a1aa48ad811f0246183c30386f106ba22ac3238fe7019a1cf43298225086d033628385db0246047c455811d02421bc43a48333076a0acc639812b0bb604448bb80cd07c201145c98a7d0c4e102c0e782050a221fb47f98b4d0b4e30925a6c875062e425a313cb9322ee462c5a688d10f5a20a431391130c3129f65c9917714fa102c0e782050fda3fcc7c483171846167c6164f89a12e0a1c62f404583ea011489391631762037c18b8e711bea39dc2498b708c8f))) (q (ReplayFast.packedGroup 6 0x1be4223802b040200d41da92490576068c4bf402b8d7e000411c827312fe45c2006c065008a004c3c6824d00e2132c283808504e20a34006802b20f900362658507010a17ec0a2812b20a21524006428d8de2132c28386af212223a489986f9033a1afc364841b20fa3bfc00084ae84e3132c28380850bf60794447851f051a09c4839909122660ebc6f24071849a0754217824d00ca0114009860f04321bc40f2888f0262049c1da85b313f610dc4b8915319ae0d5c6ae86590d3a1ca47f38070886f08942584357876a0d5c2ab8cd6885f01142df824c85cf0b9c15b424d80ca0114009824c86af0634193c23f00c10b9e1ab82ba85cb115c0118652849b1bc43078219040e079420e8131030a4924057916d04561944320864904aa05e60bc88eb062e23920bcc323063e2622049c0bb249102262d58cb480cb024c03280450f1a05e42df850d0a16175c2e9824d0df2267c26885db2336075c0e681d50b6602240a98309064e15b439486e707ee15e2126c697233e445c0c2856c82f3024c032850b0bb6174c2eb850d008a05e412686f9030a143c2b3830902a5093634b84370d6105e63c680450126019428584d309a2174c2eb850d23361bc46ca846b02f21be492186e7049a142c2ed850d1b2a175c2e9846702f21be4268919b24861b9c378827323a20fdc35f80b7030a054c2b482e70e4243a46c783d3080a0d8c1cf83eb130a0a7e18d89cc82f3467c21740658126047408f86f1008a05e414f86f90d7e000403284cb0bf6010c28385dd08ee0764295864901eb03d401a406580261e342648093053e1be435f800102f201942cc8123097a047408f812102221bc4022814d03ae07342d9917507ee14846bb822505ca09343c086a08a43141423b828d0d3646841b3435d865e0d6620b8392853f05e403280930246048402280130f1a1bcc14f84cb1b82467c283429f89921664088814d03ae073479690770f160f2c1ea82f122e909f6198908e82f301142df806480e30cbc20b878b0e7e19fc12a870a80cb1e34009809300e2141c265804500ca175c2e985db1fce05e409184bd02421bc437c92430dce09cc0a786f90d7e0d841fb878d099204440a682eb030a0f641b1839f037e469413e8359053e193a1acc29f06b109f613e81f516a2344c5ac407181260534049814f012605e437c878d00260114032811f0de2047435f800103b201c436b86cb07ee06141ae82eb07b20f54114836b0f161c846a6435d808a004c0498121030a1e340328179023e118437c86f1023a1afc00081d900e2132409184bd022208941ab82e51202093467484050ad611c438883590c1608143f68fef1fe621f48528d7b0c310d666d0910883b317ec021905122d211dc226852b229901c635f80010a0a048c08e811f02420444378807108ee418c0a781d88403190432686e683b301c423b852709920614100831d06b20da4394855d0dce01840ec4359873e22948b9840b19a90c7619887a0840306141ab866703b615ac0c8838d0e221e2c20291730c16152c10240718c7201c20bcc0650126048c08e811f02421bc402280130f1a1bcc0bc85070bae174c265843706c21ac46be869507a60f2c1ea858f05da13241b08111030a45d41b1839f053e45ca0bcc697233e1ac432087290ad606340bc40658126019410080b709890806049814f0d4e011404980650a0e10dc379878d0026132c26485d30bae3f9c09184bd023e048408886f1029a06142b487110e42194c11282ef22ea0c741008590863b132c18e83590e92076c3c5839f080a148218ec22b0992105c1d883930403064410040658126053c032424d844a0d7439091d680cb11a42828093023a047c378804500ca131c21f8445088e1be435f80010a9e0c743c6814d0a9a1b9c126864d06d200d40df91668a9b0fdc6ac835d8d7e000411282e523ae0f4c3c090da863b15742a6916880cb011404986f300261e34032429f8c160d7418e40658d56467c23484670246047c09081110de2053414f800b030a13242b587110e4201940ed819106b20cbc20b8255040345cc30582010a971fb47f9840b1b1635441d68bcb062e2eea1acc749036a1e2c01983d51b1901968cf81850ad613242348467073e0ec41ac806505de1e2c20291750a4345cc8c78fef10560d7420f40938026183c04982188a3b014c22b436192020d821abc3571571143e694856889d70e9c1f544c98bca179c2f18b3e897b020c88144af8dce17ec89443618ace0d842b2417982f200d2224c4c7087e111437344378ba6175c394866f0ac90d4e00f801d02650a362aa854a8127223c20e80450126142c2868ccb013e175c2e9828b8d3607042c681a90ad21c843a44093808a024c1458d5519fe06340e9804d02620a341fb8a68851b0d8c1ec82eb14d10a2e3c68013008a024c1a9850709963f9c21b812d0262440c378888f083a079410389fb030a0a34480844907ee406c0d3805905d60f641b181d7051616ac1aac355064a0c6c549428b84fa0d541458fae8893485c33a86f8851b06144fd85070996174c2eb84c91fce1bc42b685670e221ca4390859903ae16cc6c487490c92069c90b8243051a434406886f90d7e0d54145861b10fe214c7f990a517da178c275435594e20c7c5e04353825a04c4378888f083a079434d909b08ee) (q (ReplayFast.packedGroup 6 0x3664804876a9cf70fec3bd46478e2a0eac38e45198bd605ac32343838162029401a4011890a146485c8010865b0b0c1c1902082b305641b8832d0fae067a738c5e10c2d389e46488d11fde1eb410283759b320dd43474e218d1e1c0406886bf0d11387e268850a9c3b35043a446f180b2192c22d86790efd095637882548c4f1bc431340458de201123b4c6f10ed135a63788d689c371bc486141778de205da70cc6f12181378e3788de2834f1bc40d342098de208224b8c6f112e10496378812493d71bc44f5467f8de219fa70bc6f123b129763788a5c90231bc44084e158de2475a314c6f10c51060e37881829c231bc49194e0f8de2491a6f6c6f1246137a637891c891571bc44554de58de243626f0c6f12119376e37890808ca71bc432940358de200d26ecc05300fe12b423b90af0086115a343c05308a909d634382749bab1cbc87a85669ba71bc421b90f89b9f1a641548d6a979b0e9c5e6469f88160f9c2f3869f03dd159629385af0ac903d60fd85670ad2016433c84f108ad03c61ec83cf06c503a637880e901e9039637880f101c9372e325910d0efd00e63788039001537066e08dcb1cee13847384dcb89ca139c7cb4dc19f8e3a042718fa29b1f169c0fa4d8d82fa472a6c5c3e7106536161f1925881ef03dc1754d7f906a16848cb4d7b82460c3a6bbc1111da535ce0a6800a9abb04446acc0d102a535361f882df03dd34a60e0809e9a43185442ac855110534661d587150e6e1c7268bd089083d344e00687889a031e348e94cfb816a43c2678c6d923c533be6c2839299d30ffc36d877890c70ffc8cc4647a06a218c2a3447f88fe191c7104cdf82fe452a66bcfff24b133568d88760999710040fd4ca787f60d9a23fc47f091a12647ae4c7386560e8c39c9006854b0a943624c238bee2fde3c7862485030a047a34bef94d623423e6c04b0f992eee5dd8d988f4f1e9c3484bed8fca0a725f0c22104460f223f2c0db0fc92f2e1fa87e11fe61f6c3474bc189c6138411b4bbba03e1c025d6c71102c634725d0c6bf0cc7034411b409b8cc6026a5c9c72711792d46339877121ed221634d8884969f024453c4a7187ea4044380442b885644a2443c679147920ce1d390228ff7132c82e47cd8cd229c211ac157008e05b43e687a310661fec443823481370b74147809a969b017402981da96670d141a38ed4957300147bd834b1d7129f62eb85d30ac929c6854843c947b17cc2d78ff491bb35443a5841e917b0cbc1d8915c8e3b22f46a845558b56186a2a5c6d90f1a1dda0ecc1d90faa152a0ecc5550a96076434b86d90df107662f385e11496236446e85550a96177c36c90e508960764477871d0c4d076626581d90a151b3636691428e471b7c391877e94030f8c82b49fb8c12168430b499f87da07b241cc5ff107121e61d988788f4b0ecc3d248f9876a335a0d0c175034123a62f28cde918304a478148b587ba000435f83d105e122ae91e91148c5318143144899882648b23dcc3e70f71124671384911c81225e1b2855306c521ee1f9876a90ef1ca46f04859829a13f23ffc027003a04323dec5a715c11ee66d881ee863b05cc18e47b18cf2116a065c11301951e9e80f88748f4315bc34783d91fd91c2e20590a68ddf196428646d582263482364c13d027205046f946a18292051c6f4469f8c161f7c3f08fef10fe19de10281410c31193e2b485670e52193602c84568c9713dc45a42cd859a1af22edcd190bb60524701447f9c3211fc70d46479ec612047b846278ca60b1c6c745db9a323a6a2e1c63908ed161e2eb85d30ad115e61e983cb06c912be11284ae8ac318143bf45558bca179c528454d87f221ea13ec52b04f9152e2f385e31491148624c8f968a1f07943ff44f987e2161a258c3e703dd12be11482ec88d7178c2f08c5e889319f427e442f8d7e000218ec52f063910b651f831714810d8618f8c0086af0c8c173c31f15f10b962d58b0e853321d458c428d8bc61784560428b8d621a5c80e428385ba0b6c73d42738a2e14542d38ca684e314c43e0424d82be1be2100ce35028639da0ecc6010056371c27f412b8cde20fa066c5e70bc6178459c40b98b42169c5d040659bda051c70e404587f648c43bf403f853200fc142829b1c2100fe14c8e1705023882015c60109f1004e0098e1504f2383a009c28f05063c1a006c013008a0194006803f016a142c26984d10a1a10b48cd815300560ed413880cd086e02e2015c50b09a21434216878d0d5e16fc37c84c70892474401540b9830a10b404586590256149c18e841b1a2d01c60c887ea807f004c00680450c1e142c28685d70ba6086420e888f19960a2c04f400d80ca01140068123023e047437880710996141c05c8201029600fc0ec42018996141c05c812b0de20ed40c29153086e093410080348173132c28385fb0de202e435784690df21afc00085dd0a52491c1128227056d01c6006814f008a019400680710b7e1bc408e811f02460ed42d98437049a141c7f385d704e200d40e0827c84e30ed421b823f19ae0af439487211afd093609588b1057501c6006811d023e048c0a7878d008a019403886f1076a061412685071fce175c2e983610ad2159c15e87290e421aa4172424d876a10dc0c2812b22a60b9c01a88b1040314ac18e40718de202e435784c7098a) (ReplayFast.packedGroup 6 0x28f21cec93f082a244c1ce89350362241c49188d91272089c11590f3123a0c7c27a4907844e08ac11283b11b120f2c3b348d98bca156e1f483ab19ae20d220ac22704560b4c1d9820f122e0c9446c439d927e089c115855b12260b4c10881a9082a0ec449c839d124617942d08d188ab724fc2ad83b112463c5c46f8939073e102c1f4899d24b216f44168ff30ed617b4844892c91bf17940ad88c3a05e27ea2adc35903221834205893f07d2156c49183ab0dd9156e49f86410ca208942ad89310e5617a429182870e2616741b488cf02c6477a2adc22b044a06141b183cb07ee246418b8eff123913d610b88d8820b13d41098104886f370c20f4105820a10dc32086510ab60ed439647cb83ca250a2adc43707661f2c2ad84f5020a10dc32487fd11be0ed446148e5833236a2461c3e7006600a40da8a17073e089c11281d703a6085c15b86a311ca25944a889610b421ce446148e591f628b447289f691f70f9c4d148e58e7206646398efb0b42278a46fc913124e24d41da8c7312451f2e27a8105086e190411380230052194411283b5037e075c0e581d30e620adc2fe85270ace46948b580431ae6466a2adc20f09eb10dc1da855b20ee041421b84f511e219040118651005e0ecc0e5820b11ea1cb439888df0802181463981fb120e010c08444f58ab604143888437073e19041138651044a23641d981d703a623d439682b70d461abc47d84f5121616ac66a8d8a89eb101c3c98429214e23fa082c55b020a13d41078211121513d621b83b5020a156c21b839f132e083c0eb81cb0416239446c81d911e223d4203832b1b1613e46c3883111fe240c41481d113f6149c48341b3882a089c11581b309e904162ad8437073e089c11283b3076a075c0e581d3020a0ada2a5c6010a95041650b8105131e1f2c33284010c0a1bcc3bf47cb942e256410c8a05124625344f189d10c16107c3768831033220a43e58a1313b5281650b8a05124e25444fb85e7083e20b441887e1105240d44fd87cb13e128161958a05122625946c385e712ba107c2fe85691062149c41489fb12c128161958c73140a24e449a860b083e20c44148a13126217f47fa4a138b4e39c2502cd870f9628944d1c60b0bce107c3dc882b01a23fbc102811102a51f2e2fe85690a4e28b44d1860b0bce107c27c8831142620a43e586170b5628124c7c215042e23c447a88df11b20cac6398d87120e28f44814105931e085410b8104931f25644c7841f042620b4478890b121e3fcc8ff4a178816101c4a8498f92b2107c4168ff3142e263c48c90151359285e20f8831105220b43f08a17146a24fc4f385e713f613e481a8a31143a35845144a17883e20b47f98a17124647fc49c4a17883e20b43f085f11a9a29c2082c023044a00bc47288f5020a23644879073080e397c53845af8b5e1892504c5e50c2d269e0b18a3c933b24c45db893e92b30f8c1f2898e92ab3aac77c834b1db1156e21b83b50ab5250e20e901a8ab7250c1138225086e265c0e982b70396075c0df839f133a1a8c4aa855b064624622adc9591b1620b441787e10f56156c50485270646269c51e85930e221cdc3ad4a09864626822add0350ab6263a4aac135004600bc082906512b2362c4aa882b105a20bc7f787e10f5628244d1855b1441282639c87c90ebe16745128995842225724acc323132925562038d8b1e0620ac4178fef0f56255419189a292ab1ce43e4875b0ebe1c442d18955142e1f2c5044955842225647b18954a0cb249c4918939126a31cc81f499d928610dc4cb813520ee0e7c1918995131e24642038d8b0656179c78188311b0e267441489a113f6010c4d14943886e265c1cf8227045208541058323132a250c4c789a7080e182c1f1841f063e20ac4c48fef040a044420d830a932f0ecc21bc22b20ca10dc82e81bd0176265c2b18178932f06f40ea86a3044e265c47a88e511f6101c1d383e52152242c2d58f3d1dce0de484d50a991ea0e9c20381d5042a2364853908911fd429e27c88e4a1131e44214499783aa0c8c4cb8995080e0e9c85389a7042a422448c8f03133a10a43798688a14f16ac28b8f74a14b106c77f4ccb8c0a332a84dd09b083d230e3af88c30f5e20cc92c8950a13746c43af4eed83323bb284bcf1905ba3e1a745c30306023a2a847c7151299275e38a89d6a11b16ec312476786c606143b34e5f85be397a844c023005e05440824e5f85ba397a840d08113ce1c5c51450818e2a1c4c4ed4f178e2a24fa16dcf1705b639a283bc023005200bc0f18105001541ce487871511e1417605a8436a0930e84815cd23205538863f08ff31c4140fe1088215122525661088958a01708444a64359844e08ac1ac5009931e1c544d650038e8e41f27fdc3a122a13fb6363878907960f543be85d30d793f1e33f87d29ca31d0c3c1484787424512364c727108d1a8636486a11c02050c7284fa381222af2092c3111dfe0492083c027003a041a7c4c4670e693e060cc83a30e72103c7fd4da98b3a36a2376c6ed04053d8e2f9843f207e16ec2eb85669ea3061451e4f07865e0ec41b34f038bde036c3dc4e918ec617a43cf46cd85961b32743c66d20713a063048e708dab1d0c39e86528313182c36a4129880218140c492248207181437281031085033e16180eb0252033a73fc7e11fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67a1c2c387070a0582471cae70d062b8246bc1e71bd222d2434d00109f9200e1d58032868f0f8c1a342fd88260bf228fc1e50a3d1b262d986c88ecf103c4724723836242ea2d7c5f30b5d1c3e2f9908c8ca31e347f645658be61592324c3fb172519063008722895f19b487b43e187aa27aa1a7c6d110d10d1e1d0911c83370fe40cd42fd9dfe378a17cc4171c3109561da8d388457010c88781e903ce11cc0748035089a427a114c3370e1d089e29385b11b4908960c88da4836710040bcc78d1a6d03de16188028067345c30b402f8f1e1e22014c0fb0545008e7458ea705fe3d62009d0a511ae08a41128023095e0bbc3f383e107fe0ff400980d1069e05e4014831f08120c6c01980fb12320e7c01781df01a2089c11287630d1e1f7c3f488d31ab60d041a3882305f20bec0a68e8480670d3c48785f107561ee2014c34f139a17c434787e911a620d2011d0a511ae00a41e584050452089417580d10d7e1b6c36e8023006627344df83e90bda1db446987af083e0e7c1d58767136500ce18f890f11fe0fa42f6876d11a61ebc20f839f07561d9c47840238452089407b8023069e20f411b839f139a0c6c017d05d130900a635f8229044a1b6c36e822b01ee0d3c0bc8029139a272411b80d105d60fdc009820f11b2251a014c6db044a08a407b834f08120c6c014898520ba0e7c10781b28053102436d834f07ce077c35f8227044a1d8c3808a71119223441cf87ad12263664009833f068a208c17c82fd1e15008e112822901ee05e40118029006600bc50e89bf1436102418d83eb13020e7c82e422b845626fc18f88fe845700043248641044e08a4328822b044a0f7c12a83fd00260d3c475831f08120c6c4878a7111c6240c1cf8cef11e923ae4e688eb1247036c11b485b873e216a0d9c3e7044a08a407b841f105a348c0d9898512d202d44d1491d88360f7a48cc023005200cc01787b9107a179c50d490387ce412207bc3fd01ed235e082896d063642944c4483d8bde1ee2399c3a1065644fa2acc3ff1b690d6608981ce80f3072c03c42d387da071a10dc3e70bde07b20d9c179146901c62cf843a8027279c1a78013125a27442038922802705e44f1807104360ecc4ba81b3044e08944ef85a103ae074c009421b80e2089c11582d280e30d3c2ac853502f2278c4f3821b0bce423c2058733073e1d5c03883588e6705e44f1834f0ab214d44f3821b211e102c491421b8bce235c1f3821b1a3a056c46488d111a63fbc41487af13f620cc4ef89d103662534205860b040a187403681571c4d15660bc834f07ce42042ac89e313ce276c2f3815b11a2234c41487af13f6284c41989df0c1627440d9894c8ab300cc011818f02f20d3c399855914691cce84086410ca21ccc1d5883d0756179c1f38a29202a236421b88d112ba101c41489f113f606cc510483d82d6169c75f81d71d9d156683d8a24882b1c444d3429fa3ee18920bcc91d069e05e41cf841507620ed448c85591ea21c441f38437053d156648e8179069e10541d88919073e0f9c32086510e56240c51485f1083e20b43f08ff303da058c41e89a106461562481c6410ca21cac48e8179069e10541d88919073e0f9c2f5841f105a1f840f68163107a249c4d683231205249e1a7891d02f210541cf83b112322eda2acc2170ab124661088a16853f2614904829e882b0e7c32086510e5a105484083e7123228a421b840b132924661f3891913ce40d46c387e1077e3f7a48cc3e7086e41ec205900a82f305e448e8919069d248e2f883e7044a107c21b8a710f7220b416f8d232011246649185f1123216dc1f3822b21121c0c49684370f72249c06d89d6925b0eac1d389d0924f0f9c21b821720e5248e32086510e5a279c1d589190b6e0f9c20f882d0fc240d45148a3d02c6267c2f7908914392466904891882f305e43b3491d8f221924328878324021e2248cc40b081208444a3491387ee244a41ec22b044a20f248bc5bd211105e61e583f7042e3bfc0bc491384560894485c365175a0d8a481c217121d217e0b190128ed729c416f87b88ecf08ac11287668ab3243c8c3890289eb1e44087443987420e761f4885f0ed50d3e1ce8927080e0e9c4ce8439127e0e7449383e9044a0d3c0fe903f106624e441685e51fe6056c41a87111a1a248a1a7c559073a249c1d3893f07d21904328891309ea1cb44918f170656236449c8a3d02c60d3c40b87cb905a20ca27ac55908720e74493893f045608940c2836906c61c441e884f51272149c49f890b0bda1fec496455988720e7449383a70c9200a40198651126a1d2439c8559036a3bb44894559873a19243288749111d10e649f839d124e0fa421c8935106620ac4168fef1fe61f2448987cb0ab2248c78b815b20c915661da83f70ab2245a38ec5e90e26167438e490b874e24fc20383e9106626744168a3d1fe6344221cc93f073a10e449c85e51216249c1158225076a245c27a87110e2624c40c2836b07ee1566190891889eb0fa4483815a887324fc3248641044e194411285b70ab217a42f684f5126224b439681850a4e3c741da9117122e010c0e984388ab30e7448583b5122e0c8418d8919123a1e442ac490b873a249c49f83e9124620d4483c8d30f5e20ca1cec22704520e741d9891706362474209830c89eb17a449884158396) (ReplayFast.packedGroup 6 0x27b4105896703c2281451382e313a928162fc8cdf13ef0c8c4d449ed8bf218344c242e38ec6108421384250bd21c6417149858416259a3e8c7d10c2d246e105895e80ab182421084270bc2284c4c283bb10fe1d2c02a48e78e2201521e0c3e307ca2494473891a8777109c2128617078221f41de83bb1029230e2f288c310691bc637887fa93d7108421384251b5e36ac42b43c1884e109401983c10786215a378c52b12c9018e20086050de2332c02e806308b619d42b049d58122279225bc4b709723eda2e1c07f0b8642ba4ccc0d11a4213a24c2c4270846451c8198e8091d7083448648b3884e108c51447e5884210945f647bb899a194a38dcd990be242f220acff30fc2366420a8d5a8bf31eec2fc871b13fe17d43f285990c4616f42138a03144a1b64841877723c60fec388892b0a3227523f2c7bb0e3617e484489fe8e371c6c3f285990c4622cc10885bd12be2674880896b1292077418b894491671c6c2fc89848fcb1c6c2fc87e5085226123f2c71b0bf2261438d8a050e3622cc10887bb12be16a44ce87e512d522ce475878f116523ae108871b13d522ce31087bb0f461c6c4fb8e21105a0c7c6c5821112a6252483e919b0faa1d14905471b8bf21c6c459899911d6283a459c5f90e3616a44ce8a1f0bee1e4c31288b30b6e2852459c76723a627ba38dc791085216f43dd871b03fa04d4281c4cb0bea44048cd814506a6414c281883e8f47132c831852703d2079c3d181af08e646923d1c183006a11342b3471b842e245c48285a90f761f9451040958c6a006400780070c5605c482d87a30f6a22cc04a871b075a1d824ccc5f90b7a283a473c72711dd08ae021822b023e35ca3f2c4cb0bea1b643c9904700561ddc02c888a8bf3239c26b87bb0f2244045188d57021e0e0451c8c230c4a16bc2fc821706a6266422a8a2d0fca280c4f189ec8fcb28d43f285a9120928d62d48932945b10845108a2d1f2e144c4954a3191ce1eec4dcc7910f060e04312901d0d36482a4ccca0d12221f944a048ed8842109c34187192165239e51891af0eca188c8808a35042e26643f288ed062e239a4ccc7bb13320c5c4dc4a398812102c4a44a35842a188c880891f146246bc18b891a946308542cc85bd146224cc4ce8940946316f42cc87bb042e28b651087e5144928a64c48ff68fcb144c3f24a25941a26745014a21920a26744884a1d8daa1e0a50dc45508a600742e149998f7628348d78998942f078421384250bda480c4df4a058422085c470402f87ae00ba4dac41b005d1eee2e087bb136a0844611896a93ef08444b549f18e2e14623ddc5c10f752616108895a8f77261410887ba930b23ac4c289b50422279e4af828720f6234c4a787af1b16254c381c32f07621c0a4c2c9b50422258c4f388eb8be623aa3ddc9b513d5198e21f89850e221eec53e86bf0cc642424f5c2151229279e4af859d1339278e1d38bb693bf119c5a947a988ce1ea24edc71321651f9621084251a6617bc3f249b5936a17dc2e08bf6937f0fa492c49b5937e26d43c8840b0ec617040f08427084a276c3cf87ed040a04441c049db8bbe18924dac60d042e102c3c889b493af0c7c4e349b593ae2edc1d39101136a0c7c4848d4f11ed26d64e38d571369275e3879101120a274618f89c4939b1b542b48679247127261f4876303c2109c21288151056232492c87571aa126fe10b8215122225041f3840b0f22170431284292202174450f89cf038e044c3ef8fef1a1607fc1128a32935b149c210842308ce26b24d9c0b703b526b66d98f910b1e177422284d10da9269e23389369343119c7dd499d8842109c4cdc7130bd242cc143486b884e108c0cc857d10d61fc43e4438b8e72103c0cc838a91bb1cdc3c5482587d2102c46e42e3a30a209211ec23d0d5a0af20c5c54d03160fe476b82e306c5265e1718108932b024456948e39f561c9c66746cd85860f3419a82ed2032015c01a46419fb6330a23ac8e315b504a626584010c8204a40f185fd0bba23fc366852b0ca625a4799873508ea00d24c7c32f194d262621284270f3d24c620988a88a5310fc2df85fb02fe20e44988bd50a5614a44a680ed070628e24c2c5fb1a3a356c0b188d11ae22f524c0c085116125d636d86fa92e73e8c64148d78ce61adc32940138026235a115c013045525c60098fc68707004c1c146d580261b52072c01301c903a600980e8910b004c44246278026189a022c01300891e1e009878692db004c70d4177802605da215c01308550be600982f8834f004c0d34209802608224b4c0131335259600989708cff004c33f49618026385a4aec0131a852046009881092b3004c70a4629802618a20c1c013030525460098e10929b004c7074947802637b24a1c0131bd124fe0098de0926b004c6ed46538026194a01ac013006924c644f85d71e3904163009054802704141908012827f14f4023813e820b24d44988104927300340874935926225b418b90a512e524c61688012925b0f5c3c445558a2e1552493c3f71a812466863815a854308f4150491380b615aa487c1c7245630c23cac15700da1e523cec06d01821e7202fc05f095622c48b580430cf904fe0ab813e91ff14a43fd48f583c6149c8ac8e0c8ac310042b048f18cda19ac3bb45bb8be61ac42dd88eb8f221892472c15706ee)) (q (ReplayFast.packedGroup 6 0x182c0f1886700c6214c2eb879f230621c23cfc421084e108c2128d931b2e1e7c3f6820502222332449c66d0cd61582429c85310e31e343c148538c96078c30285dd09a210043a1885290ab11cc2c848538f1a24d2326c5a7145513a62658d788633165c087864d10a205fc66580d10416084c2d0890912c6182c2748a152296269418c8129138d13a621084250bc6145427488550c3121462d08a328c9b16643268e0d088e21440d781a5006a383469386790a4e05fc2ff81e30bba032426a81fb0daa1f461e5878a8c9b16ac7068d270cf205fc5068ccb0fa21932428c5271b491ece38a839c8b2f043c2cb860b0bca27222cbc597041617943d988378b42258a3d9cd270e461c444a986c7874e0e722cbc20b042618542cb860b0ec617940f089890fda1094213881510fa19de30585e5081619da325c5a10b4e288a30ac5a712bd165e2d389048aa717fc293861480bb01742a991c30ac10f060488850841b192c2b04189a2d2165a087c3c1031217e4106810f0d8e28da3afc5f9073e0e9c1d589f90f662792363c5f91a921e3488089a9062e272a0b6c78d23c61b1c3698a1c821f043c0c483c1041a05b43af88370366219a41bc3c1021e05b40c4820d0ebe1e348f186650d8e394449f47d191ea05fc665475f8bc2178c0f18a1f008628aa0b6c10f03120f04106816d0e760eec30588e68e770e7c1d383ab13fa1ecc4f4462b8836344a30ac5b10ad105b608783c10c2a05b41dd860b04161cea0b6c3c1073e0e9c109816d0f6623da0b6c33d0782082c0be816d0f66254a0b6c1890032003c0038427084a0784305840b03ea1fac42b819f0fae416c09e816d19a6075469a4615821e18541dd860b078218ac39dcd490f1a44044a28317129118ae10583c08c2b0e9c1d589d30f1a355a087c1890782083451984010c2a043c1d5862b13c1043e1dd860b0f1a043c4b1462b88021084213839f074e27d4197820b0c9205f41b3896314461c4430587d08c2b178c30a44ed874e0eac4fa864913c1083610685f9145e13b441b85f9145e13b44b1841d0c5618c668989e0841b214c27688530bca18c439d841d041a1e2c68989ce8e7717941f48d4f12a60e9c2038833073a0fac41787150d7e1eac39d894e8c63214c0f1862b0c620e7c1d3875f0e8e105c0d8913b0416253a3afc20b12a518c64ce85e50c6220b441788311fe61eac41491390c361afc28a87610e771cec00687370dea1a8c3af476193ba010c4ec473b8f06223c006894e8c630fa4419841f080a1e2c3a38d1313a518ae2f286350c6218ac38a8647075620d41ce873b119e234443887ab1052224c3b0861b064a145c352485383c617e44ce8a2710a6010c47648538bf20fa442989670816084c486809113ca0eac808883490a717e4475841d0bf202444f288dd0c8d2146109890c906f258c10689088ee7109c21281e10c16215a30ac179142915166dd85851ba10f062fc893b078224543058189126e13b44a0878d1aae24a43c483cb0ca239441d3817912da03341dd44ed8c1627b21e0c545031224dc1718131063e247a171c41d1e0906260c485f912761824276886b12520b8c20b840b084e108c3f586170776064443e839f10ca451c39b83c089db062427689148a8b083c46d44ed83120b8c2fc893b083a182421384230776185c1cf887d10ca451c2be873703220ddc49483c1a2760eac49242e38bf2062449d8423084e0b8c43291470e6e06242fc893b0bca25042f1892f02f21e341e5878485c717e40c4893b0bca250441582e31fca2452171c1890bf224ec2f089330bc624bc2f2894107821824435840b1252192482b8924831317e417182130312185448684ed0416259c048840b13ca0f8c2a2882b20ad15162fc85c50416259c486842708463fbc4328d0b0af625ec4e544ed8bf228642768fef0bf2082c4b3860d1a1620dc4e544ed8c0a1084212885110ba15143b984ed0d7e351a2a2c5f90842109c0b1817f0a8a289a41bc427084621944bd857a8c2b0b8c10981890c121854105895b10d634044f7461585c6084c4298609031214542f1891b02fe018c2108427084a073430a8d9f1b3620da48dc5e30842109448d485390a6062248dc9991995214e304820b11c221ac68088f68313062448d8852939f3464479491b91da1824213842314120eec43e887f10ca3fcc8a3874b02b5214e0c485f9121a28642fc87630416259c048860d142e0eac4f247738bf2034406e81fb07fa26a20c4c5f90842109c4888a1f146e145430485e30312058c0bf8773145506262fc8a370bc6182428a8421084e108c212891b0c2a21f443f886510a6451c274873701ba26bc1fe81fb0bfe082c515818912d5246e2fc8a370bc6182428a8421084a2662476c5f90bca17b450c48678bc2178c50742e3842606cc171860911da27b4433891119be0c8c4d748ed90ce337c48d820b139d219e43388ed1237082c47048ed90ce246c171886711ce179410588ed129e34bc4e7c3231289239e105896a90cf0b8c3048421084e108c4ea8a2b1222178443589fd0312273c39b89e9228e0fe40be8f0711ce219a4e7c5e10842109c21181890e6e451c43387cf0e2e150a0c4c5e10c12185c43e8fef031241f44e749d583c218244ea49ed83c2275621284270ec617943cf887f14110b8e2fc890d146e) (q (ReplayFast.packedGroup 6 0x5408786bf0e02046450f843f03a22834293859f1465046607081df084a109c02285e70c16202c46886bf0e02173c3f487af002a1a444d788111b1627f2087c0e1008a179c3058425084e077c2e787e903de03442cc856b0b0e262443f86191016234400a9067021e1c0450f8511141a1be42558506821f038402285e70c16109421381df0b9e1fa40f7898910fe186400a84e5143e015607080450bce182c4e4401580aa005404ac5270bfa1e343c18e51063100563c680550ae2011430580e10bce108c00a87730c2e27ac6e8854507860ef46dd887f1bce3b4c3f584a90fc219f40f781ed1ada003c00381d703aa364467988e5052604dc35d8660802b011430580e10bce077c0878425084e173c3f487af0fe201542b88095026a0f9c205841f0c3a12c47f582050232209c16a8014823318d4007813a802b0054007863305f60b0408c413b867e0562087c055084636ec02285ab0b4e119c501409583fa03840f585f904310156022860b01c2179c2108427012a192c3b98617077a21fc44487e10f9e1ebc0f6816300aa043c51183bb1066150c1cf89f50e22263a02ac0e1008a179c3b983bd0c16185c1e187eb032222243d7887d10ca109c211886b228e1cdc02a89f30776415c20b839f2276277202ac05500890256022860b01c2179c04a83e7081613b420f87b9077620ac41885ab1fde20a450382050c3204ec48486df816e268a04ac5350eca011430580e10bce109c21185a110d627ec3b9887d10fe220444483c3077a21943f087ab0f5e3b4c8a381ed03de1b7c20f90570e960eb43a789d3027225e404a872711ee02d467646df808a168407085e70ee60f0c1de89fb11121ebc43f87e103de3b4c32490570dbd1b862df89b28dbf034408883bd0786107c1d6813912ee23cc367c0b502a517ae8a38a328abf17f449f8776821f288c31489e081f303840ef8427084a1c6a022c0e10bf203e451385eb008a28bc0878a370842109c1f3855f12ce102c2ce876713f2105c31489e507f60cbc1d886cf0fbe21740f6854302c61c4478346cf8c1a109c2118fef10ca080c8be857a8c53038421389f08abf17e40878fe5146d03e62fc810f146e17f407c855e8b2f0f9c0cc860d0dd9157e3c691550f11153e20b873f0f1503e62fc810f146e1c9c4f285f9008a28bc0878a370f1a3f943c191d312ce1cdc07c44d18a5a33aa022c5f9021e28dc3c680450f050c663c4892d079625742ee86b70ef90bce19583a31b0d011607085f90632289c2f5874713f2043c51b83e70ebe101c02285d30c0228646c587b909f220b406889a90fc240d40f689e502c60bcc16386cf0d790bce1ff87430daa251c370824505e501162fc810f146e1d7c18c8a270e8e27e43a1854f0daa101c07085f91b1620b43f0903513ca011436f86e109a1153e2fc810f0ca228da268c9a909f2286218cc5f90e8e27e43af8319121a17e43a389f9021e28dc203875f0bfa149c3a180e10456286427c89a907fe134449f86d50dc21dfa268c4d10d9e3fa218cc0e1080e17e47818a1902df16cc076410f8bf205bc486810f0632286449e831f13950f0622686f123350c6608780e10bf20c644e58cdd0f4e26a218cc5f902de0c7c486416f841e043e2fc80e107ea259c205810f0c1a28bc3af8bb7083e10dc5388a27105a1c4438a86bf0fc227946cc809102c624341158a190f4e26a43e291d113060c6c4e5410f81c217c421284270ec6077c40a88c9105617e41fa89c924b220943af88b3145d03b62fd87a281c303842fc80ed146e24ec087816f144e1674517820b12ce1d7c2058bb681db03842fc810f02de289c2d48a0b0b3a28bc49d84210846181420083190ebe119c076873d09d2018c7ae81cb03a60f040fd40ed81c217e4087816f144e1674517893b0ebe166421084230b2a069407681bf00c63d720dcc0c9006905be07085f91276261407085f90abe28dc0dc88ed021e05bc2a78a2e8abf03842fc893b02de28bc10589670426243404889e518e634044fc454f8c1a27220b7c5f901c224ec2ff81e3021e166429385dd02fe349c7068679063205bc87b854f0fa203d22a7c5f901c224ec693816f146e1d7c39189f90e2205fc2ff8d0f0a9d05be2fc80e112760c644f283e30ebe082c4b3840b0e4627e4693871102fe078c2ff85270bba15c429a810f0b320064003840101ea11e420f85ad105a21b440b905b02de1cca2a7c8ed07390f062fc80e1144e279438b810f0b52282c49d84010c0a166421084231b96130c7c988930e610c662fc80e1078224ea0dcc5f901c224ec109890d0372452c4fb420d815e1e940518034837317e4070817f127503e67fd89f881c3038408785990b56169c2d0892b126624dc4d385270b2206940d780f91af2174c2699239088e00d207cc5270b2206bc0dc81831a8a07a4269854e81c3043c2cb831901c2193202ec40100ba157c1068cca81db06bc07681b7199503863258853099635e42cc864b10a6219c0f1860509961774297840104161854205860b01c203e407f80ed237a06bc2ca87430c5223342af89690f3e0c7c2f089c481c310842118ccb036e01742ca8f9520521d0c070862890cf078c30284cb0bba14bc296840108ce11c423986290abe03b4665902902fa19cc39840ed81da03fc01a48538c96082c30a86050816) (ReplayFast.packedGroup 6 0x108c66e8323187241f439b84191a263c946828c1304a60d1c60e44238646108c212c31f1809108e18f8325162a31b45e3841d0be21e2c6898737188a04ec32388d10b561eb462c829d0d5e44cc630442191b23222106c6ad041a492a1f9c5e50c320fc6817887487931f843d043c787e603b21e1c2390fcd0ef6122865281f303e441f4007800e1e521ddc0070f390dd6003837482cb001c0b2401b800e006a1d2c0070f350dfe205840916ed0dee18f8c6086ef15243fd437193023f9a1a4c5e90e324482092c4190dba0b0c0aa81011a3e049217dc41705831e443c4429ba22214ac4b442938dba340a112c2c30832079483e89ab07be408438690d70e9107f64908e1c82e3179c5a441598d3e04e40a381ce827720d4622413792b21b32070c7ed0fde0f2440f837a8033006453182110032298c7f280e082431804372884281f3008429940e181f22934568812115861e9c070412195a20064531893d15320c5c070ca8901f229340708ace82330fdc11c832f121503e600c820b14c503b68c4902f142500ae36d81e511de180482384cb00561c1c33c90710202189c41f84690fa9038600c8a63083a0fd466e8d1315322a9c204907e803300640708d49003203848d780ec81c303843058acf01f2085452640f988162b441fa80e10c162b3c2e280190f221e243c18417156623141d3843714e21ee45db87150d7e03445648aa70dea13cc34a85ba81c32b440708acf042a29341fa801924122a6420880f90fda3fbc3f08ff310561a3c380841f01a21afc18d834914ee13cc55340f9a4122a642088791040a04443c484170a1a25fc01140e195a2038446c800d154d0386070841107d203e41028fef021d03e607c8789082e2acc3c1873707a600641fe831b05fe29dc1a38aa702fa0ed48e540f98c1e03b60fe821881c3440454c401980322b44544878d01d90066070801901f22a6420d88d91a262a9a087c82b10fa232420f8a090eae056a07cc317151103b688080ec81c3038454481fd062e2a644da821881c329345448ad101c2182c567920901db0c5c54c40e18be2102c18b8a990ec60fc40f0804506423fbc53b8205040604448e6921b057e2acc41183710ed5025e41580559fde34f2022c5f10fbe23246a6870080330854567400f8f1a218a003c019008a16ac2d08055140e192c2cc800701c2179c0078097013e41340db89f5074e101c3dc8f0301a240dc50a409780aa011400c85a1001e001c09889d680ab006402285ab0b32001c20e81e5012e010c10781ab1e0a42148d2846713fe283402a88fc812f011400c85a7000e083c482855113a1006602280970c12001c20e878b0e6e03842f380190c8e18c407080450bce001c20e878b0e6e006432380ed00aa344c6ee812111e503b6003841d0f16038402285e70e6e0064323899d03ca344c3b0401981c20f9c02280970c120064003841d0f161cdc0f28a330e761cf43a3874313fa20cc203882d21361f8435180ed143e010c51586291a2627a2076c0e10d2226bc4ac86f8812f0064003841d0f161cdc07080450bce077c2138423084a215c30b876307860ef443e803310ca1cec2f540199fca001a00ac5270f51003e003820f1211001e00a804501f220dc07c8015008a0384003810f0c29001e00a80e1008a20b43f08feb1056206c07c859907ce179c0ef8019001e001c2138423084a18542d585a70a4e255c0768723220a119c4ad89530e6e46940e38407074e0644470837f10e602dc1e38171102a416c30887b5012e38b207cc0e1002a0f9c02285e70232258c07c896b026e20b441887e11fe620a4258876d0c36034435f87db12b6132c83389e6826f0054070811912c6362c6a789528233038400a83e7008a179c0ef842708461094304843b10ae0eec43e888907860e7c43287af0afa451c0c8873706ee254c20b913b20ae253a07cc015008a03e42fe81190b6603b44d6895b0a22255a08cc0f9002a0384022861b11121ebc087cd8b0e46254a07cc78d002a257c314894f07f60114087861b01f2255c288817912b5043e00a8d5712a6038444487af1b1503e621185b91341023e2d8866280ab038402285e70a2a1f9200ac0f901c201142f380550ee60ef4305861710fe1f840f6816303de0f0c3f581911106213c7698763002a108421183bb073e04e448886e1141a043c04780b5094a0a6c4c3410f81c201142f380550ee61d8c00a83bd0c16185c43f87e1078607bc76981391aba244207cc0e1008a179c02a8773077a182c30b887f0fc207bc06883c31da604443b180150272244407c89af06421b3c4c340f981c201142f380550ee60ef4305861710fe1f840f68163002a1d8c515862913d21f3c21384210a861c441dd839f06d20fdc11c8f07130e0e944fe405580aa03e400a864d008903e62cc8015008a182c07c87630786043c51985270b56283439189fd02320894101411981c23fbc4158d8a821f03e43b18015026e011207cc015008a182c07085e703be109c212880b11a203e408787111ab6046409bc57110a1046607081df084a109c02285e70c16202c46880f9021e1c446ad85cf0f5e005451983e708161cec20f40f981c2077c022860b0bce109421385cf0fd200540b180f9133e06144f4410f81c20f9c2cc856b01c2077c2128427008a179c305880b11a2)))) (q (q (ReplayFast.packedGroup 6 0x14cc89e467781e24032027c053009e159a03dc07b00fe46922b4c1db10aa060a1bfc23906fd11be322904a811b11bc04643938cee0e4c19b8626813737542b4403d807a026a137c0530f6109b611c8cf52019021e4bf91f504da09bc04346bb9c260a1471b46778d5a43ea325c5b91b4918d625084951c4918ce2fe86c88b9317e44b4459f830a3c822a4c40708122a4228fc3f70ff109ce1fb800d1a2639443c183d30e7a189c122872911a90056139860f002a086228cc5c9142512d62d38b44802b10746898014869f16ac59b41aba08229b20d3c5a7006505668c385a717dd04062f381588057113408084fc802b09cc307821900560054139860f0432223c3a1873d0c4e09cc1718127025a00ac0f280431a9e18cc2d981a7076e060c6928d550de1069e35686f88057192c0d584e904e606ac015815d034e1b8c8de882d1176353c44786770e6e1b3435d87e911a615246c58ab6834f06ac0158cdd04e6353c28f841d1b8a1f5444785d108e21cdc39e834f034e057428c84b50b3e1f8c3f087e90f5620b44698708896b12d43238607863e2c622cfc6dd07ce181a28cc15d0a321f843f4882d11a6169c31a451982ba1b7428c83e30b3e181e30381ee8b3f0c7c17245198dba167c28c868f0c0f3fac068816309fa058433e85a5879a35d228ccb1d0b4a2c820d5c2730c1e08647f281aa896b0c7c585444f8b7212d20d5c60f04e608643078d4f04e6181c06681e505c6223c39b8cf90fea06ac8de86e3089e1b44416861b0c2e19dc28885c9218e292428c8aa2835709cc307860703ca0b8c4478cf90e6e353c66e81ab16a6166406686f50a2e186c43f888111123fcc3d587af0e1318d414391a3164e362c63e46358c6a2d146c58ca08deb481c8028ffd083e20b43f08ff30dea46746a843598a2a0d6237accad166e0b4c64246f1a0be0bba372c40914011b8e3f08ff30a922944566903515551b4643f888111121f843d587af0cee1b3635d90351b162a7a35dd1a3148519de5258d8b1561192e30782730431113e5238abb154241ec55f434f8c52040427e834f089e194a2fcc1e71a7d0bae1e582ea84e70ff42fc8d4f04e517161da87f68afb0b0c48e444588162802139c20b04e60ff46a482a10b8a184430a84450c1615f430b45c58b3212d48de457d8c2a21fc4448ff30f5e102c2a48a01155515268638d50888b152453342739a920ff413985ff0aee337c2d98e0d02fe349c318844503f603ac299912f234a43dc23785c484e70ff42be85991ace45dc10582a10c96353c25a82730b56481c7fe86770c32182c3cb8bb7172112d623384b48c23344c00683d50f06394439e89590c4e09143f3457d87fa082c308839f0542359c8bb8d4f0d761b3430581f50c2e044c43f88891fe61ebc2be86358c6a3542366c6cd0c3614541d58b808d9b21fc7f9831f0cc11aee0068d1302fa1e0c1e9916e8c23082c1fe864b0542353c6b3867722ee186c30b85150c162dcc5cc8611173d19de43f88891fe61ebc18f86768d3f1e0c728873d12b2189c35686f68cef19844df857c8cc32dd41438b7a8c9b3e3c0eb8fdc8c970ff40068d130f0639441ea873d12b236743134635906a0fa4389883318ed18ce36586d70daa223a2a4ca6114b6152452c46318c6238322e2c3fd02fa0c742e24553a47243d42a94631a372349a314c6e30da2194a30ac5e50bc22b322a3c7130a8d18462048bb68c0323244688fef105219da2fcc5270b6638342ff8cdf02fe15dc693867903f6115c07585331b4917ae2cc80328b9f0f8c85a4533835e14ca2e2c1fb01fb03ac07e45bb87c6200a2cfcc910b4a119c642457d98aa31241d08d848aeb17842f18b98862b16e418a45598e322e622a4c3a10e320e722a2c3a9048d14e6288908685430b0c20d907d1a9e1cf43a18b0512b20a843134533834a00d225ad0fd035e2d4a252ca8f063629b2211c3fd1b190dfe07891a906d1038e33f80e286f739dc09c8e9a824b04ec09285f7235e1e4c1bd86d919e2210c8cd8dc721c90dee09d8125235e0dec08587930bee006431281d51bf50dee10a812586fe08640928019063e31b466e837a86ff049400c813b1a920dee1918c38824b108c10c812506f6006449e837e884704ec0d9837a8833169c619412582760dec00c81030832049410c441982061b6430088430056034418f84230d3e2dda092c8ef0ab219ec1ff86d92032015c16181e5024a106429c911b096a1c241a7865286f70dec09d8019199a0dfa1bdc13b1a9204ec00c8fe5094a14cc28a837a894b04ec36d83ff203200242524533884a14cc18f8c6116ee036c34f4543918200d207ec0fd006914ce58a835915c5006e883801a884b179c2f18b3a827704ec00c831f18de482409d8019064630ec18f8c6f0aea109466e8218884b0ff4252437f8646109209dc37f241204ea276c3a720550dfe09d82fb003213b4299842302760c7c1bf8c51074e3c0c5db8c61122e319a299c215027513b6108813a88470c7c58a413b884608642118019027613b420d832316ce30e468988d9182512a61fe84a889db0ff409d84a983c61296161841b07be40843c58427a1ae1c34789413b80320c8c212842300320c7c1928c6d16ee2f1c2f2860b1ace318428a861910fe22247f987af02b626fc388839f1b6e04ea211c0190416) (q (ReplayFast.packedGroup 6 0x1f847f9886b02b61afc388820b1616071c7f584b11882058c06883c10a011c9e0d48939112108ee3938dcc83533f940d442098e721c720d4c939063e22e449c831f1556179420e83e908120c5c53f879d0c1227ec2d0877f01da21fc1d38aa5094a2a7c69181a9047605d410449218bca179c59348bb8b42049245cc20b1485219e4338a9c91230c8c547486984162c2a433c32318111d7607d86dd10d200a22bfc7150eba22e445d88651fe615fa225c7450e7e253422548219f02208486a42d98be21d8c0228a7105b21ee23ddc1a320b1112e27e906708961eea248c63509211f0e041850c898313043e190be836b008400e81b48c6b219c31a88b290cf123c24d849d1c511ace71b8faf091238b2248c4911c6912f635984bd0a1908be5b4822f170d01e60e581d7219e01e23ffd09d1f1d1f4e07988908e3f1b6c1e180b5076a1c7c15247859c96189a127c0b5049d0bce3cf82f280630bbc178867b07aa00c237bc53324451b661fd8178866b486407442f385e60fec0bc820f0669152e0888318866b1f4c5ce833510ce1f4c179878d212a1dcc65d8767197d0cd626a82f385e60cd41098b07182a1e342a5855f0e2230d442388e7183e355c61c43358fa630ba179c33505e6157c3e98c8a866b083c17983350ffe157e36c878d0ca205e42af83cb0dee1e123ffc8670fa62e746398095197d18b63ff810d030618b248fc11b246d0cd636982f282eb0cd40ba91b285e70bcc18b8ccd188d0bce18b8d01042633341798c52923b1abc263891b8c6e0af2433c7d319390bce58b82f318d11b4e3c6865110ce1b4a48bc321062e2f22117c22f16ad13ee22684fa922b1c4447c491382ae05a41dd43138246466a111c3ab0445016e200860523ca016a162c3b1078608e428f8313058a242238fc799058e1c7c6e947d3999a1f4a488c32115e923ae1078b868fa71e3468088eb18a6301c4888c47212a1dcc6348c6d0ece1f4a488c213162e314c3e980df0d221f7c7f787c918da025406a8c6891d7340418b8c1f04262c1c475820f16d123ae3c688eb182a42543b98c350ece30e2475c32b074231cc61c80951b0e30d23bcc3fb0ca21de44a387830def1a5437b43198f1a1e0c888889b0a1a1a6c18c46d38ca21e342af893f0da623ac4a847738f1a1dca18ac6d506291dce72887728fa7083c5bc44d58ca21e343e9874509a9243608f80349217094c8784733858e1ba20f8c0a10069035606a902703e1128e2dc89de81ab05ac399406b894601ac1d280d48cbf131432f866f0da924260b9818100691cce38b8732920b0ca480347f98b66149c3fc490187664102097c3ab025d23f605b81528cef08e41da867691ef0b148ee48a78b66229a479c5b91e5123be80383b90dd923b61d3859691d719fc89148e78a4616744f84223875a2f42110c2210446208a472c317162d151e291854691c7148c8e0918884db09b45d083c291c30fd473f48dd8d7e29c2136c4f304da1afc1cf8a7084db08e4806826d175a03c246dc71f12a11bfe0af8e5d0dfd23561d68bb6918316d46a248b79286054a459cf991f8a125c71b487382ae0dd2438c715075610da2bec1e307fa15f2436c4070efd21ae2f2913890cf18e44b8485d90ba2e0226ac73f0cfe254426a485d91862e7a429cb11062e2c023bec17703f5038e328878d01c61b4c3be48518dce204a14cc29915f1143e1fb850e815b292c3488a868027106c68f82c307ee47348da811b0026250c0568d68906f0fdc20b832f03ca34b4122867f111d209e20b8d128fd30b243f448258e22056a40fc3d9079e0d9a40bcc050d222c52405c40708162e2a3fcc5fd248643223fbc3e507c629fa3fac23f0579059e83e8167061d1fc613082b88fd3104c86647e582463c8a3eccafd10ea2cc23e8c6d520f91f3e091921a8f8b144428a8a828f63144428a8abe86071b5c45b43018f620c0c1808e888e532ebc43a8bd2831b1ca40c68f1a8f6b1a445fe41bb8376036c06e8af8837706ec52047b19e960bfc74f47a987ca0fa461840818a4e119c6bc863f203a3f9c0404597881e165a3d1c3fb11c503d62eb80f4870f0e1c6b143c183ca0f02211c3b5084512de25684b68f43166c740418b87b2062a3cfc78d12e908d61a282348f3b005409245c3895a170a004c13500111e6e157896e886f0f9c21b46ed88161bb207ac5d301e908d613d82348103134c04047978812102c5b947958bca1e523b9c78d0ca21dca3cac3e900651dce1fd8773128e17443bc86d312a21b54675479387d20f9c59f477f8bce0f9c019477b87c600ca040c467044e16c40408183139a163a3bbc98b04091dce1fd89470ef51d862f385e316211d7e08883031d3e143417f897f1e951c96480891289ab0fec3928778859b1354166405b84a2016c02b8cca8de31bc48c840b3858602ca3a7c5b1225d1d2e43f83c99fe60f2239dc3f501d90e1e35987d9070e1652398c05308b51c6e76682891d610f268d683c884eb0a2413a47198dfa1bec286866b08ce11c4358470d89ce1f32325c5330c951c263568652866f3a840a481411c0d04de3be87790bfa48ba059c269026e00e41ef4009800202cc35f8008826f0cdc13581368deb149c04d91048de317f483146e38cd640ea368c03f0d6613120b0c3d902c23792140c2811ee91b360de8f288d93) (ReplayFast.packedGroup 6 0xfdc1f4887f1112216c1e44315905a20c45e58a6a86070c5c2d983e908122b5c18f8a550e062d7c5d88833107a29c441884e51052186c2d5819516c10b1e0b8812100da05640c285b305ca0c1c3b9802508120c7456f870317160e9c53884370f721afc38880d10ad60c5c5b183f70f3a1f4c18182f108ae0b1c18a8de482b30b94183861102b105e63bf839f02f105661c98387062e2b5c0ac8b64870f0c5c5b143078ee62e7c20482e515ce0c5c5b58703171e0e9c41e80d1060600343c18e510e7a189a0acd187119e218438983f50bc605640768bc12319071e3f08ff30d1e0c1c38041718a12071c03681250776084c3008171070e344a0b8c1710b3e1044305846b1a79167e208859e8c03344c006892d0faa1e0c20b88ff15dd167e69d8ed28a13071c284806c8b130c7c30a450987761044305800d23361e0c6898111125a1f542c48387040a010c8b485df0c0607d4235c8a50822182c7f78317021e169c61b43bb801a24921c3c3d50796464c3ce41c7824201b41c3812506360c5c5aa81c716cd0e5e2f285e715cd0e4e18b8374827716e409d4387801a1e0c728873d129a1bea1bac5a716c90b9610980151d4905c62f281708483084c09241938c161fac7698617032621fa0cac52708ce02dc25f84470c96134c08e85088277119c05b8f89097e047c08e813a83271f841fd406d848202340908b6d0c1626c420582e5189217941f4810f01da3fbc30e820500da064c62289fb032a21fc3f0837504262c2a0c9c06d18860fa44d88723187e20cc1d38193105a0e743f0871106ea349c58542e5811a04845b6840b048204d44d882131616179c1f382e50b4227ec0fa87eb10fe06543f081ef077607b2172c08d02422db44d88241026a084c58582e51886025462242e58c16024c5094241811a2a3c1918bfb0f3a16840908b6d0c16102c0808b0b07fa090462485e507d203b43ca87eb18860e7c1d383ad032217fc0bf8c3f177a07ec20b81750f1603f414cc74504ce0e4a120c08d151e0c8c5fd812116da04046a48b0a84770444367417987ee1d2c50440938bce102c305887d10fe3fbc3f080928277110c01a40938c3a08147f589130961023e2d0813a811b04840bc808f0c16179420583e9021e03b47f7861d040a064408882410b3216842d58093053206141cb846b04760b9437080b7011a0e7c4d18b1485cb16ac1f485e505ca26dc62583fb201e20ca046c27d030a1b8405b85c5070e0232235c18507621b843818c588477179430583e901da102c0878fef0c3a081414c823b08d61e9c5ff8bfd016e0e9c4d1446b961a2be41d386c0872f0484837429987d22c4c4e18c6707f61c0c3f087cb189d024e2d585a10b320fa4305840b021e3fbc30e81910532084c3ce81251a4e1c440ad860114d2024c54942998b42182c1f480ed04261e744a0424182f20fa4305840b021e3fbc30e8191040a03b42f281e10eca1d8c30b879510fe0e7c1d383ad0fc23fcc5f083fb02b621ac38886bf08d622e45868aeb030a34341978417238a147c1208397079e0a6433f8d4b162111ae37583d31a25023604688b6811f11ac3198ad90b3e16842d58b7716e2023c5b987a704e62d6a2cfc5e50b3e27ec504861b16ee24a45b980810a222dc22cfc59f0796344a319c5e507f205f42ff854d0b3e27ec5bb85b30a4e23d40dcc1b90c9d167e1f4887f11123fcc3d7815b10661c4445e8b6e88d70fa43b28b750cc203b446986090f5e2ddc419870316dd0fee036887303d908ee1fd823b162a198c62c43fb80da0fa45888c4d137a20cc0c9882d0fc20dd211dc527030a167c0e88c4b0e221b1a0bcc12102f208ec1fd85a10b56169c6378c5d18d6102c3818c55074e06e458c810107ce1b7c54e41b98a4e167c18e81e3042617fc2a68839002a3f442ee844703710fee3b985a10b4e21a4633423b96f616842d38b770c662dd20bcc12110ce24ec0bc8c6f07f6171c1c5823a87f7102c3f581990477209c62a417982f20fec3b0823b12890fee2f085e30b8e084c092838b07f611ac697894087f708ec3248c4c82f3182c30b88890f5e21fc3f0840b0fd60fec26a886902f224fc49987b512721c7c0cc892f126e2efa3dac817033224bc3da8c4c902f205c63049339266049249fc4d5042635240928199127d24ee5bd8b770c1224ec30b88890f5e13545b789471b162b624a3c21314ae3524668493b8bc617845b9823b16e9219e090893b0c161dcc205886716321dfc1d3870318a9219e109801510cd25162f385e11625250654b8323180524fe5fe8323152124ee3b98b7a92732c5449c8feb1b160ed411c81632256314249ccb15178e24de1d6877e926724bc08088ed152124be5898767161924ae1d8832f07f6078c0be8ccb1a820d8c7f880c7132d0eee02083ba925318245bb8d1307ae010a492c3fb1a6d22e60768b12913f036c06c8c0e91232c9c8188c1690f721ec6ad8afa86ff42540c283f7076a0dfa434c78d21291c9e265889f23361f544c086f88243083c0904209874e0822280c3a718e9112607d86dd089200a211dc3fb0475071e11c8028835316842d38b40824306a449c8869035224e4547872717f61e742d085010bce0f9c21d887f0fc2071c2588c4101a20482280c1a912722a3c62485e507d21c9c5fd879d0c1227ec076887f1886))) (q (ReplayFast.packedGroup 6 0xb661d082d88717082c21d838b041e10b420c443b8aa20e2c107808f024a10ec1918c1111863f9461b443b811e2a944618fe515990e2e1c5843b024212fe81a87e110fe169c28c89f08717083c1c5843b8aa210ec107808f024a18242cd87a110fe1f8425f903507ce03b47f28890897f083c09287a110fe3fcc21d84bf0d060c8c7f28b08897f10ec047832315f510ee10780190f4221fc7f987e10c12023c3fb843b206a03b47f28aaa8877290c3418fe514a110b6191831f1805106654b8317150d0f1e1918c0a87170d5c21641a9862e0c6c57441718526032e0f3852b0389023e19e862b0242023c0d48761067a18ac090808f011215c456b88270d99023e19e862b011216840b8833d0c56023404785e50196084c18b831f1519032e0478171067a18ac046831709d5023e0b8833d0c560234208808f0112182406586170fd621fc0cc8ff307160fe4109831715022a3441288bc87170cf43158089011a05c40478827082214d418b87eb03320e2c4c98193083105c619e862b011205c42d083c682e30cf4047817104261924315808d0112179c18b841983d22bf21e3c33d0c56023420880890fd6066418b808f02e2084c324854b15f905c619e862b011a0c5c047833d0c56022404681e90c920c7c540408f867a18ac04486090242106425f808f02e206a61098ea482e32b8456b83c715cd023e25f8419067a18ac0448571011e10ec0b88213035110ee109815c82e3023c19e862b011a12fc20c80890c12185c43f8ff304260c5c58482871605023e25f833d0c5602242b8808d0b12023c19e862b011a022421d83b1065e12fc20c8609019605c437583170e22237c54644bf88320cf43158121011a12fc26a821322c1135625f833d0c56048475244bf88320cf4315808d097e084c26a85e1062e2c0a26ac33d0c56023418b833d0c5602242b88419097e084c0d4808d08221fac0cc84d515f912fe19e862b011215c445d833d0c56023418b84bf0bc20cf4315808d063e2a1a25fc33d0c560234044843b08223b4c0658111062e106451f919b125510ee37085e103d20c7c5584419867a18ac04485710242023420c80b9087621fc7f984bf062e2dac8c38b64897f0cf43158419011a0c5c19e862b011215c409084d50d9910663b0874b067a18ac04684110bce07ac0448571083213ec3f5887f03323fcc41384bf0cc51d2e3a58761867a18ac18b808c8e970cf431580890ae210642a5c33d0c56023420885e70a963b4a38fc5a10b3d1b8618b84110ae2106406587eb03322a0236fc32116b11b365b38bb116be1684304886c8d830c8c533467f966207a45a44663871630ea330c0b524910fee46488d11fde1eb41fd42f58fc20bd2327c40b0c160bd4087431187c20c421fdc20305eb3fbc3b181e1040a08841fd411b876a0cbc13087a51b46454c01a811b05920bd21c5cc2103d316841c54187876a0fe419787a503d2368c0c380348c670c8c52d44198b421062049c40b07ea1d8c30581e10c2e07d43f5887f0fc22f8404983fa858f41f440986f90d560b1a300c9091bad172648483628b3f182c30b887f03c21d8c1fa80ed17c2064a284c5a7160513ee21d87a1160513ae2f285e7161106e62d381b8897f306c8c38afc8717103c0cc838b0b8e1faa1ddc1990dd907e63a083bb03f107a60f487e888d72cdc55f8d331959109660c80d9165102b60568ac087ab1f6459543c98e8235ac1ddc69d0b290b1e20d873d058d0e4e26585c8860f121c7db43038ba246fa163c3e1160902ae05587f4852717ec265811f023a03a427d803484db03ec14941f18b4e2b320b8ca5102e2292a0dcc5ab184905c61e38a3e82b302a40f8408980c604940b8806d024205640dc821306060b1c204800d1a261bec1ea84170d7e0c1c1638409011209b41f5831b074e2f6a044c3e70c16328c1d3877f134602dc0444307969213ac5964303858e00346898783082e231432186e70df50b1e3cf85e3062e21a418c8c330222363a0dcc409024a06e45d4831716ce084c571800d1a261bec1ea84170d7e09b46d041b9862e2d9c38f831b16a90566031812502e201b40908b9b1422182c2088213084a2cec1f381591982043c0768fef1972064c10281850b3216ac0888ca9001a344c3c1850b1b2a105c3fe858682b30c5c616871f06362fa2031c15900da05c4090806303721dcc30882c685cb16641a7819516890b1e8378703001a1e0c90c90e70bc622941728599082216ac1638195062e2bfc60c83a70046053c4d142c78822182c163846b0eed0b1e2d585a7062e3092139c0b51ab106e60be82c70ee606e429385b3042617fc2a6844f0c9d06e610985e306b245940dc8317176906e6208860b00660c5c1d387031501018e0ac806d02e204840318773037209cc0dc879300da104430583031fde081430e8111032216cc38191a512fe00340114303862e043c61841b98c221c0c305879300da0c7c14684c9082200343c1921921ce0b9423581b904090b962088ed303730444011406382fa0b1c0dc860b00c61ea418f8213051b2b1c0768ac080c705f4031821319963454172830706060c7c1464307863e46f2181c0cb04650b962dc84670d9a12fa0c9c3f5032506e62d985270bfe06e42a642c784261e720acc12100da05c418382e502b20b1c1398302870f) (q (ReplayFast.packedGroup 6 0x182c20581f5039e08142cc8fef10561c2c1cf8207024606ec5008c0f00da144418d8c0d175e02dc48e42078c16044420582051fde20ac1f38123037628042058fef10fa182c0478a13021e30442af8c168377102c18b8a0100d905c60c9808b013e048c0dd817116b6102425f887116ca2dac36980950d9905c604f819302e2022c0918207013e064c0dd878d062e2dcc1d58789080a13e2103c31716e61e9c5bd41bb811e04b45ae41718326022c04f808f037605c45ae8b5b081212fc4388b650abe2daa0b8c09f025a081c2fd8170840f12fc19c41bb8246022a0d4c835171d05d60d181748327027c3078219011604440c9860b081608147f7882b02462804047812d15f5069e0878b268327022c04f8ad7024606ea045c09f0c1e022c10c412790e22b32049c3ab034d022e04985352336022c103860b024e179c0d482e3062e0c64888889b0a16134c0c983430c32185c288859905b218b447e419387ce179c205860b011e263460b833f07f621ec0c986190fb61d5c3dc42e3881601b4171831910e23022171c06d08160b8a0d4c40b011e06a418c8317181e21c461841a98816182c03683ab11b21dfc63285a1012a3182093c2070116466c04988530bc60c64888889b0a16134c19d8317024e166431686cf03510cee03688d91631081e045919b013e023c8b1834b06320cec1038409062e21c45b5420796b61e9c103434b813e466c893808ba336024c20d91cd246e0c3c16591111136022c05b85bf0c5a054a045c41b246e143404581831136444483e838d0cb222ac2d986d508a2159a19fc08f10fa21fc7f787e10c3a1a443278c1686772b6c5ae8b810f4e2e2216cc8d918510b5646c8c5c857f16ac58e41bb862e2b620b2c165108106e60d78854832b168459140cd8b660652049c0930376033415f82d507ce179c205860b075600cc4d180b703710b560478c1107ce182c047831901da305a15fc0cd057e12fc16a919b08160b6418b8c5f05c70eac27c42d98816078416c8ccd11b20b8a16cc3a105b213e46668cbc85c732846a785a119890b661f3832b05b10b561f385e70816182c0f0808f0efe1fac30b839f032221f443f87e103da07bc0b1833f068a0b540ed8823016a45246af42bf819a023c8cd82bf190e1e9c18b82e319210afe04785a707ce179c205860b0efe1fac30b831706420e7c0c8887f00da1f847f981ed1a9a058c3b681db016a33345e940cda336033415f8509024f023c0938afa857f466c06682bf0676049c1a5910111b21e3425a433b8c160afc1a18a12857f466c205860b011e2c8415f819104063fbc19d42bf811e2c8458f860b06ae0afc09643578a721e8458e88f316450afe04782be86970c5c58943438816068219dc87d14250afe1f288890f5e0c84576890110662c6a0f2c73704a60d1a0ddc09f2336079415f81ba83cb027c3de919b013e2b7c570808f03ca186c3d0851115c618fc56e4339862e2dd2096c31700d9024e8cd80cd0b3204b4305840b0c2e22243d78a010b320334305861710fe3fcc3f08135011e0ce41f381ef01a20cec049806d06361b3c5d74093811e0bdc6668093182d0cee1f3861710fe3fcc3f083170d223534036876d199a323219cc08f163e2bec43a8317164e0b8e666806c825b466c04f81bb025a0afe25f8b6517321e9c18c8ba4840f0c645bd412da336027c2cc808f15c22b7c0f2861b0f42144409641e595ae21fc18b8ff315b2333423a41bb811e2d745c08adb062e1e9c0368ccd1711068644487af140104b657185b915b9049e205860b0b75027e105841d0f161cdc7f283c1041e0e2c047810b114a100c264809f026204841ab82070376049c39189df025a47fc46987af0c8e16ac90388ca825b183c3d88641158d049e20e878b040e04b409381831fca079420c8965034205d419c88c50e9243dc23485870a0d079620e878b0262081c096812703063f940f282bf02ea11844b2901d0a0e0b8c2eb804e857f231421d90f7004242b20ddc08f0716083c04f841d0f163f94098820706ae0484096812703060f043c481bb024a149c2c889df0e7a0afc19d8b511ff21be219dc56b1e1245ac37c42bf86ae023c1c5820f013e10743c58fe5080604c410383c1024206ec09289df0e4604b40938183114a042c0f2802106760f7c15f889d0c7643dc26a87251a4a00141cf842d06860d2c2d58425106620b43f08ff323fe11aa1a5ce57069639f21a1c4c9114a152420f882b105a20c43f08ff3105218642e585cd10460cac1a181ed07a910b6763834b1f9106ee2d081ba86af023c1c5820f013e04c4096812703063f9420183c1021610743c581e503aa16fc2d981c105c625940d081750a560ce4462874921ee115c34d901d0ad90b8e3c58021087611843a2873f203a141c7f386530bae11442b6867b00c106ee30484c9114a184c43f87e103760d5c6bf890e813f10743c58fe5209a0b8c04f8d29118a06dc87b85870a1510662df84470162106403084c7055a076a20cc4470ad6460403041bb8c12132430c88890f5e21fc3f0808f083210b437281bb0961135687b851d0ad50f1e41983c687830e2c10581e500860e2c2fd841d03ca023c49e83c1038a23fc2958fe508061e2c8cd843b21ca1d144a6443b8c860cec6dc442d8c1235fc563441983b218245218d7f14a1) (ReplayFast.packedGroup 6 0x182c593867f07c60514251409380aa1e7c8e8820f04da0afc04983e90816182c46c80ed15da2c841d68081032a1e52049c20f00aa47443cf826d057e102c305815d15ee2c9c1d683e3012605c401982e516910afe02a8ad915ce10241418adb1a26171404484170c1216841748794850728047ff91fe84db01543cf91d1071609b419d83750506344c006861119f6105c3c1865904621432141c40b0c1613241a788d9163a0afc58f8ed30a220444141850d0602099c230434f869e16ec59343758676102c26484bd06ea003404480230b4235da1bac40b0c1613241ba88d907190dd61a78af7164e0eb43bd426d80aa1e7c1c584c923a2083c56e8ae715be16ac28883750c3621fc7f991391aa247fc35f87111b5a2b6a0aec15d04da13221c6c31b15d90e2e36e90cb08910dd656a831b15b10d66073890c86af14bc325434b8bd2151a1a1c5990c69032e2fd80ca8683047c8fd433f80da311a044c33d0111023619e808c81cf039c47b40e1881a038218cc5ff0aa50b662d886f4853b09dc368410f87d2043a146c7910a050a0e17b875e84830f6421341f18a2a48a414e41cf83d22ada035c06b094d06ee14180048357290c56d8359163d04b67b08f830a823aea05ccfad0c6e3cd204fc71707462082045c1cb1995015602a808f0116027c09681ab017104b60dd809f0c16022c2f181cf03e2049409683430c32185c28a87c5176a2a040d88226825b0f8c2f1840b0c160e842f5812c83e30f8c2f1840b02e1073e2f181bb013e102c305808b011e29fc28a83590c32073c036887d02223fbc40d861d064a06445d781f104820494146900318150a361dc83a702cd0906045808f013e07a44808c0a83e3023c30585e30a2a186444487af064a2ebc0e7811106b201b490d83c6835706ec0458055150a0c7c6668c00825b178c205860b0742173c376882b106206447f78829040a18640888f290f8902e660788d91861027e0458055013e023c5b18b5d0bc606ec0d58b6b11861c5409284391a9e2d7a045c08f017204b42f181bb0482182c191808b051a0b64222882b105a20c47f78ff31052187443a8619032207c411387b0851b0f9455583f301da144455280811541022e05c816d011509060dd812d0172027c047824106320c8c2f18a6707560c5c38a8a57073a400c31942418376027c1918317199a295a0a2c19107561bb2096c0b900aa022c04f808f028a04b430581bb0482349c70690f5051a0c8c46c8aa2851b0f9464683ab216e1bb2120c1bb013e022c02a8145025a182c1f283230519024e205860b012504b6109832314bd02e60458241017204b42f183e50116023c19f840b0646084c0b885e315560fc44fd41718c1205c219fc0b9013e023c0dd831911861b0219cc40916f502e609685e30172022c0478213024a06ac191833903d21b4c54f43398b420b620d5c08b0426027c6668ea4825b015404f808f028a06ac0968b9a83672b1c18f8c648357051402a809f011e21740dd81ab11b20c8c56341ab86462a8a0a2c08b00aa084c66681448173022c05c8240825b108466040b980aa06ac8bb80b90116023c0d9812d042622ec16cc40b0c160f94401412d8816182c04785a1025a07d43f5861702220c840c8819910fe3fcc43a8729120231f20d9d1770816182c1f285a10c2e00cc43f8ff3075632341438c868357022c200808f0c0a19443c68665034348bc49a8782828b0c8c11940b981160904047809f0116015405c85750c12185c43f888111123fcc3d587af028a0c5c0d08b89174a2dec2e790450dbe106c5c78737076622a20d0c09f011e181420082130632173c752832301c6296a0b8c5a11005051643a815b0ab22e02094c1b303c616cc6938e0d1bbe113487a84cf0ded025e1d987f080ab022c0948145012e068402a852902e206cc0d540558816182c02a41a1812e022c0a281290c06027c0d085290aaa2d820d0c08f16ba21fc4448ff30f5e47fc18f85cf0341015602a887c8357155416c4171811e15546064097825206ec04f808f14aa29fc305840b012e28020a2c1290376022c04f814503560ce4305840b012e05c219cc1ab16ca1e8409283750c36145c2748b608357180c43e8fef0356182c16bc40b1a7906ae44487af10fe3fcc0478b5d16ca173c341831f03432d7c5b58b5b0802038a0b8c60b088a023c5098c10828b04a40dd809f14aa2a1c305840b028a2ed47384145811e068453f41298646022c0f1833f00860cfc0a2860b0376022c04f808f024a06ac0b881250b4205fc205860b0c06078c30b85c703d207140948aab156e280420b882b0f163fbc4328737040a15ec088845d119904a626581288357102c30581e107ca023c43e887f11120ce47f78ff30f5e1d8c30e82050f9221ac0ad9259062e064408882d7073e0c844118341153e06ac036433f828a06ec045835706960cfc27491bc86af023c43f83391fe61d9448c434b91760cfe30586170366185219cc40b011e22243d78a0103662aaa0b8c5a1141105160dd809f011e05141918a5914ce17941d588c30e2a0e740b88124828b06cc0454129999604a40a2431986462962171d1891711081e0bf8e0d09ee332a0ddc2130115064e08e811f0526060c21f85bf0a56410a045c09f0c1e022c10c41719a9e296a045c1930bce022c088808f02e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8a011c00d002a008c01980248047008c3b28417002a078c012832f124e0ec403684230315008e00a802300e100c60188071802a00940068033812200aa018c015006201c40194081801a082455a40718eca14d420b802500db0ff40be832f07623c1c211916f072a3604673913a804b00340124031802a00c4019c03300ab00340488a650ece2ad2019c00d18f61d9c5c34031802a008e011800d020634bc64a4023801a008c012c31f1551008e006892b132900561058215001a008c00a8b78804700340128cfd0046183400683ef0756156c18f841f0bda20ac6318fef05ad008e0128031004a003454d87630046156c55a85ed082e2b143c5819d089500c6006803100660c7c63440338bd2156a018c00d15960eac04f871d156a1cdc86e4025842a00340128c71001a2de46398d0118a5009610a800d004a0c7c6a4800d00570c5c5454025863e2b4a00ac31f14c9003e1fe81e3019e0b0c2099069204209ac059895905d90036012800f011e0fdc006801500560894090402b801e18ac012806d0812003c047800d0f3a18241fb85a100560fa4504879501da21fc1cf83ad074e0c7c7f9886b02b61afc38882a514de22f453a402b804a01b418f800f011e00343ce802b0062073c5334031801e023c00680b68057209c007c025001e035c090400f801a009402a879d0c12003c01891cf022201c4490803314b22e2456d83e903e203b45c0802b170500ce304840b01c2203401983e91fde04040d340718062015400a84a88063009403680550f3a003c2048031063e00ce5558a590112290a018c02500da0c7c02a83fd004a01b43ce800f081218245558a590bca0fa446f85a103d200cc25290c70fd62a7c1cf857700e2064420b817501d6020414c8034801f1e7430480251a921e34328800f0db633a41ff81dd026e25b466685a10bbe01b430b81ab10fe1f8401884b081c32aac0808b2681af337402a402581ae3f9401240d7801a015401280b79a9241ba046d07d04820c32040c3b30f7603f40d6839880d7078c3fd907d19b602dc225402b8586032c36e91cd005625a2012c025001a015400a88c30249009602a802519ba0094105800d01c2003400a812507c627ec046887f153a2c643f084bf05a631ac63286dd0e4d00961f1800d002a049406b8081021e03dc0358024821f0f8c1cb806ba07a01aa040c015024a0f8c4fd817110fe102c2038ff3010206a419290a116b1035e06b85e301c2043c66f81b2821f17842c48c6a81c3179c30381d881af0f8c0b8808d08162dea05bc0ff053502262f2871e8103230c53340718bfe12ea018c0d10061018e6bd81230ddd008e3e4819903c20f8c1d0832b01c10086010813a801b01548e8800d0bce01c4040808913f621fc3f0802300da10442d08ed30222018c05b815301a212c2040c071004601b42088063001a015405b879f0126035c30583e711f60e9c63c8c7d010203b463b40d78bce16840f4859f18f901c603180550046083c006879f012601b42f3805507ce1024038841f105a20c47f9882913f602245c282e301022e0a038c3a705d217145be4023804601c4031409390221ccc37c86ab05f101c600680b7081601c2046c40902e1008e03180b700aa1e7c046820f004616e42338d451af23f9c32f402396ee008c5d4408d80aa1e7c00685e7041e05744fd402180420d5a038c3ab11f5018e02a91d100c501ae305840b025d018e038860b001a01ac2f3826d011a024c036841101ae15c40318c85240e0fd438586ed176e043c0a2c2f51059035e03684110bce035c65a88ed1931024e006806b00e209b404682d511b200342f3806b07da1044049833d240e12fc3058c991962051422288fb065644c441580b50e6e206c2a28be4812723640b88cb4811b182c20b808d01261c0c3918c850e7631fa049c06d0822179c04980d78b3e16840448c808127344c642408d8bce0fb425f82d5082223640b88cb10e4632d2038c05500d600342f3826d00e2083c0368b7f172e0224204838713f501c6136806b041e2dc40118b9680d701548e885ab001a179c02a820f00d6035c19e8089011a01c443f87e10f3e05e40f484111da6167c08884b104e6024a0bcc00d00e221fc3f086090b5601540fa840902f1035e1368195041e09b4035800d00aa0e2c2d580d716fa2e245c083151b15035e2d5815d0c3614443cb80d684db1e7c02a406b882e344c03541f58bce3fac258831b02c6034433b8b5880d7083c02a800d026a1e7c0fa838b00d507d602a879f032b00342f385ab0c16185c44487af10fe1f841f381f524b2102c258811107560eb4068859f0d9e2f4a035c06b0a221e5c5c080d785062e7a035c3e70b56179c0ef861b10fe220c44487e11fe6213c3d78feb03de01040ae806d12962e045c482e308120c6c06b87630e02356c5c1841f09ce137c3918755170a01ac304852510ad057644487af10fe3fcc80a83391401024e62a831b17bd0036109800c80471024141400d841e015407391d10f3e09b415f840b0676024c1fb8d130b8a003430883d3082e12f43c186fd0df6008c33f86950e921afc08f83eb0e0a24241cf83668127083c02a91d10f3e09b415f840b016e024c35786f922661afc408815d07d60e7c15d906d12fe13020aec05504da024c35786f91022083c8e8879f057e) (q (ReplayFast.packedGroup 6 0x390c7eb849f1f91019e006809080b7003c0928003004a06fc4ef404f801a25f201ec491068600f445984931f4100f624f852080070094019800f024a07ac044803d037a0724001804f01c202bc05d805b02de18c202dc00d0e5e427476a8fdd1e021d647f0865d05523cd411a8f5a809f000c01e81bd01120094007812503c6013c6938e0d0cf243d439685950c8a3762027c00d00cd000e006800f024a01a401e8025001e049402d80030bfe149c02781290c61000e0068089007a082c019800f024a1cbc84e80030cba1bcc84b8d4f187a30d44e08bb68007003401e80890e5e42740128f8303923afc02d800f024a00cc7c280970e861d1c7c58681000635ac8a48f411e3209fc0358be28007003439b8f8504ee02bc0018f690c6e470c15a909704a630541a38c1e80b7003c0928089007a07240de8025041600cc05d80a50162092402d83190e9d016e006872f213a3c645348eeb00b60bdc801907d21fe07e47c5873724b23d04417868d00e61eac31788af1012096c13f875a807b00340078125007a01a66a790aa807b00f40199101011d019e39787fe807b00340448025001e049401e806700d2349c84e8f831c463dec24e8149157901a60f1872f095e05fc70690710f160f2c07a4067807a003c0928089004a00cc03380690e5e17fc2938dd5012f41f40474069801a076c0d88d27213a3e0c7118f851d7e12846418caf196e325c29b843880cf00340f9817f0e5e42747358f831c463e142508096807b0224012820b0066003c092803d0362019c37986a7058e113a033c00d001e00cc0128089007a06dc0928067013e349c84e8f831c463e145348ebf05ee41f403483911e81027e0078125036e022439785ff05b1019e00681b1035e019c397909d12363e147c184c30b1a1d347c640679c1a0c6431b88a720fa0ae4236904a807b003423c81db02f607cc0bf872f213a39ac7118eeb00ce025c7c286f30d5e20147c3803d1e31025e04b8277052e45fc78c40979eae446444a8f8b0d02455c7938f190c6e3da2044c00f02da049202ec93524461bc202dc00d045d00960068033001e04942d985b903ae07040ea81cd00ba016c044872f213a025c2188e5d0cde180c41f80ff03f60f347c780b92156038459985630049025e00685b3213a1cbc2dc80972156027c0708fad1c9a12047e185851262023a04bc00d0b66427439785990c99022602e800f024a16cc30284010cca3f040d0405b801a01740e681d503ae003c09285b90b661664019805b0e5e427404484310c6e033c7c790ab012e0382067c00d213a1cbc019864d1daa02e41a28025804a0cfa044c64d013e3eb47f084991c99016e02e81d50382075c00781250b6600cc0f186050802016c33291e31f8248bc4a889350a5a0af40c4871880bb00340ea81d7001e04942dc85b300660224070805d0de645e4067872f213a388c7bd909702922a2a02ec00d011203840ea81d7001e04942dc85b300660174397909d1f0a388c534907d0b0a3dcc2468091984e0c8c55e405d811207540eb800f024a16e42d9803303c6181402e80d701210386006822281af035c0708e830b06161428284711e461be43b8822912a10386006822308fd035e0068c2706422f8a067c6f31126158491786b0812300cc534808983aa07040eb800f024a16cc0198089001a2264855812501220af435686f30eea1f42048c00d05ee016c31b872f213a3bac7118f691f1641f4033862f0b0a22b47b9884b090244da047c00d1376023a044c1d503ae003c09285b3041600cc04482b3057a1a646a78090816f0c7c1d5833e811f003404740b3801a0eac554409f801a0eac641409192fe1f0c8254089801a016c397909d1a9e42ac71180891cd6050c047ca8b062e2a6a044c1e303ee067402b8d15021203248f5407180e22fcc38a8bce80e31c4c38b8bd280d716a45f84033842a00cc1fe800f05420492019cd67001a00cc6a4800f024a353c855831f001a0cfc6318c5318e217b43d94033801a082c007812503c62aa454d8a6508120eac6a48ad30ab62edc2f68acb00862b1200ac2270c61003e105800d001e0854048800d001e0854047802301120054532803308160cbc0c383b11dae29e446a8aca801f0854007402b8c1a07843b185e911c5003e007802b0416003463d8b870332183439c90ab11dd00ae006800f1552027c41d400f801a01c400a800f215602cc10580f700d60034105802b156a299429487390c1a066455e85a30afd02ce0068071001e42ac059808904160c8c0068c1f16d21ce48a840b3801a2b1455a87150bda10e2035c323001a2da41d5840b176e01ac61a400f801e00540448323001a02041928bb8801f003400a800f15160c840408a78813f003c00a4081883609841d9893121460c343a282c9041a0f82038c20b010202240068071011a023e666801480e30034038888c811b32946398baa811300542be841b05860ff42b881e3011902060068a6515a601c46398ab480e3100430280e3002b085400a40318b3a42c41a54023801a265200ac00d002a008c19f80911535008e1058022805700340408aca804700540188023001a00ac0128091006700341f48a65156a18341d383ba80570034012806d006600aa036c00d012100ce006817d14ca2b4c55a8acb06fe332c1d38739120a) (ReplayFast.packedGroup 6 0x16cc09b81b9032206c40d28943040e054c2e781111a11053e14a817d046a00cc0f488471a9e081a079c0e7042600cc02f820f00420a5447483e901e60a3c6a888d30f5e353c135826d083d03ce10980330b660fa401088e9041e02a40738137032206c4299826b04da03cc20f8153105620b40888fef1fe607fc6a88715034104de29385688153474410980a900660ec41cf820f076a03ec09b831b044d04de09b831b01ad04de09b831b048104de2cb831b01c503ee0ad80fd027623b409b40a9837e075c05480fb16a611c423386f9055a457a07dcb530d961b5c23889590a5a1b542c940a9837e075c0e581d30426008407d80a90dae1bcc5a989df08e21a7c35840a985de05340798d6508e602a44a140fba1161be414a86bf01f60344184803d017208dc09040fb8d961b5c07385a506b647f401a806102be1b5489740a98a5e47f40b083cd05d9017e0ac80a90a6614bc05480a1039205448fe81610b4a0f3412782f080430e2c02f821301ce0084019405f8542039c07d8181023e0e2c2218035052a0fdc0b981930ed2083c45a8123029e110413e82b904e2068c0e0800d0cee098415a829d00be1b7480e884284e309c445142b9899606fc45185d10a62210c31484690a0d09f61b58363037e1cac29888a2829f039c07d814f0303054c0de8159063a228c13e85d1119a170c828417381ce06040b9815906b2054a15ac12f176e03fa153c3e9030a0a9c1128833074e0e7441587111fde15ac3e485b303650a9e0c283f7076244ac11c831b01f90a9610d823a854303ec36e84fc853712e4029883e85330b84386402f8a4e17dc01790c90ff2177435b8a1c801b003467e4297801a245a14ac00d05e50a4e0068cf6851f003484e4283801a25ca008c00d002109ce0068b4e84db0034855426b801a2702130c00d1a0d096e0068ab48497003454d4249801a301a120c00d16f108f60068c70847700346614235801a2d2a117c00d158908a600685ac844f00346294225801a2cba111c00d18f508360068c9c8417003464b4207801a32920fdc00d195d07e60068aca83ef003465d41f5801a2e8a0f9c00d193d07c60068c6883d3003466341dd801a30e20ecc00d1965073e0068ba6836700345a341af801a33220d6c00d172906ae0068ae4835300345ce41a7801a2e320d0c00d170d06560068a648317003460a4189801a322a0c3c00d155105fe0068c8e82fb003464a417b801a2a2a0bcc00d183d05c60068c3c82df00345b4416d801a30ba0aec00d1869056e0068bf4829700345e84145801a2ee209dc00d16ad04de0068bdc825f00345fc4129801a2c1a090c00d1669043e0068b3c821300345924103801a2d0a080c00d149d03fe0068bf081fb003457a40f7801a2faa07ac00d14f103b60068ad281d7003463140e3801a2c5a06bc00d18d9033e0068baa8173003465b40b1801a32aa052c00d1579027e0068c5a812f00346134093852a0a2478640919eaa3cc413d8f84811b03140a5905e81131d0c83e406980d22ba406e8af080d3036406d8bb280cf0b6c16e82df1cb50176149919a80670034019821705e6324c5a38cc90756019a019c033042e083c00682f300ba01a4044808d011700344e08870811300344e083ab229e0f945a58ae5165e1d8c38a8f8106560f1440e4069801a0bcc02e8069075602240458bab001a183420582f307ca1c2c376882b03223fbc407811112020c845fc408b801a0eac80a88d30f5e1c2c190808116ad02260068081122101a600682f300d201e418b8c7080f3003467e887080d30034472405d801a2e1c64a8b25081601143d38fef1916016e69d880e8067016c012805d001a00cc00683ab042e2d1c033d01511a61ebc385820f174d0176006805b004a017410b8c3d00ce083c5d54067801a0eac1f18c73194a003420b840b0f16024c4088737196e1be42d186a32135017602d805d042e083c00683ab202a234c3d7870b16d221c48e88cfc80bb003410b8b07041e0034572860d088a156c41588e91fde03ec3ae823b1019016e006802500b6085c64a405b801a016c10b8c9280b70034012805b042e3054475800d0c1a102c02e909d1ab610dc46488d101c23fbc3d680b5040a3574347405d801a23b463d860d081617c41f3853507f60174380839f01c21afc05a823d0a9e1e1202ec40b0be20f9c38586ed028a20aa02dc00d042e2c92019c21719910096006821705e5005610a8003801a00cc0078125004a000c0e581bf03a6016c02e801500d201e4693909d1c9a3f74033849d1fa901e60078125000606fc02e80150e5e12bc8984069801a11e435586af04960edc1b780691a4e427476a8f011c9a3cd4147845880d31cbc2578e0d0956165202ec00d00b6000c0e980250066005403480790e5e427402e4079802a000c0df8025001e04942ff852700f2164a034c00303a60094007908b024901767f08e4d1fba1284033401580b6000c0df800f024a022c8f1805d1c1a081c02c801480bb016c33291e30ce6000c2008605037e0094007812503c648bc7e0805c80b7000c0df81cb004a00cc00781250f1a01a402d8d4f076e0a9c356808f00d7106c83e830d05961b52034c5ff1a4e149c6ea912e80b7003402d878d0006074c01280330e5e4274033806900d6391c24d8e3a80d7128424e8fcc80d3))) (q (ReplayFast.packedGroup 6 0x2a8454180a706a902e605280970162004c8d78120816302c406e82fb002502c618f83a7080e02947818c56814f027c11c84ed01b902969048012813f0ebc08c4097842e004e00980a500da005404b80b9199a027c009831f0149025e04b84070812102c06e809f1a0a06b204bc013050621c40744013802603741d384070042025c14a80b907d220cc5db882b105a07ec7f787e11fe621d4058821301d210dc538868f1b321c4435f80d102c60c0c0e885b303b2083c05340138042025c14a80b907d2083c0d6840b029e027c009841f105a3fcc43a83130161053e0108317012d04de21491010bea0a340ce9051125a0dda098c42908a504be2e88624822f05ac44f811681b3054459c80d91855048654183171525041627384e51d8104062fb825681f7085407440f58cfa225a074c0f501d22c3a07ad209024103a6074831f148d03a610b812081bb082c06e820b24120c7c62540dd842e2ab206ac457110e1152053c7c9035901e61328310800701e41d5871507de0cf41258003014e038c12485f1202a10dc46788d1077e20643d6834d09620b4c11680d1054603aa03cc20f00f2084c07140a7826a000c036833f014e038a067c109044a31cc0d540b380da021e10c80cf1a0a04041258409010e05ec06783e700be36c47f2805f01da21c421b8d99030e1c440b180b2810f033c8268131010d033e080805f04b6101c6c5882d0fc2008c5db868f03f2033c0bd81c701b9033e080825b1b1620b43f080230d1e0344203805f14e21afc438818702aa13cc09b4087862e092a033d035203e0d22014c63d0d61008e01481350046028201fc13501f5008e7f28029026a00fc011817c807f081c1918171063e08f420d907d05860794186402980aa03b4014812f00420c840b8402980aa081c07a80ed005204140be832b074e101c10780d5019e08f4385882b1036048c0b34029816a081c1d383b5042608d407482bd041e1bcc067814f0e1606bc416831d0fc200fc0b8851f0052021a01fc067007e0cd411d40e9847205c411f8207074e083c10980cf046a165c01f81af04760c741a080e9006a04743674105842608d207ac05501da440411e80d58042025618b817080ab1e3414a8055002a003c3b9801880ab025414a88630bfa07e467487110202096c7f28055108e061a04ac29500be096c06a81f9212a061c1958295012a049439c90071fca065206ac0d50e220a540bd810100be096c20384f9108e08bc36c818681ab0a540bd810104b6041408580dd01aa061c0c9832101e9064e14a805f076a39b2094c3230315047e191817881f7054406e816c80ab21a43b981f900aa0492050c06d014103ce079811f01f604a471741818bea07120b9c12f028a03f43d380f681bb037411780df0201037606e80d9021d058672e824c82b71a3418241598d521c220a9c31f067d054606d80dd0071021e0b1808682770c7c075413784960c6c07a4129823e1214720411f81e603ec24d84831c6103ee24f849d060d03ce3598faf0942122c7d840e79e8209fc04840e19eca3de42718e68819708240d340b7842e0082059c8370736143a054c5f71cf5023e6268c650412317a040c171052a05ea01cc1290072085c51f403982524824173400b8bea4392000c00b00720f741e880010d7e065a009c05f052a0eac1d68013025e046c0be4013875a017c1078413073e023c80180810066056c48f80fd02760cbc009860d1b46051448480451fde081410181110322473489d83cf07ba375c52e408f8426017e02f80b3075a09cc040808f015207ac162821912c2223a059c05f0166038404080b681531c0c0368125001e0402050c0030431017e13683a700da096a02ec0cb00b900fe2f787a701be081c20387b88043474402f8213041e02a40738295001a00fc11a8021036e24240c28103176e0e9c1d6822501fa099c1ae4021852a084c01f823507d2008447491d101c6083c0d5800d00be02a4050822510660e9c415839d176e3fbc38881030f92346c1b482a703660914066845681430fdc079403f841e4744006805f07ee02a4010829507ce00fc46888d30f5a1ebc20f808702c60284079d12b048a0542050d1d100be02a413080b521e21e644bf86992096047c28640879b320a9201fc20f23a2003402f80a9026e028401f8d5b0e22054a01fc0a1007e04dc1f3820f23a2003402f83f70152008407382950476081c0d785ef1b160e9c18e882d0f7205643f080d103da058c33b8363010e090c1ac86c90069028609b91d100be039c14a832907a60cc43c581590e6e028411e82071b160e9c415881b048e0df4485812e8143017c09b83e7041e474400680a91ab61c0438886bf1b5a0984079841e807f04dc10791d1001a017c1fb82130152039c14a8571029e356c38087110d7e346c0a98dad0ed20f4c1ec83db066603ec050878b202e387434a803e82a70f9c1fb856f105a1b14130841e829f033c4768206826f0f9c107805f07ee02a401080e7052a0cbc20b878b0e7e1d140a7823b02a2033c09b85ef1bae217c4164151882e1e2c3a2873f0c4d053e1fb8d5b0e021c4435f83650e660ef209bc32f07ee0a5492c83ad025e02d411c90f104ce1722079cd311059017e14a80f30426017c147814e80bf083c14a80f3019e102c0be80e7042600cc02f80a90a4e) (q (ReplayFast.packedGroup 6 0x20cc5db882b105a040c7f78ff30f9221d40d98043021d01b61918057841e0152021c22b00ae010a034ce3f032e3ed202bc42f022900fe7ba81471ccd00a605080b7211200a401f80030142085409a92090f2203a2014c0a1016e00a43c886250dfa12cc80e404188e2037201fc3370f220282014c0570142000c09a8041007e01a40e8806d00fe1a5c8a0905301f61b8c014862680db04d407c850c80d300fc0e9804100ae028410a813500d2467c03f902500a21a5c8fc90530d620464336866b0dc63cb40dd8071007239f4765811701b101a6020803f1b9e074c02b80a1042a02dc001813500da02741bd8e770502231c829808500d1027605b8135037a2d4c0d8812480db04d4029865b00cb33fc39a403f8082015c05080b7026a0194100806d007e38b40ca8e250cde1ac434a8e3d0ae63364092403f8d42467c4c0869702321ac482986e3007d01b60a18013035a39bc8cf8e7480cb05240a38df5033a05546f8919f1bdd010602b80b7018a03b40208065029237d40ad8df680cb39dc6f981871cf1010605b8147028638d470986bb1c7238dc10f875900ca06fc0e583b71c1601b419e807302ae01041af880120b602741d240ed80ae028405b8003026a03fc03f80bd00a603dc08980ed028e3a4c1bd81d91d39044e09a80f881ff015c05b8135023e03fc67f80530225047e0a081391cee39d40d38e788227015c05080b7000604d407b80ff01f3482446340f7828204e406740c5814202dc3a080b124122282042c2c3061e0c346aa82ea80af03dc09a80a1042a000c0428da70216437c02c8057022602dc01e8991065a028405b8135000603dc10a80850226042c6d390df00ae016401e8991018a1894335828a818b02dc01e86f30659021609a80f70226028405b85f5010a016487284290de600f2042c13501ee028405b8003018a02143ea40c58bea044c06290ed006a0e4c09b85310a561f544c08477007a18e407c4113809a33fa07bc0a1042a04d407b804d017a041c03f873481ff03fc0898e9d033a3a62089c15b034e3a5207fce9b1d2e068c75140f78142085405b800301ee050409e81350bb6466c08380ff007a3894791819522f638b408988b10d2e04640278087064a2f0a08cd1170ac903fe02c906081ef02dc07b81491d36004c0d681871d263a548cf8e9c81ef02dc7018e01033a05540ad8dff1bfa467c70240ed9c9e394c0ec8e54819f39bc73c81d91ced02de0018135016e17042dc85bf001e049404b80ed01ee033c19183250072428407e40f7816e17042df81350b72003c092800301da025c07b81a1025205fc19287670296428411140f7816e17042df81350b72003c092800301da0c9447380ff03ea21e463981f281db04d404b8153063e038c47381f0801f003c09240b7814216f40ea8623016e08540018135066e059c074cda71bf502de90480a08153236c054407180e246bc05b40a1826a000c05040b7826a48245344071864a01c2027c31f064a2f12001c211009e04d404b8153063e000c7f2823c809f084409a809702e2013c892802319ba047c0948323080e21c401c409f844641ec0f9404f99ba013a012c12f0b21005608c8025013e083400a8021012d0056203818910e2043c05b8014813f009408c80ed00aa04ec074810f013e21c40c4409f82320094074810f01ee027c07540f781da474402a409f8636027c07b40e981da03a209dc40b041e06a2076c13b21420c9407b4025823208ec01180ed031200946a4878d0da6043c6ab812511ce07da08cc16d0406482408c4203842e05b20fac0c314c207d418f920916e905a62da8c228187085c0fa40318c1a17c420581e107d21d8c8c380310056148c2ce88c911a205a41018fef04421eb43e382050d1e030c00384dd0f7d05be0b78317048100c60189188841705e40ee816f0b2e00e2104ce1f05f1081e0f8831b01fd080e4ed828683f7014c06a41f983f207ec7ce81951f9107ee0ce81931f4907e67dc8f9302aa3eca0f6c4790d49079e23c822883cb11e42314013892e004a0ecc495002507462898012838f16a400941c58926004a0e0c435002506e624e80128363168c00941af891a004a0d6c48b0025069e2448012834b121c00941a3890a004a0cec4830025065e2408012832b11f4009419388f6004a0c3c4a10025060624f801282b7126c0094119823208ca017c78f005d01be037815a82fb04d400a417b8cde0a6a054c0a901d905c6109801482d717c4470416789ea0a32082cec9020a395a0aac48f0025053e2f485f10205051614b82490636051209bc1e7030104861d58a9e8173085402a40998b160262032c0b900c901b670481471bd500fe6f9806d040200fc00982150b520362036c06d0c4637ea036cdf3007f04d40368015007d0466191836081f70c941918bb2807b00f4263801281e7139412c40ed852a025a074c21300a90376896894c817305240a18e64816313140798012814b038473184e11cc9025e0368054810f10cc009405580aa025c38180a480ab096c203805501da0fa402f8087012e02c40fc841f105a3fcc2a680a51a4e23d43888d53045d02c602a80ed04b6101c02f8bb6814f0fe43be40a5810e003c00c4097802a021a009c01309ea025c0098791026e004c07d8097014a0f9c0588a93081202e455f8871062e) (ReplayFast.packedGroup 6 0xa041d0e3000501e62de800280d716dc00140618be6000a02ec2170005015e2e0800280ab1e4400140458422000a021c625000500ce31080028063187c00140238bea000a010c623000500568298002801b000c31180b08007028402a8021000609dc0508055001a00c43f240038062028402a800d0836247c022805d0086000c0338173006602d40538023002a015c050805511f206d42ab86608047028402a8045030a02d4011823f064e03c40a691cc8047028402a80b50836247c00ac10d0a35000e02b826b001a000c048800d08361e2c39e80890142015402285b3123e0174011804303d605cc05a801500c2025403587d100f20f8404181830b0e237435e40958d5a1be433a803c80c3028402190f7095e19cc37c40158b6619842998915086d000e20d878b0e7a028402a80450b66149c02b826b123e008c1cf829304c209b405a8213030a198404e8003032214cc03c823f11f204440a680610aba07fc0b587ec801b015c006802301420154022803100ce000c2f88095028a0ed402e80150f4e05e41d3839d0f7229c4052820b0e2213942d980cd06da3d7c83c90ee80bb028402a805d0089025603380230006015c006887101ad008e018802281270adc4bf80b08123019c001408b8a5e1642042c2cd0f0d02060628093012100c6033803080db1bcc166815880d33dc40bd8f5c80cf084c05b406380c6019c6df818719c1019e0dc815b19c9018e0428ce280bf0204034402f95622a7c0338ab68033015417d8aaf017229241b7805f14be01543c88019158e46bc611802f0b7a04943b38ac08033017c52f80550f22482454a841100aa0e9c5db8ac10b2e16bc00c405b94e6021c53a403989fe0c0c27e9223099a22142c8402f805e015410a803900c60e9c20384f900aa16dc02d842900a9016e6c5882d0fc2101c02a8ac713c61054056403980aa16dc02a803918462ada01cc0550f4e4224557402f80aa016c00c808b042a00e4036802f150e1e3c546918920f6234c53f87af0e06362c540402f80b6006402a8215007201b402a802f0e462a3454084150f95022e02a805b00320254543808b151a459410a8039082a20b46ab8833150102560458a8d00b600646ab8a81080e278a045c05b0032018e080805480b7015402f8a5500b60bec540405f8422015202dc05511da085401c40578142015a022c0cb00be016c04587650042027c022878b082e025c1e583d320fa04d403186f90d5e02ac1cf80f501ca084c00a8095000502ae02f805b01160084022878b082e41f4109800d01c2000a031c08b00be1afc03182130165018e02287830de61afc02f808b0eca027c3c5841707960f4c83e800d0426000c5388bbb046e0e7c0b180d1016a1f041ad846f0575011604587650042027c02d80c3019602ac0f183f900c6011437c40639afa1abc0fe806301ba0dc470f40ab8196022c3b2802100b600c432188c501560c4c42880628157022c3b2802100b600c446286430196030c3c480e3073e02d405586f30dce0aec118919a8157032c04587650042027c02d80311a5623e4001805f012e04d437c86af0256039400a8095812a02aa072c8592335038e001808b0042017c02d803104d603860a7876b0415032e045805f042600c413582610fca2edc10340458196350402286b901bb0b3c44e8f2a8197190c46286e709961f54301842a8167000c018826b0165030e04587650042016c1eb8405082e1e0432188c50dfa1bec37386950d7e466c26587d50f0e260430186af000602ce1308a70813f084c02d8032812f07d406581ce8117022c011805b001e00c2045c023042600c202dc05b1a9e008a02dc08b012e016c0014097813e07ac018808b00be02cc04b829304d610da059c1eb0166008406181eb006205e43d38317041a0c4c11340c3881e278a04fc08b03d602cc01885f107ea017c06181f308160e9c8118a71105a1f840108d4d02b9025e38981f48117022c0b880308117017c0b88003011609b40bf826b176d017e107809700aa05f40188023029e1d94001805f051e0e7404f40d7867e0c5c0c540c581ce3c6205bc215012e05c2034c0691f3d012e025843c814f0ed401940a594e2139c41e40859b7a06046e440818102064c0d28e2a810338cc0e28f9480e3038407980a480db0f9c1f280388027004c7d38fcb038a3912009c0131f3e06e4715401382aa004c71f405b8426025a022c32f0826048c3e78d7b246e09a444d911102ee029c0728385033500c60018071041e00846a7806d0626003414a813502de011404081dd006201740ae4045862e035c11e80451fde016a036c071052a353c01984170f161d1439f8021041e04d4001806d010a0054055809502dd02ae0f487a702b900560758317002902560558095047902ae3d3803103b9027635687b6810b0ec419781231b46483448f8311079e1802036c41700e200846a7803307621e2c3a2873f02ea01b40a28175082e1e241d8832f010a0a4408e803504aa063405583cf05f21bcc37440858762142c367820909a621dc086406d82460bf40c6831080870a5402a40038006010c01080388007086400180548087010c112806d0212025c18b80e302360c8407e406d8086089418b80e3200601b4038c0a100a901b619e803280870dbc01183a700da06ac20383e505a2)))) (q (q (ReplayFast.packedGroup 6 0x1e0298571000e02f403d807f02f6222c7db87551f71001e25684b71de209d476140058006014c00081bd03a60724035857108ba01dc34991a502f600147738ef50512001c0f2802f10963bdc44a865703d9001e0358ee708ba46946a7867d111625541b48bcc800b000c0de806b08ba46940bd869300ee07242b8800508ca0dcc1298849109a441c404819f04ba055c38d4005800606f4035845d234a05ec349807703a615c47be800503ca00bc4258f7f112a195c14281ec800b05ec7be81a31ee9000e03581bd0002001401789df0006353c02e8067000e417c6e080290031002e0ab8009a23e0792002c001037a074c0e4805d001201fc0058d4f00a202f43a08037009a001400a8e631d6a3b847878f3702ae087403980171d1a03041d288011ece09e4037401780ba0024000800b000a00540e981bd1dc2353c3a08f370ae201140e48eb5002e0de47b58d8319f200cc7b6401780e60144787821d02ae01fc05e804d1cc600dc88587d70fba0e9440380c11d1a231c17b8f670d1a097a00ac1c9000201ac04c800b1a9e071c1d683a717b1001600b800b02aa0174004807f000202f40268d4f0e82014403581c9013206f40338015005e00140128ea91d5e04141b9827b17ad00960aa853b068a009473082991e91009613d805b17ce2f6457980db06e6396200bc00b02aa0174004807f000202f40268d4f0e82014403581c9013206f40e98067002a00bc0028f3b1cca01c475c8ee51ef208743348073003214ec1708b3900961f3406981648017119c004c1bd00d62d4a003c01f004e02f2000c00100d60292000c06b039202ec05780c50132353c0e98067008a0024003802d002e000401281c719360e9c0058f5e804b01547e54017804a005c7ba40258132202c04e8024805b01ac0e480bb015e031404c8009000e353c0e98067008a017404e802d02aa056c405803f004b071c012403f805e01ac04c80010a3e042c73981c701b100b603580bb001202740e480af018a0264003802f1a9e074c0338045005a000437c402d8e5e202c00b812d004b32f459c8871190d005e1d58500801300bc03581c9017602bc062809903a6019c02e80190012027400b8dc10216147c39790c71f4a13847ec401780d6027400c80991a9e055400b872f218e00947b44017805e000428f810b002d002603581c9013202ec6a781d300ba00247af8f97004b071c1d38ab0802f05540ad8fa909ca39ca004c0b5000e019c05d80871496135c343802f00d600240858a870376037c32e80ce801302d405d8d4f1562019c017806b002e0bbc004905e802f0aac1578239154a0e84005cf7703b23dd2004c0c700ce292c017800b05da2a941ff89031599001e05d84d70d0e02d40578277005e019c03581d1002e0abc15882a90012001410e80250382021c01f82d107120bbc024802d20be023406380c900161fcc05f82ed0616063c1ff80411d1e3ae40de80071dc901060208e9b1e8e3b1c1a282ff188501063a887570e5e3f547e981f90066460a01fc0bb00ce00bc13b80af016a135c34381d1002e0abc1588025010e353c08581bb00e20e9c60d402589ae3d7c0128e6f05de0542012cf9b000a0b7410e802d20be023400580bf1d26063c76080470d8606f43f980071ddd005e01786f8800300fc050802f00d600040658e5d025600cc02c8842800301040128697007e1ac46a7802f00020f0c87882c312fd000601780250d2e00fc3588067063a353c020805d00c208fc1da806b08e6000401a84d3012e076c00b806d0106460a036c0c309a201b204bc4730002162c2ee80838066004a030c3b5056625fc1318003021643442a14041804a1a5c01f86b1076a01ac04e831d01421e6c05780a3016a000401a84d3039206f41b48e870e5647dc383403f8cda19c401f8579016500fe03580550086175402e80a70d5a19c4336802f03960e6c870835114d10096035803f004a3cb40df8b52804b00fc050802f00d6027402a8043019a00942e9858f037e3a1c36a881f0d7900fe03581b716a500be03580610392020c04c81bd013a0104022805d0d7e019c04b86f30086024406180250ba6177c743879b0966142c1b48d4f011a026c01f802f1476156c528402fa18e00bc4238407024d00fe1d5803f1572051c0aa8e628137026c0588c8d18fa32440e883a7038e3dd2058c09b016231d44918b1a816344e41f489068137431c54f86c71555026629380d0812f015437e408380c201ac02986750106018e02a804280c301ac0208061012e026c05880630132028602a80a0813301ac0af91c301322d3204dc6f30142024437f409780c201ac84986f309564074021406180d600f437980b70025010603581bf13be06fc0e581d300d6038403180b1007a027402080612262149c04b809b0d361c8446b9070808300f403180b102be3ab4277804081c301ac0e986f3014202440b0801281bb037473e81431c7503760a481471bf1002e08580c70fcd000e005800281af07ec0014025804a000a06ac1690005034684c8002819b04bc00140cb8262000a062c0d50005030e14f800281730bec00140b79182000a059c2c1000502b60b38002815726e400140a7a412000a052d089000502862d78002813f1c3c001409d9846000a04bca3d000502561c08002812310a400140898d12) (q (ReplayFast.packedGroup 5 0x548d2802d01160e0c0048007000a164429685d902f6165400583c91ade0e3c164853f0eb21d5c7de400b8eb23d12004c00300ba000400a8053039200a42b8806b039206f4001805d000200548d2817b000a001c0058011005e005c7a78edd1e9a195c03a8685001207944258895075207b200bc7591dbe005c3458f52802f0e9c00440119d621d64759400b800e06f4035805d0002000c00a85910a5a17642ca91a502f6022c02981c90ae200ec03e83c91ade0e3c05e803506de0b2405f853f00161d642b880110eae3b42008c0110eae3cc2008c0110eae3bf2005c00b1dea3b34797801180ea055c00b400b80161d54767400b8d0a00243aa8ef8801301d40054007800a000c0de806b00ba000400a91a502f6074c0e48571000e004479e8ebb1dce3dbc7be83c902ae01d4342836f0011004603581bd00ba000400180150116001c1c180bf000a16442ec91a502f6165421881d3039215c400880691e7e3af4774803b0792055c03a8f1506de005e885821d008e006a008c06b037a01740008003002a022c0038383000a164429685d90b2a46940e980111e720f246b7838f059214fc3a98f72802301ac0de805d0002000c00a8007005e022c1c180050b2217642eb85d10b2a46940e981c90ae21a1400883c906de005c13787531ef63bac75f86b500ea41aa00bc69d08820212008cedb1e7601d43a98f4104de135c0084007800a000c0de806b00ba000400a91a502f6074c6a783c91e7a3ce40d38f3e800b06f4035805d0002000c00a91a502f6074c0028007004a005c0ce81a71eed005e01280070d2601dc002821f037a01ac02e8001000600542c885d1234a05ec045859503a607242b8838303ca00bc422884910de079c00b80271dd1005e2b8869300ee0794425889504a605ec3a9801704de1cc47f180810caa07b200bc07709ae110400b801121dd009e05f817b1d7a055c29e83a51f0a011c1378039004e3c52012c0070d2601dc00281bd00d6017400080030ae200b40f2884d10121d5c3ac845f002a46940bd8595004a3bf2016c00300ba000400a8053039200a2003c00300ba000400a80530392001c014c06501ad001e0038005000606f4035805d000200548d2817b011607241c1802f00521d647794029817e087c2c885d1234a05ec2b8807306e61d64762815722161f5c3ab83a51f7a011c13780391e3e009e0778666800f00140de806b00ba000400180150b2a4694029843103a6072475b8ee300d2001c3a98f73004b19e400bc0d52071001e33e888b1e223dcc13f813e800b01740008003002a06f40e981c900d600140038f6e802b014c03f84ad0179) (ReplayFast.packedGroup 4 0x18343f7902d0fda1f8405380b9000a407439b845d000e148c2c08199148a003410d4007800e29d2006c7ef205a1fb4291800d0a7a15ea006c3f503be17b43f08ff31d2207bc26f876e8017000c02b809c800f0c6c54b40038002000c055400180d6001c00580110046024400080a10026005402c84f101de04ac2fc800d08e600d200ac011005e0222009c00b0022008c0178067108601746e3919a8023002c00380a100d60154022805d08aa029c1a98094801701ac0008007002600cc0358062800f13a400080571a8a001c35580a1008a0174255845b003e007428680a70265001e0009092800b01543c14003801201ac02e8031004207340eb81d5001e015c03c80030cb2001400880151162260434b801d020e001c05c878907a60f2c1b3801701ba002c7bd8e23038a3da2003c79f11e2001c12881c2802f0cdc863401580421bf2008c00900ae01ac03c81d50042000c3c180b920e9000e02f8e5d0005002e1d381208013029403c805700ba02b2003c0a90ef1000e0048003000e069472440099f9e3ed40d78e3e800f068c001400580f201ac50d40039f7e0604719400180d601740de8001000600548d285950b22022c2ec852d000a001c004802d0706002c7a184b7079235bc1c782c90eaa14fc7dc400b8002000c0de806b00ba))) (q (ReplayFast.packedGroup 3 0x27c02b809d014e02940028067063e002c00380b9011d001e0018055013e029c000800501b6248c00386bf209e013a005c3e916222c4c291859d0056266c26c8fca8013000c02a809f00ae029c05280450002001403381f5050e23443d6831f16e634cc56c40078d1e1f8c43087df0be21d8c29187130b3a205426d88be8003000402e8124800b01740018057000a02ec357803d0012015404f8fe3014e000c35780bb00ae02e404940058016001453d80a706362a72002c055000a001c306880d0222000c02b8094800f01140034005808a0014003ca53014e0c6c52b400580aa002400c8001001e000c02b809f0086) (q (ReplayFast.packedGroup 1 0xc000800500ae029c04e800700120c7c5bd4009800e000c02b8055013e02740538001000a0c7c635876701723152003c001001218340f0800300aa) (ReplayFast.packedGroup 0 0x8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38545 : (runProg 6 (evenMask 217) (s38545,get4 s38545 0) p38545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h32 h60 h64 h76 h80 h103 h104 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u127 (R u120 (R u103 Z2821 103) 120) 127)
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s38545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z746 u16 16),Z4562,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),Z5422,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6740 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z994 24),Z4801,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z7017,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z4021,Z292,Z292⟩,⟨(R u24 Z1155 24),Z5093,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1975,Z6066,Z1975,Z1975⟩,⟨Z2893,(R Z7396 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4278,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2215,(R Z6446 u64 64),Z2215,Z2215⟩,⟨(R u127 Z3244 127),(R Z7714 u119 119),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4650,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5452,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2477 80),Z6833,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨(R u76 Z172 76),Z3817,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1018,Z4828,Z1018,Z1018⟩,⟨Z1838,Z5691,Z1838,Z1838⟩,⟨(R Z2626 u119 119),(R (R Z7151 u64 64) u104 104),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u103 Z335 103),Z4136,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u32 (R u24 Z1212 24) 32),Z5120,(R u32 (R u24 Z1212 24) 32),(R u32 (R u24 Z1212 24) 32)⟩,⟨Z2083,(R Z6138 u104 104),Z2083,Z2083⟩,⟨Z2982,(R Z7539 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z539 76),Z4342,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u32 Z1414 32),Z5292,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u60 Z2248 60),Z6546,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3325,Z7748,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4754,Z924,Z924⟩,⟨Z1750,Z5512,Z1750,Z1750⟩,⟨(R u113 Z2510 113),Z6863,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1065,Z4869,Z1065,Z1065⟩,⟨(R Z1867 u104 104),Z5805,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2754,(R Z7249 u104 104),Z2754,Z2754⟩⟩,⟨⟨(R u24 Z363 24),Z4183,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1311,Z5172,Z1311,Z1311⟩,⟨Z2156,Z6238,Z2156,Z2156⟩,⟨Z3041,Z7585,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z4388,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨(R u29 Z1475 29),Z5330,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2286 76),(R Z6610 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,Z7789,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z967,Z4777,Z967,Z967⟩,⟨(R Z1788 u39 39),Z5553,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2528 49),(R Z6963 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z269,Z3983,Z269,Z269⟩,⟨Z1114,Z5066,Z1114,Z1114⟩,⟨Z1936,(R Z5998 u104 104),Z1936,Z1936⟩,⟨Z2778,Z7343,Z2778,Z2778⟩⟩,⟨⟨Z455,Z4230,Z455,Z455⟩,⟨Z1353,Z5212,Z1353,Z1353⟩,⟨Z2181,Z6378,Z2181,Z2181⟩,⟨(R (R u60 Z3078 60) u64 64),Z7690,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4447,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z6690 u119 119),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3452,(R Z7841 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z776 u111 111),Z4570,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u32 (R u29 Z1555 29) 32),Z5429,(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,⟨(R u45 Z2383 45),(R Z6756 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z998,Z4807,Z998,Z998⟩,⟨Z1826,Z5619,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R Z7099 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,Z4027,Z296,Z296⟩,⟨Z1191,Z5100,Z1191,Z1191⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6082,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u113 Z2928 113),Z7495,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z503,Z4314,Z503,Z503⟩,⟨Z1395,Z5245,Z1395,Z1395⟩,⟨Z2229,Z6510,Z2229,Z2229⟩,⟨(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),Z7725,(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3261 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4666,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5471,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3822,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1025,Z4833,Z1025,Z1025⟩,⟨Z1846,Z5755,Z1846,Z1846⟩,⟨(R u120 Z2661 120),(R Z7180 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4143,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1254,Z5128,Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R Z6154 u119 119),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2992,(R Z7543 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z544 76),Z4351,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u60 Z1422 60),Z5301,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2256 60),Z6562,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3331,Z7754,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,Z4759,Z930,Z930⟩,⟨Z1754,Z5519,Z1754,Z1754⟩,⟨(R u113 Z2514 113),(R Z6873 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4883,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u120 Z2763 120),(R Z7267 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4199,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1323,Z5181,Z1323,Z1323⟩,⟨Z2164,Z6270,Z2164,Z2164⟩,⟨(R Z3049 u124 124),(R Z7607 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4402,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1483 29),Z5335,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2302 45),Z6630,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,(R Z7800 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,Z4784,Z979,Z979⟩,⟨(R u103 Z1797 103),Z5567,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2532 49),Z6987,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3992,Z277,Z277⟩,⟨Z1140,Z5073,Z1140,Z1140⟩,⟨Z1946,(R Z6014 u119 119),Z1946,Z1946⟩,⟨(R (R (R Z2808 u39 39) u56 56) u63 63),Z7347,(R (R (R Z2808 u39 39) u56 56) u63 63),(R (R (R Z2808 u39 39) u56 56) u63 63)⟩⟩,⟨⟨Z477,Z4246,Z477,Z477⟩,⟨Z1357,Z5217,Z1357,Z1357⟩,⟨Z2185,Z6394,Z2185,Z2185⟩,⟨(R Z3180 u64 64),Z7694,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4463,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z5384,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2335 45),Z6713,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R u76 Z810 76) 80),Z4597,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z5436,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2440,Z6807,Z2440,Z2440⟩⟩,⟨⟨Z147,Z3794,Z147,Z147⟩,⟨(R u24 Z1002 24),Z4814,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z7121,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,⟨(R (R Z1198 u88 88) u119 119),Z5106,(R (R Z1198 u88 88) u119 119),(R (R Z1198 u88 88) u119 119)⟩,⟨Z2041,(R Z6098 u64 64),Z2041,Z2041⟩,⟨Z2946,Z7513,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4319,Z512,Z512⟩,⟨Z1406,Z5270,Z1406,Z1406⟩,⟨(R Z2237 u111 111),(R Z6531 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7734,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z904,Z4686,Z904,Z904⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u49 Z2497 49),Z6850,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3830,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1035,Z4842,Z1035,Z1035⟩,⟨Z1853,Z5772,Z1853,Z1853⟩,⟨(R Z2678 u124 124),Z7220,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4162,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),Z5136,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6194,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2996 u124 124),Z7554,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4369,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u76 Z1442 76),Z5317,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2270,(R Z6570 u104 104),Z2270,Z2270⟩,⟨Z3341,(R Z7770 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,Z4766,Z934,Z934⟩,⟨Z1758,Z5526,Z1758,Z1758⟩,⟨(R u113 Z2519 113),(R Z6893 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5962,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z7280,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z390 80),Z4206,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1335,Z5196,Z1335,Z1335⟩,⟨Z2172,Z6358,Z2172,Z2172⟩,⟨(R u60 Z3062 60),(R Z7614 u119 119),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z606 76),Z4422,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1487 93),Z5347,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z6651 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3417,(R Z7810 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z985,Z4789,Z985,Z985⟩,⟨(R u103 Z1808 103),Z5579,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),Z6994,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨(R Z1145 u88 88),Z5079,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1957,(R Z6026 u64 64),Z1957,Z1957⟩,⟨(R (R (R Z2812 u39 39) u56 56) u63 63),Z7363,(R (R (R Z2812 u39 39) u56 56) u63 63),(R (R (R Z2812 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4256,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1363,Z5225,Z1363,Z1363⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨Z3195,Z7699,Z3195,Z3195⟩⟩,⟨⟨Z696,Z4486,Z696,Z696⟩,⟨(R u29 Z1508 29),Z5398,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z6722,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z4603,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u93 Z1593 93),Z5444,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6829,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z164,Z3810,Z164,Z164⟩,⟨(R u24 Z1006 24),Z4820,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z7139,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4130,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 Z1204 24),Z5113,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6118,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2965,Z7519,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨Z1410,Z5278,Z1410,Z1410⟩,⟨Z2242,(R Z6538 u104 104),Z2242,Z2242⟩,⟨Z3319,(R Z7742 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,Z4704,Z920,Z920⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R Z6859 u104 104) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z186,Z3858,Z186,Z186⟩,⟨Z1039,Z4859,Z1039,Z1039⟩,⟨Z1860,Z5796,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R Z7240 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4170,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1299 93),Z5158,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6214,Z2150,Z2150⟩,⟨(R u60 Z3009 60),Z7579,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u76 Z593 76),Z4383,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1469 29),Z5322,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u76 Z2277 76),(R Z6586 u119 119),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3355,Z7779,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z4771,Z958,Z958⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R Z6924 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨Z1105,Z5059,Z1105,Z1105⟩,⟨Z1925,Z5978,Z1925,Z1925⟩,⟨(R u120 Z2774 120),Z7313,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4218,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1348,Z5206,Z1348,Z1348⟩,⟨Z2177,(R Z6370 u104 104),Z2177,Z2177⟩,⟨(R u60 Z3072 60),(R (R Z7629 u64 64) u119 119),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u76 Z611 76),Z4435,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1493 93),Z5356,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z6666,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3425,Z7824,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z990 24),Z4794,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z7010 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,Z4009,Z288,Z288⟩,⟨(R u24 Z1149 24),Z5088,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1971 u104 104),Z6046,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120),Z7380,(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2889 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨Z495,Z4267,Z495,Z495⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨Z2209,Z6426,Z2209,Z2209⟩,⟨(R Z3206 u125 125),(R Z7707 u104 104),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z714,Z4495,Z714,Z714⟩,⟨(R u93 Z1532 93),Z5410,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),Z6728,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z747 u16 16),Z4563,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u96 96),Z5424,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2364 109),Z6741,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z995 24),Z4803,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1823,Z5612,Z1823,Z1823⟩,⟨(R u49 Z2577 49),Z7029,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z4022,Z293,Z293⟩,⟨(R u24 Z1158 24),Z5095,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1976 u104 104),(R Z6070 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2895 49),Z7490,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4295,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1385,Z5240,Z1385,Z1385⟩,⟨Z2217,Z6494,Z2217,Z2217⟩,⟨(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),Z7715,(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3258 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4651,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5464,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2480 80),Z6836,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨(R u76 Z175 76),Z3818,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1019,Z4829,Z1019,Z1019⟩,⟨Z1839,Z5696,Z1839,Z1839⟩,⟨Z2628,Z7152,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z336 103),Z4138,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 (R u24 Z1215 24) 32),Z5121,(R u32 (R u24 Z1215 24) 32),(R u32 (R u24 Z1215 24) 32)⟩,⟨(R u45 Z2084 45),Z6142,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2989,(R Z7540 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z541 76),Z4346,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u60 Z1417 60),Z5293,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),Z6550,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3326,Z7749,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4755,Z926,Z926⟩,⟨Z1751,Z5514,Z1751,Z1751⟩,⟨(R u113 Z2511 113),Z6866,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3864,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z4870,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,Z5809,Z1868,Z1868⟩,⟨(R Z2757 u56 56),Z7258,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u24 Z365 24),Z4194,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1315,Z5173,Z1315,Z1315⟩,⟨Z2157,Z6242,Z2157,Z2157⟩,⟨(R u127 Z3042 127),Z7598,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4393,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1476 29),Z5331,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2289 u124 124),(R (R Z6614 u104 104) u119 119),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3375,(R Z7795 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3715,Z88,Z88⟩,⟨Z968,Z4778,Z968,Z968⟩,⟨Z1789,Z5554,Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z6982,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨Z1127,Z5067,Z1127,Z1127⟩,⟨Z1937,Z6002,Z1937,Z1937⟩,⟨Z2779,Z7344,Z2779,Z2779⟩⟩,⟨⟨Z459,Z4231,Z459,Z459⟩,⟨Z1354,Z5213,Z1354,Z1354⟩,⟨Z2182,Z6382,Z2182,Z2182⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7691,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4450,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z5377,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2331 45),(R Z6694 u119 119),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3454,(R Z7844 u119 119),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z804 76) 80),Z4571,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u32 (R u29 Z1556 29) 32),Z5431,(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,⟨(R u45 Z2386 45),(R Z6771 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z999,Z4808,Z999,Z999⟩,⟨Z1827,Z5620,Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z7106 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z297,Z4030,Z297,Z297⟩,⟨(R Z1195 u88 88),Z5102,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R Z6086 u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2027 103) u104 104) u111 111) u119 119)⟩,⟨(R u113 Z2933 113),(R Z7497 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,Z4316,Z504,Z504⟩,⟨Z1396,Z5249,Z1396,Z1396⟩,⟨Z2230,Z6514,Z2230,Z2230⟩,⟨(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R Z7727 u119 119),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127),(R u127 (R (R (R Z3263 u111 111) u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4667,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5474,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6847 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z179,Z3823,Z179,Z179⟩,⟨Z1029,Z4836,Z1029,Z1029⟩,⟨Z1847,Z5756,Z1847,Z1847⟩,⟨(R u120 Z2666 120),Z7181,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z343,Z4151,Z343,Z343⟩,⟨(R u29 Z1255 29),Z5129,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6178,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2993 u124 124),(R Z7544 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z545 76),Z4352,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u60 (R u32 Z1426 32) 60),Z5305,(R u60 (R u32 Z1426 32) 60),(R u60 (R u32 Z1426 32) 60)⟩,⟨(R u60 Z2259 60),(R Z6565 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3333,Z7761,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z4761,Z931,Z931⟩,⟨Z1755,Z5522,Z1755,Z1755⟩,⟨(R u113 Z2515 113),Z6876,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4884,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5935,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2764 120),(R Z7269 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z380,Z4201,Z380,Z380⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2165,Z6274,Z2165,Z2165⟩,⟨(R u60 Z3056 60),(R (R Z7608 u104 104) u119 119),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4403,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1484 93),Z5338,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),Z6634,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3390,(R (R Z7802 u64 64) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,Z4785,Z980,Z980⟩,⟨(R u103 Z1798 103),Z5570,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2549 113),Z6989,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨(R Z1142 u88 88),Z5074,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1948,Z6018,Z1948,Z1948⟩,⟨(R (R Z2809 u56 56) u63 63),Z7350,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z478,Z4247,Z478,Z478⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨Z2186,(R Z6398 u64 64),Z2186,Z2186⟩,⟨(R Z3181 u64 64),Z7695,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z671,Z4474,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5385,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6714,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 (R u76 Z814 76) 80),Z4598,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1590 93),Z5437,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R Z6810 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z148,Z3797,Z148,Z148⟩,⟨Z1003,Z4816,Z1003,Z1003⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨(R u49 Z2591 49),(R Z7129 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z4122,Z308,Z308⟩,⟨(R (R Z1199 u88 88) u119 119),Z5108,(R (R Z1199 u88 88) u119 119),(R (R Z1199 u88 88) u119 119)⟩,⟨Z2043,Z6102,Z2043,Z2043⟩,⟨(R u60 Z2958 60),(R Z7514 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z524,Z4321,Z524,Z524⟩,⟨Z1407,Z5271,Z1407,Z1407⟩,⟨(R Z2238 u111 111),Z6533,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u120 Z3304 120),Z7738,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4687,Z906,Z906⟩,⟨Z1723,Z5488,Z1723,Z1723⟩,⟨(R u49 Z2500 49),(R Z6855 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z183,Z3848,Z183,Z183⟩,⟨(R Z1036 u88 88),Z4843,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1854,Z5774,Z1854,Z1854⟩,⟨Z2681,Z7221,Z2681,Z2681⟩⟩,⟨⟨Z347,Z4163,Z347,Z347⟩,⟨(R u93 Z1287 93),Z5150,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,(R Z6202 u104 104),Z2133,Z2133⟩,⟨Z2997,Z7559,Z2997,Z2997⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨(R u76 Z1447 76),Z5318,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u76 Z2272 76),Z6574,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3351,(R Z7773 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,Z4768,Z936,Z936⟩,⟨Z1759,Z5527,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z6894,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3879,Z249,Z249⟩,⟨(R u24 Z1096 24),Z4896,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5963,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2771 120),Z7285,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4207,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1337,Z5199,Z1337,Z1337⟩,⟨Z2173,Z6362,Z2173,Z2173⟩,⟨(R u60 Z3066 60),(R Z7619 u119 119),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4423,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1489 93),Z5350,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6654,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3418,(R Z7815 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z986,Z4790,Z986,Z986⟩,⟨(R u103 Z1809 103),Z5588,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z3999,Z285,Z285⟩,⟨Z1146,Z5081,Z1146,Z1146⟩,⟨Z1967,(R Z6027 u64 64),Z1967,Z1967⟩,⟨(R u120 Z2877 120),Z7364,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4258,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1368,Z5226,Z1368,Z1368⟩,⟨Z2197,Z6414,Z2197,Z2197⟩,⟨Z3196,Z7702,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z708 80),Z4487,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1509 29),Z5401,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),(R Z6723 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z830,Z4604,Z830,Z830⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5447,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6830,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3811,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u24 Z1007 24),Z4821,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1835,Z5673,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R Z7145 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z329,Z4131,Z329,Z329⟩,⟨(R u32 (R u24 Z1206 24) 32),Z5115,(R u32 (R u24 Z1206 24) 32),(R u32 (R u24 Z1206 24) 32)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6126,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2971,(R Z7523 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z533 u12 12),Z4332,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨Z2243,Z6541,Z2243,Z2243⟩,⟨Z3320,(R Z7743 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,Z4751,Z921,Z921⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6860 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3859,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1040 u88 88),Z4861,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1864,Z5797,Z1864,Z1864⟩,⟨(R u113 Z2726 113),Z7241,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,Z4171,Z357,Z357⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨Z2151,(R Z6218 u119 119),Z2151,Z2151⟩,⟨(R Z3025 u63 63),(R Z7580 u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4384,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1471 29),Z5325,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2279,(R Z6599 u64 64),Z2279,Z2279⟩,⟨Z3357,(R Z7781 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z4772,Z959,Z959⟩,⟨Z1763,Z5546,Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z6948,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,Z3979,Z262,Z262⟩,⟨(R u24 Z1107 24),Z5060,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1930,Z5986,Z1930,Z1930⟩,⟨(R u120 Z2775 120),Z7321,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4219,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨Z2178,(R Z6371 u104 104),Z2178,Z2178⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7631 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u76 Z615 76),Z4442,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1494 93),Z5357,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z6674 u119 119),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z7825,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z991,Z4797,Z991,Z991⟩,⟨Z1819,Z5593,Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R Z7011 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z4010,Z289,Z289⟩,⟨(R u24 Z1151 24),Z5089,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1972 u104 104),Z6050,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120),Z7381,(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2890 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4273,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1381,Z5233,Z1381,Z1381⟩,⟨Z2210,Z6430,Z2210,Z2210⟩,⟨(R Z3207 u125 125),(R Z7709 u104 104),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z722,Z4496,Z722,Z722⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z6730 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z748 u16 16),Z4566,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6742,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z996 24),Z4804,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R u49 Z2578 49),Z7082,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z4023,Z294,Z294⟩,⟨Z1167,Z5096,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6074,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2921 113),(R Z7493 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4306,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1388,Z5241,Z1388,Z1388⟩,⟨Z2223,(R Z6502 u104 104),Z2223,Z2223⟩,⟨(R u127 (R (R Z3259 u119 119) u125 125) 127),Z7720,(R u127 (R (R Z3259 u119 119) u125 125) 127),(R u127 (R (R Z3259 u119 119) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4654,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5466,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2482 u104 104) u111 111),(R Z6840 u104 104),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨(R u76 Z176 76),Z3820,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1023,Z4831,Z1023,Z1023⟩,⟨Z1842,Z5700,Z1842,Z1842⟩,⟨(R Z2651 u56 56),Z7165,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z340,Z4139,Z340,Z340⟩,⟨(R u32 (R u24 Z1218 24) 32),Z5122,(R u32 (R u24 Z1218 24) 32),(R u32 (R u24 Z1218 24) 32)⟩,⟨(R u45 Z2096 45),Z6146,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2990,(R Z7541 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z542 76),Z4347,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u32 Z1418 32),Z5296,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2253,(R Z6554 u119 119),Z2253,Z2253⟩,⟨Z3327,Z7751,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4756,Z927,Z927⟩,⟨Z1752,Z5515,Z1752,Z1752⟩,⟨(R u113 Z2512 113),(R Z6868 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),Z4871,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1869 u104 104),Z5841,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2758 u56 56),Z7259,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z366,Z4195,Z366,Z366⟩,⟨Z1321,Z5176,Z1321,Z1321⟩,⟨Z2158,Z6254,Z2158,Z2158⟩,⟨(R u127 Z3043 127),Z7599,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4395,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u29 Z1477 29),Z5333,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),(R Z6622 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R Z7797 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z969,Z4779,Z969,Z969⟩,⟨(R Z1791 u39 39),Z5557,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2530 49),(R Z6984 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3990,Z275,Z275⟩,⟨Z1128,Z5068,Z1128,Z1128⟩,⟨Z1940,Z6006,Z1940,Z1940⟩,⟨Z2780,(R Z7345 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z465,Z4234,Z465,Z465⟩,⟨Z1355,Z5215,Z1355,Z1355⟩,⟨Z2183,(R Z6386 u119 119),Z2183,Z2183⟩,⟨Z3158,Z7692,Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4451,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z5380,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,⟨(R u45 Z2332 45),(R (R Z6698 u64 64) u119 119),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3455,Z7846,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 Z805 80),Z4583,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),(R Z6798 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3767,Z139,Z139⟩,⟨(R u24 Z1000 24),Z4811,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1828,Z5623,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z7118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z4031,Z298,Z298⟩,⟨(R (R Z1196 u88 88) u119 119),Z5103,(R (R Z1196 u88 88) u119 119),(R (R Z1196 u88 88) u119 119)⟩,⟨(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),Z6090,(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2028 103) u104 104) u111 111) u119 119)⟩,⟨(R u113 Z2934 113),Z7498,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z505,Z4317,Z505,Z505⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨Z2235,(R Z6518 u119 119),Z2235,Z2235⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7730,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z4674,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5475,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2494 49),(R Z6848 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z180,Z3824,Z180,Z180⟩,⟨Z1030,Z4839,Z1030,Z1030⟩,⟨Z1848,Z5759,Z1848,Z1848⟩,⟨(R u120 Z2667 120),(R Z7207 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u103 Z344 103),Z4154,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1278,Z5132,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z6182,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2994 u124 124),(R (R Z7545 u64 64) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z546 76),Z4362,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u60 (R u32 Z1431 32) 60),Z5313,(R u60 (R u32 Z1431 32) 60),(R u60 (R u32 Z1431 32) 60)⟩,⟨(R Z2264 u12 12),(R Z6566 u64 64),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3337,(R Z7767 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z932,Z4762,Z932,Z932⟩,⟨Z1756,Z5523,Z1756,Z1756⟩,⟨(R u113 Z2517 113),(R Z6882 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z4887,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z5954,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7272,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z381 80),Z4202,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1329,Z5193,Z1329,Z1329⟩,⟨Z2170,(R Z6278 u119 119),Z2170,Z2170⟩,⟨(R u60 Z3060 60),Z7612,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4414,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R u93 Z1485 93),Z5340,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2305 45),(R Z6638 u119 119),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3412,(R Z7805 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z983,Z4786,Z983,Z983⟩,⟨Z1799,Z5572,Z1799,Z1799⟩,⟨(R u113 Z2550 113),(R Z6991 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3995,Z282,Z282⟩,⟨(R Z1143 u88 88),Z5075,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1949,Z6019,Z1949,Z1949⟩,⟨(R (R Z2810 u39 39) u56 56),Z7351,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z480 u12 12),Z4254,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1359,Z5222,Z1359,Z1359⟩,⟨Z2187,(R Z6399 u64 64),Z2187,Z2187⟩,⟨(R Z3182 u64 64),(R Z7696 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4475,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),Z5388,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),Z6720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3555,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4599,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),Z6811,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z162 u12 12),Z3799,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1004,Z4817,Z1004,Z1004⟩,⟨Z1832,Z5645,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R Z7137 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,Z4123,Z314,Z314⟩,⟨(R Z1200 u119 119),Z5109,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2045,Z6106,Z2045,Z2045⟩,⟨(R u60 Z2959 60),Z7516,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z525,Z4322,Z525,Z525⟩,⟨Z1408,Z5272,Z1408,Z1408⟩,⟨(R Z2240 u111 111),Z6534,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,Z4702,Z907,Z907⟩,⟨Z1725,Z5489,Z1725,Z1725⟩,⟨(R u49 Z2502 49),(R Z6856 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3854,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1037 u88 88),Z4844,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1858,Z5777,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z7238,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6207,Z2136,Z2136⟩,⟨(R Z2998 u124 124),(R Z7565 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z564,Z4375,Z564,Z564⟩,⟨(R u76 Z1453 76),Z5320,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2273,Z6578,Z2273,Z2273⟩,⟨Z3352,(R (R Z7775 u64 64) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,Z4769,Z941,Z941⟩,⟨Z1760,Z5530,Z1760,Z1760⟩,⟨Z2522,Z6895,Z2522,Z2522⟩⟩,⟨⟨Z255,Z3881,Z255,Z255⟩,⟨(R u24 Z1098 24),Z5057,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u109 Z1917 109),Z5966,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2772 120),(R Z7291 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z406,Z4214,Z406,Z406⟩,⟨Z1346,Z5202,Z1346,Z1346⟩,⟨Z2174,Z6366,Z2174,Z2174⟩,⟨(R u60 Z3067 60),Z7620,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z4431,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨(R u93 Z1490 93),Z5353,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z6658 u119 119),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R (R Z7816 u64 64) u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z988,Z4792,Z988,Z988⟩,⟨(R u103 Z1810 103),Z5589,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2554 113),(R Z7001 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z4002,Z286,Z286⟩,⟨(R Z1147 u88 88),Z5083,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z6034,Z1968,Z1968⟩,⟨(R u120 (R (R Z2887 u104 104) u119 119) 120),Z7377,(R u120 (R (R Z2887 u104 104) u119 119) 120),(R u120 (R (R Z2887 u104 104) u119 119) 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4262,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨Z2198,(R Z6418 u104 104),Z2198,Z2198⟩,⟨Z3197,(R Z7705 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u80 Z711 80),Z4491,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1510 29),Z5403,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6724,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4614,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5448,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6831 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3813,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u24 Z1008 24),Z4824,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1836,Z5675,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z7146 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4134,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1207 24),Z5117,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R (R Z2054 u39 39) u56 56),Z6130,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z2978,(R Z7531 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R Z534 u12 12),Z4334,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨(R u60 Z2245 60),Z6542,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3321,(R Z7745 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4752,Z922,Z922⟩,⟨Z1737,Z5501,Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R Z6861 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨(R Z1041 u88 88),Z4863,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1865 u104 104),Z5800,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2731 u119 119) u125 125),Z7242,(R (R Z2731 u119 119) u125 125),(R (R Z2731 u119 119) u125 125)⟩⟩,⟨⟨(R u24 Z359 24),Z4172,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨Z2152,Z6226,Z2152,Z2152⟩,⟨(R u127 Z3037 127),Z7581,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4385,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1472 29),Z5327,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u76 Z2281 76),(R Z6602 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3359,Z7784,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4774,Z960,Z960⟩,⟨Z1765,Z5549,Z1765,Z1765⟩,⟨(R u49 Z2526 49),(R Z6951 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,Z3980,Z263,Z263⟩,⟨(R u24 Z1108 24),Z5063,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u120 Z2776 120),Z7325,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,Z5209,Z1350,Z1350⟩,⟨Z2179,Z6374,Z2179,Z2179⟩,⟨(R (R u60 Z3075 60) u64 64),Z7688,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z618,Z4443,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5358,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6678,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3428,(R Z7831 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R Z7013 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z4011,Z290,Z290⟩,⟨(R u24 Z1152 24),Z5090,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z1973 u104 104),Z6058,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120),Z7385,(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120),(R u120 (R (R (R Z2891 u88 88) u104 104) u119 119) 120)⟩⟩,⟨⟨(R u76 Z497 76),Z4275,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1382,Z5235,Z1382,Z1382⟩,⟨Z2211,(R Z6434 u119 119),Z2211,Z2211⟩,⟨(R Z3208 u125 125),Z7712,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z724,Z4507,Z724,Z724⟩,⟨(R u93 Z1534 93),Z5419,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),Z6738,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z755 80),Z4567,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u32 (R u29 Z1554 29) 32),Z5426,(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2381,(R Z6747 u64 64),Z2381,Z2381⟩⟩,⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z997,Z4806,Z997,Z997⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R u49 Z2579 49),(R Z7087 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,Z4026,Z295,Z295⟩,⟨Z1186,Z5097,Z1186,Z1186⟩,⟨(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),Z6078,(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119),(R (R (R (R u103 Z2024 103) u104 104) u111 111) u119 119)⟩,⟨(R u113 Z2927 113),Z7494,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z502,Z4307,Z502,Z502⟩,⟨Z1394,Z5242,Z1394,Z1394⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7724,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4655,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5468,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6841,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z177,Z3821,Z177,Z177⟩,⟨Z1024,Z4832,Z1024,Z1024⟩,⟨Z1844,Z5754,Z1844,Z1844⟩,⟨(R u120 Z2660 120),(R (R Z7169 u64 64) u119 119),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4142,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5125,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R (R Z7542 u104 104) u119 119),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z543 76),Z4350,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u60 (R u32 Z1420 32) 60),Z5298,(R u60 (R u32 Z1420 32) 60),(R u60 (R u32 Z1420 32) 60)⟩,⟨(R u60 Z2254 60),Z6558,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3328,(R Z7753 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z929,Z4758,Z929,Z929⟩,⟨Z1753,Z5516,Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z6871,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z4874,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1870 u104 104),Z5845,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u120 Z2762 120),(R Z7265 u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4198,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1322,Z5178,Z1322,Z1322⟩,⟨Z2159,(R Z6262 u104 104),Z2159,Z2159⟩,⟨(R u127 Z3044 127),(R Z7605 u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4399,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1479 29),Z5334,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2298 45),(R (R Z6626 u64 64) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3384,(R Z7798 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z970,Z4782,Z970,Z970⟩,⟨(R u103 Z1796 103),Z5566,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2531 49),Z6985,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3991,Z276,Z276⟩,⟨Z1131,Z5071,Z1131,Z1131⟩,⟨Z1943,Z6010,Z1943,Z1943⟩,⟨Z2785,Z7346,Z2785,Z2785⟩⟩,⟨⟨Z476,Z4235,Z476,Z476⟩,⟨Z1356,Z5216,Z1356,Z1356⟩,⟨Z2184,Z6390,Z2184,Z2184⟩,⟨(R Z3179 u64 64),(R Z7693 u119 119),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4462,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z5383,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2333 45),(R Z6711 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u80 (R u76 Z808 76) 80),Z4595,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩⟩,⟨⟨Z141,Z3793,Z141,Z141⟩,⟨(R u24 Z1001 24),Z4813,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1829,Z5633,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R Z7120 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,Z4042,Z299,Z299⟩,⟨(R (R Z1197 u88 88) u119 119),Z5105,(R (R Z1197 u88 88) u119 119),(R (R Z1197 u88 88) u119 119)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z6094,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R Z2942 u125 125),Z7512,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z510,Z4318,Z510,Z510⟩,⟨Z1404,Z5256,Z1404,Z1404⟩,⟨(R Z2236 u111 111),(R Z6530 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3293 127),(R Z7731 u64 64),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z4675,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5476,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2495 49),Z6849,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3825,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1031,Z4840,Z1031,Z1031⟩,⟨Z1852,Z5769,Z1852,Z1852⟩,⟨(R u120 Z2673 120),(R Z7219 u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4155,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6190,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2995 u124 124),Z7546,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u76 Z547 76),Z4363,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1441,Z5314,Z1441,Z1441⟩,⟨Z2269,(R Z6567 u64 64),Z2269,Z2269⟩,⟨Z3339,(R Z7769 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,Z4763,Z933,Z933⟩,⟨Z1757,Z5525,Z1757,Z1757⟩,⟨(R u113 Z2518 113),Z6891,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3876,Z244,Z244⟩,⟨Z1091,Z4889,Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z5958,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7275,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z384 80),Z4203,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1330,Z5194,Z1330,Z1330⟩,⟨Z2171,Z6350,Z2171,Z2171⟩,⟨(R u60 Z3061 60),Z7613,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z605 76),Z4415,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1486 93),Z5345,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2312 45),(R Z6650 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3413,(R (R Z7807 u64 64) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z984,Z4787,Z984,Z984⟩,⟨Z1800,Z5575,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R Z6993 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3997,Z283,Z283⟩,⟨(R Z1144 u88 88),Z5078,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1956,Z6022,Z1956,Z1956⟩,⟨(R (R (R Z2811 u39 39) u56 56) u63 63),(R Z7354 u104 104),(R (R (R Z2811 u39 39) u56 56) u63 63),(R (R (R Z2811 u39 39) u56 56) u63 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4255,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1360,Z5223,Z1360,Z1360⟩,⟨Z2188,Z6406,Z2188,Z2188⟩,⟨Z3183,Z7698,Z3183,Z3183⟩⟩,⟨⟨(R Z695 u16 16),Z4479,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1507 29),Z5397,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z6721,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4602,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5441,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6812,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z163 u12 12),Z3800,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1005,Z4819,Z1005,Z1005⟩,⟨Z1833,Z5667,Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z7138,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z321,Z4126,Z321,Z321⟩,⟨(R u32 (R u24 Z1203 24) 32),Z5110,(R u32 (R u24 Z1203 24) 32),(R u32 (R u24 Z1203 24) 32)⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨(R u60 Z2962 60),Z7517,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z528,Z4330,Z528,Z528⟩,⟨Z1409,Z5275,Z1409,Z1409⟩,⟨(R Z2241 u111 111),Z6535,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3318,(R Z7741 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z35,Z35⟩,⟨Z908,Z4703,Z908,Z908⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R Z6857 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3855,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1038 u88 88),Z4847,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1859,Z5781,Z1859,Z1859⟩,⟨(R u113 Z2713 113),Z7239,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z354,Z4167,Z354,Z354⟩,⟨(R u93 Z1293 93),Z5155,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2149,Z6210,Z2149,Z2149⟩,⟨Z2999,Z7578,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4381,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5321,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u76 Z2275 76),Z6582,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3353,Z7776,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,Z4770,Z957,Z957⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R Z6909 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z3923,Z256,Z256⟩,⟨(R u24 Z1099 24),Z5058,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1924,Z5974,Z1924,Z1924⟩,⟨(R u120 Z2773 120),(R Z7312 u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4215,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5203,Z1347,Z1347⟩,⟨Z2176,(R Z6369 u104 104),Z2176,Z2176⟩,⟨(R u60 Z3068 60),Z7625,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z4434,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨(R u93 Z1491 93),Z5354,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6662,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3424,Z7820,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z4793,Z989,Z989⟩,⟨Z1815,Z5591,Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R Z7009 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,Z4003,Z287,Z287⟩,⟨Z1148,Z5086,Z1148,Z1148⟩,⟨Z1969,Z6038,Z1969,Z1969⟩,⟨(R u120 (R (R Z2888 u88 88) u119 119) 120),Z7378,(R u120 (R (R Z2888 u88 88) u119 119) 120),(R u120 (R (R Z2888 u88 88) u119 119) 120)⟩⟩,⟨⟨Z491,Z4263,Z491,Z491⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨Z2199,Z6422,Z2199,Z2199⟩,⟨(R Z3205 u125 125),(R Z7706 u104 104),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R u80 Z712 80),Z4494,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1531 93),Z5406,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),Z6725,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4615,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5449,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u80 Z2474 80),Z6832,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R Z167 u12 12),Z3816,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1017,Z4826,Z1017,Z1017⟩,⟨Z1837,Z5688,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R (R Z7148 u104 104) u119 119),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4135,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u32 (R u24 Z1209 24) 32),Z5118,(R u32 (R u24 Z1209 24) 32),(R u32 (R u24 Z1209 24) 32)⟩,⟨(R Z2056 u56 56),Z6134,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2979,Z7533,Z2979,Z2979⟩⟩,⟨⟨(R Z536 u12 12),Z4336,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1413,Z5283,Z1413,Z1413⟩,⟨Z2247,Z6543,Z2247,Z2247⟩,⟨Z3323,(R (R Z7747 u64 64) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,Z4753,Z923,Z923⟩,⟨Z1749,Z5509,Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨Z1042,Z4866,Z1042,Z1042⟩,⟨(R Z1866 u104 104),Z5802,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,Z7245,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4182,Z360,Z360⟩,⟨Z1310,Z5163,Z1310,Z1310⟩,⟨Z2154,(R Z6230 u64 64),Z2154,Z2154⟩,⟨(R u127 Z3038 127),Z7582,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4386,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1473 29),Z5328,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2283 76),(R Z6606 u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,(R Z7786 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,Z4775,Z962,Z962⟩,⟨(R Z1787 u39 39),Z5552,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2527 49),Z6956,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3982,Z267,Z267⟩,⟨(R u24 Z1111 24),Z5064,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1934,Z5994,Z1934,Z1934⟩,⟨Z2777,Z7326,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z4227,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z5210,Z1352,Z1352⟩,⟨Z2180,Z6375,Z2180,Z2180⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7689 u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4446,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5361,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2329,Z6682,Z2329,Z2329⟩,⟨Z3451,Z7835,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4800,Z993,Z993⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨Z2575,(R (R Z7015 u64 64) u104 104),Z2575,Z2575⟩⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,⟨(R u24 Z1154 24),Z5092,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1974 u104 104),Z6062,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),Z7390,(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u76 Z498 76),Z4276,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,Z5237,Z1383,Z1383⟩,⟨Z2212,Z6438,Z2212,Z2212⟩,⟨(R Z3209 u125 125),Z7713,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z745 u16 16),Z4555,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5421,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),Z6739,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38545 ok38545)
