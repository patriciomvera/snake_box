import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s26495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 1044936280432214152) (lf 9297942725255005323292) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12027736550504384708614) (lf 1130517865075179532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203907735727) (lf 9076861048134287851600) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9597722763) (lf 1144021518205829148) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 1080950779504492574) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192721) (lf 1130531061630828592) (lf 62128917192721) (lf 62128917192721)) (lf 69826975031351)) (node (node (lf 99516339626117) (lf 1144021519950659638) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 9298239972726016966702) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523620447) (lf 7305703361494888349704) (lf 8523620447) (lf 8523620447)) (lf 3547567)) (node (node (lf 1573020) (lf 918820090991050768) (lf 1573020) (lf 1573020)) (node (lf 4094074925) (lf 1080969471202164800) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 8707691943194918322190) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 85768350007324) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1130485979774369812) (lf 1663115) (lf 1663115)) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 810742501865848876) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 864785692898099244) (lf 16174686381) (lf 16174686381)) (node (lf 1613973) (lf 1130512371275055172) (lf 1613973) (lf 1613973)) (lf 2007273)) (node (node (lf 819742003734659206) (lf 1144019866924638272) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1144013269854912564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 9076861008551869251592) (lf 1892581) (lf 1892581)) (lf 3473689)) (node (node (lf 12148056197) (lf 819750793317302288) (lf 12148056197) (lf 12148056197)) (node (lf 1564735) (lf 1144046255204073544) (lf 1564735) (lf 1564735)) (node (lf 16040960235) (lf 8560081966206000955414) (lf 16040960235) (lf 16040960235)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 10939531280) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 9372080982320913285148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132676) (lf 1130500273559961622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132506789224625)) (node (node (lf 10671480967) (lf 819750794189783086) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579237) (lf 9298239971626505338924) (lf 31339638579237) (lf 31339638579237)) (node (lf 680011) (lf 1130537660848177232) (lf 680011) (lf 680011)) (lf 1139548161054703804)) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 1581241) (lf 8855301946572114755638) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 7305703363693911605260) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 12282290311) (lf 105559559241744) (lf 12282290311) (lf 12282290311)) (node (lf 12819292319) (lf 1144046255204073558) (lf 12819292319) (lf 12819292319)) (node (lf 132507057873069) (lf 7674737337554715590692) (lf 132507057873069) (lf 132507057873069)) (lf 3473751))) (node (node (node (lf 9597689991) (lf 810733699330375708) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221931) (lf 9297978755151535980574) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040845455) (lf 828753594659684379) (lf 16040845455) (lf 16040845455)) (lf 1675407238955302964)) (node (node (lf 10035389090457605750796) (lf 1144013269854871604) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 101716973625493) (lf 8855301942174068244526) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956932425629850) (lf 7231754255613330292744) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8523751521)) (node (node (lf 10551960965571011592206) (lf 138549404860512) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056381) (lf 9298239977124063477814) (lf 2056381) (lf 2056381)) (node (lf 7047274567) (lf 7231799294908138962958) (lf 7047274567) (lf 7047274567)) (lf 3506479)) (node (node (lf 15637733513) (lf 138546787303440) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 1130512367248523272) (lf 614467) (lf 614467)) (node (lf 9298226494919463764140) (lf 8560181059691454447664) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162467)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 9297969746852769595420) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 1130538755796418572) (lf 40136939708425) (lf 40136939708425)) (lf 17114718439)) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 9372026940224896368670) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1098975073886666779) (lf 1728595) (lf 1728595)) (lf 16577880247)) (node (node (lf 1237015) (lf 918841539252813888) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 819754094670823476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8523603999) (lf 9002803816279254106120) (lf 8523603999) (lf 8523603999)) (lf 3227913)) (node (node (lf 1368227) (lf 1134992876326060048) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 9372026958916594040896) (lf 8389107757) (lf 8389107757)) (node (lf 1621357445551800420) (lf 6789194534027151147028) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3440961))) (node (node (node (lf 872488965) (lf 107212852920336) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 8855355975473992138780) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1130500273425743892) (lf 59928551661581) (lf 59928551661581)) (lf 7584194641)) (node (node (lf 918828892453707914) (lf 918828892922937388) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1466419) (lf 94564443029548) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 1130534361507938372) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 135256306679992)) (node (node (lf 3825377289) (lf 6443040803) (lf 3825377289) (lf 3825377289)) (node (lf 4362543159) (lf 9371864822732938641460) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 6493920523659648335884) (lf 1925351) (lf 1925351)) (lf 3440925)) (node (node (lf 125906229502117) (lf 1135002771930857488) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523358271) (lf 1135019264605601868) (lf 8523358271) (lf 8523358271)) (node (lf 9224444023324234301610) (lf 7674674279463350894614) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457353))) (node (node (node (lf 11074183301) (lf 131954482479120) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060971) (lf 9371720695450234617886) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 1130511268676403222) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1085498367919390896)) (node (node (lf 9346855575561) (lf 95663954616366) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 7527082325669036064814) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 1130537662458789992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 10478164998020038606868) (lf 6443155523) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516147) (lf 1080963973643829302) (lf 516147) (lf 516147)) (node (lf 7852564517) (lf 7674674273965792755724) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 127005875364007) (lf 112155286896656) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 1144052852273938528) (lf 17114325151) (lf 17114325151)) (node (lf 132507057823949) (lf 9002947946860493013028) (lf 132507057823949) (lf 132507057823949)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 918820090991370268) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 9371810767442782191646) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159822) (lf 1130517866820010022) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16980549875)) (node (node (lf 12013707411) (lf 107214598111286) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1080959575597318190) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321693) (lf 5534662808028219293704) (lf 6510321693) (lf 6510321693)) (lf 8389533761)) (node (node (lf 12819095703) (lf 139646433230915) (lf 12819095703) (lf 12819095703)) (node (lf 2056383) (lf 1080969471201968192) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 8707538820807587446798) (lf 7986798663) (lf 7986798663)) (lf 3424565)) (node (node (lf 12416491657) (lf 139646433230864) (lf 12416491657) (lf 12416491657)) (node (lf 1663171) (lf 1130533257969762312) (lf 1663171) (lf 1663171)) (node (lf 69826438324271) (lf 8560172056890246201400) (lf 69826438324271) (lf 69826438324271)) (lf 3178857)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 8855256896282189807644) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1130511268139532302) (lf 57729796874309) (lf 57729796874309)) (lf 1974385)) (node (node (lf 42333143965709) (lf 86867861594142) (lf 42333143965709) (lf 42333143965709)) (node (lf 11216124835161333678096) (lf 810742497369554988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728709) (lf 1130511270958104632) (lf 1728709) (lf 1728709)) (lf 140204310421687)) (node (node (lf 47832447049751) (lf 107215269396544) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 7527136372163099492404) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321745) (lf 9002839845076273135624) (lf 6510321745) (lf 6510321745)) (lf 3244303)) (node (node (lf 29140078338053) (lf 1134993975837704208) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559197) (lf 1135019264605519944) (lf 12953559197) (lf 12953559197)) (node (lf 1621357445551784008) (lf 6789140491931134230550) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3547567))) (node (node (node (lf 2483134469) (lf 100060054863888) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 1080949679992782876) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 1130511268542185492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 62129454063665)) (node (node (lf 25839664226315) (lf 94564442988588) (lf 25839664226315) (lf 25839664226315)) (node (lf 12282405043) (lf 9371864818334892130348) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1130531063107223622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2072827)) (node (node (lf 153935386148872) (lf 138551552344136) (lf 153935386148872) (lf 153935386148872)) (node (lf 12416639157) (lf 1080962874132398132) (lf 12416639157) (lf 12416639157)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315)) (lf 3359007)) (node (node (lf 56628540203047) (lf 1080962874132037648) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228243487) (lf 1144026463994642508) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930637) (lf 8560226081394077073430) (lf 68727060930637) (lf 68727060930637)) (lf 3490125))) (node (node (node (lf 1543577607) (lf 139648916504592) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 9371729702649489375262) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027382927) (lf 1130533258909286422) (lf 14027382927) (lf 14027382927)) (lf 16577896691)) (node (node (lf 44531361898505) (lf 1144009971319988270) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864341) (lf 9371756733043346669614) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 1108015261108060268) (lf 1810587) (lf 1810587)) (lf 1148555360443678942)) (node (node (lf 12684861589) (lf 138546787303491) (lf 12684861589) (lf 12684861589)) (node (lf 417835) (lf 9371864823832450269238) (lf 417835) (lf 417835)) (node (lf 16443613413) (lf 8560226075896518934540) (lf 16443613413) (lf 16443613413)) (lf 3375405)) (node (node (lf 12416508069) (lf 139646433034256) (lf 12416508069) (lf 12416508069)) (node (lf 12953575609) (lf 1130481580922486792) (lf 12953575609) (lf 12953575609)) (node (lf 132507057627309) (lf 8707800042780114944038) (lf 132507057627309) (lf 132507057627309)) (lf 3318163))) (node (node (node (lf 13355901063) (lf 89620667432988) (lf 13355901063) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 918821191845249054) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 1130537658029604902) (lf 53331750395977) (lf 53331750395977)) (lf 2007269)) (node (node (lf 14161436819) (lf 100062001127478) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 9371864819434403758126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810637) (lf 6789077433839769534472) (lf 1810637) (lf 1810637)) (lf 3187075)) (node (node (lf 14966841503) (lf 1135039060579942512) (lf 14966841503) (lf 14966841503)) (node (lf 2056363) (lf 918839883542921280) (lf 2056363) (lf 2056363)) (node (lf 16577798375) (lf 6789149494732342476814) (lf 16577798375) (lf 16577798375)) (lf 3424567)) (node (node (lf 15637881009) (lf 711654509474201628) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 698136016963354636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503584177088541540398) (lf 8560226106682844512324) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 864776896805077020) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101424440460528091144) (lf 1130531059349127182) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 62129856913489)) (node (node (lf 95118293049483) (lf 1134993975838007326) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460911) (lf 819749696624312364) (lf 12953460911) (lf 12953460911)) (node (lf 1810629) (lf 1130533261190987832) (lf 1810629) (lf 1810629)) (lf 2023669)) (node (node (lf 86871553228934) (lf 1135012670153392192) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 9371810779537410097204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 7674737322161552801800) (lf 942181) (lf 942181)) (lf 3490065)) (node (node (lf 10773348927598900822020) (lf 1080958476085461008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 131948912312392) (lf 16980091061) (lf 16980091061)) (node (lf 1908965) (lf 7305658333195195957270) (lf 1908965) (lf 1908965)) (lf 3260741))) (node (node (node (lf 4630814725) (lf 13086818320) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 1134992876326617116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960662733) (lf 1130534358286712852) (lf 130306960662733) (lf 130306960662733)) (lf 132507192107185)) (node (node (lf 9961448981879698046982) (lf 1135014320024813612) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308953267) (lf 1144008871808516140) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 1130538759688732742) (lf 761939) (lf 761939)) (lf 2072701)) (node (node (lf 221195) (lf 112156629106755) (lf 221195) (lf 221195)) (node (lf 1515703) (lf 9372026952319524274228) (lf 1515703) (lf 1515703)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 10847144912192639614982) (lf 1080963973643681808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575599) (lf 131948912312406) (lf 12953575599) (lf 12953575599)) (node (lf 68726792233005) (lf 6789194542823244169252) (lf 68726792233005) (lf 68726792233005)) (lf 3293521))) (node (node (node (lf 4764852231) (lf 711654507528044572) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 9297969747952281223198) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13624729743) (lf 792723697592205339) (lf 13624729743) (lf 13624729743)) (lf 9224480056519836713138)) (node (node (lf 44533509398541) (lf 107214464090164) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025196665124454420) (lf 8855256906177794457646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826971) (lf 1130538762775740532) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054)) (node (node (lf 121506572181645) (lf 131948912312355) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 1144014369366655030) (lf 1564861) (lf 1564861)) (node (lf 15369543845) (lf 6051207674188580175886) (lf 15369543845) (lf 15369543845)) (lf 3359023)) (node (node (lf 11879637129) (lf 1135019264605519888) (lf 11879637129) (lf 11879637129)) (node (lf 12953526449) (lf 792708304429342728) (lf 12953526449) (lf 12953526449)) (node (lf 9298240007368016167116) (lf 8707691961886615994416) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473761))) (node (node (node (lf 4899086345) (lf 1080971123422527516) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715618958) (lf 86867861749790) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 1130504673351368752) (lf 62127843418129) (lf 62127843418129)) (lf 16980549813)) (node (node (lf 3556941829) (lf 1080971125167358006) (lf 3556941829) (lf 3556941829)) (node (lf 31339772698647) (lf 1144009971320143918) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832738461) (lf 7674584199774221926408) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 1294492) (lf 1144052854756982908) (lf 1294492) (lf 1294492)) (node (lf 4362575925) (lf 105559559422016) (lf 4362575925) (lf 4362575925)) (node (lf 16040911047) (lf 7231952417295469838350) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 1044936280432230564) (lf 9371720694350722990108) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1026932878448541828) (lf 828739305504964620) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735783) (lf 8707800060372300988486) (lf 140203907735783) (lf 140203907735783)) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3309941) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 9371729701549977747484) (lf 1400875) (lf 1400875)) (node (lf 126457193447558) (lf 1130531059214909452) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175194287) (lf 9076861061328427384936) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 783713201077731358) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622097) (lf 1134993975838244894) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396716465226405969936) (lf 1062946276330831899) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 13798732086116386390070)) (node (node (lf 10537312389) (lf 107215269199936) (lf 10537312389) (lf 10537312389)) (node (lf 93694038668630720082395158) (lf 9372026949020989390894) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338079) (lf 7674638242969750470664) (lf 6510338079) (lf 6510338079)) (lf 3383707)) (node (node (lf 303139) (lf 85767678558224) (lf 303139) (lf 303139)) (node (lf 4094074909) (lf 1135012667535917120) (lf 4094074909) (lf 4094074909)) (node (lf 9076870068535266164902) (lf 9002839848374808018958) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 90673421184014633310388236) (lf 1134992876326420508) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 1130494775867523092) (lf 1679437) (lf 1679437)) (lf 7584194665)) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 2007189) (lf 1130517868833275972) (lf 2007189) (lf 2007189)) (lf 16443580601)) (node (node (lf 1543675913) (lf 1144021520621748288) (lf 1543675913) (lf 1543675913)) (node (lf 1515577) (lf 918833286473154612) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 6493893502061884063756) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 15369412773) (lf 95663283355664) (lf 15369412773) (lf 15369412773)) (node (lf 4362592311) (lf 1144052852273938504) (lf 4362592311) (lf 4362592311)) (node (lf 15906726059) (lf 8707655918795945803798) (lf 15906726059) (lf 15906726059)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 6442999824) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 774706003769131038) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 828744798566572054) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1085498367919587536)) (node (node (lf 11745222791) (lf 864786790463569966) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579221) (lf 9372026947921477763116) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007699) (lf 1130538760359821392) (lf 1007699) (lf 1007699)) (lf 1139548161054572732)) (node (node (lf 1286173) (lf 1144026466477916236) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 9298023804341949300790) (lf 516157) (lf 516157)) (node (lf 7852630117) (lf 7674638245168773726220) (lf 7852630117) (lf 7852630117)) (lf 3326245)) (node (node (lf 15503646887) (lf 1080969471201902608) (lf 15503646887) (lf 15503646887)) (node (lf 17114325175) (lf 1144052852273938518) (lf 17114325175) (lf 17114325175)) (node (lf 139104127639757) (lf 8560226089090658467876) (lf 139104127639757) (lf 139104127639757)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 819740898585133084) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 9371765731446508404766) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071978771065159878) (lf 1130504672680280102) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 16980549875)) (node (node (lf 10035389090457605750792) (lf 1144021519816441908) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134702591025317) (lf 9298023799943902789678) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (lf 8523751489)) (node (node (lf 10551960982613777399830) (lf 138546787385411) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564851) (lf 9372026953419035902006) (lf 1564851) (lf 1564851)) (node (lf 7047274535) (lf 7305586271203111387150) (lf 7047274535) (lf 7047274535)) (lf 3178801)) (node (node (lf 12416589989) (lf 139646433148944) (lf 12416589989) (lf 12416589989)) (node (lf 680003) (lf 936833943771676680) (lf 680003) (lf 680003)) (node (lf 9298240007367613317292) (lf 8707800048277673082928) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3195235)))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 9371756723147742019612) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 1130485979371716622) (lf 57729796874311) (lf 57729796874311)) (lf 140203773452463)) (node (node (lf 24740152582155) (lf 918821190502998046) (lf 24740152582155) (lf 24740152582155)) (node (lf 62125695672337) (lf 9372080983420424912926) (lf 62125695672337) (lf 62125695672337)) (node (lf 7718232147) (lf 1130537658700693552) (lf 7718232147) (lf 7718232147)) (lf 17114783975)) (node (node (lf 3691241495) (lf 105558888177728) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407757334) (lf 9297978767246163886132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2089183) (lf 7231952413996934955016) (lf 2089183) (lf 2089183)) (lf 3293449)) (node (node (lf 1400995) (lf 1144000075715018768) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 9372081002112122585152) (lf 8389107741) (lf 8389107741)) (node (lf 13282160193960349040712) (lf 8707655917696434176020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473729))) (node (node (node (lf 1409359877) (lf 94568939094032) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 9298077833243826683932) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 828747553519894548) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129722499121)) (node (node (lf 7527046286980775231620) (lf 918841537910636588) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 918828888426643500) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (lf 1024123)) (node (node (lf 153933104447496) (lf 13087014984) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362543157) (lf 98962489655348) (lf 4362543157) (lf 4362543157)) (node (lf 1990887) (lf 6789068428839538032652) (lf 1990887) (lf 1990887)) (lf 3473693)) (node (node (lf 8412526040113556504708) (lf 1144009971319816208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 1144026463994560588) (lf 4228309039) (lf 4228309039)) (node (lf 1941613) (lf 8560117995003019984918) (lf 1941613) (lf 1941613)) (lf 3375437))) (node (node (node (lf 13221798021) (lf 138549404860432) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 783713203023888414) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1130512368188047382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367650955440)) (node (node (lf 26939175854093) (lf 107214061436974) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 810743596881182766) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 1130538761970434152) (lf 1827037) (lf 1827037)) (lf 8523800687)) (node (node (lf 10478164998020038606860) (lf 13087014998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516139) (lf 918834385984782390) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 127005338427527) (lf 6443040784) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581121) (lf 9372081028500401651824) (lf 1581121) (lf 1581121)) (node (lf 132507057823917) (lf 9076734923155465437220) (lf 132507057823917) (lf 132507057823917)) (lf 3440987))) (node (node (node (lf 11208351879) (lf 918841536836894748) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971407) (lf 86867861635102) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978771065127054) (lf 1130531060959739942) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16980549861)) (node (node (lf 14161191059) (lf 918834384642531382) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135002771931070510) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369933) (lf 6493893499862860808200) (lf 8389369933) (lf 8389369933)) (lf 8389402689)) (node (node (lf 14966579351) (lf 139651063988320) (lf 14966579351) (lf 14966579351)) (node (lf 1466539) (lf 1135012667535720512) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 8781325797102559870990) (lf 7986798631) (lf 7986798631)) (lf 3473717)) (node (node (lf 15637880997) (lf 1135039055815114768) (lf 15637880997) (lf 15637880997)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 69826438291503) (lf 9076861034940148318264) (lf 69826438291503) (lf 69826438291503)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 9297978754052024352796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946281)) (node (node (lf 42334217707533) (lf 107212987695134) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 8855247897879028072492) (lf 11879702701) (lf 11879702701)) (node (lf 2007251) (lf 1130512370469748792) (lf 2007251) (lf 2007251)) (lf 140204310323383)) (node (node (lf 100615985488019) (lf 1080969474624847936) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 864790090944610356) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585320401457348688) (lf 7305793433487435923464) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 55528894341157) (lf 1144001175226662928) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980123837) (lf 1144026463994478664) (lf 16980123837) (lf 16980123837)) (node (lf 16175145191) (lf 7674584207470803320854) (lf 16175145191) (lf 16175145191)) (lf 3178821))) (node (node (node (lf 4630618117) (lf 105564055535632) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 1134992876326535196) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1130512368053829652) (lf 112713566560397) (lf 112713566560397)) (lf 111225344864161882050265136)) (node (node (lf 25839664226311) (lf 107213927219244) (lf 25839664226311) (lf 25839664226311)) (node (lf 12148170899) (lf 94564443144236) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1130533262130511942) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2089211)) (node (node (lf 237595) (lf 139651063988296) (lf 237595) (lf 237595)) (node (lf 12416639157) (lf 1135006070466150452) (lf 12416639157) (lf 12416639157)) (node (lf 1925283) (lf 6493929530858903093260) (lf 1925283) (lf 1925283)) (lf 3408159)) (node (node (lf 10846928735012479320070) (lf 1135006070465789968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8523341871) (lf 9298239989218691383372) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930605) (lf 8707800033984021921814) (lf 68727060930605) (lf 68727060930605)) (lf 3539277))) (node (node (node (lf 2617319431) (lf 139646432993296) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 7084360459103108497438) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845521) (lf 1130534358420930582) (lf 16040845521) (lf 16040845521)) (lf 16443662515)) (node (node (lf 44533509398543) (lf 1144021519413788718) (lf 44533509398543) (lf 44533509398543)) (node (lf 64324987297813) (lf 7084369475098456277038) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 1130538762238869612) (lf 1827027) (lf 1827027)) (lf 1148555360443678910)) (node (node (lf 14832345237) (lf 138551552344150) (lf 14832345237) (lf 14832345237)) (node (lf 417819) (lf 100062001283126) (lf 417819) (lf 417819)) (node (lf 15906676933) (lf 8707800028486463782924) (lf 15906676933) (lf 15906676933)) (lf 3391789)) (node (node (lf 11208532105) (lf 112155958018064) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 1130484879457419272) (lf 12953575601) (lf 12953575601)) (node (lf 139104127590605) (lf 9076861025044543668262) (lf 139104127590605) (lf 139104127590605)) (lf 3375457))) (node (node (node (lf 13356032135) (lf 85768349966364) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 8855355976573503766558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 1130538757541249062) (lf 44535388905489) (lf 44535388905489)) (lf 16443547829)) (node (node (lf 7748434236364146507923) (lf 107214598307894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 95663954772014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2072797) (lf 7231799291609604079624) (lf 2072797) (lf 2072797)) (lf 3293443)) (node (node (lf 8191210140077751713934) (lf 1144046257687216240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056347) (lf 8855355995265201438784) (lf 2056347) (lf 2056347)) (node (lf 15638257863) (lf 8560036925811680657422) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 15637815433) (lf 774704904257503260) (lf 15637815433) (lf 15637815433)) (node (lf 11953940559313576148996) (lf 1130494775330652172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 140203907735787) (lf 8707800059272789360708) (lf 140203907735787) (lf 140203907735787)) (lf 3539307)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 8855301932278463594524) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679563) (lf 1130534357884059662) (lf 1679563) (lf 1679563)) (lf 62129856913457)) (node (node (lf 112710479093899) (lf 1135014319085289502) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 8855256905078282829868) (lf 16174686383) (lf 16174686383)) (node (lf 2007261) (lf 1130534360702631992) (lf 2007261) (lf 2007261)) (lf 2023657)) (node (node (lf 100066162565266) (lf 1135012667535679552) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653869361651925158) (lf 98962489540660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827427) (lf 8560181037701221892104) (lf 827427) (lf 827427)) (lf 3522833)) (node (node (lf 12148121765) (lf 1135001672419213328) (lf 12148121765) (lf 12148121765)) (node (lf 12684992669) (lf 138546787385416) (lf 12684992669) (lf 12684992669)) (node (lf 1974505) (lf 8781397859094644441110) (lf 1974505) (lf 1974505)) (lf 3293509))) (node (node (node (lf 9463472261) (lf 112161125400592) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 1144000075715575836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 1130537656821645332) (lf 130306155323533) (lf 130306155323533)) (lf 132507192074449)) (node (node (lf 96217938911371) (lf 1144008874291871788) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 1080958476085887020) (lf 16308920467) (lf 16308920467)) (node (lf 1007709) (lf 1130531063778312272) (lf 1007709) (lf 1007709)) (lf 8389566573)) (node (node (lf 1286299) (lf 112163273048140) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 9372080995515052818484) (lf 12953526453) (lf 12953526453)) (node (lf 7315726437) (lf 6789149493632830849036) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 12282355879) (lf 1135007169977434128) (lf 12282355879) (lf 12282355879)) (node (lf 12953575583) (lf 138546787385430) (lf 12953575583) (lf 12953575583)) (node (lf 110016824881924623630630988) (lf 7674638258362913259556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359063))) (node (node (node (lf 2617434119) (lf 774708756574732316) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 9371756724247253647390) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681615) (lf 936838892849070116) (lf 16040681615) (lf 16040681615)) (lf 2007157)) (node (node (lf 44533509398537) (lf 1080962874132160564) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 9297978763947629002798) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728715) (lf 5239505895649074839560) (lf 1728715) (lf 1728715)) (lf 8523849841)) (node (node (lf 8117414155484147122316) (lf 131952334995552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548467) (lf 1080963973644025910) (lf 1548467) (lf 1548467)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (lf 3408175)) (node (node (lf 15637815463) (lf 1144026463994478608) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 1130500272620437512) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9298240007368016167084) (lf 9002839867066505691184) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490145))) (node (node (node (lf 9740205138888510980100) (lf 1134992876326379548) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450033) (lf 1080950779504410654) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 1130511270421233712) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 99516339626131) (lf 1135007169977540662) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 1080959575597514798) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353181) (lf 7305658325498614562824) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 12886196380) (lf 1144052852273938499) (lf 12886196380) (lf 12886196380)) (node (lf 4362575917) (lf 1080969471202082880) (lf 4362575917) (lf 4362575917)) (node (lf 16040911015) (lf 7305739393590442262542) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 1044931881714614408) (lf 7084333436405832597532) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 1130504670935449612) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 9076861042636729712710) (lf 16175194343) (lf 16175194343)) (lf 3457393))))) (node (node (node (node (node (lf 548871) (lf 3342709) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 810733701276532764) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 1130534357749841932) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 9076870070726705397868) (lf 17114718443) (lf 17114718443))) (node (node (lf 11476787339) (lf 819741998096760862) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 1144001175227203614) (lf 62125695688721) (lf 62125695688721)) (node (lf 16174948557) (lf 1130533260654116912) (lf 16174948557) (lf 16174948557)) (lf 13798700558169410289718)) (node (node (lf 12147990677) (lf 918839888039215168) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 9372080992216517935150) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523604055) (lf 8560081958509419560968) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 319523) (lf 85768349646864) (lf 319523) (lf 319523)) (node (lf 8389107765) (lf 1144019866924875840) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 9076861011850404134926) (lf 1908841) (lf 1908841)) (lf 3375425))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1144000075715379228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 792714901499109396) (lf 59928820162629) (lf 59928820162629)) (lf 62129722695761)) (node (node (lf 918820095354028164) (lf 864785690951942188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174817457) (lf 9298023798844391161900) (lf 16174817457) (lf 16174817457)) (node (lf 14832672917) (lf 1130531062973005892) (lf 14832672917) (lf 14832672917)) (lf 2007225)) (node (node (lf 3825393685) (lf 112163272884296) (lf 3825393685) (lf 3825393685)) (node (lf 35737953558581) (lf 8855355988668131672116) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 7674485122781442850828) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 15369281669) (lf 95663954444304) (lf 15369281669) (lf 15369281669)) (node (lf 4362592303) (lf 112156629188684) (lf 4362592303) (lf 4362592303)) (node (lf 16040943819) (lf 8781442895090918227990) (lf 16040943819) (lf 16040943819)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 13087014928) (lf 11074117765) (lf 11074117765)) (node (lf 26941189349415) (lf 8855211861385427648542) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707800064226900869260) (lf 828744803063103510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1085498367919587504)) (node (node (lf 11745353871) (lf 95663283527726) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864371) (lf 9372080991117006307372) (lf 64325255864371) (lf 64325255864371)) (node (lf 679963) (lf 1130533264412213352) (lf 679963) (lf 679963)) (lf 1139548160517701820)) (node (node (lf 10478020865789331144716) (lf 1144026463994478659) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499763) (lf 9371810780636921724982) (lf 499763) (lf 499763)) (node (lf 7315693637) (lf 8560081960708442816524) (lf 7315693637) (lf 7315693637)) (lf 3162407)) (node (node (lf 15503515783) (lf 1135012667535654928) (lf 15503515783) (lf 15503515783)) (node (lf 12819226783) (lf 1135039055815114848) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639725) (lf 8707800041680603316260) (lf 139104127639725) (lf 139104127639725)) (lf 3539287))) (node (node (node (lf 11208302727) (lf 864776894858919964) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 8855301933377975222302) (lf 131403519221927) (lf 131403519221927)) (node (lf 999913480043151502) (lf 1130511269750145062) (lf 999913480043151502) (lf 999913480043151502)) (lf 2007283)) (node (node (lf 10035389090457605734408) (lf 864791188510081078) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996881045) (lf 9371810776238875213870) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321741) (lf 7674476113383164837896) (lf 6510321741) (lf 6510321741)) (lf 8523620417)) (node (node (lf 10551960982613777399822) (lf 138551552344160) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564843) (lf 9372080996614564446262) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 7674521152677973508110) (lf 7449927751) (lf 7449927751)) (lf 3244337)) (node (node (lf 11879620745) (lf 131948912312336) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 1130517864806744072) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 9076861030542101807152) (lf 1957999) (lf 1957999)) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 819740899860201500) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 1130500273023090702) (lf 44535120453641) (lf 44535120453641)) (lf 17114718383)) (node (node (lf 24740152582149) (lf 86867190505502) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446929) (lf 783720899605282860) (lf 62126769446929) (lf 62126769446929)) (node (lf 1990867) (lf 1107982273275625499) (lf 1990867) (lf 1990867)) (lf 17114783927)) (node (node (lf 5838725143) (lf 105564055797824) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730988573316399126) (lf 9371765743541136310324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1826975) (lf 7305739390291907379208) (lf 1826975) (lf 1826975)) (lf 3326217)) (node (node (lf 1466531) (lf 86867861291024) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 112156629106760) (lf 12953559221) (lf 12953559221)) (node (lf 1621353597059760200) (lf 8560117993903508357140) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506497))) (node (node (node (lf 2483101701) (lf 95668450738192) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 9371864809538799108124) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 828743703551475732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7584161873)) (node (node (lf 918828892453707908) (lf 94563771899948) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187603) (lf 8855355984270085161004) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672326) (lf 1130538759554515012) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1040507)) (node (node (lf 153935386165268) (lf 131954482479176) (lf 153935386165268) (lf 153935386165268)) (node (lf 1405158271937331252) (lf 1080962874132316212) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 1368103) (lf 864790088797028368) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 1080976068271931468) (lf 4228309023) (lf 4228309023)) (node (lf 68726792478765) (lf 7674728322658879438870) (lf 68726792478765) (lf 68726792478765)) (lf 3391821))) (node (node (node (lf 1105927) (lf 138546787147792) (lf 1105927) (lf 1105927)) (node (lf 61026184060967) (lf 8855220868584682405918) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 1130517865746268182) (lf 14027415695) (lf 14027415695)) (lf 1085497268139327664)) (node (node (lf 44531361898509) (lf 1135002771931029550) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 8855247898978539700270) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810635) (lf 1130534364192292972) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718)) (node (node (lf 85837127663780156267462668) (lf 131948912230467) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516123) (lf 8855355989767643299894) (lf 516123) (lf 516123)) (node (lf 15638241477) (lf 7674728317161321299980) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 8486322024707295297670) (lf 131948912115728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 698134917183275016) (lf 4362543153) (lf 4362543153)) (node (lf 139104396091597) (lf 9076861023945032040484) (lf 139104396091597) (lf 139104396091597)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 85767678877724) (lf 13355835527) (lf 13355835527)) (node (lf 105015105872015) (lf 1134993975838048286) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 1130533259983028262) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2072821)) (node (node (lf 12013723795) (lf 107214598225974) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1144009971320029230) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241755165) (lf 7674485120582419595272) (lf 6241755165) (lf 6241755165)) (lf 7584096321)) (node (node (lf 12819095695) (lf 1135039058432458864) (lf 12819095695) (lf 12819095695)) (node (lf 2056371) (lf 1144019866924679232) (lf 2056371) (lf 2056371)) (node (lf 6912794663) (lf 9002686725987477143566) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 15637717129) (lf 1144046255204073488) (lf 15637717129) (lf 15637717129)) (node (lf 1613893) (lf 1130537656016338952) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995246) (lf 7674737355146901635140) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3228009)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 936833944174329870) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946225)) (node (node (lf 42334217805837) (lf 1080950779504255006) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751783085) (lf 9297969755648862617644) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728661) (lf 1130517868027969592) (lf 1728661) (lf 1728661)) (lf 1144050111280365750)) (node (node (lf 100615985488007) (lf 1080969471201927232) (lf 100615985488007) (lf 100615985488007)) (node (lf 105015642742935) (lf 8855301945472603127860) (lf 105015642742935) (lf 105015642742935)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877)) (lf 3408145)) (node (node (lf 10773132750418740527108) (lf 94563771711504) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058221) (lf 6443155528) (lf 12685058221) (lf 12685058221)) (node (lf 1908967) (lf 6494001593950499291158) (lf 1908967) (lf 1908967)) (lf 3195205))) (node (node (node (lf 2483200005) (lf 105557613084688) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 1144000075715493916) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 1130531059751780372) (lf 130306155323589) (lf 130306155323589)) (lf 132507192107241)) (node (node (lf 25840603766799) (lf 1080971124496269356) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 1080958476085805100) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 1130534361642156102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056435)) (node (node (lf 253979) (lf 112155958018115) (lf 253979) (lf 253979)) (node (lf 12953526455) (lf 1144013269855109172) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 6789077436038792790028) (lf 1990851) (lf 1990851)) (lf 3440927)) (node (node (lf 10847144912193109418018) (lf 1144013269854748688) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8523341855) (lf 9372026965513663807564) (lf 8523341855) (lf 8523341855)) (node (lf 62129722466349) (lf 9076861016248450646038) (lf 62129722466349) (lf 62129722466349)) (lf 3178833))) (node (node (node (lf 4764803079) (lf 139651063988240) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 810734800788160542) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966988943) (lf 1130537656955863062) (lf 14966988943) (lf 14966988943)) (lf 16577880275)) (node (node (lf 26939175837705) (lf 98966986031156) (lf 26939175837705) (lf 26939175837705)) (node (lf 93089501971846011145191444) (lf 819750794525327406) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827019) (lf 1130537662861443182) (lf 1827019) (lf 1827019)) (lf 1148555360443547838)) (node (node (lf 12684861581) (lf 139646433148995) (lf 12684861581) (lf 12684861581)) (node (lf 1007667) (lf 1080963973643943990) (lf 1007667) (lf 1007667)) (node (lf 15906676901) (lf 9002947933666353479692) (lf 15906676901) (lf 15906676901)) (lf 3457325)) (node (node (lf 15637733541) (lf 112156629106704) (lf 15637733541) (lf 15637733541)) (node (lf 12953559225) (lf 1130485978969063432) (lf 12953559225) (lf 12953559225)) (node (lf 139104127590573) (lf 7231952435987167510576) (lf 139104127590573) (lf 139104127590573)) (lf 3408225))) (node (node (node (lf 1122313) (lf 107212853477404) (lf 1122313) (lf 1122313)) (node (lf 8781442908838841073806) (lf 9298077834343338311710) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 828759092217905179) (lf 62128917192781) (lf 62128917192781)) (lf 2007221)) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1080959575597432878) (lf 1499191) (lf 1499191)) (node (lf 1810589) (lf 7305586267904576503816) (lf 1810589) (lf 1810589)) (lf 3318163)) (node (node (lf 12953313437) (lf 1144046255204073539) (lf 12953313437) (lf 12953313437)) (node (lf 9224227824150015983770) (lf 9298077853035035983936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15638257831) (lf 6789194530728616263694) (lf 15638257831) (lf 15638257831)) (lf 3522871)) (node (node (lf 15637880969) (lf 8855211860285916020764) (lf 15637880969) (lf 15637880969)) (node (lf 11953940561512599404548) (lf 792710503452598284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194347) (lf 9076861041537218084932) (lf 16175194347) (lf 16175194347)) (lf 3195245)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9298023790048298139676) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1130537656418992142) (lf 15772262603) (lf 15772262603)) (lf 7584211025)) (node (node (lf 95118293049477) (lf 1144001175226966046) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 9297978762848117375020) (lf 132504104607919) (lf 132504104607919)) (node (lf 1810581) (lf 1130537659237564472) (lf 1810581) (lf 1810581)) (lf 16577798329)) (node (node (lf 100065692762246) (lf 1135014321366990912) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925142) (lf 1080962874132201524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 8560226073697495678984) (lf 876647) (lf 876647)) (lf 3375385)) (node (node (lf 11611185285) (lf 1144008871808172048) (lf 11611185285) (lf 11611185285)) (node (lf 16980091053) (lf 139646433230920) (lf 16980091053) (lf 16980091053)) (node (lf 7449976939) (lf 6789194535126662774806) (lf 7449976939) (lf 7449976939)) (lf 3342661))) (node (node (node (lf 10000343173) (lf 112155286855696) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 9298239962830412316700) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121509793800333) (lf 1130538756333289492) (lf 121509793800333) (lf 121509793800333)) (lf 132507191877809)) (node (node (lf 10671480971) (lf 1144008871808360492) (lf 10671480971) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 1135001672419639340) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761883) (lf 1130533262801600592) (lf 761883) (lf 761883)) (lf 114852565098911132447113276)) (node (node (lf 1302683) (lf 1080976071694614604) (lf 1302683) (lf 1302683)) (node (lf 12953526453) (lf 7527136373262611120182) (lf 12953526453) (lf 12953526453)) (node (lf 7852597349) (lf 6789194529629104635916) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 11745419399) (lf 1144014369366392848) (lf 11745419399) (lf 11745419399)) (node (lf 17114341567) (lf 139646433230934) (lf 17114341567) (lf 17114341567)) (node (lf 139104396091627) (lf 7674674287159932289060) (lf 139104396091627) (lf 139104396091627)) (lf 3408215))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122137102) (lf 819742000042917918) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14966907023) (lf 1130517866685792292) (lf 14966907023) (lf 14966907023)) (lf 68727329415221)) (node (node (lf 10035244958226898321416) (lf 1135006070465912884) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 99517816152213) (lf 9371765740242601426990) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403)) (lf 8523849825)) (node (node (lf 1302559) (lf 131948912312387) (lf 1302559) (lf 1302559)) (node (lf 1548459) (lf 1135007169977778230) (lf 1548459) (lf 1548459)) (node (lf 7449944167) (lf 6493929531958414721038) (lf 7449944167) (lf 7449944167)) (lf 3440943)) (node (node (lf 12416508041) (lf 6443155472) (lf 12416508041) (lf 12416508041)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 8855504637150434525356) (lf 7305793455477668479024) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3514795))) (node (node (node (lf 9195012228) (lf 1135014318951071772) (lf 9195012228) (lf 9195012228)) (node (lf 35737416622125) (lf 1134993975838162974) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750363153) (lf 1130512369932877872) (lf 53331750363153) (lf 53331750363153)) (lf 69826975260759)) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 10537312403) (lf 10537312403)) (node (lf 65424767508503) (lf 1135002771931267118) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826911) (lf 6789194527430081380360) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 12886196380) (lf 1144052856904466556) (lf 12886196380) (lf 12886196380)) (node (lf 4362575901) (lf 1135012667535835200) (lf 4362575901) (lf 4362575901)) (node (lf 16577781959) (lf 7674674275065304383502) (lf 16577781959) (lf 16577781959)) (lf 3440955)) (node (node (lf 1044936279761125512) (lf 783712103512260636) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736542807803314182) (lf 1130512367516958732) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507192058031) (lf 8707908152260916215888) (lf 132507192058031) (lf 132507192058031)) (lf 3482023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7181033515) (lf 8855247889082935050268) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 1130537656284774412) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773485231) (lf 9076897092324469669996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 9298239963929923944478) (lf 35737416605713) (lf 35737416605713)) (node (lf 16107839692) (lf 1130534360165761072) (lf 16107839692) (lf 16107839692)) (lf 17114783987)) (node (node (lf 810733704834072708) (lf 918839882200670272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 819754093999734836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376054815) (lf 8707655911099364409352) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 1351843) (lf 1080949679992307728) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 9298239982621621616704) (lf 4094009373) (lf 4094009373)) (node (lf 13282160193960349040712) (lf 7674584206371291693076) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3408193))) (node (node (node (lf 1089541) (lf 89620666875920) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 918820092333621276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 792714906532446228) (lf 44535388872717) (lf 44535388872717)) (lf 62129722695729)) (node (node (lf 918828891447050372) (lf 107213927022636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080969475564880044) (lf 9371810775139363586092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443285653) (lf 1130533261996294212) (lf 16443285653) (lf 16443285653)) (lf 1908921)) (node (node (lf 3825393673) (lf 13086933064) (lf 3825393673) (lf 3825393673)) (node (lf 3825655861) (lf 9298077846437966217268) (lf 3825655861) (lf 3825655861)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 99517413499013) (lf 1080959575597105168) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 1080976068271849548) (lf 4362592287) (lf 4362592287)) (node (lf 16040943787) (lf 7305739397988488773654) (lf 16040943787) (lf 16040943787)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 131952334995472) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349391) (lf 9297933719155262193694) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 1130504671606538262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8892402629997261095088)) (node (node (lf 783713206178758790) (lf 95668451147822) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 29140480991253) (lf 7084360467899201519662) (lf 29140480991253) (lf 29140480991253)) (node (lf 614427) (lf 1130534363923857512) (lf 614427) (lf 614427)) (lf 9335178535360133824700)) (node (node (lf 10478164980977407000588) (lf 1144026468625399884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 499755) (lf 100062001168438) (lf 499755) (lf 499755)) (node (lf 7852564549) (lf 8707655913298387664908) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 100617059360903) (lf 1144019866924613648) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 1144046255204073568) (lf 17114325167) (lf 17114325167)) (node (lf 139104396091621) (lf 8781587017975575740452) (lf 139104396091621) (lf 139104396091621)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 918823944650850332) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 9298023791147809767454) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074081079438) (lf 1130512369261789222) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443662517)) (node (node (lf 10134659219) (lf 878307492667850806) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 95663954657326) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 8559919828922833928200) (lf 8389402717) (lf 8389402717)) (lf 8389533793)) (node (node (lf 10671546511) (lf 139648916504672) (lf 10671546511) (lf 10671546511)) (node (lf 1564827) (lf 105559559307328) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 8559964868217642598414) (lf 7449927719) (lf 7449927719)) (lf 3391797)) (node (node (lf 15637815461) (lf 138546787385360) (lf 15637815461) (lf 15637815461)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 69826572574767) (lf 7305793459875714990136) (lf 69826572574767) (lf 69826572574767)) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 819740900531290140) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 1130504671069667342) (lf 57729259986953) (lf 57729259986953)) (lf 9372026984762366017710)) (node (node (lf 24740957921293) (lf 89620801650718) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124826914795126800) (lf 9297942734051098345516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728659) (lf 1130538758212337712) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 5838921751) (lf 105559559266368) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 864790089333997620) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587295) (lf 8560117987306438590472) (lf 17114587295) (lf 17114587295)) (lf 3195149)) (node (node (lf 1351717) (lf 1080950779503951888) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 1080976068271767624) (lf 12953559213) (lf 12953559213)) (node (lf 1621357445551800392) (lf 9076861015148939018260) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3522881))) (node (node (node (lf 4630585349) (lf 98966985670672) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 85768350122012) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1130504671472320532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584161841)) (node (node (lf 1171471) (lf 94568939520044) (lf 1171471) (lf 1171471)) (node (lf 7717953587) (lf 9298077842039919706156) (lf 7717953587) (lf 7717953587)) (node (lf 12617996332616565440534) (lf 1130517868967493702) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1007723)) (node (node (lf 153935386165256) (lf 138546787188803) (lf 153935386165256) (lf 153935386165256)) (node (lf 106115288719541) (lf 1135006070466068532) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892515) (lf 8559955859918876213260) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 30239724199943) (lf 98962489376784) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341879) (lf 1135019264605683788) (lf 8523341879) (lf 8523341879)) (node (lf 59930564993069) (lf 7674737329858134196246) (lf 59930564993069) (lf 59930564993069)) (lf 3457357))) (node (node (node (lf 1006706695) (lf 138551552344080) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060943) (lf 9297942726354516951070) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730823) (lf 1130531059885998102) (lf 16040730823) (lf 16040730823)) (lf 7986913395)) (node (node (lf 26939175854089) (lf 1135014320159031342) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 9297969756748374245422) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (lf 140204310388959)) (node (node (lf 10537312397) (lf 131954482479190) (lf 10537312397) (lf 10537312397)) (node (lf 1007679) (lf 9298077847537477845046) (lf 1007679) (lf 1007679)) (node (lf 15638241445) (lf 7674737324360576057356) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 11879637157) (lf 138546787188752) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 698136016694919176) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 139104396091565) (lf 8707655927592038826022) (lf 139104396091565) (lf 139104396091565)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 85768349704220) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1144001175227007006) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1130534359494672422) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 14161207443) (lf 100066497658934) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 918829987938271278) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 6124994647185017716744) (lf 8389369885) (lf 8389369885)) (lf 3162371)) (node (node (lf 14966579343) (lf 1135039055815114819) (lf 14966579343) (lf 14966579343)) (node (lf 1400987) (lf 918839882871832640) (lf 1400987) (lf 1400987)) (node (lf 16040927463) (lf 7674584203072756809742) (lf 16040927463) (lf 16040927463)) (lf 3408183)) (node (node (lf 12416589961) (lf 1144052852273938448) (lf 12416589961) (lf 12416589961)) (node (lf 11953940561512800755778) (lf 1130538755527983112) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13503584177088541573166) (lf 8560181070686570725444) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1130517865209397262) (lf 57729796874249) (lf 57729796874249)) (lf 7584211049)) (node (node (lf 81000833945388945089052676) (lf 1080971123556745246) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 9371756731943835041836) (lf 132503030849709) (lf 132503030849709)) (node (lf 14161584277) (lf 1130531062167699512) (lf 14161584277) (lf 14161584277)) (lf 16577896681)) (node (node (lf 819742003734659206) (lf 1080971125838446656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 9298023803242437673012) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 10773348923200854310916) (lf 94564442800144) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 131948912230472) (lf 12685058205) (lf 12685058205)) (node (lf 16175145189) (lf 6789149499130388987926) (lf 16175145189) (lf 16175145189)) (lf 3227973))) (node (node (node (lf 4630683653) (lf 107215269134352) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1080949679992864796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1130533258775068692) (lf 114912724033677) (lf 114912724033677)) (lf 132507192107217)) (node (node (lf 9961448974183116652550) (lf 1135001672419401772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 1135001672419557420) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 1130537660177088582) (lf 778333) (lf 778333)) (lf 2056427)) (node (node (lf 221203) (lf 112161125564492) (lf 221203) (lf 221203)) (node (lf 12953526455) (lf 9298239976024551850036) (lf 12953526455) (lf 12953526455)) (node (lf 8929278100447367282850) (lf 8707538819708075819020) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473695)) (node (node (lf 10847144907794593103878) (lf 100062001020944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575607) (lf 9372081008709192351820) (lf 12953575607) (lf 12953575607)) (node (lf 68726792429613) (lf 7674593222366639472676) (lf 68726792429613) (lf 68726792429613)) (lf 3244369))) (node (node (node (lf 2617368583) (lf 734173611149213724) (lf 2617368583) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 8855247890182446678046) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040730767) (lf 1130538756467507222) (lf 16040730767) (lf 16040730767)) (lf 16577880243)) (node (node (lf 44531361882121) (lf 98962489499700) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 819750796135940142) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 1130538762373087342) (lf 2056415) (lf 2056415)) (lf 1148555359906676926)) (node (node (lf 14832345229) (lf 139651063988310) (lf 14832345229) (lf 14832345229)) (node (lf 94905178124558540946620442) (lf 1135007169977696310) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16443547813) (lf 9076861010750892507148) (lf 16443547813) (lf 16443547813)) (lf 3506477)) (node (node (lf 12416589991) (lf 1080976068271767568) (lf 12416589991) (lf 12416589991)) (node (lf 12953559217) (lf 1130494775062216712) (lf 12953559217) (lf 12953559217)) (node (lf 139104127393965) (lf 8560118009296671146032) (lf 139104127393965) (lf 139104127393965)) (lf 3440993))) (node (node (node (lf 1140924423) (lf 1080949679992627228) (lf 1140924423) (lf 1140924423)) (node (lf 8781505959783715651726) (lf 9371864810638310735902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 828759096714264624) (lf 53331750395921) (lf 53331750395921)) (lf 16980549861)) (node (node (lf 3557007381) (lf 1080963973643788342) (lf 3557007381) (lf 3557007381)) (node (lf 31339772796967) (lf 1135002771931185198) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980353229) (lf 8559964864919107715080) (lf 16980353229) (lf 16980353229)) (lf 3326211)) (node (node (lf 12886196380) (lf 1144046259834699888) (lf 12886196380) (lf 12886196380)) (node (lf 1548349) (lf 9371864829330008408128) (lf 1548349) (lf 1548349)) (node (lf 16577847527) (lf 7674638246268285353998) (lf 16577847527) (lf 16577847527)) (lf 3178809)) (node (node (lf 828759099600830600) (lf 9297933718055750565916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15369609413) (lf 828739301008433164) (lf 15369609413) (lf 15369609413)) (node (lf 132507192090799) (lf 8560226107782356140102) (lf 132507192090799) (lf 132507192090799)) (lf 3162479)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 9371810766343270563868) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1925323) (lf 1130538755930636302) (lf 1925323) (lf 1925323)) (lf 7584210993)) (node (node (lf 112710479093893) (lf 1144021518340046878) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 9371765739143089799212) (lf 12953460909) (lf 12953460909)) (node (lf 2007237) (lf 1130538758749208632) (lf 2007237) (lf 2007237)) (lf 2023609)) (node (node (lf 100066162565254) (lf 1144019869408149568) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076626847213796245654) (lf 1135006070465953844) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 106994141370981130044981282) (lf 8707800026287440527368) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 15369347237) (lf 810743593928343568) (lf 15369347237) (lf 15369347237)) (node (lf 16980091037) (lf 1135039055815114824) (lf 16980091037) (lf 16980091037)) (node (lf 109412288176133265261412394) (lf 7674638250666331865110) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162439))) (node (node (node (lf 11074084997) (lf 112163272884240) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 9372026939125384740892) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (lf 132507057660081)) (node (node (lf 96217938911367) (lf 1144021519279570988) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 1144008871808598060) (lf 1482805) (lf 1482805)) (node (lf 1007711) (lf 1130534362313244752) (lf 1007711) (lf 1007711)) (lf 1139548161054703836)) (node (node (lf 1269907) (lf 1080976073842098252) (lf 1269907) (lf 1269907)) (node (lf 1515701) (lf 864791190456238134) (lf 1515701) (lf 1515701)) (node (lf 7047258181) (lf 7231916387398939181068) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 15503581351) (lf 105558888153104) (lf 15503581351) (lf 15503581351)) (node (lf 12819292335) (lf 1135039055815114838) (lf 12819292335) (lf 12819292335)) (node (lf 132507057873101) (lf 7674728330355460833316) (lf 132507057873101) (lf 132507057873101)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 810737553593761820) (lf 4765048839) (lf 4765048839)) (node (lf 97318524510351) (lf 8855256897381701435422) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 1130500274633703462) (lf 16040648847) (lf 16040648847)) (lf 1675403390463279156)) (node (node (lf 10035389073414974177288) (lf 1135014320561684532) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573461) (lf 864786792409727022) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 6493884492663606050824) (lf 2056395) (lf 2056395)) (lf 8523849793)) (node (node (lf 10551816850382935736334) (lf 131954482479200) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548443) (lf 1144014369366736950) (lf 1548443) (lf 1548443)) (node (lf 7986815079) (lf 6789077437138304417806) (lf 7986815079) (lf 7986815079)) (lf 3457327)) (node (node (lf 15637880999) (lf 131948912230416) (lf 15637880999) (lf 15637880999)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 9298240007368015970476) (lf 8560172052492199690288) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3539297))) (node (node (node (lf 1006739467) (lf 1144000075715338268) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 1144001175227121694) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843385361) (lf 1130517867491098672) (lf 62127843385361) (lf 62127843385361)) (lf 69826975162455)) (node (node (lf 12147925139) (lf 1144014369366499382) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 1144009971320225838) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338135) (lf 7231916385199915925512) (lf 6510338135) (lf 6510338135)) (lf 3514795)) (node (node (lf 1573022) (lf 864776894657298448) (lf 1573022) (lf 1573022)) (node (lf 8389140541) (lf 1144019866924793920) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 8560117990604973473806) (lf 16577781927) (lf 16577781927)) (lf 3473723)) (node (node (lf 1044936280432230536) (lf 8855220867485170778140) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 98531217821732469624815622) (lf 936833944040112140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114734831) (lf 8781713142954398154832) (lf 17114734831) (lf 17114734831)) (lf 3195253))))))
set_option maxRecDepth 524288 in
private def p26495 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4a46c38f098942128c7968dbe84d3106c234416f9e2605bc1344ea7830a3a9a0b7c69b1b9605bc7848db682df076c0b74f0980a60bec7848f0c84d33c446e0416f9b76033c6b78c5d0b3605bc34e81df1b9636dc02982691e3105be2cd8dbb019e35bc03a8c5d03ee1a6c6e5816f1e33370422f845d1b8e1b4430f86cb17413c263a787830f4e3b8277ac14f01493b8602a8ea2887b0f7c1808edb1e1a10ce77a87a484d306142b48f390f4a1f443a68f0d036e0bd418082430e86364a0b7c18900aa317462d8dbb019e03546b78d3901023ce43d088110f2a3c24013802f005636fc6c383e51dc2053c012843d086603ac270816f04d23ad2784c3df1e123c6279cc5691d413cde21f83f89e6b059c08d4f338e8e20443ca8f0982523c246c34efb9df61d3a798cf0f1b793cbe2b28ea09dc3010c0678ee11add3b96772874e9e5b151c6e44f2b80aa3a82794c6870a6d3c9e0948d8702ce3afa405c78310151f8e40887e30a3d1e6e0918d928deb1bd43cd4f258f423a8a116c043029e020c11680a29e17370c7888f0a9e4706140298ea78ad63a9a790c5a10bb93c7e1ee802f07e53c7617a811c9e17370c6e08f070d363c2a78dc56d1d253c660ef8dbc9e2f1c643994f1584220dd274cce990f293c4e3538dbc9e2315cc7374f0f824e364a786c1850ada06e2785cdcb0ad23a4a784c4a107e636fa148c3cd05213bf602a8f071dfa01ea783c02f0056361c2508dbe9e0b00ac7494f0382ce35ba780c24b036d3bfe3d28ef5036d3bf63868efb8f061e9c7514edd9dba1d3a119c233045a0dd277cc14f03013bde20a8e57805e0f7472b8eca9deb1f443a64ef38a761632778c58d1ddf3a84776ce8d0fd13bae12681b69dd30f742a383f29dcf1c34772c7830f4e3a82134cdbb019e35bc75582691d8a10fc11c838f02f93b8e032807c9dc3053c7554edf86020bca76ec7830fe2162276dc56909560ffa76cc7d10e153b5e2be832180ce100a18fc31f06c60c8276ac03b1d651b5e0c186d685e706141794ed3823a003403e4ed1830a0bec0dc8e950b1d3b3e3a48ecd900e1c42179c56300b606e2177c2f306b60bba721c50b0bfe1b4208fc3c71c85046e08f80150235178e3468e6c8bbf039c08345238bc6148c2ef4817902e1d563fe87549d9715842c64ec9840a096a763c5590355125e24b84e09d8b02040514ec38126354a0e6c3c1078a0732760c3bf06313afe07381189d7b024c5134ebb8f061fc216fc2df020d3ae6407879f1d413ade08282ec9d6b02040634eb38102029a758ce2506ea195c15e4eaf83123ab62bf81cc90430c1c4108771901a1dc2755c0810149196624686588fff1fac40887fe9d53062c10580249d2701547494ea785f606e2752c0170a6d3a8e2b68ea187be0ff274fc3df00be0ffa400c7f910013a760c4857b0a6d3a6e3c787049d3320443834765900e1d9274bc58b036e3a563c787e88f731f443dc4763901e1d8a3dace8d0f693a4e1ef83fd00f61e7c40787049d23105c2058be08cab14dc35a865509c13a3e003873d101e1bba1f8c3dd07e13a36407879e832f060c0cb4e8b80c601f2744c3dd0a7e10441f846d7859a150401a81988cf319e436140ad8a1e0f2436b40a98152002c0564e8788ee0382742c135075a042c0b14e83877a1acc34386d48cd319a429b4e818d660ef436b4e7f89621bee37d87349cfb2a1436d8a809cf739ec5c28b810db62e0a73dce7b178e1b7c5e24e7b8dc61ba45e446c589ee1b1273cc41f0d6e142c30286d706ca16a2328c6b10d861b1432885510a6d39de35986870daa134c32c471f901a1c7a73ac3c70db139ce30d855d0b1d39c62a081969cdf0f9c2014e6d87861b4a735c55d0c2e163a734c08504d2031a72cc39102f1097e0b38e67023e04641df825f01da0dd41eb817e800b00140008e589ccf059c063801b0231399640787e89cc7039c08e46d98d661b62730c3d706e9397e1f2818700960092401c4f109c11fde40787f68deb1bd44014e5d8e7e1faa72dc55900960fe23a1c167022e006c063473f90221cfa37cc0e906e9050637c8742810f05040434e598a7e163472bce2b07e53916048809313e92b0637086dd15811cc672287309cab1acc36b4e538d6607342bd857f0db139460c481cc9c9f0e341ed4e4d81da045a725c0e7022d39263738ae29c8f031413b4e45903a1f4a07ec10301fa0092721c6b30a16183436b4e41831216040e64e3f8b56088271ece3d178a174455e4e3d8b9a175c55d4e3b8d621b1271cc8110f2938de3e987bb903a1eea71ac7190fa91d4e40a87528f871f743e146fb8df61efa719c7c30fba1dca718c29907b5388e1c78e229c5f1da440687288da71acc3694e2d8b1a38ae3ca88110fd538a62d085da8ff7082413946fd8dfa1fea713c345060d38960c5818d06e9388e104823c9c430d7413947038e061db418347e187461f8270fc6fd0e2e0382393c7870e33205439346ff8dfe1c6270ec19b072a08da3b3c8150ecd386e1f483eb09c138662d982249c2f08241ca83749c2b04cc27781489c270e540cd823e8fc30aac183478f901e1d12380c7010f1d1bc637887e10a3d1d7e3fe875e8eb320743ac4813902a204a708c7851c1f207439847398fba1ce240dc81d1035383637f872c9c1704cc047814b01c2382639388150e29) (q (ReplayFast.packedGroup 6 0xf941fc43fd8a1639d2179c57d080102b635980ac84bf01cc720424187ca396a0b7c43707f102e612080b91b820ff402f8db704be018c76981bb04be090405c8dc107fa01646b780631ccd02e605c825f048216041f38063080502e66db80b91b7a05bc2b1818507ce097c12080631e82100c769857903de0bd46e382f31b7502e66db83e704be09040318ed70806372c2bc8dc7017235bc03e800d1e650bce126861b1dba06d205cc25f0482018c02b82551d4e1d24403871100fa003401d81191a72057405c41b98ac6061462d81b88483097c6c982f300ca1d3c7928dbc847708ec1ae82408fe31b9459c474f84be0774179cd931b6e3c6412f805b07fa05bc2b18d871b960c0478e8dbb05e61d3c3c187f11e823b940b74f1d83de097a78ccd931b7a097c6db805b07fa019c7924f03829e041c00d80a29ccb157c62d8ede9b7f00f47714d8787ce3b5a3bbc15d02fd1d162b08f1d1cca3b2a05cc07f01710ff612f8d871e06361c34f8dcb04be05bc6e08777080e36fc0208f4107fa158431785890fd2203c3a28edf1e993bf62a98f188f3f06142b083df1d961fa440787450f3e3bf40dc4d879b82097c0b78dbd0eee101c6df80410942361c0928f4d9d16364a3bbc16f1e823d321fec16f1b82097c6db806507fa101c3bb472d8e5a0d5c3ee87809e9b3d346e04f4b81ce3d421fec3fd1b6d3d067a5816e87fb097c7a0816f1b8215841ef862f07fa163a7aac7830e9d3d4e1e2817e9e3b06143a28f1d03713d4618b811c9e9f00f47454f4d8ac23bc27a0c1d91b753c0e0f78dba888f106c2234ef78e9e1e0c3f88ee58c5e1622770c0411d2f018403e4e95830a093430d8e969b931e943e887ef1b8b18bc2c54cf98ac23b9262ecea718b73a542c6479b9dde162a393ceed0b1509b6286841b08c5097e67c816f04be10542078dbf1b820f94136804d00a636dc2c0840284db33e40b7825f082a36fc250872719f205bc12f84151b7e0f942078dc104da36ec3cd807103ae100c6db855b0af2371c62d874f0f061fc43528dc90a7a185c2c44c5b87ca01c420185791b8e06142ad81b9036e0bd412a8f0302351e6e3cd8cf88e4f33e40b7825f082a36fc2508f4119f1129639383ce892f129424b425f84da36ec67c8dc504be014c0eb8db684bf3714770826d1b7605bc62e8c5b1dee364c0388f4f1b96157c12f8d6f0d4a372429e858d0fd2203c3a284010b0215e46db8dc7030a09540db4f4b8a7a3d321f9c3dd07e53bde6e2816f1e9636dc2b18f4f1b963b7c3a787830fe23bdc2c64f4f8d3e37127a5cf4b1b893c9e30b858a9b8b33e46de8dc5009a01440278d931e4e35ba6e2c16f1b7a3d3c6e5855f1dc237147a885810af236dc6e386171da13d462008ee09e9f3b842be8cf9024e10046c94f49830a06e2796c1850ac63cb277bc53d1e913b866e08ef71b6e3b843d287d10fde3d3a770cee119f13d3e0b78e691d963d366e4853f093e36fa77bcdc11dee3d2e13681d71b753d263528dc89dff061479782551dfd3c262b08ee69def05bc6de8cf90252361c2508f091dee36fa7a3c0c900f53ab60378189062e3ab2775c5611d411f2e0c28eea8f7f13243df880d0f953d162b18f009e7318bc2c74edb81aa01ea734c53d1d951c2e2b08eee87fb1fa4407879f07f909b667c816f04f616140fd82010d3e1a9419c8dcb1b9218bc2af853d0b121fa43f7880f0fa21e7c385826d1b823936039830f8b0239ba136c16f07be103c02a8edb1b2601bc08e80e71b0e01540b7840f061e01bc62e8c5b005601ec06780d51ade34e40b387431c9a39a4136837502aa0f540bb4ebb8e1a3aec2c54f139d761c3273ac60d1ce9370e313858a82df370c353816e9e1f1d3c28f87830fcd3c1e0388f10892b1254270480b88ba1382200c3e700e2100a190c06700f905be0b78dc30ae60f9c1908dbd02de33e42008dc31e2205ba200c0711e1d0cb6029880a82df370c789832d02de33e40328db700c6364c17c8dc10ada01341ef8dc30d361a846e58dc90956193c3428401101105be6e0816f1b8610246df86a709423d023fac3cb02ed1e8e40887f4865b370c353832c8eef3cc46df446b88361382196cdbd1b82370c7838cf9065a07cc6dd446788ce1354235432d9b861a846e4869b1b960cb43d18db6865b0f3402f82fb1d4e1d144078777065a0b4479c4f438a8e197a3d1c1e11b8510063fc87a308011d8e3b1828e8f371e6c6c34f079b7a05bc2048dbf09423c1a7a0cf071b7920163a7865f0f062012799c16702313cc6020807c9e0f04a46c34779903a1de41ab4dc59b2636f40938cf882df370c0b78dc50d4e019c67c80711e6137166e18dc502dd3c060c28f009dfb043c1ff4dc58d4e37040268dc500c601946db8d930d3610f46e54dc59b8233e46de83df009a3c1c798806f00d236dc6b7869b0d423bf46e58dc901923a9c69c8f330a72151c2a18dbf1e32371279fc39905d13cf617c8f0c9e4b3c9403e416f9b863c440b74f3b9d9e02da405c56b1d4e193c342880b0e9d3c9601e81251b0d05be0b78cf91b8607d46e08f251b793ce66c38f37807a01f2792c69b1b9607846db8efb80be3bec75347958f2a204402f8f248ec71d8c3a24f0b807601f20b7cdc302de3c2a28dc51b0a2a3cb617c81b882df05bc7894f1987ca011c79b416f82de) (ReplayFast.packedGroup 6 0x3b36318840b0b151d063a08d569b7f1edc2414741807237ac0ec8de503d207d40ee8dcd1c06374c2a082190ac63ddc39e87410e7e1e3c3b287eb1b8e36146df8e010c6203642c5828f08163cb26dfcf751ebd1d266da81251b1d00e60ec8de51b7e374c7788e03007215b42b38dfb1c0a019c783845f1b6a113c6c2805b05f2380412580d303661d2476680b71e163d8a01ccf5100713dde0188219032d3d467bb8dcd0a92152c7a84f779de207b470140399de2380c6df8dd31eee36d401c8f309eef3bc470181d91bca36fc6e98f071bf6017c7bb8d851e0200e63a3873f1ef237d40f68dcd1ef600e46c78199059e128c7034f7b806e0b340cc4f799de2380c24f84a11c0e363c0f682d11b9a00d40cc4f779de2380c7838dfb1b7e374c7bac06303b2379403e8027007e00ec6e68d570432065c39e878f1eea316a798c05b05f23d22778c1d91bca36fc6e985631de237ec7b28f730b121fa43c78dc71e62361402d845f1b6a381412681b51eeb0bd44084f738a7e3dc629e8f519bea127c7034f318ac6371c0db8d85049a3d42778cdbf1ba6158c0ec8de500be3bc46fa849f1c0e14f477b8f309de336fc6e98ee180be158c29f84071de136fe0e98dcd1dc20b346df8d8e9dc307847018ee3008200fc6fa8dcd0a7e07646f280391cba06646fd873f1eca1fac2c78589082215747704e5d8072101c0cc8e5d1d953dbe3f7858e9edb13c422341418f3a05040cc4f6b9da61cf27b4c4a71c0d3d9e0ef8dea9ecb18c430d8ee19dc238027b1c07f1aad3d860a781789ebb38046fa854d02dd3d5e22b8e009e5b09347a88dfa9b2700fc03e46d786ca08f20eccf5d1b2607646c781f303de07947018deb1b9a158c36b8e5d1ead364e6c98d8500ae07646c781ef1bd63d846fa803703ca37342a582cd03321cf43c781f31c06158c7968407036e36d46fd8255080215e47024f619ec207946e64f6183b2363c0f78deb093e381c1688d931b0a015c01a854903321cf43c78f3103e6380a798cf311e5a018c6da4ee1889e38120ecc1d91bf6019c79b41d99b26361402c81d91ba63cdc0f7806303e607946f58db51c0637342a081b9080e12846fa41b985f206e26c9c1f31c063b846fa8d930822101c7b14d939dc237d40f28dcd03e6380c7b081ef1bd607646e98e971b2600f47008d8f0dae1cf47698f5e9ec73d7c7004f618ac63d727afc4511bf53d760ec8dd29eb7185c7024f59886e121a7abc1e51eab37342a0858c9ea3117c7024d938076364c6ab4f4d80720fca225c76f060d111622284cd08953d2e2b6805f1e8b093440e426f84de38662bd8e5080673864019449d87820c7224ac49d0929145e3aa877a89b7145c2f644d3829e0bba234c4d309b611a27a0c3cb0eed07360e68f2e9e7b38ac2c747b58f6a3a822f6c24f0bd93ce62b0853f1de13cbe28681729e4b169c041c08304253c762128e889e33106c2204f0d82860602781c05b1e593bfe3e387249ccb14fc7324e538ac2394a776c14f010d1c9e75086190e4d3b5e3f48ed39d1a1b52768c53b0c4a162a763c0a702ae11aa751c53f03711ed63da84829d2b03fc0794dbb8a7a1632019c0331b7539d6318858e9ce3043c1ff4e6f8c5a162a733c177053e028a330c62d0b1d150e2a186bb0cc1396e02083209ca73a84776858e9c87106c22145918e7613222c7c5910a2a163a720c553088d38b628781729c3338ac6e04e0b9b8214fc01b8dcb8fd638e41f94dc780ae3d126e1c563036d370629f858a9b7b15e473744338daa10cc62d4dbb884e3a2262ec05918b9207640e86d49b6f14f42c84d93884e00cc29f8e2d1d1135be12a80b71d9e06da62ec6d50ada092c40ec7a71eaa06da40ac4cb099a1192408c0691da5203e2b18ed0901b0e1c705480980863c0a403c5631d291ff629d8dc28ff3158c79c47f38ac631723f3c5651dfd1d0e03487428fcb01a473347e18312394a3eec3891c3105be1f2816e8fb701bc7a5432d85f60cb228dc05b0a3510f602f843c8fa3017c79e42df81d20b7a3e7c1831ce119e63588678829304cc0a4415f826a057a0b2c13502c91af635586bc832b060c0ca4199830606620a5c13302950536099814c828b04cc0a241478266051a1f7c3dd07dd0fd61ee83f48f230c943f04163826a058a0b0c13502c106ce0c281b287ff0f7c1ff41b7830a06da0dac18503691b3635686cc8eeb1e443ba473b8f221cea397c7910e5d1c6e3c8871a8f031f743c047b18fba1f6a3c1c7dd0f611c8e3ee87228def1e0c37b470d8f061c32379c7d10de51e963e887a48f5f1ff43d747a98ffa1ea238bc7fd0e2d1da640687688eff20543bf46ef902a1bba3d6c8150f591f1e40e87c68edb20743b647cd8ff220223dbc8070f6d1c3e408870e800f203c003459f8fe6167a28fc7e70a3d1f263f2851e89931f3c26447c78f8e13223c0c7cd09911dfe3e484c886af1e041ab477d8efa0d5a3bdc77f06ad1bbe3bd8356800f1bbc00346f38de6001a37bc6f7000d34e602c8f2e98b7017c78641cd831207323a7c1871d8d196635a86588e231acc72146d580be3a8a362c6b10d8903ce09f80f28427062c10946d18d661b42363c6b30da9056e09d815a8357061c0d545a98d6e16a2361c6b10d851b0635886c08d7f1ac435f42bd831a0af20b9c13d02e5100e35886c687f3))) (q (q (ReplayFast.packedGroup 6 0x15742c58dc11ee1011e74680271c0a0654701855d08a23a846fd40399d7601ea013c027007236d2013c0011aae065470180351a42105c700840f1bf6009c70284010b0211446e98d8500a6095403f8f3b000500e60ca8e03006a348420a8df502463d42013c0351a4203243a04001832a380c01a8d210002105c20784151c0237ec6fa816f0a42128420080388003065470180271b9a1504702855d008e000476c87ef1e4d011e01a8d21009a0144029804f00ee36d46e98d85008e37ec0ca8e031c0a059c75a826308a21162000c001008e37ec01a8d2100f602dc6f280cf01b6371205bc1951c06009c6e685410002011c6fd8e050aba00d469080b71c021864068858b1b0a1fac3f4806d0e7e1e3c3e78199042a0afc4048d8f025207646f58eb503ae10da05bc1951c06009c6e685410002011c6fd8e050aba03bc6da80b702de37d40ee8d8f0c2e382a0eec043029e177c15f814107e503be01a8d210246049c6c78deb029e0f640c040b78a421002013c001006a348405b8d8f01de3614027802700f604a40678deb03c63792013c0ef1b0a38140ca8e030aba1c1476c80270fee1fbc6f2861b09b6162a0ecc0351a42048c79640ef808a011c6fd83e7030e01b40408025016e363c01a8d2119a633440ec8de5045e3acc76284f90f9603bc0fa41d99c0a065470184511c02186401a8d2104f6036c22a40b7806a348402280471bf60f9c0c380b71b0a01b4040802501ce36d4028800103b201ec38487b701d6011c6fd81951c0638146698cd108a21f2c70081590c32120c2118eaa83b301140ec84511c0102de022800103ba02dc6f241dd806a34840278e05032a380c2ae861b049e033c03d87091db21d943f7828f1b82162c10a8df50a7a1d3c1738e06816f334c668822f029e08b440482e505ba07741ba8db507a605a40bb4027806a348402781951c063814382878f039e374c001c2551b8500060238dfb032a380c70280351a42334c6688001004e000c016802f005637346fa8d8f0ab205bc70081d9089a361422e81cf1ba6095405b8ecf1b85117670281951c061166700861908ab191c4e6444d88b2117424b41d9806a348406880db1b0a37940a7822f1d89011e01a8d2100aa38140ca8e030aba07640238df50a7e1e6c0ca8f5b1c0510de1218dc31ba5076601a8d2100aa38140ca8e030aba07646c287e71a72374c3d287ef086e3a4c0678de5039e3d5221bc3fb08ce00d4690802d005e37346fa82918ab205ba0ecc081006a348402a8e05032a380c2ae81d9005a00bc0158dcd1bea363c0a78ef51d8a108c21b822f1c02379430c80db0f6907666698cd103b237d422682911c01113601a8d2100aa38140ca8e030aba0864749854101b637346f281e31cce37aa148c4990922113422a84e08433157439341d9832a380c29f80351a420154702855d1dde3c9a0cac0351a4207646f2819501b6380406a8d57052211446fd8f631c0a159402a82191e8a374a10cc0351a4208646fa84511bf63d8c02a81d51b9a152475c873c8a93152c01a8d21005e06640cb82bf042a20246c78f7b1ecd08662a6816e832b07646f28e05006a34844058dfb00aa3a6c7b184091aae37d401484a11b1e17c438387050e7e1e3c2b38dd303aa373410c8f77032a15241668f7c8be300d46908d5700521d242f84e9b9c0a202c6fd81d91bca3a6c7a58dd29d3738144058dfb0aca00d469081d51b9a00b4749416f808e05ba6b7c02f1d25202e78882908f97116440545678ace1f2a148cd85052217c63538dea852300d46908291005e00ac7ab45ef859e3dfa148c1d91bca381412780351a42033c02787490e121d9430f82908a3b17bc28e85f08e9300d4690807b024e04a46da8d8f1e0e12846fd84091be9076670280351a423dcc0ec8d5703e2076c6f58dd30ace3a6c3a48d8500fe03246b74749806a34847ae8dfb08a238042098df509423c1c3a44f5d806a34842048f5c9d3738140ed8dd30ace07c46f581e71b9a00d469081d91aae00a47b98f791c02190474d8d8508a237ec75c87930252363c25084871bea108c2a583f09d37159c01480c91d353de670281db1ba6159c01a8d2103b2355c0148ef11ef236146fd8f1180da3c427c0c1291bd53dfe2a481989efb381c3518dea9ef300a406b8e929eeb10742d44f73806a348402981db1ba5076670280351a4207c40ed8deb1ba6014c09381291cce36d46c78d851e0e010c6fd81d90fcd3d8e01a8d2103b210240238df49ebf053c0514e67810200d46908127025236d46c781670086053c7334f5d82523d5e6fa8f518942363a796c1671b693bc62b3805301a23a6e12a807b1d3606da01cc0391b693716700874188a236120fac1231b69077601a8d21024e048c6f582e11b1d076601a8d21081a10247ae40398246363a01ac1dd006a37ec0338f0a806b00e46f580350ac2076201ac0391bd600d40ecc1f51c0500d60ee803b007237ac0ec8de51ee61d04009806500c2374c6c28dc70e8e1e3c39f87e91d9a38040f48dcd1b8a101c6fa8437014e128410a8d8f006a1f3a6e2c1d91bca3dcc3a080651ba601846c28dc70f1e1fa46e247419e16077601c8deb03ba374c0ec8de50e8236d402d81f51c06158c0f48dcd1aae00c410c87cf0e7a1e3c7808d85036e0934702873f0fd63dcc22f8dfb1eae) (ReplayFast.packedGroup 6 0xe7c27d85c11c76198c2e347958ee21e222d2c6b70b4a13823b2c18b031209c23a4c4e902b10b9e17382788e83083c13b45c78b8e16f429b473d89fe14045bf47278b9a112238dc4e90e110d1e38d87de8453027c0ad422384520d1c111470f890a09a2384c387011e052a330cdf11a3a10246fb46538c6e3c822f8c4f50cda170216dc21b05b50c7e0e0831e8b830e7c36142df89f60b7a2b2c37b04fa153213cc557035509d613c836504e9153610282248a9317342204541872638ea28dc089043d136e3bc87510441129e33782ea8933116412d44938a163a02248c68d0d8d1176377876f0605116639c876088ab06b40fc4315840a0a0411243118b7213ac35e42df873e38ea137c59b0401071e0e38ec0845b1bcc3e441f58b96170429b41f185620bb20efc1c10631076e3b8873483b30adc24780f28333066c17541978b9e38ea0acc0f70291048624984e081d7043c18340ab85561de2027c2c9044d011e0dd82708087024c05a827f02ca3a1c01ac7170e6d00b6016803500be01746774035805a33ec02d8cf4805b014402980551b3100060238001006a34846698cd108c2116c016802f005637d424b8d8e805b00b4000804708be37ec01a8d2108ae3804206812103b100b6000804708be37ec01a8d2108ae3804206845b08c204840278cd319a21c1c3828e390e7e3a3436a8ea11ba614540c4806b03b607540ef8de51b9a37ac7bb802d0bde065c0cc8d571c0e085416680811b1e010c2538df507e2108c05581591c361384075802483b301ec0ec80db1bc907760738e5e83b3013c0f88deb008e076c6e98001006a348422b845f1c0237ec2b68e9301ae399c6ab41218002011c01a81211a41013e0238001006a3484027812180aa0482027c047000204847018561006a3484207804f005e37d40158d8f1d4200d46908e03081e15843d287ef0622380a027c0351a42380c207856103b23734773804e80ff01ac137404f806a348403d807f1bca036c0278e0080ff011c01a8d2103c637ac09381291b6a363c034807e83b3380c2a081dd1bf6076402380691b6a01ac6e980351a42103c02a879e83b300d46908e0303ba37ec207856100aa150401680470002115c7498ea11c021e8406b80db0e7e355c6f287cf033202041338215057e031c40481d91b1d0776023845f0001050612d875f0ef5048622f8dfa81df059c090407f81ce3ccc023404f8002115c023c0ef006a34846c2804f08aa37d4017814100f63b643f7804700fe380c04bc53f0b1901fe01a8d211b0a013c07784551bea00bc0a0807b00fe1c1c71c8096808f01fc07780351a42361402784551bea00bc0a0807b0e0e38e40238dd30ac6380c04bc0351a4200bc3518ee91c0d01fe6f5822d01de00d46908d85009e11546fa802f028201ec3828e8d0e0e1c3c0ee80471ba6050c0a78d5700fe025c2138e010002113c0fa422d81de00d46908d85009e11546fa802f028201ec3838e3903ba08b40248dcd0a960fca116c0ef006a34846c2804f08aa37d4017814100f61c1c71c81dd045a0c546e683f305ce151c703422d81de00d46908d85009e11546fa802f028201ec382878f0e0e38e40ee80471ba6177c6da851b07e505066c280351a4203246ab81dd019e3794116814f008603bc22a8df5005e334c668817903020eec1eb837501d20b7c0838e07057e0b742a383f302823732077c4551bea000401a8d210826102407744558942077221bc7790ea20892188c58d0a7a3da20eec0351a42363c7c08d8f0d4e380c1888de5006a348401580471ba6361400081dd019203446ab8e010c7a3d646fa84150a7e0004243844f084637ec3ca83f083bb1a9c70183111bca011c6e98563006a34840158d85009e077403d8ed90fde3c146fd84371c0239bc2a081e31b99113671984b0886f113c0004311808e374c01a8d21005636140278001019e371c3a68ed900f6048c2078db51bf615e420041f58daa37ea023c1f51c063d9c01a8d21008e37941888dcd005a07d47018d85009e033c3a487070e7e17bc70381290946363a18ac54b1e990c460fa81d51c050c3e32982bc84c7142c36341dd806a348420781dd1bf507d600081f51bf6113c0fa8dfb03ba00d46908d85009e011c6f280cf04c637d4017807b1db21fbc73a8e00851f1ef4256426383ea37ec01a8d211b0a011c6f280cf009e077401a8d2104c601ec76c87ef1eca163a131c0351a4200ac7a841f5806a34840238de51b0a033c207856104c607d46fa42638ac200d4690840f008e37946c280cf1add07d601a8d2109423c146c741dd800200d40ee8d2083af3b647b740b78b4e084a023c04703b6380a023c0011b0a00d46908047016e105c20780ef9c02113c6fd40b7800209942bd80351a42013c6698cd1004e355c0e78dcd005a01ec0688e010c7a03bc6da806f03ae39446f58315062204a41198d8f054e08b47304047800200d46908d85009e011c6fd80b703bb105c2278e00832b18442c740b7806a34846c2804f008e37ec000844f1c023b643f78660808f1c1474680351a42103c77540278052013c7a340019c0a0654701861700023b643f780b6800300d46908001009a014c02a8dd3061e37ea000c027006a34840008d57005206547018e0500f6035c0648e011b0a011c3f48e6a816f009c70281951c06)) (q (ReplayFast.packedGroup 6 0x60409d8395079e1e143b68e7b0dd21acc19f817f07923a6c3688e770cf61c0c5dc867303313ff614b82091fc917f62e585fc9ff705fc7f2c3c51fc93fe604e823686133fe41a8825704b202bc365830902e53fe6181830502121b2c0b980af04b93fde08583069f530a840cd8181072a0cfc2cd8fa90402019403e809d007a3fd670e836b05d13d6e27a8f5a9fe701847974ff18a123a12103c2070bd20962223c0a109f2111a7f7cf8506521ba45ae4fed8a1e0f2403f4feb8566039c1744fe980f22e6a7f3c7550e6d12662f384989fcb180c7234e998b9e3a627a1c4851e853f8e2f286429fc3063c03a82009fbf023c7ef821f031e19d41774fdf82661d443bc82a90cea0bb27d1cfa3043d3f7633785c09fb716d45d74fd98112024c0ad84f9175d3f5e33981a305dd384e0568e9b1c0e08342d08e129c0b174411d4bcf815a17cc7024565979e15927eac5cf05bd3f4e70d86509f23068417446d9831e0baa03fcf9100fe1b627e8c5cd0d893f3e1be8e329f9b180c7e5c4850c953f1e28686031f8d3f262cd86449f8f03143874fc5823e39ea7e1c18d1ef93f06084831c9f7f02bc7974fbd88de038a7ddc6b7041a0dd20d4c395035219cc1754f698a123da27dccf930e1d3ede34682629f6b2a043ee8a428a370e5c35587530dde3ca4154851b17593e361e4850f0dd202b474d8e7700fe15dc7c681a30b3207e27d9c5b3040a0882349c0a10d253ec638c8e149f5f1ba457d4fad8a16395228dc2e909f2063c28d815a9c3f387c39b40e181c21bfc3ab4fab951a3ce44fe4f9d9f3a2a627c9c0c11f253ea62cd82a1033607e27d3c2a90ef13e961d881649c2f04fc1598e169f1702fc7c54229820208a27d1c18f05d13d4605a83b11ea13e863aa872a9f3f2b5c05a8a5c9f3b3ce45074f9b95e603ac56b4f999bb21aec6ed4f978a1617fc72a4f9581f60404012430982120c2275bc3971d6d3aa60e08ea89f2702f40124f919d5a1f840358e0083332d6c7c281989f1f0a0c1468afa80ff01fc3f0806f02e53e363028f828e073dc41bf86e91f062ee45ad8afb1f0a043c1068283079e0dd43c282a90e053e2e05d80249f132d4c0868a5c8deb1bd401b4f87915e22cc29b4f8586522d6a7c1c95b12be14da7c0c5b3155539de15a86671ced3dfe27584ef144d107e20f85a89efb0acc0124f7b87621262349c4f902b51a4634986909ef30a0c1438a8c9ee30e947b84f73821e12c27b8c3a315ad3dbe15a83749ed302d40b24d8587d236127b3ce1b1d51384670883ce9ecb006c08e4f6380c238027aec28d050e2aea36cc50f07921b627adc10502b53d6630585368d231a4429b4f579d2605fa7aac11f054d3ca62dc8f289ea3141c0b24f4d8736028411e4e6f816a39ba7a3c601052e19126a5c1571a953d16088850702c53d0e04484469e77083c0234f3989de1c220e4c5371e5a072418d4f33834614da796c6890d1e14da0ccc10f060e0aa40cc4f2981260892793c46f00ea0392790c18f05520baa783c0f505520bb2782c25b0eb21e12780c5f50bf614da24ec2b1093917f61ca82970352082411c45f78bee17f429b40438762010a710c3b91c41372e2038dca8433102c10c4bf18ac62fc272ec54b1cb93b362b08ecc9deb101c79c4d578cea355a720c41b1c813ae614b8eb89a3b14f468e41618a0e0582393c4f70e4d05661c1815883330e540cc4eef80d23cca001c05300051abe02b8f008b3f1abc2cf4ee785263b9a774c3870f413a661cc8e989d0f0e2c74346d18a161b4201bc0371dd10c461c483109d77143475d4df18aaa37c22e0c4fb0b811d3e025874e9dcf0f1c30581bf0ff51e8627687a0894b13b425287a08207040c0ad4d57856204146ab4ec183763b02767c6890d1e16fa762c37b050e0f3a719c4ed1c653aee1e280c502e5390672084429d7306fc2fe87fa9d6b18040564e7f9cfe058a759c165006a038a755c507021a058a713ce27079d3a96145880c9c430a7471083da808f0efc0234e9b8a1e0f243634e998cde1b02749c5ff01593a1e277814a8da3182434586d09cdf042c0af4e6780d63aba731c5d70d89398630285369caf12142234e338122052a716c3c70c021b4a703c68b1e5138161e4850f015a1b1c2fc8f289c070ba407d8ea89c030f247164dfb874609f410283cf06ae37d617b82569be3011411a81aa9b9714fc72b430b805e372a184c30b06920c226e1c0531b8537ae0318e628433017c10c4de583c60bb26e9c4350bb1207602f881c9b9b0064752481d8ada20726e2c0f7028936d67778dba9b3314fc1f84d8f886a090237ac6f51e853056029807a806710440194bff8a1205925f8c53b0b152f8e3c383ce979f1d543c54bcd979e2f3406480cd17c52f365e680d117fd2f3e5e78bf101ae30523b1c33d07b50d9e12687630acd05de1af813b06ce04f40bb8cef86820f6a481c3cd1205154e2a9804119dd36161f384629adf04ec09e817a9aaf0ccc17642e780920b9a473c2fb079a239a329c553086a194a1ffc05507fd34862d08e9c9a3b157c2c64cfb8aa633be21a83f899a7176c35086c299a319b4361480b8c26162201cc0550c4e14ec207856100711f9e214841507e11f2e1f88e9900f51ed609d813d02f1058608681608f4b13cc33cc3990cf11e8604a814a8b7f16fc2e485368f3f) (ReplayFast.packedGroup 6 0x1fc0ba8f711cfa01fc1cb81751ee219d47da901503324094102827f07121aac09a8fab07b6146c80687330ea61bbc7908fb2a01b02d4727815f0562042417581cf1a0d146e09a820504fe0e245e3851b1ed13ed67b890029d1f0e5c3a98e8f1f69146e28d87329fd33d445dc4fdf9cfa2a0a24cc4991ed1146e082851a9f5705d480a83b71c9e02d4102827f026a1aac1c48fff021637d41e9900e9f4f1ce41ab4f738bca192a7b8c07f1edb19d41cb82a507b60d8c75b44b7896e1af2747c0891eb501960fc820100ca3942727cf691cde2d7a70ac205102d1e0e242864c8ebb00d406e45ef844a10dc3ab84c70f0610ba186c3db077605e2116c28304fe2a8203fc7a500fd06be7d0822480ff06041168a39033219d4727902902f2143c09e83bd13e628dc2d9838d0d560e244fe820504fe21d4439886f10e202b474d85e50cf63dc419882a9056628bc507807f0756043c70a825b0eb61d743a988130dde1dc43ee8fb3097a04dc09c830d060e023435e81af1d1e17ba70ace9b0d0e21d443880af1c023f0473086fd834616640fe4633876204d41de838d0d560e241028fe91d021d442f28fb304b6063c3ad900d05d512fe1e5818088ff12147b6422d88fe06020d8c1b1035e08b223fc47f071a19d40cc8e4f204212fc15882eb05da063c07a86fd157a3fd41c386328dfb40841c581791c2a1cac3aa83312046023c261c205043d12fe0cc847f1c9e40841c686750dfa08140bc8fa716ba0eac7d586ad097e12ec2618bc90e121c943dd8e9b177619ec7b94fab811e0e1c0998fdf01ea0514392872b0ef21d5436cc2a90db2087a7d3c205011e0e1c0cc902102661aac79c87250e561d5410f87dd031e2d6c17583ab1f4d1bf60cc8e4f0cea2af455d817907760e2c0cc8a990dfa2acc0878fab05de03d470a87290e3e406e817812a9f57066473b81a320753dc635982eb06ea068c2d38e068dfb066436d8abe8c67081480d814488ff2bf40cc8fab0e521c7c39586fd151a19d47278afb202e0a2c2d98f7115e6063c0bc82ef066202b407a8ad71fda179408790330b0a18cc23f8ae6a07f0aa4158877907562cfa81ec4c1096140ee45988af1cc140e62cd8642a06f13c4220503588fe0392819c1fd206301d4095502f80f22aa2814d0291471205e1c48311102e3ca2727c2a51c9d40b6286870ea0573c043874e4f82f20eec7274fe98762383c3ac816504b613f47f450299476409e36d8a36a04b2af4811cabf0db62aea810c28504fe2aea80fc485203b166c326501b9f42087a6fac7330e6e1bbc3af8df48aeb1cbc2ba5019877a0f6a80bd00315f940561d883b31509404e1de8f969feb2af40478a389fe704cc3964fd38bf21b4a7b8cafd13fa2a347d5808f04471cac3aa8222833306647b88fd30b813fae2878e1a9fa719bc0cc4f719c3a060273fc5071cfd3d9e0b5811502263d9a7b1c6b11d3602b428785771fa53abe1dc83da9c3b0e5414f833b07b6066c19d829f072a0d8c1b283bb1d5d384e1dc829507b5069e1ca81a71ff135de2858e550d8e181434840998122051a043c099010d340e1c58e3285d3340c39a419983320ba41de83c902fd34261c58e1485d30ba468482a11cf50ba619f8d0903320d941b183950336387477c82e89a1306641e881991a120eec1b28363072a35da20fc1f5083e14da6bbc19b1d5d34261e981998332047c684817f1aee06641048fe51a1239ea6bbc199023e34240cc82971cf5348e0378eba9a130cf46844d19880e3462684c199052a348a683c2b10631340e38f812e83330cfc0cc406380c63d8a2bac8190d79070668486bb1a0d06667098199072a35dc488890d1fd6066c2ba82b103820ba40c081011a0515d66bb817f1aee384c7f5819b1ee215d27f5cd771c26066c0fb817f1ee33fd40cc890d122206047f98d0383360e546814e039f263cba6bbce131a470e541ed4d039ee238741b58e028aeb08042ba8d031ca133ae6758d2301ae35da681c06b1fd503366758cdf019a340a808c41b08d9403e6ba87431b39403615486ee9fe7018c7f94ff583360e5401e803b1fe9384e19f8e128e431c5c390500b86ea137c04350098016031a803c5e50925400e8018afa9fff3ffc5ad4e618a161b447308e54a00b1b6c4b550038db62bfa16ec2dd06e940063b687249fff1b6c5af4feb80de3cba709c29f02fe384c14f82a11f8b39ec74d868d1fd9384e14f8e1302fd3eb61588fac9c27066414f82a11cf624344888e9b033606047e281fd0d2e1664177814f1c253f161ca833103363fac7e28e009fd7066c0308f711c263f5c07d81011f253fa62f28e549ee302747b84fc59fd63f06031811c9f5b1a3418d4fa98bca3eb27bec00d02393dc61ca814f01323df41744eaf85d23d8470e4ea9840207e40328eae9c3308040fc828d80ca38620ccc33f079606644b28961030204ec7d483951cf60a3415883c3035239dc7b8428d87963ea473d81991d522bf41d28bc5051a2d747f7817f1d3619ec5dd810f1f0a3fa40974f858e3a1c7c3b687891c4d3dc67dd85371e5a070c18d41df822a077a754c3cb1f523f12198c68d1d3506667d48fc51f52060409d839503360664158833105d2040407d8e7b0dd21acc1e1868d12be0dd4754831a8e073f0409541999f5206643748f8483333dc47d48f8f06fe)))) (q (q (ReplayFast.packedGroup 6 0x27cc10f8221011202dc2d5847e9e43085c78acd3d1012362275bc6e916b51e563ca87909d5f13bc0ac47958f2a0f3a723c3ad1e8937961c28de51e71088e0478f390d76088a714c6df1669379607b8dcf8e521da416a41db8222141c18381db02c5351e14e8eae9a4708141c48f3907561aac7f94d0780fe2ffe59a86db16611d9633885368aeb13bc1c585751d0d1bf600e800f01490bc66f282f08c0f181c7ac44db89b63df4053410186f6089203fc1011fba060419e807f077204041cc8e308ccf0bb402482ea89b7004c00480a68873007c00880a2877f14241da816284c30ed45ff41c98d76089a080c1c9077e01fc130810106620a6c73d43bf839205fa133c5b9175909860e48181072e05fc3da810104c201fa132c50f018a3aec30683fd05e64042130c29b067e0f1473d86b31cee3a6c056868b04ca099c13086071c020dd41598fc1023a1bf46e641c980fe0a6408041c79eba2a841458b8082030cfc0804199821e042c53c410180fe38a409d83971a8e066415883bf1b9e071c4b0896502fe072408041c79c52351c0cc807f09b605fc080811f0871040633382b1038e0efc1cb813b05da040407d8153029e1d94760816702d6011c1b88e1a8ecb00947c5820f201510e6333843905620e5c1df813b1b9e0722333c3bf03121d940b38d0689b738a46a3819909b601fa0e3c115038d136e1588911121a3b0426d817f03be059c0898f3b0049066675b8d4700fe199c0bf81990c1a0dac723807e8333351c0cc8e7a8ccf3eac71441cb8aa2176a0ccc19906d6351c7fd807e83333adc6a38e29072e04ec0cc81cb157a2d745c183a306f60a1c1948c791d8a0dd43c382030ea63ccc7ad41cb8396047c03f41cb9d6e351c714807f02fe072c3018ebd072e0bac0c382ed01f6040403f8f8b0e8209d469180248397351c03f86730cce072c4b38ebd0bed259e48686df12cd072e7148d4702fe01fc1cb8eb70276373c0cc81cb1d7b244421cc6df12d5072e73e86670ce60e5c29b85930c8a192c2f0843b087208a40ad80fb1f161d0413a81cb00493ade6a38f5300fd39f60c5818904e538fe2aa85da9c53351c0c04dd98d021b320e4c2b10ce6199c0e44dcf8d6e3c526d1c115022600926a3c07f071a3aba675c6b51edd02de31989f301222aaa042c085016d03467128c82819b033467580c901a2350a641c4fb02760b7c7b185a101591b6627b86c50b863d8a319c08f1d79018e031807c845313e41cb822880ff0cfc03f44db872e04047c844d38e6a0bde38f812c856b179c666425d8276386c27c893a83432af413f8afc80ff01fc1cb813b03421acc12e84fb05be18cc1e480ad1c4a16847b1425d834209740bf833105ee0ad457e83a504ba25940d08199045a05fc74d867b015a01fc09d83970d660f247128fed16ba181470383291776043c7c28e7c856b068412e817f0662066412e81a105ee0ad41538f8d02fd12461e1849085ef06840cc825d045a01fc56f82b5054e18cc26980ad054e2a841cb84f905ee38a42a88555020a0bba17bcb83170216cc1c48adf040a1aac6418dd91f8a373c1988b3f07560be417b8da309b610dc0c7808903ee37ac0ad44d395422e0c5c085b30712081435583970a462dc46418093102e3ca46a3865b0ea2053c81f82ec856b09747ab81a180fe3f740cc825d045a01fc3198f210cea06845e48b851cf6066455f8205074a0ad4286837f0d56066455f839702760f3c3c3875309a63ca427a80891762056c242841b1c7e390c1b68496856b0e5c1948d5716bd068612e8e7b0c663c8433a81a1033201fc12e822d1ee20dec10283b30d5a0e5c28686df12c2259475b83cf0f0e1d4c269808901263f645d7810101f6054c2428e3f1f26390415a902a89a71d4c1cb86d9043e2fdc0c784d29d6f0e5c1948d5716b938fe27c839705d63ccc0c78e3f1cad068679086330cea097403f8b83033208b47b8890d12223adc5b88397020a143417782ed1fae068415a82b31e023ee275bc389040a0ecc356809309d616e475b82a90bde11cc5b34f7980e204727b8caa10dbe2af2799c3970112053c7d14f2195fa3c8457f41df8782077a790c25d0dbe2b7a36cc7530db21bba747cfa71ed108b67bc822d15bd18ce12e817e8a372af436f8abe84bb09747ee807e84bb01fc1cb81750a360ef41ed827b04ba3ccc1028633150602d41d8850b1d02179412d87610e723d445dd46339e6609740cc8f7100fe0e5c28d83bd07b609ec33a81751e4218cc8038e8f05620bac0e78fac9d1f081452e83ab04b63a3c3ad463380fe3dc433a851b04ba3ccc1cb83bd07b609ec79083890d56081409a83b10c661ccc37782a91f6918ce1d88fe902ca13f43194fb580fe3eae33a8eb69e4302d41cb817502760ef43598e2511263c820b0ce0f02c13cce03f867511960e5c28d83bd02761acc7128f218a163a0430286091cdf041475b82ef056a3cca12ec19900fe0e5c28d83bd07b609ec33a817502762a34521900704ba0ec405a819911661acc71282eb06ea068c101825b0ec235dc39c8e6f153109760cc8a8d14860ec405a82b505622a6473787370ebe09740d68199151a290c1d88a991cde1cd438f810b207639f60d18fd70b3203d4819451b9ee201fc0ba8199204a146c57e8a8317922f1413f8205202a126605a84988a37) (q (ReplayFast.packedGroup 6 0x9ae33684f30d85094e279854084930b1c10f4227808e0dac760422387863eda003c00702f1073617b87288393081456b41c1864e0cac59f4007800e06020d0c3a31d8903e675b8b3e816f3ebc56f408584d60212003c00714723fd405b8b5d00fe2ccc1558341070604cc55e81a1178a0a9407c832701ee2bf40a28f151d6a1c943948bc90ed21ab41d782d5042e1de20d0c07f16662af414581a115fa0a6419380f71e29068603f80f987562af41028b3305560e0c099832701ee0514392877917f2202461640b794723fd41988bc90d5a0d0403f8b33070604cc55e81cd15fa068410283b3016e2f1415280f71e2a0514075c7250e561de43aa847e816f08141988bc900fe2ccc1c181330776179c05b87251b8902de1d986ad10361d643bc8259055206b4799831a800f03ac19880b707120d0435583bb00fe07340e489fd140a40a451d827f040a0a942cd83b307b60d6c1b081df000e088c0e082d102520b3440b8a2701f21d6c3778c8918b22f6410ec03f04f107062cd82230766081413f807f140a21c443a83890d56087432d82cf0d52288403c82270c6603e4767875b03821bbc79b8c24844f0ecc102827f043e1d443ac877901f202a45fa421d8766166c102827f00fe28141c486ab102e289c07c875b0ec21d4c3b388130dde1bfc22a82d9097a087435e4223840a09fc03f8a0507120b041628817144e03e43ad8753044216ac3c140f9876621c443a84850c9a192c76785e500ef0c6c0d68258800f0ecc2cd820504fe01fc502887110e621bc43a83890d5604f46eb8c750446001c3bc87130ea23ca422a8a27011213c4286841b090a1384720864b091a3c02003c0f9055a0b1c1658db9102e376c3a782791baa00fc022853f07ea33f469e879300ee022c00342239e2a362431984a31f323b3c35441cd877609220e4c0eb016e3ce439587550e2e023c1c4834100fe094c152859b08aa2b2c07b8223039a0d2c1a48f591e721cac3aa808f07123c9c16781c8839b0a941c4808f1e721cac38b87550b36115407b833115fe0eec1ed835b15e6077c39487690e3e1c9440d81330d560b6c1138779042e0b6457985050cb61aa433d868f15ce1b3403c85e50256192c084846f0632037c05781cc844f03dc2828f390e521c7c39587550e4a206c047838906a20b0411385ab0c8a179457386cd00f219ec38142db81ee3ce439487690e561d5404782db1edd088e79c872b0eaa023c1c48f15044611fe1a882c1043d115613f8205043e3884112425381d602dc79c87290e3e1cac3aa87251036023c198838906820eec09e807f1a0e405c13f8205043e1f747948225030606440c98bc7175a16b41d98f5d05520abc16482c70582143420d8bb90a0a3c54129831d021204b2129c3b312ba19ec36685eb0de21e4c3f483f50b12094c34b81f3173201e468842539bd2325c24b8d8c816f0d041dd80b7151a092614c83db06b60d7476081b182ce011a05bc331157e01fc54889f3070613bc09986ab07760ecc81182a50b360f6c1ad8eaf01ee1c94394872f1566206c38f876910321414124902f026202dc16281b08493141435e85ab0c8a1794366867b063a042480d41b190360ecc3bc82490d9a19ec18e86a90212196c0958fe105b102de03f8a9113e63abc39788190e561c5c2cd838309de06c416286bd0b5619342378485016e40bc07241b180fe2a444f98eaf0e5e206439487690e561c5c392881b01ee166c1d9838302661aac3bc81b10cb61aa433d86cd205e17941298fbd0c9506c603f8a9113e60e0c27782d90d7a063c2d582010c9a01d423780e5090a02da075c3411bca06c454c8a8d075627cc22a807f15220aac4f98eaf064e1c943b690231d3619ec0758ab288ab01fc5488a9905560e0c152859b1d5e0c9c07b87290ed20b5c16a865b031e3aa435441b19bca01fc1c481b11596281413f8205011e3ce439587550fba08947948b310b562c8c184c2a5203d06c66f2834103620e2456b8a0f1f3a09fc102808f0e561d543ee8225043e2d6c2d5818f0b360a9470c864483630e246f283410d560aac69189fd10de21cc13f820507560c9c1848a37205216cc7f680ad1d36179433d8a2f021e0c1c3b787750ea6204c3778fb3098e12f409b813918c206440c9859f0d7a19740d8430987560eec2cd82a518ea1df4377877b0ee21d6c3aa83091d2628ea184c3ab0a1a11fc184818f08a9348e1558de50682023c79c87250e561db43aa8d23064e3dbc57d901705163a6c3ee867b06963e6a7b7c59b054a3d627aec3890d5604cc3968f389bcb379454c807f152227cc757832701ee1ca438f8ab3021e04b26f2c3411bca047c1dd829907b60d747f28d069bcb047c1a08de514763d748134de5868237947ae83271ffd3d761dd82990cb20f6a793c08f0aea3ce439487690712088c10d82d884473ce439487690e561c5c0478389044615d416c8e218b56063c3268f270401088e16782229bcb0a641a083bb07b60d747f28f391c1a023c09983890d5601fc07b8f1505162d6c5e382ab075e379410b835685b738841c482db0ae938861a883890d76013a182c3050d9a06b42f28e209eb33ce4394871f01ee37940c7820100ea04c27a9c2031fc93d1632d86a88cb30d747f242b98572199432c4f3b88de16ac3264f338cf62eec28286cc88ff) (ReplayFast.packedGroup 6 0x7047cf8199038e056c11984fb09f20b342918267016a34dc546809315dd071e006801b02763b1a0e0c11b038e08ac0e081c91531002e02683bd04c60134003813b00620e4414f8299077a0d0403f869302a2046c3598e250cf61a1c16183750406067434b86cf0b4e3c94109800b0026007c3f08e610b3208ac7cf819904660b3405a832715950b361938a54846734d4064807d19e108ae2f2811b038e08ac0e0c1c10c4618b40cc8d691aca194c2a885550cd635846b68d591ac60b3c72e422b94ba2d4c56b8f7b1ea1071e6b88d5f1afe016c311862d1b0235f4329866b1af23bd46bd41c19ae60be46b3419d96622d6c5408bb905560c9c0ed4151877a1acc36c850b1d021b1c0428eb081f30cfc7eb40b7833a3fe2018c0b7009a3a6c198800700fe03440188175015a03e45d681c1021e054408f835082a319ec1e4822b1b3a1a746d0862d0e06367a05bc04d07920cc400380b7073601fc068803102ea3a6c056857702761acc1898fbb06ea08247568233102e067c2cc869f03f102de0268331016e3a6c003803102ea071c068807f01f22eb40e0810f0d3e3672068c3c902761acc1cf80d0816f0134003803102ea071c3ad839f1d3619ec03f810906620ddc3b4815101f2070408f86550d5602dc37483ab15422c4c2d9820505560c1c3b7875310260b141668fb3097a0b4c0b2475b809a001c3ad83c900fe3a6c18980ad02761acc1ba85a7023e084a3adc01300361bc2119c9650466257a378c331023900c60268e9b0d3e00c2115c22b16b519565998afd17060e941bc879484572e045e2837f0eb500c6026895905260cc47f6807f000e0e6c378813b006208ac0fe8599009a3a6c34380070d660f2409d8e25190602b42bb86051cc23e0c4b282338dd22442115ce9b0d0e0cc435983c91c4a067c11583750f063982018c04d0caa38044ac829306623fb474d83c900fe001c359813b0736389464182150de202b428781e503e6115c22f845b046603e45d6810f038236446d38d351b2e36ac6d4803108163dac3e74bad97722de43748bba846704ec0ab823309c203c41614655809a256414983311fda3a6c34383c900fe1acc003813b07363894056857706260dd47dd822b0caa07f42cc8e071b9a008c08e4655809a3a6c4ac83c9000e0e6c09d807f06261acc11983311bd60882189c3130ca9256602686f11ea9205e3438e071b9a008408e41c183823fbc589476996b61d6e5c08b310def0e8c3ca46f182ea001a36cc01b002a031a34bc493009919ae285844f1d0117562ea866b0d811a4e111804c8caf04f43598e250db1195607682c38cae0af20edc3ad03b503ae09980eb05860532081c39b0d25027627a839b013a040a30ec5e50bd30ebc3b445b7816a3aca2d1c3b31ed1147e1c9849884cf099c7ed8abc896f0adc046447f830a3c3c0da4245848a0c0a22ac57d0ca910de01f8e8a87eb11cc07240778d9a19ec03b42c9890a11020e5c7350ee2072a162c20507021bba160c5d11e99088627a815a83970aac1938ff682cb0e1435e41418a421554032408d86723b02026c0070be2001c5ec804d1cf5022e3a986ef05920882026c007072201fc7ef859f0682013414f83db09320e840458afd16662f145ae80b5050a042c193900e811704d403f86ab20062ffc7ff80b51c9e0e14155810b064e1ccc39a86ef0ee20c0c122900e809b001c1c8859f1fbe40940268bc915fa2f1410283f4809b001c1c8859f204a11547ef9003202a022c04682670a46001c1c8859f200640548128205071201fc5ff86ab08aa0d047ef8135175a013404988171a960b1421b408d800e0e442cf9003202a409422a8fdf09f20134045c3910b3e400c03f8bff016a022c2d9820507121aac09a814104b61d6c3b0875310261ce47d98165059212da045c6db016a18745de85071d6601e45ce404d9fbe001c1c8859f200602d480a9025040a0e2403f8bff0d5611541a0813502762f1c4ac895d1ed21ccc39b87530dde1d7c15482ab055e0ab412d82571ffe17ac2f481ad076e0c6418d87e5039611fc1608089011a022c110815b0b6e3afc28f804d0ded072e15782a90712303c1ba86971b0208842d182c90396360a34bc5b70d761bc46c187e90d2e16246bf4bd982ea39ea133c2670b623e02133c26715752e661928e1086a33e3c1a88ade8f2b0c943ca40f981f22d7257dc01d002e031a2e2c3c90d6604f471285c51c7528de19383068b8b17147b1486f871e0a7c3d040ab875602aa410c2ab0e5920261c180f71b9e05623d0c3bd19dd1e4e1d787690d02043c41041f780fa07da15dc6b505760dd23c1c53500460af23bec38f0b3d1dee19382d487eb0a141fa47698a0a3762003c00702f11d9e1ce8e62800f001c0c0470388ae3cba1a8cf8f050a2e0203bc351055201da361c2b70639001e003829f07760e3c677466d87460ea45af46699c0e145e27b8516843b07e410e81fe8c6738bc0a245ad8726167e1dc829919dd145e2e9866b0d7d131e27b86c50d86170c2e9866889330edc24bc33507b51156145902115f50fd61d88498869715cc29b434989ee173472b43158cda1afa166cc25184e1bba003c00703010b0e16682c30a2e087a075c38101d50bde18a8fa10f410b6e279865085b30a9467742cb8ed21df2163c72d0289001e00382798726))) (q (q (ReplayFast.packedGroup 6 0xbf65e38553187e319c6118c7105fa12ac1688b068aa70bec2a98c551842312c29e82d10c9e201462d45539e061d2c3e68553095618be0928c328aa70bec358812516ae2c1c342865d187511fe2278ca2879b14ec29e8bad1982154c66741b3886e07b40f28c8103d2325c1e681ed03a631ac0f48c97189e0be41b4837103ca00fc1b683191d2e09c46408c1904960d841ed8ad2832b07a40f281d303da0da41b681950f1e11fc64b8c6b190206cc62786d51962361c665831b0c5e100236ac47f03da06540e98ed318d506ce02d87d105f2159c65881b317b2331a23fc1951d1a1e3c0f481e503a611fc21b8c0f1b8e158c6128c4718161b5462b82fb18b606d4625824d08be314a36acd870daa312a612c5631e623b7c64f8d870daa324a607c1d3086e06547468c3f06422f1c633805d1d410c8601f832097ff15f434a4bf58e86303a408cc9300be318a23fc78f06d20db462f8c791e06310423f831b191e3a9c02b8811181911fe3c78c791e06310474686d505e631f20cac1e503a607b43f481951902317c2b18dbb1916163429f849f18f510ce30c8c7d0af2321a0cac7e903d207940e981ed032a325c635847f19623bec0f681d303ca07a43f4819518d611fc658881d03da332c23f8cb103a631ac35a86b3049a331c2bb8433178b0bd434a4ad58d6e1ad40c383e50ab214da1f7c42507dd11fe0f6847f1b0e332a23fc1ed03a607940f48ad5194a0f741f38c6b192e1adc35a836906da061c33d856b05f60c6c31785370a7215542ab8cc51992193c23f8bc5198d2f66125845f18312f160338dbc88ff09342ce847e8c5f31ac17d837106d215e43174ad587ce31ac64b86b706e2137c35a837309ae0da4267836d030e156422a853719960c6c2bc82fb0c5f09cc663824d15a9065601f86b70d6a061c0ca83e70c5e156429b855b0af21ff42c78e730c62333467d8cbe8c5f0f9c35b86b5030e18bc29b855b0af2025c7398ca88c5f15542ab84350ac631b463886271b6d10d63fe8dbb199d06561b88369178a10d45e38195048609c43178c6718ca14fc766845718d118be40e862f194106565e381951926318c648853f1d9a325422b8c5d181d2f1e2b0856318cd065635b86b3178e15dc0ca860e978f2f1c5ec8cad0c5f18bc6e04bd985f62a0429f843319412f1e6338b3118c910d601f86b70d6a061c1f285590a6e156c2bb84350ffa31b42c785530c6231a221acbc700be10d464f849f1a3a327221ac7fd1b76127c1fc8ccf19b210d4407863119812f1e6dd849f196d2f165e28e7319692f162b08e730ffa33345988ca90aa639d465f4bb9996232942048be6975b14fc29e8caa8f671ecc3978ee897030cf46a34b318a7e101c7654a818ac6163237ac2d10de927461de86c6939b042c742832709a5200e20d88028a8b00bc2a283f2939300a476d47bf8f7e12d24c0c56d1d3d25fe4bf89cd08e2275a4bfc47d08ee2e3a4afc47b090227224acc00713a920fe71a851290530e4c360481782b2203678b8eaa8cd3173412845c384a23a6c2e186688ca70e4c7e845ef89d2194c41388290bde09e44bf82330dca262a33bc3c70da5174e2e18f748807174c33b8402883f107c20a840f1bb902662768098840f0ecc10345d5873a17523f0c4e71efd1f3e1cb8d568e930e0c3a447618ec237ea3a2c05f0e8912961c384a4857704fc15d4795875a0ed456e4783870e052a3b4cd8500491d96280850309fe29fa3adc49f05d91c0e280850313251b661d38eaa81a702d47d240cb819a033c06580d319c9036606d80d919b51b3e2c085368d2f342c2038d0c883f377c2048de0841b14dc106841e8d27341467f84071a0119ae2dc8d528ccb09fc5534657803600340534239830e08e232ac3e709ae137c231465389ce13a44c4462d872e3d6a1a8c48f06a117be27484e51301169e03c812e898f13a440644bd907e11c441c4239831608e2256c9db08e2274224dca1f16ee02444e344978a1a05fa223c3b115b90b4e26582d288330e5c7e182ed05d6061c7ca437789f211020b0c1610fa50d461598e9481ff03fc254433b89ce13a42728a2a8243126c09043158e62058a079c16701e50c4e27384e516e90bde23e8b9085b71744242844685a7133423140398052035401c42cd80f211f420c42c389fe12b2009c0131ec90af610285ee809b0ec409a804c84cf19943b242638792195a128c4f3062908ce368850b0466170c73c4233898e19a41ac86c6845702542da82f683970ec475541418b320502005c00b0a16001c4d78491136e072c193898d092226dc4d782ab077a1b1c33d81db13b9072e2858491136e26bc1938175135e26142858e810c0a182424889b7108a21041de86c70396279c1c982da8397047c4d2850b077a1b1c33d89dd07060eac15580f7021e0c1c7d8876e809b383c3b6877902be0944181400b84f2001c4f489e50db6279a003c00b04f6001c026811f01e20d420e4c391092d06660cc8f88838f0eb40e541c1877a098a0cec33506760af20a8c061201201f2018c5550355002e018800b009a001c0bf80f187221e82074c74f03561554220400b801600c40bf400b853e0a64349800b0d2e0054006802300360134003813b00620e441de834100fe054408d86b31c4a142c30286c70fc2084c703867b06ea16640ce80f101d2) (ReplayFast.packedGroup 6 0x156c63381e5197208643f587a315aa15dc65a859d0d3232dc35d85bb0846090210ccad50ab614ec0f28cb90aee0f3465a41e59dba3c8a0d9c61105fa06cc0dbc4a1025230ca0d9cad50af206cc2508129187106ce30984a1030b04a461b4097805a06541b4836d17ba318c04b8c9115aa06cc64982f30ae615e418d81ff192e326c0db8ad50af2326c2b98c970ab6014c0c28ad50af2326c2b98c970ab6163c20b8c951b1e0f3464c41b3812e324456a81b30b2a325a0d9c19517ba318c0298585081e07fc0f28e52812f318c0ca8097192606cc0ff8c970a7e06545ee84090ada014c3cd81e58c220bf43118c98836706545ee80971926102463181e718f206cc2b781e4836731e463181b303cb3d2c64d41b38b361adc359860f0486207204bc6b70d6a061c1f38097192e153c1a5409798c600b40ca8bdd05e6327c2b5836d06d20c6c1f38585082a07fc04b8579193606cc6e081b78c22184c17e8c988367014c0c2c7e90f1e06dc001824317e9025e29f856b032a2f7401783dd00a6061435b86b50d66061c29b85550aae326464e83210c9e1fac3f487e31c721e3c2ce8f1d036e326c64a82430c7a183a016c1950d6a0da4359836d063206cc0f3802d17ba318c64b8c470ac6079464f847f0432324404b851917fe324a28cc56300a61fa43c78e8d1ce2316a10cc19517ba079c64b847f00a61adc26f837309ae133c0c383e50ab21154649870b15aa15dc64d84d7030e0f9426786b709be0dcc2ac84551926012c0ca8bdd03ce325c23f82190d32327210cc5630a7a08642c58c950c2633ec64c447f882a103c6488c930afa2b520f2c195005a2f746318c470366079c64b836106da3b7c3c787e903ca11fc20a8c9109421d6c3a7447f9a3a32741738123185d07960d981e7005a325c6318c471dbe1e3c3f48563032a2f7411881e51932105c76843218a7e07a620a858c83cb06cc0f3802d192e318c6238edf0f1e1fa43a38e390ac606545ee8231045e32645fd81e503d2103c6498321079a326a0f4c53b18c6311c76f878f0fd219ec2b181e90b160c843098c9a83cb00a429d87e6805b06cc0f3802d03ca11fc17c44ab889e331a23fc1b3005a079423f84ab0a320bf42af81e51e461e3c3f483cd0c2d14662af81e50c22179c2c78589082e105428c853b0c5e0bec791874b0f9a1b2c341462f98d231946c78c6c8bcf1fa43c78f23095511fe01681b303ca12ac2f3847f00a6203c20b812718a618f462645e788fe0bf42f3853b0c2f049c62845e78abe16243f4878f0c2e105c79185e718dd185e25580530fe511fe23f84aa8bcf1054207832118cd11fe30882fd0abe014c753878f0fd2049c6298c511de6189420a840f0642312a17ec6b70d620bf2190c57915aa11fa0f2c1e7032a2f9c5eb8bd503ca179c2b88beb0af22f84190843c8bcf3b7c3c787e90ac606542c4853f0a7a2f7c24f8bec8ae31adc35886110c262fa417ec2311c7d079676f878f0fd2158c0ca86b70d6a061c56a8bdf0a7e3994598858908222f845f283e70a6e15545f486130373113c5f5402d8366079c1b683690632065435a86b3005a06e45ff8bee837312ac0dc857d05f906e602983e70d6e1ad4359818715aa14dc29c81e505f21a540dc8c5685f3049c62741e58d6a1acc0f286951995079635a86b3082a1a54656402d8366079c1b68369063206540f28ad5005a2ee417c8553881e105465042f9832a0c845f0402d805a154c2b88be717ae2f7c17c8ea28ae3049c2a9c6b50d661a5462b41e5832a07945eb84ab824e30fa0f2c19503ca15dc5f782fd824e315a0f2c195005a06cc0f3836d06d20c640f282f917aa313c625840f0e160bf221bce8d1dd50fe62508c34864306545f38bd5080e04945ef84a117a507962ad8f490f1e1fa429081e7032a1adc358832105fa0794149829b0bb6049c5f38beb17d20f3629d880a86430654625812717c107962ad8f490f1e1fa40f3819505fa07943088321024e2f9c598840b0b122f7c5f2853b065b012c67d8be8864306542c7832085fb2f546278c53081e39aa0f2c1e505fa049c5f542fd8d660bf45b186170643049c5f342fd8d62179c5b086dd16b5079635986b115b22b6c36d8adc836706540ff8595030e0db41b48319032a07fc2a781b30d6e1ad41b08ad50a6e0f9c35083db03ca0bf4190832d1926239c63e432d879a10246248c91195612ac19643cd97ba2f5417d84ab11d90c865f78cb9081232b217ecbd718ce102463241e998c6311c649843d193d07961b6836906321acc474892712661a0464f8c7305f2315a0d9c6b50d6615c434a419583a607940f48195036610dc17e8d8706422b5425083cd192618bc62543cd9b0e0c84250849f08160f342bb83f918f230a40928c4087f32f1c77b83f918c6326c408856687f30fe461f812518450fe602f87d11882159c6294321978e0c842038c4918ca324463d8f030f1e1fa434c8bad1dc90c865e3865c85fb10dc0d9819503d207940e98321178e0bf41fc85530cbb324c63e8c6718963284781853f1ded154e2038c4918ca324478182f909561d2c09287cd18621a14251864f19550fe665c840719590bf601f836106da15641fc849f09420bb40d5810305fa327c62b812518790bf61b0836d05da0da418c82fd18c6311c6498c2f060212ac58380f71419)) (q (ReplayFast.packedGroup 6 0x9c0f58567005a015c65f863101b601b417182e119aa30e429e802b0b163c4c60a406d80a6159c6e38c1b0ab20f942b18f490d6e137c1b984d7099e061c0368cd708aa32d40eb89c9180a37c46668bf10fd23a344c0810f18a601a4038406d80a6159c6e38c1b15aa19ec76f858318a601b40388c0503ae2722038c0531be202046668e5f17e2039c3f78c391db200ac03d4057805a00a46e38ad50ac6014c7a480270aee01c478489c90192035c02b8d1d01de048c6f88e751801048e73a8cbc81df156435b86b105c6066c6678c07087e178206bc02900a600b438580708193014c4e482f5183e330c604863101b601ec0158c3d05c237c40008bf10fd23a344c0810f01de315a038cad50aee15e46e38c13197232bc76f863101b6312c0eb806900a6272403d8bfd005602040ee8c32805b014c2b380291b8e2b5401687ef1db2272403885790192115c60940c98052014c385802c80e315640b78c04805b014c2b38ad5009600a401381eb00ae00b42bb8cfb199900b602b80530ace371c56a85590d6e1ac40388579005a000431b8dd280e3363c66640578c4e2fc2016cd1d15aa160c22b849f183900a601381eb18d606545f381e306e20d8419f802d189e015c0388ca500961d3c0148cb1081a32ec04bc29119f608f2038cbe700a60fb42098bb919761a7c3528ccb19920c042b5864f1e921d2c3e686830d9612aa02bc33f068207ac0ca8be700a6078c64086b70d6a061c02b8071194a00bc03d87070e0a38e43c78567198e025c65883e70af214dc29c855507e23314212844f1975025e21e869f199501c60298c8115aa1d3c0148215196210f46658577012e331a02bc0d51806048c77c8c34805b009c19c833f03d606545f381e3005a01c402b84011ef2148400681aa80af065401381e303d60ce45f3833f005a01c41f38c6b00a6320435b83710d6a0da40c38215033e14dc2bc8273198e015c04bc61f06cd015e067805680e32f9c652802f18d632046588bb90ada01c404b8c190d5e033c3a68ed91829025e0178f1b01b6115c65d407198d632047a58cc6805b00b43a740578e863062016cc6b005232c40258c8106e20d84016823d19f632ec2068c5d1e6a3062016c0291962012c1f281870522320465d80db081a317460c8069010200940738c3500563c6a014c21515aa15640298c810af2331c0148c03046a05bc6628cbb0c2a036c1b3402995aa15e4663821500a632041b883610112035411e83671b1e188465d4027832a0da41b6802d012e015c10c807103fe31ac013831b005232c411880e71ef100a604b805700e231ac10c802d032a07fc0138ccb1e461d3476c836d06d20c6c02983fb0052329401781b50252004c08d8c3502ce012460c80c9180608bc7af402980e2015c10c802d012e06540ff8c6b004e332c791874d07f63b640298ad50b0606141178c03005206d406b80c91976115c60c41858d520b9c1184027804e06146524231825230d2077c06901ce03ba013c699032a0fb4185802f05f61adc26f836109ae133c358836d030e009c662823105fa18e42f0863f198e32ec2218ef1008a37c460c82ed00d20204073876886170bcc5dc40279992151c17d802706160afc2a287991002150a185c3ed099e13740d580490951009e017822f0526300c21483f10f3a1c3401387e518310bee02981950d6a1acc29085550ab2331465282f319622ee42b682fb178a3d2217dc7471c7215120dac19500f62ee40c2c12907f101c62ca81870a9e01c410c80970d6e1ad41b486b10d660db456a8537036a319c34d831b19720bec0c241b5836a102435886b30b3624b449886db126506d60da869b195906d60da8c64830b23f40c289008433015c04b8195030e2f9c2a785950d6e1ad429b82190d362fba178c3db120508665eb81b586d20db433d82fb06361acc48086b111fa06162cd86db11f101c635b86b507ce0d2a02bc097005a06541b4836d0b0a07fc0c2821917ae2f7c2b1853f1dc22f84038805717a20bcc18d8bef05f606d42c4857108be2faa0dac5630fd21e3c0da82430e8501c60ca8ee117c2158c35a86b300e21fa43c78ea71e922fbc17a8bfe80e306547708be100e214fc2b185890ae236f45f54219830a06542c281ff0432015477a840f0ac20b44178858e85a3103c02a870a843306140ca858503fe025c016821918ca3284029856305a23c8c3c787e90616105c651844f19520f34653863f05f90c2e2b1880f05e33bcc30882fd194d0b4665082f3195908660ca858503fe14fc20a81e51c721fac2c7858d150218442ae8bc705fa31bc636844f0c4a31a20f2c53f082a3c7a0d9c30b0b1906160c281b3081e01540f28219093e31c210ccad50ab636d20f2c1b3030a025c0f2869915aa156c250840f043204a461d41e5830a06cc2078ad50ab6025c0f2849f19b2086676b8dba83cb103c77d41b3830a06542c281ff012e2f5c24f805f15aa06541b0836d17da14f42508bd305e20b443a782a104622fa40d98bef1d4e193c40241b38d6215dc5f585710d762cda0c2c1950b0a06145f084d70ab2061c1f284cf0d6e137c1b981e4830b06cc04b81950b0a07fc1b0836d0942127c178874f046206120d9c5850ab20f9435b84df06e6135c26781870366079622a849f0d5106ce29d8097032a16140ff81b315aa) (ReplayFast.packedGroup 6 0x75400281870002155c01c8cb1039e31f4318846f0d6e137c35a84cf0b5600a42208ca1084a24945c78e9d0c8d00a624f8001804e000c0e881cf03aa061c000802b0096160401c8ad50a7206940d1802900a218942c587eb1c7200cc6488127189101466408ca5189e036c017842500a21f2a014c07300a600a402a8c97192230bc3128e0a80ab015406d862b00ae1ee43f787fd0461015663d8c8f191601546144057890610940948c3080ab193c37a405387ce039c012837109be3afc2ef80bd1dd9012e01585ab0002009c002800303a2073c0ea8c93196231f421a87eb1c7204a461984a1194200ce0178f1c8057009c002800303a2061c0158559007206dc649402b805600040138003039e00cc2aa8ca7190a00dc21a40338056000401380050006073c35b86b1030e00e463e8cb7194218c46dd802f00661fac5fe8e391d12108c0408cb280731adc35a83e70d9d00ae002800303aa1adc35a8187196233141f38581007100060138005000607440e781d50d6e1ad40c3855b15aa00ac0008cb1198a0f9c01cc5550a6d000600181d5039e074400280270ab62b540c3802b0d6e1ad41b083690abe00e400085550a6e0f9c1788c928003326400081270052314201cc0050006073c35b84df06e6135c267818718fa323c64283e70aaa1152015c02b0c561894640402b80563244652855f195a049c0148c4880571454017842507e21e5c71c87b70fd6163c64080db0905009e0028003039e07540ca86b70d6a061c5f38bdb17c20f9c2c08ad50a6e2f7c29c855517d2189c2c787eb0fd238e43fb802717d6113c015402797b62f9c5f4862717be15742ce802700570fbc5f2402788a217b45e840058056000c0ea8195004e2f9c2b081cf17b600e45ef853f1b92061c35a86b7000a0654001802703aa2f9c015804b17aa014c29b80231dd601647778bd080a706fc0e1857b17d634e43a18bd0809700ac00181d5032a009c5f3805d1dd5001600181d5032a009c5f3803917be00ac29080570ac2001201cc00307f61adc26f86b509ae0f942ac8e9d08c600b600181d1039e0d841b6802c8057000c0ea8195004e2f9c1fd81d1039e0d841b684071d222f7c0168be4804f0fec00181d1039e07540ca836106da009c015840d177232ec016c49f09420bb4025402b80060754013805507f600e402987a70e1a00b401583f880a700e456a855b1e5500e600181d5004e074464b805507f63294017802d0e0a3a3402a8ea10ad2332c01482f8805b000c0e781d51902074464b81b501aa033c09481271806306461a8c4f02ce3d82013c003039e1adc35a8561081e009c1f285591d3a0b4435b86b11de6163c308802d007239cc65f8dd3199900e635b86b1190a374c63f402d8c6218646434027800607440138dcb1921009e02a8ef5004e32ac09484a3186100a635a86b30afe0c5c34a4027881e158402a8db480070654013802900062f5c0168c65082a1a94638869f18e6347401bc7eb1c720792016c19500062f5c01381e318be00a41b883610ab200b4633803718d2363c0b7823d067e1d3a01bcad50af231bc30d84d707ca061c2ac84cf0d6e137c1b9845518e6105c06d86a518e2090468e84231b7e1fb2016c19500062f5c01381e318be00a42ac802d18d205bc6c78bf3007231b2016c6a518e214f420780551d9a036c3f78ed900f600ac2508c22800700a401381e3032a000c19f8053006e2f7c0168e9100962f92016c003032a00a401687e900a62f8402f8436806f000c0ca802703c62f6c014802d0fd21e3c6e38bd100a62f8402f856717d6015c2bb8bef1dbe2f5403487eb1c7214fc203874501ce1a945e9803717d9015e0ca8ad51dea2f7a029c003032a009c0f18bdb005200b43f4878f1b8e2f443fb845f17d6186c126856700b62f541798bef0d96147201bc407006d00b60018195005a2f7c01381e317b600a42b180530b1214f43528bec80a718c4313832d17c900b60ca802703c6000c5ed80290ac614fc598858d0b122f84208861b03722f92001c029000600b4207805319f100b6001878f0fd21d3476c80290ac6009c0f186a500ae2b54016806d067e012a016c0530a7614f40168c8b199e105c4e48efd180d01b603684170b1618c4219406d98fe32bc2bc806d197d015e01386a500061e3c3f4874d1db21d1c71c802903c62eb40388057082e105465140578ac6162c02b8c7b0c62328a02bc5630b16014c0178d9900f611e463f8caf100e033c02b8cbe80e3009c35280030f1e1fa4014856303c601c2040c2350bc101c65d681e9175a31ec650844f195201b630d85888007014c014802703c6000c20b8415081e0cfc0368c7b009631fa036cdc70ace01b40258ca1089e32a2025c04b0e9d01b665f8caf00af117c60b404b80960dc41b08096805b14ec29e8ccf1b1e3302001c029004e078c0018057005a01b43fc402d805e00b2036c053004e078c014800300ae1fa42b38dc71952304422f8ed31941015e2b18c7b0a7e06ca016c53f07e638ac54040038052009c0f18ad5005a000c02b85791cd6321a02bc00318fa39a424f8c8a80072b5402987e91d1a000c64385791dd631f2001c003181a1fa4746855907ca158c0298f4905ea370c12186b709be0dcc26b84cf030e1d0c6208edf021e323c1ff845518f900b602980290ac6))))) (q (q (q (ReplayFast.packedGroup 6 0x31423241d1806624ca0dfc5310a4a0fa41f28439088611140dbc4f70bb501b61f483e500a213dc3b38439088500ce0db827903a2143c0db817500da138c09e816f0d660fac0eb8033129e21244b884ff03ba144c40181be83bb1f5438c8d0309e224fa019c16f03a20f2403684e3036e143c01180190de205d40b980af03ae1b9c42780331d4a21bc45c41d790f21b9c43e41b782de0744287818100e606da0dcc4e9029d06de0db86e7037107561c6876283a3142c35981790f6a13d470d41cf8232254c0868d64837f24fc23b884883731bb448e41b792e21bac48b41b5836a212423e892c836b120423d8838836725fc23a895e832b0f9c1f281950cc2101c0d2c40f1a29065e34d8e9a832b0f9c1f28ded005e37da0c2c14d0db101b609e806c82df0f9c00c83e9003e142c2ff846d1d26047c063415389ce13944a0414f8a2638d43a4414d8e62144a080c3b1102d03be07b812c819f13a4272886a81030ec42db406d8d663faa01bc5cd05bd00a603685f1108a00a4036803701020fa41f28875019e0e0c4888101065603bc3c38719028a38cc04487271275049e1ce85cf0d81048e1ce81968203040401b405d89ee0172077c875019e24441e7827b10ea033c488806d006e14c42968525002214d400f884505063b144658f8704121d9c1ce85cf014a08f2036c02912ca03bc488837f006e01b415081230b36040419583cf0f121c7c04083e707ca04c420f892a824700dc077891112ca211414188cb024605fa092c6d9021a134a091ceb51d7904061d283a9074e232c4b58eb5112501b6459806d01de24444b2803704f60a6c42288cb074a0814091887502020cac7624101840a09ec4b280ef12220dfc01b83e907ca1e1c3a98f29127613e40808089089218fc2214101840a00dc1f483e5020216ac164412386fe1aac2778f39011e1c6407587871d8901b6077891111662114143818102fe1ed40778965010214c42928123024a097470d842300da054c2f08d8a824b1acc75e412381de25942878ebc81df00dc0678875072200a407782a50682049409383270245049e1528081024e3622092c0cf10ea0e4401b88b3108a09fc6a388ca81df033c43a802902ea224c09d84f501de000470d84fd0249049e067887502ea224c42283910032007c1a0859f0932232c06388f31c9602d408583271abd04960678875006e0a8c1c88081139a048e24c88f281df00dc15180cf10ea0e4429683e507d613d4077814f09521a942cd859f09320192077c0370546033c43a8391046e0d9467740e78b9e1502067c341019d035e16582d4819f03bc15280e712ca0e4c06788d90706020406b80ef0b9e15042718125029103be067800a81af033c459800b01ae232c10280e712ca0e4c06788d9070604cc329901907b624ec4b583a1076e3ba4356882111e5039e04080ef1a121c94707812306b2039a092c7251c1e048e80c849907b625ac47983bb1fe2224a077c0ef054600da077c8b301de023c42240ef81ae232c102827b09de033c46c8383010214c429685250a6a053439587550fba0a947c140d78772035c073c0cf11b20e0c0a180810a4a008c008884506820f6c1c9838f12ca22cc0d5843909de3424047872f1032041c06dcd2b1a52349c167821b0d79035e14e8036819f0afc0144081819e13d407a83e507d600a425480db12220cac06b83e7003200441f286a5125601f404040db87ca211406b83e7004600640ba8893005a24ac4a5811900f2043467a840719e5035e008801900fa035c067c0cf10e9035e422813b01ea0f9c011801907d20f941f584f5095224ac35286a100f22ee468784e1024a33dc2868118819f03dc01440c9873e056a038c38d00e1025e27b867881031a5c20784151bcd01ee27984a880e71ac409d84fb1c3501c6158832f05d901b64b285b9116501a619f819b05dd01761f483e50a91016e30782b480b30a54711405780ae24fc2dc88b480af16c42d988aa80ab1b7448e40538dba213a01cc039122e1b944bb40398dda00e2028c5310a5a149429a804b1f0640144b2404b80961b8436e8970809725dc373897c80731b844914037800e2112019c9710902213a017c4151a3100b600c801100f900ae1c68b808053211403f88d8804f107c34940059c6e144a001c55317c2101c5ef4001800639340008005000607540ca8be11962105c20a8caf005a3282000c00303aa00140158cb1004e00a401b8001000a00ac00181d50b1e32c2000c001000a00ac00181cf18fa075465886b50c4e186c6598cb50aaa20e46904001800200140158caf0006073c63e81d51962009c35b86b101aa2ff401786110c4e32cc2aa843b0bb100be01580050006009c0ea8cb1006600a2015c187000600e42aa80290002009c0e781d5005632046428c7f0066184c2278c868057061c00180390aaa16040148001004e0744200802f009600ac019404b800607540e880270b02100417c8c96806700dc2c7402f992a049c626402b8c4e186c2278ccc805300a40138005000607446508c910b02049c2008c48805300040028003030e156401c802d195d00060028003030e00042ab80390052127c6504029830e000c0008557007200140148cb303aa32c40e78c7d0c62009c35b86b10056108c21385e1046a2ff2015c53f005e3cf41f840298006) (q (ReplayFast.packedGroup 6 0x8663318194841b1824302802883eb001c42041f38a163a0a0f6c5610a7e101c2c340338aee38ec2d0803283d7166c32541e98a060c5428940038006170a0f0c0030831075e001820c83a3000c11941cf8006099a0dfc0031b4506de0018606836b000c737419d80063c020cac0031cc105be0018e028297000c6bb411980063e4a08bc0031f1503f60018bce81b7000c34840cf8006381a063c0031d9d02e60018d20814b000c0fa40a1800617da036c0031e590156001879e80a7000c2e34051800616fa025c00301f900ce00186508053000c29b40258006009200fc2c50f0d000e01480330006015400cc5f10301000e001802904f2007a008c3b9052a1fea001c00305460e3c2968019002212640258e510682166c03e81fe80971df40014027854a1262011c3470a25000e13c8029003e000c013846f005205bc029802310fa22e44be84e90e12140441f4023805205bc029800308721494011801109ce1b7444088bf0e12023c1c5872f10320a941a0830d071a06ac08388e301ee036a00fc0330095000e03685250be204ec00184f51c360064008801f014e18b40d5805100fa017a028c50b00a101ce1da8eaa80db09e4036813b000613d470d85310a4a176c285807280db1214013405f854a0d04137405780f2039201cc39319dd00b609a86ad076a3a3a013c02d004e24b401486e103a1009e01c802d004e00a4298852507d20f940df81b509f20e441bb8cd3032900e6013802d00720064785403987d20f94221806d088900b601c802902de009c329802d00ae014e029885480af00a423e859b032900e6014816f004e194c05040278052075c1f28057019e37cc1f38df90072009c0f080a4804f015c06783e51be6045c05c854b004e37fc1f38df90072374402f811903e6378c2b387470e7e3ddc0638d5282330f9402b80cf1be60f9c0528df8822f015c06783e71bf20f946f9803903da029668f84090149033e01c85310a4a166c2ee40398a62149406785dd054a00e2067c05707ce0f946fc8df31bfa101c052c925114e004400f80a71d8620e202bc0270b56015c3218119019d015e2d58027022e19242d5802707ce029402b41178b560a9402b86a11051033e45389250b6a24b2063ced508cd0296169854080e715040284039804e192a001c6b10d6601cc001803900a1000e01683e50d621acc01483e70006028201cc36106d2190401c4073804e195202ec40b082e344a01cc6a707b5009e01480270302009c01c816f0be20152013c05d02f2017405286dd022e009c0118019003e17c4427889b00e6031c46780b5039d017605286dd022e140402e803902ea033c3018175077604f40ce40cf819e05bc43e814f0296237c151838f067a0c320cec0390a62008c29a801f0d620e4c0db86390b9e0c34109819d06e906de1c98829004e00e40f4830d0d46193208bc0a500ba00e40b786e50dba045c0db85f103c70e4c0a941d7897a11dc23e892482a70a940a941b7909e11dc4a04117836e11dc48440a5807205bc02e8947004e004400f885508ee078c31c863503d6045c0a18091014a086a08bc3cb02de0f9c011801907ca22040eb839102ea12644808117021636bc6d682191b61086e01c805d004e078c31a816f128e215423b83e707ca353c6a68d510433101c49941eb82de251c42a84770022007c02a89230b9e22fc05382870126350a0f1c03902de078c128805483c700e40b7805d128e21540138011003e078c44080a50122086445f82a3071e08ec11e864d06ca07ac1ed4219804e00e40b7805d128e11dc6a985b904a625f20f4c2a50071078e0b7894710aa11dc008801f0be225f480e82a3117e029c049866a83af248c4408175113d009e01c816f004e015431b82df030106de41b86e510a9009e01c863d004e17c41c9815386820c32039c6030071009e01c816f01420d0403980390c7a18ec29683e700320f94016884f0c06009c0ff88cf1ca209fc24c838f117101ce01c863d02de0d04050863b0a5a0f9c00c83e50dba00b40398855004e07fc4698e5104fe12641c788be8297054c4a0897d10fa22e4280883f1dd1017601c848500b901ce0b7852500221ae402a83410b3e0e3c1c6802d0356080202ec03902de0174039859b014204660168194814324c436e893280f70e442cf405580aa25f4375892280ab1b9402a4073807205bc03986dd126611f442a407388de0174498847d109d01b62988525036e177202bc05712e222e42da8940807300a4019852d0a62183c03d81d70232225c4bb83b503c60f9c1f483e500da22d40398815088602244a78029007221e41c384e9101a052a01cc06d0a6214940f1807b07ca0fa429683e700e6205422085db073e00a4307859f007101ce0f1807b0a6214941f483e508c206fc1bb80730bb501b603d81e3014201b208cc0290dc200a429685310c1e01ec0eb81e90902078c0118019113e01b405088bf051604644ab810d1b3e0a640bf41e990aa1b8401441e380a214c429681e300521364265860f00721ac42988525004614d41dc83930a821774104829506ea06741ed41e38a5a14c4307807b00e6075c0bc407b83c6114c02887b507d20f941f58495024201ea0f2c3b91c61078e01486b10095000e0018bb883bb0e1c11540a187d20f9427c80a10885075e1f383e90a1a) (ReplayFast.packedGroup 6 0xbdc5d741bf8542066c75441bd871e0b620dbc159200203620dac3e107c61dfa02cc5d100b10386049820504fe03840bb4033877a0e4c27b8032833b08bc58d4195832a2e743738ba2832b1b8436d8b9a817714f432f400f801e02ea019c00f0065055e007815681b7003c06d40cd801e03320c6c00f0419014e00780528007003c001418b801e062a0c3c00f03a105be00781ce8297003c0df4119801e06da08bc00f0369041e007819c81fb003c0ca40cf801e05ba063c00f0295029e0078118814b003c08b40a3801e03f2050c00f019d01d600780c680db003c052405b801e028202ac00f00d9014600780548097003c0284029801e012a012c00f005100860078024802f03440bf400f801e005a00fc379014500767cb835904d5003e00e829b03ea003c02d811f003b007400f800f03ea008437582b480432464376896c803b0a7c00e401f85420076007801d003e0084152800700b7016c4bc86e112d9016e37386dd12e5008600f83d70f6a029a00fc00f054e007c7ab81bd12c1007e007801f037a259a00fc2a70eee007c3758e93110d007e749888e803b003c425801d10661bac420401d801e212c1e983d7003e214405384d91caa17fc00e401f8dba210200ec847001e212c299852f0a4e0a6414f882d0bb620ac2d987b5014e389402d8850801f007c00783d3106621040bf83c903ed003e00f800f07b220cc00e8021108d003e00f801d108e003c1eb88330043007c03a400f831a061c253801f105e09d43588e250466003c0108291020e30aa148c01f046603dc4134275803e1ac413a8833072638942688cd084eb0c8c00f83cb05210076119801f04f60a6c15282a1003a20ac13a832304f60a6c1528233003a007c150882b04ea0a460c6818705220e64253429190660cac4174275803e20cc41683a50466209c2528349107506f616882d5123d030e0de80c304e90a06719871b155d02fe37289ee817702fc05d8025037e12da133c59b053600fe0ff803f03f109762468802805f10440174171850205c200ac38f1c2500360068014847f13dc201423980362842075c38701d507be1d58df483c31e343b041d786de3d9a0e4c01309b5062e0ce81d683130de437b417787123ca20b8c3891f6505b61db81c882d30e742e2414b8786052a0abc393077a00ce0198e8081b70ff430681e101b5051e33d81c0814f062c0c686b3077a0dd2051c3a71732391a03ac6ed10810076007801d01461bf41508238803f1ac400f839d00ea38946b7829f02ed01d60a380a7003e0e740c5818700ea173c11f82df04b9055614182ec814f007c1ce82c9014e0ef40bf40a7803e0e741648168803f003c00e801f014608cc053814787a60a42053c00f003a007c05380a302aa3f44007801d003e028c1198147078e01d603a81f4828f05fc007801d003e029c20d80a3046604ec0ab81550d6214cc29782c902e205b430784e108d210ec362401f803e06240f78349000e051c164807483df05fc0c4c29505220f4c0b4c23302f1007e35885330a4e005c00f801907260a541e98e2509a215042ee863f053a2bec5e64147873e060203ac2d3123e1b84489401f802e0624007802100ea07bc17380f505e2051c03f88af11aa041c049823307420f4c486817f06560f040b483c51a6a34ec5fc8bf71d8a23bc46382ff003d051e13d84e508ee099c07287150e32051c2f8818105f2216a133c267012608cc1e9817f11460f2437288ba85e3005c49b82f104ce08cc1e9890505f605fa178c937002e01d413d85330a4e0c042ee82f101ca1c5438c82df05f90c0649b82a5030224140bf823305f70f24372894285cf005c0f7807504f60b9c064826705f60394185893706020bc2185c47708f2256c180c2a503010bee13387150e320bf417d88d511421c6c42f42fd926e219c45484e90f050bee38a871905e6216c0c0887105f30e4c14a81e510ae2174021c50300850bce1c18e3285cf06340c38f3e84cf0b9c1334295827a1ac414a42f188ee120449e42ed81a602d470f421181ee0842173c08f012222a2171c5031d090b8613e83ce859304f416441f78dca214200bc01703ed09be34f8e9a802f06240078017030e1a9c13742d58dba2462169c6ed0dca25ca168c6eb0dca25e2165c08f02890b2635983c91c49032627d80c8856b1b9c4894177831606341c7817706e908e62eb839d04710a561dd83931c49076e34081da85230d040fbc189001e005c0c381f684e71a0406c426f80fa07ea133c85b0126219a12ec00f003a028c3b386fc84a71bbc5f1423b8cea0baa119c13b0d620e7c71240d9855628da029c68b0d0e014c12840d58b7a035472a84cb09aa38ec1ae85a881ab0d641b28e3b099a16a2066c0db1cd9032e06680cb01b233b406a8d2484631ec43b9422f80fe272a115c2771cfa045a108c1cd1a11078610885d280372d6c00d8b410dd6078210dc6eb16c10866345860b0ced07862f88b6080372d6c1c881e100362d8a0f0c1e105be17042a88218806700cc3634219877a23d410c41e182ea297c09d8b6116b626e427385030dba2d8c35983bd16aa043410d8e0f0fa6144c23b8b4d09f2106c08f850b09c22b643638489076219ec73f401b8dba09ac5b04015803600540f0408b81160592069c50301a506be04781af0e35086e069811f15b1))) (q (q (ReplayFast.packedGroup 6 0x48c00188530006048c088897b003e1aac02984e902660f8c1f08f390e4a1f1c27f89548247044400f80050dba1b844b781230e5e014c09983e107c6007c27486ad0a021e043a488dd071a0cf433a802b119a0ecc0b488b7070e08140a48f0706ad05a6091872f003e014c3a488dd071a050c151830c8247014c00f84e902660f8c1f086ad0a021322088c279000b000c0888053003e13a409983e307c2248435685010dba0bec3e3891b0e4a014c27986690246241c77488a48007007c0da86e7022205a40f98111036a007c37380030382007c002847504a22264119822311f509461118187111608cc475400582d207040a3800482d3000c0e0890b05a62222001c053003e13a41ee83e104a6246c14784f304a2000c0b485ab120e22943d9842a851f007c23a8187120d094e74d867b0382007c0f98279000a1204426400580a6007c27483e307be001416141f384f225420e0c01f00a613fc2818951111a242c1e480db03e6047c07e8935118a17540ee88ac836b07040da81111d26404c388890b111219ec12941c1836a044400f8915129a13fc0e0867b021e0c0413c896e84a7007c27f83e307be0bf20e0c111038224520dac223036908fe0b786a90b2e0ae401241b58222239480988f68223007c37586e50dda04441d383a3036a0a5444c833111f506d61d183a7069e06d411f88f70662225211fc3a3074a0e9c11f88851d6a230211fc3310d1a38b414741b580a6007c274813307ba0f8c1f0897512aa13fc27982510cd21f1c09185ab128a1eac16888bc8223007c37686e50dd608fc08881b5065223ec19882c8847f014c00f84e907ba0f844bd897509e609443d28669024616ac4708945117a1d2404a82910e5506d6029801f09d204cc1f183df0222254427f82c91d360cc433d88fb058606d408787c506aa1dd41834111803e014c1f183df003a1e944a688db056a1d2444a872505ce3a6a00fc111121e007c4b48253047d083e107814a84a7094c49c8111121e007c4b486e30cd22572129c111121e007c4b482530dc62572129c111121e007c4b4823f00a613b41ee83e104a61cac3d7826b11620254166843084d70e74135425380a613b40ac8ee904a50b4604a8430859b16ac128427580a604cc1f183e105a104460298843022213bc13c896282230f841f1801f12d21ab4029813302221f1c392805300fe0c2a088c01f12d214144a4401f8222258c00e895d04f2243c135839d11620a24279867911ae252417b8891003e0bfa06ac5f301a9044608882d5121e3a4c166411191220444283894882230b5448783a700a613bc3558275044623c4088894885ab404c16a430b82b2235a180c05309de1aac09983e307be0f843df42ff844623c217ec1111c8e1bec25a42fb8dca0bea17cc09b013e0082067c3c9019d08361f183e1113a23fc09a85911d09014e10682f90dba083417c805312a209e4372890a85f71b8448a42f980a62522178c3b705db0e4416c425391ae3a64458423f8dbe258a117c4fb045d083610680530be208fc12989511292242c80986e71299094e1298950859b1ba44ae42538dd6252211fc20d0be225ec4298969047e1bac490423f872208fc4b484e70d560f8c1f081350a06132439d86e701a63a144ba88d111fe0cdc6a3423f82ea2272106c05310d9031e368805080a70834029810d021e031c42c8863047e219413c887b06621b7443f423f897e031e1068053018e043c129823f11ca17c448d86dd0662248211fc10d021e08fc37686eb059a17c41988294859b23ac47b803711f508fe27284ff07ba0f8c1ef83e1047e11dc28987d30faa1eec3d682c3085619ec2d58e9b05be0a5417886dd12410a5637586e512f5094e106805302fe031e086829480a70834063805304a60a560ba827911321b7437382ed1139094e106805302fe094c37586ed0dca17c44b78e9312f5094e2f8891b0dba1b9c4908e93122908fe2f8884d0dd620d2029c0c7047e219402986e510fd014e11f88650dd621ec42c86ed1d36014c43b423f90b208fc129415789e6055a129c25310fe143c1dd83df07c613fc25787c50eea09e419889d110f6218c33d86ab036a0d341a980d9060e2184191838d07b60a94373887684a709e436e887a847f139c13c887a81b7143c01940c787be0f8c27f84af0f8a1cec3e087a9026a0ad40b18e47077e0d3c14a84e309ca139c063887f10ca21a443d850b0065031e0b183b1077e031c129827912f5031e1ee83df01b6031c166892f045f142c0ab40db923623944618907073e08fc06d40c7872220f4418884d047e031a106c873045e25a4106889105ef210c7498006841b141c10687c50e76210c7a8811f119108be28282f7045e224217bc5f112c605d436f890e85e30b7c44c817512350bb6809889485cf1eec33d82c285ab001c42142d3841a1f1439d8eab0762047c46141b587c60f7c0da41fb83fa0f640fd42d19a1213bc77f429587c60f7c14a428f874a0e9c44141b5836a0a3a164c95111320ad6283820d0df61b62153c67b0313043c0c44295836a1ef425742918f5e10c213ac13507c60f84264873b02c5094e1df8163074e2482119c3e307be044425787c50e76391a117c20d0f8a1cec039420d87c60f7c08684ae83ef01fc4f341f58e4203920e8c3a90d5a08141bd8252839f) (ReplayFast.packedGroup 6 0xb4437686e50dd62f2a168c2d10dba1b845c342d197121b9c5c542cd9c22034a164ca1f1716126c743429385262db2160c64b0c92164c03642a18542407215ac3a3074a2682159c5cf0baa049c331818b020e164c1508644852b2e4451182f3163d0a4e36e8b6a85231bac5d9428f883a1122000c00105b90696330802f034a37b213ac47d08ee2e4a138c209052602da130c03d019102de1cd80b684a729a436e8a668493092454486e71515092636e86e1150d08ce11989ef0dce27b2119c6dd0dc227aa112c6c90dc202fc7ea89c2817f089437580be844b271c36e89c48417034c05a875c825304a407241d1832609e4008406f80de09c209bc137055a07420c9c1810be200420c8c75306f20e9410282490589000e0c881930005023604686ed0dca2f020d3cee70c020f1c2cd8f470da61a1c0364003834e000a0ebc6e7000d05ce05781728007000c3e441a780061bca0bbc20b0295014e32685ab00ea014a00fc38f003d053e102827f044903ee13f820502ed03ce03c83f4806b01e481a401584c200d406f401181e62eec00a80050022001c5bc86df1d262ef2043c3c11e5e075c0a584df06e2021a079c14f002a00440f78e9301f9016e14b820907360f1409e85fd19d6069c02d8277045603ec70b82b309ba03ca0a7c011002a2df40a786ed177d075e0a581d70842021a0d8c08907da10b20a7cb7d0dca3a4c5e1414985060e941028f051d8903f637386eb16f502365bf86e116f5005600280fd002a03f4002800701fa2ef40a48bbb002202340ba8a2e811b1aac277838b1ffa0a742cf80051566023c03f8b2b07aa053c0468b52829f056470680f702660ebc155832710123c841ab408d86ba0d6c0d8808c829303f45dd801115e605d41dd8005000e0014517807f165613bc0ac872b0eaa05240de8ab282930e2c047827f040a08940bb85ab06122e9207ec0fd023e05240a780fd002206de14e8fe506ba167a07ec149002206dc0ba90130dce0cc4355800515ea2d54518838b046603f423e8b96846728c409983ab04662cb439282ab0ef208144378ab481fb143c74183bb01fa21bc2cc83bb03aa09ec1988fed000a2ad426380f9034607ec0578deb1c0106de0a48011036e053a119cb2d0e9228c20dbc1b703830eec0de41b7829e05d400286dd15f228d455c827f071608140d785ab0b720c245d5414f8dba07020a4c149023e00440a4817515ee0cc45ab83ab0a1e274433d800520262efc2408a3309d2053c59781b7021238040578ea510de2ada0a7c3311fda404c1dd833d10de28cc5df800515ee0a142408ab7098e03b40578599034603e47008f4f03f905260a48005002208cc0a781751465053e0a784771f8e2ea20a7cbc300562cbc2748501029d08ce5e1823300210946072824f01bd091615181d484672bdc1d986ad077606f40ba8a3309d204cc57b8005156e081413f871b070e023c3928779041a2cbc07b80eb05562d5c19b82a51e2908361dd81f3871a0b62008c01102fd07be36e86eb16fd05265df86e11785010e0e08bc2802b404c0034011802a001400380150022404c5de4015802200540218149023e07020a4c11f1785010e00a801102f200140218149038203c413d829f0dce001457a8ab5038f034c05a83b1040a1cdc3af900704b507063738bc082931b9c53d404394fa2bdc5df8bc301a602d41d88285077a1cdc3af886f156e08147d4825a802b05e400a802d87720bb200ac01102f2005401682a502920014069804309ce0e4470787d30a061e8416c836505822eac23b851280870e440218149a0262be2021c00501a6126408d80b5026a1aac3d0834115722d641c4827f040a042c0f78d9c805b404c53f40158022404c5e1401182f2001401680431776001c1c8814915e60a8c53c83b500fe2cac00a832309322d4c0cc8ff105561cd43b88303035a180c0084149854601fc595838514f20ed435683910b4629e409a849916a6046c0cc83270556031c0a44043836a05e403d8179005a1b7453e800515ee168c70787d30a020e44151800505b20d941608ba908ee1394289402d800a010c5dd800702f20e442cf8ab30712001403f8b2b14f205e41c88af3040a00b4155802716a5010e02181b58dc21b745df4043854a05e41c881b50646351c1c8832307b60e8436e800514fa2adc57b85a3016a010c102827f0e6e2ea43af84850b363dcc12d41b582f20e4400286dd14fa2adc24c8b570236042c0da859f15ed06d613f814986823672073c4fb01cd031e39987350dde1dc412240539e8a1af2002c9dd000a27840a489e3018e05244f183bd000a278402985d501db142c07640538292278c00289e113ba265402980c7937e1bb400e89de80a705244f18053036a277c06389830292278c00289e103ba061c4e941b5800a27841c9814913c60ef416c40c7800a27840a489e313ba06d44df86ed018e277a0dac14913c6001411789e082d30eec16c414993ba00144f086e504f226fa091c2a50a3d00164ee86dd0dd61b9c4f18005137d04460e38e8481db1b1c34380fc80df03b4037811c80e33c443214053823e268a00fc2a30931001680989de800700141a080050006044400f812312f61b9c4ba80530776052445e838f05460f6a029c6ab00a6007c274889d0a0609d410680f501ee238433a80708293)) (q (ReplayFast.packedGroup 6 0x3040bc81b5037e03f408684e504462d041d681e9037711dc16941b5837606d40e284750dce21bc291834b0446046c0ec8a60838b06ec0da8a8710de148c0e2886f148a16e4111811b0036076608784871b6506ee27281bb08ea1b9c0e8810d03d20ec41d68223023e2b6a0ddc1b310de06ec0e841cd8446006a0e2c477131d06fe53286e714cd03f607e8b7c8377139427f851304460e7a0daca7b0dce29f2060c00d018217c40bc4177821a0ed40f4411d81ee0732060c087065e05e41c882490086043427281e907620ed42cf8372810f11dc1194085947e1b7451e4069947e1b9c5204043836a010a006c00d1d2605fc809800c80ab19d405e404d8f861314258403b82160c9c155804c80471a342f183330be617e411f400d89ca0154011803b02ea1cf40428fdd07c606ec05f84770126144c3e987d50f761d4c3d68813067e1f3c0438b8b071216e435e80690cb63aec301829b001a030c08e4087872e139436e8b43021e1a0425884c1091219d408280bc810b008c01d81750e7a02140c985f109ca0b7405f84770a261f4c3eb876d0e3e021c36e82731685021601185f100aa008c01d81750e7a13941f182dd070202fc23b80930a261f543ec87530e2e003c0428b8b0b7201a2042c6dd06322b8a01dc055004605fc01d8051867a3db2022c2d906c63eaa01dc08500a2148402285930b820d04152821d00be071401d807c810b07441c88765010a0bc413a81bf0422139428987d30faa383c3a9834103ca03040bb80fb05ed06fe2728a49133a083c54f41779326072c4d5408583a20e443b284e50dba009c0bb87d30a2611dc4c889b3010a26ea011c05502f20604011809d87760fb2011c3bb002213fc011809d03e613fc27281bf06ee285450584770a26043c19387d70e3e169c51241bf89fe06fa04ec1a909ca06fc520837713f211dc28987d50e321d4c00780fb013906fe272839d0e321f5413a8512804713fc1dd802303e61b7427f84e5054a166c0df83bf14120ddc50984770a2608c413941bf89fe1394392871910361f54289846f08ee192c30e89ba8047008c0d4c38d004d008e36e84e503520ddc4fb84770126144c3ea8719001e280413f8023052906a636e84e5077e1c643ea83530a250216340811080d32b94130854c80b740f4217405584d602140e0873d0376015403481a900b62c620d4c4e5017e11dc28987d70e3e00a4043cb45021e0c9c2d38b6c80d3015404281c10e7a0f1c16480bf0e3211dc3ea832c80ab02140e081bb0e7a1b7402a8069162e016e02d87cf0b360cfc0df86750d5101a611286dd09ca11dc28987d30eda09cc0148b4280ab1b741e381d9162e271423b832d0faa1c6404c867501ea01a2000c395027a0f0419982b103e2199c1758fbb0352000402a808683b306c40dc41bb83de2df20b0c10f02c10216159876509ca021400881d904a62e2c08683b50375076600f81d9042313945458b6513de083e08683ad08ee07a20ecc01f09ca07641f084770a261f4c70e817683b3139408683b506a607a20bbce0f0eda01cc530827314b102163b284e50dba05e4008817704a607641d083b115ca082414b8603138e021413b41d9821a13940ddc1e9036311dc05f41778736167c3b284e504ea007c28987d30fae383c38f80c114c60f840878e1d14b60c9c2d38a6e82c30c9c10840c19d0a111c7554085815e11dc0b0851280df0f240378e008027021410980131c0102f627a815b036212a204ecad10e92280a043c1770939003e19c829b0376099c0078047041e089a014c09d09ea021c0b380c1017a029c01481d887db0e4c16c43eb8cb212621f4c5f1176d0f9e4eb870915590f9614d8fc883432d9419481a087c70f8c55386eb15890f8e37286dd15490f864c986dd13210f7e1e386eb14810bb637082ec86db2b041b643dd8dca1bb44f643d9936a1b744d943d7937a1b744dd43d59cb212621e6c02902b5094e12986e50dd62a2a1e3ca1d0dba287a1e1ca410dc228f21dfc1591dd22a521cfc7d30faa383c38c8e8506910e760ac8ee9152d0dde4c586dd13110dc61b88373960a1b9c58143718dba1b84580436f854a12645a7436d958a075c561436982ba050c0bc4367976a1b9c5db404f871216e43558ee9012a1c9439585750ef21d54027435582661cb438440f382661c241c3872c8047008c079435388e211dc4e7434f82ba05e21a6c17514e90d2e2d885b5148d0d1e7228346869308e47748a9a868f261c774899885cb15ec32542918dda0a4213ac27509590006172800084bb1ad412e4273875e09ca197c2d11cf5075e30881d683c30dec0f04273821e09ca115c3c5045506be1c381ae830b141c0c2432d89d2144a17fc47705fd0c8638f903086332dd44e28aa516d609fc04980f2862f0c2c58c431595c61b74572430b8dc22c52184cb730dc22dda00bc017030109863328ae4808b06ac0248045019100ee01d8260860307e46c981fe85ff27b423a89da829b05343ca81e885fb2c9c3738b2485f70e3c1a0829f061906560ca8b9f0dba2e82035c6dd17650186035806103fd04fe09f86f885ef294436e8a4e829b140c0a680d285e72bb436e8aea85db1b9c5b242e7949e1b9c52642dd96321b7458b42d596ea1b745bb42cd874e0a0c16642d385a6270c37389c485a71bb437589ea85a3) (ReplayFast.packedGroup 6 0x3f637583cb01fa06cc59b86e5002e2ce20d9c1b3036b19bc33c85c109ee01520d9c3cb027a01a45b08b0107460a0c1978e9b0d66143c008867b09fe06d40d0c489100503f607e86e5034206c456741a180b6025c7498b0481fb1b9407e81a10363016c1e5819e81fb016c04b81b30fae1c7c0d88e930dca2d94194810f01f906ce02d81b11d2606ca0dac329021e12c43e287010eea389a0d9c0970dca0a0c1e58b650652043c0d984e90a220f7c5d1862d00f2169c04481f4836713fc04b86e50a2611f45d141b18796064a0d0ce931675067e01b8180818f04d408580c702be092c123845c832f0cc4197419185560eac162844a81af0aac1d580d682f71c64757408b870a1aac409808a81ab2d9c5ce86df1735028627b85cd0d7e198c7e883590a2e03540508fd3004905de38c8783028a12ec0c8415988b23b220a3c289094904a62c98644809f081402741258b2e172c326411d820e0b0208bc2ab03b503ae2d18fe701f50236276809501d61292035c2bb045501a602d805500360034094817700d20bf409283bd067a1b4424980ed0c0a19cc08b4069824a05d40348503028e0442034ca730dce29d202dc01b1d2601ac0bf40558036003402a805b011a04742748223024a05643768b4d021e01a43d28b2482b313a459e810f00d21e94588412585222dd43738b72823b285c3768a28811b2dbc3768ba680b7016c749801a80d30564394871f02ae01a459e405b82f6015600d805500b605e202ac01b001a015400884ff0676003408e86e713b2120428987d50e320bec046411d8036047c008800d003605e4198806b02ee043c08e83bd06763fb4076859905f60f9c07c81a30e5203d419081fa823b05e4008833b00360034198806b05fa05dc193810f023a04920bbcb4d0dce2d3a02aca2b0dce01520abc327023904a6111801a824b28a43738a2a823b04740ac40cd8a4217e4066406ba026006a02ad0131451006e006801b00862ed402a86ed16ed015600d800d008609e41b340438036003402186e50611010e13c800d00361b84035401b801a015400d804309ce0fa202ac0550be2006a02ac00d0086139c02a86e516e9015602184e7001a006c25c834d001a2ea408683b51cfe1a045a787cf0dca01545ba4043803617c40068043176e1bac5bb8bab003605d41c88a77021a04940138b50824b0eb413a81e88087006c2f886dd0dca006c00682d5175201540ba8a750f9e010a02ac175001a2c9c5d4839114ea01cc39a877104e60dba00dc01b001a1b943758bab145a2edc02a87a516510156195874901ee1ca438c81250e3e1e1c53b8069021e2d441598ab10176003c578401b82f2003400d820d0f4a0b5200dc05502f2060400683bb07da006c27f8129165209d40dc412989fe1b7459381b9039e2762046caaf0e12276202ac00d17562dbc36e81e31751010e0bb80730dba11bc39c8b4f104a17a42f282a503d5006e51686dd14550036272800d07961bac3768043011a055c0948e9b01a219ec5df833109fe006c194810f032e144c3e987d50fae1db43dd87ad0e3e1e44258812d166e130424480f5072e01520cbc0d1037502361e5808d065e17c41e5832f0dda1b9451f81970f4a2ce20cbc6e509fe0bfc0dc418586560de41e74043808617c40abc4bf0019010e0218e93025300341e5817e81df0cfc7d540bb86f60e941704043801a0f2c0d8800d0dca1bac0218bc301762a2c27f83cb09ca144c3ef870102520f8c0778b05001e068405f40ef801a0f2c02186e50dd62f0c05d8a8b02520f8c1bd84e509fe144c3ef8701074a09f407783ce82531b943758bc309ca13fc28987d70e3e0f2c077802916ca043c05f80fd8b4e2e8a077c32b06522cec3e78b6481770f2c27281b10309010e00680431d261fd2021c6eb0dca010c5e14069865603ba021c6e507960f7c1e581b106fa13fc1e584e50a261f5438c8e33017d003603485f1001a010c07e832f01820cc405d86e71686043c03481bb1d3619ec27f80ad0a1e04f427285130fa61db43dd84b1091213d42d280a1023e2b8c1d580d9162e02f608280f881770034060804300d206ec07e80bb15462e1c2dc8143065e0cc411c810f1d3619ec27f84e50a261f4c3ea87bb0f5a12c4260842f01260b4a05dc00d008603f40348143065e03041988239021e02b474d85770cf613fc28786b3027a13941cd82d308ee144c3e987d50fae1eec3d6871f0962130424484f509c2169422d80a102de38042cc819f017a03d43ed8deb025a0c8c0fe408794361b9c50e40698086060202dc50f02ad010e13c80c102ea03041dd84e500863a6c33d806908ea1b9c437801109fe144c3e987d50f761eb419880871312284c4fb8093021e16d402d408789ca13fc28987d90e2e1f5438c87d30eda3ba41df899b153a075414080990122043c13d8343068a04a41834069808603040068069002206cc19884ff1d3619ec27285130fa61f543dd87190f5a0d2408784b30962130424580a9068e10b41a084871a92065c34c83271aa235540f687ff017501a64378043801a139402184ff010e144c3ea8719036a1b8437380691dd20bec56241b5801a021c02184ff010a0bec27285130faa08cc38c8ee906d903060bc85f102f2030400684e5036a03f40df810d038a11d437381e90762047c57141c5801a)))) (q (q (ReplayFast.packedGroup 6 0x3d5a0f3c37903cd07a6141818883cf0cac166405b890a016a0d0c2ed0341078e0f186dd16160b8c52c41e3961a0b8c52d41b3806e07ba07ec0fd0dda06ca053c0a70035076601b81b281fb03f458a41cd84362d020d5ca590dce295a0cbc4e9037d0586580816113fd00f60cb84e915c606cc0df8101007a2d0a0cbc4e90dce1bac5708b15037e04045a0803d832e00f2043c0870dda1bac51e414194b61b7452c400980ca03b40a081ab00123942096c12d05b906fe0878156836b2da43738b6a83672c5c3738b14814f029c18b4153890a076207fc3a701fd033629480cc826f004c565411984fa04da07fc3b507622b92060c2ab1f4e391a052cfc70001014650080db13f500de05282bf006e0144015817e80af11f402b40a5836a0afc01b80a5023e0b42052c0a5072e0afc2cf8036806b0a2c01a40a580a205e2037c2930dd61b945d140518f4a01a415f80371f8e014202bc0570659014615f803704ca014415f80370532029a028c4f10cea0afc01b83c503aa029c0568e77023201441fb806f014a123c07f406f857e00dc03780c104de3eaa090c3df0dca0f1a060c2bf006e0f140ea8180817b1074090406f86d60ac403740518452060201bc0370002004c06080bd071a01440a941a183662d8205ec1b5017a068412441b38dba2d8a0d0c1b504660ec475587330e3238741b6827f0e3602143168089032a01e410540bd877a02f40bc414d8d66142c235403d807a1bb40df40c1836a0042042c3c30dce0212050c27f1d9101ce324864b0b26012a02dc04b0c8500f60df86eb150d004e01e805b00e62b3c37386dd002501ce039803d00b6194c56686e1030e2b42039c05b079600f400080c11591016e01e8ac70dda1b943758acd15a22b3c050805a807b00dc000807303421b7401e901315f2139c1c68027135604340da814d08fa0bca039c037000200f40d081b520262c1457b80730e661c640da833d071a26a40288a01061a1c6c1518a8e834300f40da901305ed00f60da837105ce00f427386e702f2269c0e68af5021a0eb40f4847d15d100f60da82e706e22bdc086817915ee2c041de81d5067a26a424081a1075a00f20d0c1e9097239fc33a81050cf61aa40f382ee807b088c56d4037800205fa019c1e30629004e566901315a1003657186e715c1000601b8013000200345644001806e004c01e8acd00021b845684001806e004c4cf803d159a0004287803303ae2b3a009c03d006e004c00d809706e1004e009800081a30684258401390de004a02bce350e35000601e80370002015c570818101a2392202bcae50dc22b8201ece93006e00f41068ad10036194c36e8ace807b00dc0008ac715ca006c04b86dd15c500de02b803d000200dc0fd886f0301015e01b850f007a00040fd8057135a015401989b30dce3a4c4d84057807a000401b81fb0a1e01540f581af03fa00cc00881f100ae2a540eb8a9280af13a427f81b3011e1c6c39587190e2e1f5402b85130c522c720f8c1f1141107f601e8001006e06040fdc17501a226b458b8e9303ae2c520f8c6e7140d07ae7498036827f1d9c00d4037807a000401b8279027e00f40d1c23303461b840eb8b3a83472ce436e8b3680af068c02b41af850a09fc54941a388f611f44d8413f800200f401b81c1000200f401b813f02cf194c00d413f807a000401b817500361214152859b0c9a16ac1ec8043040a09fc0d7807081db07e401f8030819f2c8436e8b1e80e3282c36e8a0880872a5436e8a96806f2c6418581811632010c01b82dc807b059c01e886f00e100f6038816700270e3428783c90d6612447f680ad01da1814009859901f2068c0fd813f1f8200f4067416780e206041e480bd817a03b2053c2d109ee07aa038c071014e006c04b83bb02ce05d44c58a4103ae07541528a3e82cf0e341dd86dd02ea0b641e140a78036029c1cc84f71fa207aa053c01b000201c409e82d1078e08a4286848503b240b4053816706a1029e053902c80e3000400d809703e21b7403889c5041a08ca038c1f1041e01c424281fd0ba20a82107c2d1071a0eec19e83db04f60ecc35684e9041e0e1c102871b011e0d5439582a90eaa087c0c7823a841f0b4470e836c83e3025c0a181f1138e083c11941f183e200420f9c07908fa03920f8c1f303e207f4038c20504fe06bc2d58070841f0e340a94071890a143409e81d9205a01c413641f183e607c478641fd841a0f8a0f9c4ff09d207cc1b6871b0e321f5428981f588fa06520f9ce1d05a107c61dd824483df1bb43f841ed801a2c9a0d8c6ed036107ae33c82d083c71b943758b0483b317ec20d825d020e012c1fb9036839f0dec13e84c2838b0154068801a837700dc00d41b3840a06ba0d8c6eb1601067e34482b8825b1b943758b3a81fb1bac59b40018dda0002077c0f502050006077800101fa0cc41ee40fd87960cc402d86e5017e025c4da400181de1bac1e58001032e1b941988b39012e006a000c3cb00b6067c19886e516760cc437283cb002203f43ea8719000103f627f86e506621f3c5208ba308fa0cb2000c7cf0cea2904000871b07c503be37580fd01de27ac4d883990cde0f742e0826300a903be0d8805b056a0f2c4d489bb13660ca405f8e9b0022060433d810f01de1c743c2812d017603d4081899a81df1db418382a901dd) (q (ReplayFast.packedGroup 6 0x3c600089fc81df000456f40e980022a0a06dc001173503660008b8481ab000454240d380022ec2068c0011791033e00089e88183000457f40bf80022afa05dc0011739029e0008928814b00045c640a38002272a045c0011635021e0008ae6810b0004554407f870e0b2a03dc001138226dc19289ae80e3000436f8e9313d101be1ac86d680d3000471440638002146a003c001000d010e0218055800208b2023c5650175010e00089c1132e09f44d2403d80022d9c4e5828315cd007600080d4800f001c00089c1003a279a009c001002500de00081f68067000403f401d80021ba44f2401b8002001c4d240138dc62792006c0070003003400d80010366003400d8033014e000601b80010dda006c009800d008e295a000c11f003a00cc00680010079007600d8033001a076200dc03703d6007400d81c5001a07ac052801d802600cc0068a5b0dca294a00dc00d006607ac00e4013806e004c019800d01fa057401e40138026006c33480130066003400ec0370259004e01b801d002201a4009847d00dd004e00680630026003402186eb03d9010e034801301a6383c3e98033001a0c4c02a401380d2003402181a70026034c70787d30ba213c40388f4302a901c6019800d162e139c02ac055161d010e0068043002638b430082190d0e012c1f2404380d2034c70787d300860154037c00d00de1bac58f406f80660034587404380d2034c39c80b5026a00cc00684bb09ce2c5c54a804303c217942f18b0a80d300dc019800d135a1bac00e89b2808709fc0ac4033806e09e40218033001a068c0d58047815a1834000404384f200cc00681a310de00cc00681a300c600cc00681a3008e010c0d781c680c7047c0094047801a2a4c3738a94808700344d886e7136500ce8098167006e404c006801b006602940234033a02600cc006801b02ba140c0318043003e07440f1810d019e1cd4707847d00f21c7c3e9832d025603bc038406382ba404c019800d00c6004c14e83d503c61ccc38c871b00f601c2031c215202600cc13f820501a60ec405a81590e6e17943af8257035a013615283410b3603b400b4047801a0502019c3d9001b00cc006804705a217c40c0804784f200cc00682330036011c0ba82490a0601341b6810300c603d44e681a0809b00cc006823303ea00cc006804702ea09241c8859f06e208cc13f8503010201e40ca404780660034042834f049201341b882990b3e0d742748033001a3aec0628109008e055c0d0404d80660034119808505f60db404787490e561c5c13f81f3032900ce019800d00360a6c026405180c20c02026c59b1f9900ce019800d027e00cc028800d0036013416d8120809b00cc006801b0ba20744051846f054100ce006804d00a200cc334801a809b01440068087009a06ec1f1404d810e003404581bb074a013413f8051001a01a40c281e70f16094c38b813b00de11f403c80e3015e125c0a9902c8117021c00681bb009a021c028800d01160ecc280801b04fe04ec037847d00f2020412984850a1a054c134826d015e0fec07181930e261c5c3ac87bb0fb23b2428986cb09720b0a045c087001a0144026827f1716022c1298b8b09ce006c09d806f08fa01e428681530e1e02bc07181930e2e1f6402a408b89ce0034102827f026a140c07f80d302b21ccc70785e501161f4c2d5903908de144a043c18100a3003400d82bf00a20e4427c80bf004e021a05fc2db00a1021e043874f090a3c646f88e42810f166c1a082a500be07e41468fca80a301440bc405782a6192a02ac4ff08fa144a026c00d003619a4026800d017e006c028c4850a1a04f412e8153054a01ca026c00d02f2006c20d848505b613e405f839107c21c0c15f804d01ea056c04f80e9054a0d042cd802703f20b94032404d801a02fc4e6802707ad005e1528fc8801b00340268016807b17c40be400d823e01340f5805103263a6c33d833105a6003401e86ed050606240e6403d809a07ac0068051032613fc74d867b066204f403482bf007a021c27c80550dce2d0c0a6810f0756122422680d880ab07ac026805103263a6c33d833105a62d040878327075603643b987230b4e06d2006c1b1001901460bf804d90de047c06080db01823a6c33d83310a1e05d409e83cb03d61acc00884ff01e2013424081d700aa028c50980510756043c06c87730f860342026c4ff02021aac02b81610756065c087832701b227d40c8804d0ee5015e27f8a9b0472015c5a440f181e21b9c4c48197137503c64c38197137103064378179045e047c111811b03a203040dc81d7068203c45278a61148e081408783270702310c62280ab0e3a169c53640f182f203c413d80c10372075c11181d109fe142c24989d10bca19ec0f7815902222b6a0acc0d3016a0ec40ac41ef82222a720dcc22302f207440a181eb04720d0408d84ff0a16274433d8111150e291452686ab021e0c9c6218190820328f40cb8b608183047c08080c10dce08bc002899113520ec40868eab0e6a142c111877113a226ec33d80d88203047c2f780c10dce09e40028991131204044d440c190de047c13c81eb134e263c0028999040a0ec41c089eb0d56030411189b8818304d406040db81b60712051c4ff0371018e14f816c807f3ad41988fed0146165c152834103fe00fc03141eba026) (ReplayFast.packedGroup 6 0xecc102809d040e096412b821f055a0abc2f580b080b300040bc40138002004a028d013007100f671980db0ca60292000c03d00b205d4000839100723f4406d83850d560714152826300a2021a02cc01d034d00f600e81a700b2021c1dc8391007a0b641084059803a069c01e8211054a028c00e81a702ea071401e8211014a01ec0428059003a069c0759013017501ee00e81a702ea0714000839101ce036c355838500a3028c05a8001076200740d3849903de0aac085832702be031c39a8771060606b41a0859b00a235d201ec611007100761e5801d00f607bc1e580a3000200347a081c51d6a3a6c0c9803d054d01ee051807b0019007600e8019007101ee066868d0bc617cc19c823e80b3036c00cc6b90c22006401b40539a5a34bc20a8cdc8033048c00c4039801a028a015c1db0015004e019800b8302004c005886f019e084413c82448027002c0968178801705e4005801301fe0cc4067802b042209e437181fc802705e4015821100160cc4119400b805600e40058039044a00ac1088161020207f403d83a30dd203fc0098147030e07ea027c3a107460eac0fe801b03a900e6015821102f204f401c80cf0a1e013c0fd809701fe1ba40fe8e83015a1acc0c6841b092a03e2027c02b0422058408081dd022d00e6015821102c205e408086db01fe06041dd8097045a07540ee801a805706040b0811f019e05e409e810102660eec015867b00a60cdc1068197001e0a942cd82d90072086c354835b06c203fc1d9804f043a0c740fd81c302d602f411f40538056047c06782250d020012015c179023e033c04186110202014c10d802b032e003c02c8225075e0aac193834102f60242029c1790776058408f80cf0d5a04041c38133040a0ecc15283410b3600e40ea80ff032e013c2778eaf03f61c9439780ab103208942428052823f05e401f8180822f047c10d4107806607f4038817e81af03040bb80be8133055413f82148123207c3b78304810714140024037806e016400c406b849202540a6403780b2045c0f581af01d203fc01b817d039a084403580d11d363ad433d81e9042501ae155832904221a04139879303121dbc2f2827b05060a1c38c821302ae0f141f28eb90412089c035820f1f9e082a02cc1170422020c0f580e91d2603fc108803702fa0aac0ba820b070603dc09980d1023a0ebc048821301ae0d5c706814501320224047820f00b2055a06bc211006e05f407f80910426006c7a9409181a20ebc08e8327055605d4105838301ee084404e815705460e3c06b820301220514392876d04e60732048c1570112024411e8227041d035e1c182ab023a03441d7809d02ae04cc1ab80d71c1a063c0a2809901123814107409d8266023c10282c681071e941088107022e027409d8083036a05d40fa413b82aa05d409a4083822e0274094821102d2194c0648082825306cc0ba81028193025404981750371020e04e8211022e020c0ba812881070e04193821102d2194c1c986b1037604ec16f85c10b5616f40648657061e16b410a8083040a09fc0a783750ea20f441e98c7518ee02aa064c1bb0b82196c16f85ab07020c9c1558393019203d416b876b0eaa053c2cf8214813b050c0bc809d042105a61c981690361045e108877704f2045c1304263868207940bc411783d603fc019817d064e045c0e64261a02603420bbc13306f205da058c0b10166000a0bbc08f02ed08460068210827f13d40c0406d827e1b6c05f406b878a0e6c138806b00d907961c881e4812b09840fd809502010986049808f02190976194832b03e5094e12980ef07660362129c3a9074a0302124c091012604d20d2cfe5026d062e042827f010d04b60e08180825312fc096809d0415041e1518106824b04940fe83bb0726049e16c800a824b17c425f411d8d5a1aac068406380c60502009c01303f9041e2e785d5024e198c0c5810702510176092811c805f09240d2802f00b909260d282490826101468d42499a2e10346f7402182961b0c01042478a120ed41748162848b1b6c07f419d81ee18cc0ce423b81ca38240a2401b85320a9400d42398db63f7407f4013801a004c06741db83b609e407f41db8016404c0ba81b1044a065c19386b90556033c0ed801084671b6c0674231850a09fc09f402980520602117c01f045e0b6c096422f803e3c320cec2ab01ee1dea000c001033908b60008958833300040cc400b8002002a115c0010cd908a60009014844f000471e4225800226da10dc001134908660008a8c842b0004525421380022bf2108c00113c9083e0008bae8417000451c41fd800227020fdc00113a907de0008ad683eb000450741f380022c220f8c001169507be0008b4683db000459f41eb80022d720f3c00116bd078e0008b9483c3000451741d980022de20e6c0011775071e0008bbc838b000453541bb800227c20dcc00114e106d60008a5c8367000452a41b1800226320d7c001170506ae0008b70834f00045b341a380022a420d0c0011645065e00089ae832b0004589417d80022cca0b3c00116690586000899682b3000454c415780022af20aac001148505360008aaa82830004550413f80022aea09ac00113e504b60008a188243000451d411180022882086c001144d040e0008a04820300044c240ff8002279a07ec00115dd))) (q (q (ReplayFast.packedGroup 6 0xb43bb4003a0261dda000c223000209e400181cd01a214140ba80490266047419b819f07820014003817d0706003c011800b003e166c04e81570766081403f827f012a1c9401280510bca005a007c04d0001000e0008003003e002a001c0010006002c121801b07d5000e00080030026003c108401383ae0012007c17500920cdc0cf82a5000e0014047800f0152004a001c00102ea0cdc0cf80bf000601b41528007000a003c054806b0079000e001801d00f6001200ec27b066e067c003800f890a0072001c17500921b6c1088005015201ac0094001801600640148001001e000c010806304fa020a010c15704fa084a001c00b0032010c06881cd0a0a00a40ab800f04260814000837b0042083c129811d078201543e780050b360ce4025817d1d8a024c08c87850f0e1e2c023881b0ea61c5c2d585af039e016c02886cd029204e433f867d0166000a02dc5e50c8611bc018825080ab00640ab8205041e0474017808d000e05f2021c005000200cc03480010042003c129800b005200640c287870ea6018c36f80c101f6034a007c00f001500860058fc70016166c00580190052018c00282530002001c0258ec50f121c7c3c587170f0a1d643c380430782015406080a5040a00bc0108057006201d40848fbf01c6096c2378fe280ab006409e86df02fa084c0bb802f00421434242807502a6190a025c0a30dbe0cac0be40258096070c076401d8b3601cc32685c9017203b2000c001003a001c0ca400181b2076428280290282002c00c81af000a0ce42cd800f00aa094c07780250356024c70a80fb0cb61d443ab86a910361bfc33d80010d990096005800f04a603642cd81d90a0a067c010867b0d1e01d4050875f10461b342f2805a8043166c19c84f5033e1aa4338849f094600941ad82b702b6027c17c809b022a0082012c3c103be0c6c18e81c30226009402582f9051d0076014800b003206bc0178eaf0e561c5c007802f02820014021808f0039008618f8020814b035c0b340a38656059a050c00f01de04fc1e08005045e050428684851cae40e404f809b0bca052c0b980a0813b00640078212807f33fc680803f1a09025e0f686df03cd008e011802e810300c4040404d809a0012043c10f00ad008e07b8022805f00bc0c04057806204ba017c00502f2015c01781b70421015e0248057005e00da02bc00b00ae0d3c0e081ba80af0a94355834f037603c402481f50066040c1558135010e0c9c8098121012a12140f0810f0d021e4c0c88c8d0bca31d434e864a8093002c152801f093204d41af80490b3603c4002817904fe143404a848500ad02561528095015200f2027c02302050136152800c8093003c1ea40459ac635840228ce880830064005403d812e0eec0ea859b037a351401e8d43008234fc01f8d41089e393402640418682166c3a7805f03f20104771403d8092013c01e8d411a7e396c66f409787aa066408d8d32812306141e7837f02f900ae12e81ed064e0652009c0130055022e27a83cc807301ac0f880d3029a043415583af0072085c079408782ea0574078827f0275021614180838dbe030203dc21104620a2c10c407980f201ec127824b1b3501ee6ad824d1ad501e66ca8da504aa357203bc023025101c601b80fb02b10006018800104a101661c583890269014e0e380d503960302028c81b0eb201dc3bc400188e60002027c411000101262058000808b1024000403f880e000201ec417000100861e0802080730e0c0ce40358756031a001c183000500c603c8000805f18440054013866a0a941db8023070603dc0a287290e3e0b642cd83d506b6077c0008013060201e40e98f3702620b3c693402b80460e0c07b814300d605143978819015200cc19b802b1a6205e400c82a50b3608740078d29038605bc01781570aea16ac2fa8016805f09fc109831101f900ae1db8023028601ac19b817905b20d6c0ef8f370025008e019802302fa00640064023801a3c34019802303460da40e081b280471ae4000814302f2050c0c0803302fa00440478f390e561c5c01a82110eaa1c9440d838b00f200cc01181f300660a942cd800f026e09fc0a78f3b01c9008e1dd8033054a166c16c803f06ba059c2f485e50c8a16ac0a781a4803b000403c80dd015e050c07b807f0e5206040bc871f07763cbc084812a8027166c0a1803301ee000403c818106820a94100874f0046005c326844f002602a400e40238e9e37c4018804900a5004e2428012803b3384671840719cd004e017800080170034002400780660016009800b000a007401c8fdd0046001a00ec013000a088c067802b03520842002c039003a03fc11280130016013c002810f008a05d41de833d0362075401e850702c6006c10887330ea6041433a82ef031e066c0b88160808b004c00e80ff020e001a01ec17f202600e600e80ff0016004c1cb80cf0dbe1b6c0fe8211067a0112015c00b0472004a00ec00b1fba004e009817f002607f409280ff00e2001a009c00b00560edc1c88126800300740d380130116014405d80010e4a01643b681ef04e6078a000c0a300020444009808b070600e4757803c80b300e400f872b0eaa1c943ac805900a202ec35680a300020444009808b01ee0e0c01c80a7010a023c1528027066a0d6c0ef859b001e0c04043818b035a) (ReplayFast.packedGroup 5 0x1ac3f0805900223a1c011804f00621cac11d803905b206fc3aa835d00e23f940fb401382f2002c0068003090a06e41a08007001e05542dc84eb01920e2401981b30d5611bc152839102da079416c81b5042a02641d082ab0579001e0068611006e0bd40208006801f003c006801f0015003e006800b071e00cc15282d90682166c17d859f06ca0eec01880b7001e1d0c03081990026017400181b500ee3a5c1938cf0802700342cd800b06820a942958e510601003e006800b054a0e3c16c83bb0b3e0d043d08033001e000c0da807701aa085419382ab001a002c15281d10332046c3c98d5f049e3672007c00b001a0bec152838f05b20d9405b859f0b360d0402e864d0a56019411a80cb00fa003400582a50b3619341a0838f0b3e01742958065046a032c32585e505f600c416c83bb07421e84033881502b603d40e8819902561c74707881b1d56014c2f481b4801705fc0008033005600340058013001e3f1c30180c5078a0a6c75d8fe5018606043a081c906ba022a007c00d1d26000411580190022184401b800f0f121c7c043800d0c22000404b803680270034308817f000200dc019800b1d260064008802b1ffa004c08780968027003400c8611006e08ac00787890e3e015a007c0850121002e006801902fe004474980d9000207b40ca82730ee61c8c0158086800f03a400081ea800705743bb82a507aa05740bc8611006e1ddc0058005000e00c4001846f00260054044800e802b02d4355801501be059c0f38713070a00ea007c005000600c4003800b0eee004c1c8800f02ce07cc2d1810b0e6a1c7c09580f50441003e0028003090a00c4003800b0eee004c05a83910c2200dc355800f054a05741c282d900be0d042cd824103fe097c01f827f002e05640f381f100de168c27585ab0e66204c0b2865b0d52066408d8e670089003e0028003090a00c4003800b0eee05740bc8013016a003c1c88151054a11bc30882d909320d9401b801b034207cc070810b034601bc05b82370c6e3a2c0e98078803718443bb8005054a05740bc8391093200dc0018019023a0d0401880070016004c05a8151070a006c0f38327002e35d200dc6110eee0014152815d02f20e4424c8037070a0b641b28003003204742428031000e002c009800f02a211bc28485a301021ccc3a9801703e201c403780b7046e18dc74581d3033201e200bc2ab064e00d2009c2a5018204dc0b68012801f1ddc0ae817907220014152800b000e00c40018089001e030409b8499002707dc0858327048d003e3bb80050062000c0ae846f045202d406f80150e26383c0af810b004e079a005c15d02f2)) (q (ReplayFast.packedGroup 1 0x340078033054a0004003c59b0682192c32686030bf60022001c00b001a404c0078033054a18442378003090a001c35586b9002600040ba83bb005e) (ReplayFast.packedGroup 0 0xa003c019800d00160a94001800107aa001a000c0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26495 : (runProg 6 (evenMask 217) (s26495,get4 s26495 0) p26495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h103 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1041 84),Z5113,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1791 u39 39),Z6072,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2822,Z7810,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z221 65),Z4188,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1205,(R Z5303 u112 112),Z1205,Z1205⟩,⟨Z2050,Z6472,Z2050,Z2050⟩,Z3018⟩,⟨⟨Z502,Z4512,Z502,Z502⟩,⟨Z1380,Z5582,Z1380,Z1380⟩,⟨(R u45 Z2385 45),Z6820,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3339⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R Z4759 u72 72),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1505 29),(R Z5743 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),Z7123,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,(R (R Z5152 u100 100) u112 112),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6172,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2850⟩,⟨⟨Z293,Z4318,Z293,Z293⟩,⟨(R u84 Z1240 84),(R Z5459 u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6536,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R Z564 u107 107),Z4551,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1411,(R Z5616 u100 100),Z1411,Z1411⟩,⟨(R u113 Z2506 113),Z6876,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3436⟩,⟨⟨(R u84 Z923 84),(R Z4814 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1553,(R Z5785 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2708 113),Z7337,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4030 u72 72) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,Z5192,Z1147,Z1147⟩,⟨Z1971,Z6248,Z1971,Z1971⟩,Z2885⟩,⟨⟨(R u103 Z344 103),Z4375,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1309,Z5504,Z1309,Z1309⟩,⟨(R u45 Z2306 45),Z6620,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5659,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2526 49),Z6973,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3491⟩,⟨⟨(R u84 Z970 84),(R (R Z4854 u72 72) u112 112),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u93 Z1591 93),(R Z5859 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2764,Z7531,Z2764,Z2764⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4139,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1178,Z5256,Z1178,Z1178⟩,⟨(R u103 Z2023 103),Z6405,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z2972 u42 42) u60 60)⟩,⟨⟨(R Z377 u16 16),Z4467,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1347,Z5538,Z1347,Z1347⟩,⟨(R u109 Z2328 109),Z6721,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3272 64)⟩,⟨⟨(R Z746 u16 16),(R Z4702 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1488 93),Z5703,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2578 49),Z7058,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3542⟩,⟨⟨(R u84 Z1025 84),(R (R Z4892 u72 72) u107 107),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2785,Z7654,Z2785,Z2785⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z5125,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z6096,Z1822,Z1822⟩,(R u103 Z2830 103)⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨Z1216,Z5309,Z1216,Z1216⟩,⟨Z2083,Z6481,Z2083,Z2083⟩,(R u124 Z3029 124)⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1384,(R Z5593 u112 112),Z1384,Z1384⟩,⟨(R u45 Z2398 45),Z6826,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4766 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5749,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7227,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,Z5161,Z1121,Z1121⟩,⟨Z1943,Z6188,Z1943,Z1943⟩,(R u64 Z2854 64)⟩,⟨⟨(R Z297 u72 72),Z4334,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1254,(R (R Z5468 u100 100) u112 112),Z1254,Z1254⟩,⟨(R u106 Z2187 106),Z6556,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R u124 Z3100 124) u128 128)⟩,⟨⟨(R u12 Z579 12),(R (R Z4569 u100 100) u112 112),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1419 12),Z5624,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2511 113),Z6905,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3454⟩,⟨⟨Z927,(R Z4824 u72 72),Z927,Z927⟩,⟨(R u29 Z1557 29),(R Z5805 u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2731,Z7345,Z2731,Z2731⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1152,Z5221,Z1152,Z1152⟩,⟨Z1975,Z6256,Z1975,Z1975⟩,(R Z2890 u128 128)⟩,⟨⟨Z354,(R Z4403 u112 112),Z354,Z354⟩,⟨Z1316,Z5512,Z1316,Z1316⟩,⟨(R u45 Z2312 45),Z6664,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R Z694 u16 16),(R (R Z4675 u107 107) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1473 29),(R Z5668 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2531 49),Z6984,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨Z980,(R (R Z4859 u72 72) u100 100),Z980,Z980⟩,⟨(R u93 Z1595 93),(R Z5868 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2772,Z7543,Z2772,Z2772⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4155,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨(R u103 Z2027 103),Z6420,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z440 65),(R Z4476 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R Z5547 u100 100),Z1354,Z1354⟩,⟨(R u45 Z2333 45),Z6732,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u80 Z756 80),(R Z4707 u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1492 93),(R Z5713 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),Z7063,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3566⟩,⟨⟨(R u84 Z1029 84),(R (R Z4897 u72 72) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2802,Z7691,Z2802,Z2802⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z5134,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6132,Z1830,Z1830⟩,Z2840⟩,⟨⟨Z262,(R Z4235 u112 112),Z262,Z262⟩,⟨(R Z1226 u20 20),(R Z5438 u112 112),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6496,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3038⟩,⟨⟨Z531,(R Z4536 u112 112),Z531,Z531⟩,⟨Z1400,Z5599,Z1400,Z1400⟩,⟨(R u64 Z2449 64),Z6836,(R u64 Z2449 64),(R u64 Z2449 64)⟩,Z3385⟩,⟨⟨Z900,(R Z4782 u72 72),Z900,Z900⟩,⟨(R u93 Z1529 93),(R Z5759 u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7309,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4003 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,(R Z5179 u107 107),Z1134,Z1134⟩,⟨Z1949,Z6196,Z1949,Z1949⟩,Z2859⟩,⟨⟨Z303,(R Z4351 u112 112),Z303,Z303⟩,⟨(R u93 Z1281 93),Z5480,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z6580,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4584 u100 100),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u84 Z1441 84),(R Z5643 u112 112),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u113 Z2516 113),Z6914,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3460⟩,⟨⟨Z954,(R Z4834 u72 72),Z954,Z954⟩,⟨(R u29 Z1567 29),(R Z5810 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2748,Z7371,Z2748,Z2748⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4046 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1160,Z5234,Z1160,Z1160⟩,⟨(R u103 Z2010 103),Z6276,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z360,Z4419,Z360,Z360⟩,⟨Z1323,Z5520,Z1323,Z1323⟩,⟨(R u109 Z2317 109),Z6682,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z709 80),(R Z4687 u107 107),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1477 29),Z5679,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2553 113),Z7010,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3527⟩,⟨⟨(R u84 Z1017 84),(R (R Z4867 u72 72) u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1638 80),Z5960,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2776,Z7607,Z2776,Z2776⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4170 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1195,(R Z5280 u112 112),Z1195,Z1195⟩,⟨Z2041,Z6440,Z2041,Z2041⟩,(R u124 (R u106 Z2986 106) 124)⟩,⟨⟨(R u65 Z452 65),(R Z4495 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,Z5558,Z1358,Z1358⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6768,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3318⟩,⟨⟨(R u80 Z760 80),Z4716,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1497 93),(R Z5720 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2603 113),Z7096,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3575⟩,⟨⟨(R u84 Z1033 84),(R Z5068 u112 112),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,Z6030,Z1735,Z1735⟩,⟨(R Z2812 u39 39),Z7742,(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,(R Z5143 u112 112),Z1107,Z1107⟩,⟨(R Z1840 u44 44),Z6148,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2846⟩,⟨⟨Z281,Z4247,Z281,Z281⟩,⟨(R u84 Z1232 84),(R Z5449 u112 112),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6516,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4546,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨Z1407,Z5607,Z1407,Z1407⟩,⟨(R u49 Z2492 49),Z6848,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3397⟩,⟨⟨(R Z907 u20 20),(R Z4809 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),(R (R Z5779 u100 100) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7323,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4012 u72 72) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R Z5185 u112 112),Z1143,Z1143⟩,⟨Z1964,Z6220,Z1964,Z1964⟩,Z2870⟩,⟨⟨(R Z326 u39 39),Z4364,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1293 93),(R Z5498 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4603 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5649,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2522,Z6951,Z2522,Z2522⟩,Z3465⟩,⟨⟨(R Z960 u20 20),(R Z4845 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z5853 u107 107) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2754,Z7501,Z2754,Z2754⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4123,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z5245,Z1170,Z1170⟩,⟨(R u103 Z2016 103),Z6353,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2942⟩,⟨⟨Z369,(R Z4452 u112 112),Z369,Z369⟩,⟨Z1332,Z5528,Z1332,Z1332⟩,⟨(R u109 Z2321 109),Z6704,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩,⟨⟨Z715,(R Z4693 u112 112),Z715,Z715⟩,⟨(R u93 Z1484 93),(R Z5697 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2558 113),Z7054,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3536⟩,⟨⟨(R u84 Z1021 84),(R Z4874 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),Z5981,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2781,Z7638,Z2781,Z2781⟩,Z3761⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4176,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1199,(R (R Z5298 u107 107) u112 112),Z1199,Z1199⟩,⟨Z2046,Z6452,Z2046,Z2046⟩,(R u106 Z2991 106)⟩,⟨⟨(R u12 Z473 12),Z4500,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1368,(R Z5576 u107 107),Z1368,Z1368⟩,⟨(R u109 Z2364 109),Z6798,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3328⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),Z4730,(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1501 29),(R (R Z5738 u107 107) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2613 113),Z7118,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩,⟨⟨(R u84 Z1037 84),Z5101,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1761 u100 100),Z6059,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2818,Z7771,Z2818,Z2818⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3848,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1042,Z5114,Z1042,Z1042⟩,⟨(R (R Z1815 u100 100) u107 107),Z6080,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u103 Z2823 103),Z7835,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z226 65),Z4199,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1209,(R Z5305 u112 112),Z1209,Z1209⟩,⟨(R Z2053 u39 39),Z6473,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u106 Z503 106),(R Z4516 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1381,Z5583,Z1381,Z1381⟩,⟨(R u45 Z2386 45),Z6821,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3341⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4762 u72 72) u107 107),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5745 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2626,Z7125,Z2626,Z2626⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R Z5155 u100 100),Z1118,Z1118⟩,⟨Z1924,Z6184,Z1924,Z1924⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z294 u72 72),Z4326,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1242,Z5460,Z1242,Z1242⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6540,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u124 Z3093 124)⟩,⟨⟨(R u12 Z567 12),Z4552,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1413,(R Z5620 u112 112),Z1413,Z1413⟩,⟨(R u113 Z2507 113),Z6889,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3437⟩,⟨⟨(R u84 Z924 84),(R (R Z4820 u72 72) u107 107),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1554 29),(R Z5788 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2714 113),Z7338,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4031 u72 72) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1148,(R Z5217 u112 112),Z1148,Z1148⟩,⟨Z1972,Z6249,Z1972,Z1972⟩,(R Z2887 u128 128)⟩,⟨⟨(R u103 Z345 103),Z4379,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1310,Z5505,Z1310,Z1310⟩,⟨(R u45 Z2307 45),Z6624,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z671,Z4618,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5661,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2527 49),Z6974,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3496⟩,⟨⟨(R u84 Z971 84),(R Z4855 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u93 Z1592 93),(R Z5862 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2768,Z7540,Z2768,Z2768⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4143,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R u103 Z2024 103),Z6408,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z378 u16 16),Z4468,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1348,Z5540,Z1348,Z1348⟩,⟨Z2329,Z6722,Z2329,Z2329⟩,(R u64 Z3273 64)⟩,⟨⟨(R Z747 u16 16),(R Z4703 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1489 93),Z5704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2579 49),Z7059,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3545⟩,⟨⟨(R u84 Z1026 84),(R (R Z4893 u72 72) u107 107),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5998,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2786,Z7662,Z2786,Z2786⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5126,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z6108,Z1824,Z1824⟩,Z2831⟩,⟨⟨Z250,Z4219,Z250,Z250⟩,⟨Z1217,Z5312,Z1217,Z1217⟩,⟨(R u45 Z2095 45),Z6484,(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u12 Z518 12),(R Z4531 u107 107),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1385,Z5596,Z1385,Z1385⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6829,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4767 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),Z5752,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2651 u20 20),Z7233,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3990 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1122,Z5163,Z1122,Z1122⟩,⟨Z1945,Z6190,Z1945,Z1945⟩,Z2856⟩,⟨⟨Z298,Z4336,Z298,Z298⟩,⟨(R u29 Z1255 29),(R Z5476 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4572 u100 100) u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u12 Z1425 12),(R (R Z5638 u107 107) u112 112),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2512 113),Z6906,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3455⟩,⟨⟨Z934,(R Z4825 u72 72),Z934,Z934⟩,⟨(R u29 Z1564 29),(R Z5806 u107 107),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2734,Z7347,Z2734,Z2734⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4042 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R Z5230 u112 112),Z1154,Z1154⟩,⟨Z1976,Z6260,Z1976,Z1976⟩,(R Z2891 u128 128)⟩,⟨⟨Z356,(R Z4404 u112 112),Z356,Z356⟩,⟨Z1317,(R Z5516 u112 112),Z1317,Z1317⟩,⟨(R u109 Z2313 109),Z6668,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4676 u107 107) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5675 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),Z6987,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨Z981,(R (R (R Z4863 u72 72) u100 100) u112 112),Z981,Z981⟩,⟨Z1606,Z5871,Z1606,Z1606⟩,⟨Z2773,Z7544,Z2773,Z2773⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1190,(R (R Z5272 u100 100) u112 112),Z1190,Z1190⟩,⟨(R u103 Z2028 103),Z6428,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z441 65),Z4479,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R Z5549 u100 100),Z1355,Z1355⟩,⟨(R u45 Z2337 45),Z6736,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 Z757 80),(R Z4708 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1493 93),(R Z5715 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),Z7064,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3568⟩,⟨⟨(R u84 Z1030 84),(R Z4899 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2805,Z7725,Z2805,Z2805⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,Z5136,Z1091,Z1091⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,Z2841⟩,⟨⟨Z263,(R Z4236 u112 112),Z263,Z263⟩,⟨(R u84 Z1228 84),Z5439,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6500,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3043⟩,⟨⟨Z550,Z4538,Z550,Z550⟩,⟨Z1402,(R Z5603 u112 112),Z1402,Z1402⟩,⟨(R (R Z2457 u16 16) u44 44),Z6839,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3392⟩,⟨⟨Z901,(R Z4783 u72 72),Z901,Z901⟩,⟨(R u93 Z1530 93),(R Z5760 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u124 Z2659 124),Z7312,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4006 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R Z5181 u107 107),Z1135,Z1135⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,Z2863⟩,⟨⟨Z306,(R Z4352 u112 112),Z306,Z306⟩,⟨(R u93 Z1286 93),(R (R Z5494 u107 107) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),Z6584,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4588 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1443 124),(R Z5645 u112 112),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u113 Z2517 113),Z6920,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3462⟩,⟨⟨(R Z957 u20 20),(R Z4836 u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u29 Z1568 29),Z5812,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2749,Z7372,Z2749,Z2749⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4047 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,Z5236,Z1164,Z1164⟩,⟨(R u103 Z2011 103),Z6280,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z363,Z4420,Z363,Z363⟩,⟨Z1327,Z5521,Z1327,Z1327⟩,⟨(R u109 Z2318 109),Z6684,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u80 Z710 80),(R Z4688 u107 107),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1478 29),(R (R Z5693 u107 107) u112 112),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u113 Z2554 113),Z7011,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3528⟩,⟨⟨(R u84 Z1018 84),(R (R Z4870 u72 72) u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),Z5964,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2777,Z7625,Z2777,Z2777⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4171 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1196,Z5281,Z1196,Z1196⟩,⟨Z2043,Z6444,Z2043,Z2043⟩,(R u124 Z2987 124)⟩,⟨⟨Z455,(R Z4496 u112 112),Z455,Z455⟩,⟨Z1359,(R (R Z5572 u107 107) u112 112),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6769,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3325⟩,⟨⟨Z776,Z4718,Z776,Z776⟩,⟨(R u93 Z1498 93),Z5721,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2604 113),Z7101,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3578⟩,⟨⟨(R u84 Z1034 84),(R Z5097 u112 112),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1736 u42 42),Z6052,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2815,Z7743,Z2815,Z2815⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5144,Z1108,Z1108⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6156,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2847⟩,⟨⟨Z282,Z4248,Z282,Z282⟩,⟨(R u84 Z1234 84),Z5450,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6520,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R (R Z561 u76 76) u107 107),Z4547,(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨Z1408,(R (R Z5612 u100 100) u112 112),Z1408,Z1408⟩,⟨(R u49 Z2494 49),Z6850,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3399⟩,⟨⟨(R u84 Z920 84),(R Z4811 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1534 93),(R (R Z5781 u100 100) u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7328,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4014 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,(R Z5186 u112 112),Z1144,Z1144⟩,⟨Z1966,Z6224,Z1966,Z1966⟩,Z2872⟩,⟨⟨Z340,Z4366,Z340,Z340⟩,⟨(R u93 Z1299 93),(R Z5499 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2300 45),Z6608,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4604 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1450 84),Z5652,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2523 49),Z6960,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3467⟩,⟨⟨(R u84 Z967 84),(R Z4847 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1582 93),(R (R Z5855 u107 107) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2755,Z7504,Z2755,Z2755⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,Z5246,Z1172,Z1172⟩,⟨(R u103 Z2019 103),Z6370,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2946⟩,⟨⟨Z372,Z4455,Z372,Z372⟩,⟨Z1333,Z5530,Z1333,Z1333⟩,⟨(R u109 Z2322 109),Z6713,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3266 64)⟩,⟨⟨Z722,(R Z4694 u112 112),Z722,Z722⟩,⟨(R u93 Z1485 93),(R Z5698 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2575,Z7055,Z2575,Z2575⟩,Z3538⟩,⟨⟨(R u84 Z1022 84),(R Z4875 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1654 u128 128),Z5984,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2782,Z7640,Z2782,Z2782⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4183,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1201,(R Z5299 u107 107),Z1201,Z1201⟩,⟨Z2047,Z6456,Z2047,Z2047⟩,Z2999⟩,⟨⟨Z491,Z4507,Z491,Z491⟩,⟨Z1369,(R Z5577 u112 112),Z1369,Z1369⟩,⟨(R u109 Z2365 109),Z6809,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3333⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z4731,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u29 Z1502 29),(R Z5739 u107 107),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2614 113),Z7119,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩,⟨⟨(R u84 Z1038 84),Z5104,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1765,Z6060,Z1765,Z1765⟩,⟨(R u103 Z2819 103),Z7789,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3849,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),(R Z5122 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z6088,Z1819,Z1819⟩,⟨(R u103 Z2827 103),Z7844,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z232 65),Z4207,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1211,(R Z5306 u112 112),Z1211,Z1211⟩,⟨(R u103 Z2059 103),Z6476,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u106 Z504 106),Z4518,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1382,Z5586,Z1382,Z1382⟩,⟨(R u45 Z2394 45),Z6823,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4763 u72 72) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z5746 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2628,Z7165,Z2628,Z2628⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R Z5156 u100 100),Z1119,Z1119⟩,⟨Z1936,Z6185,Z1936,Z1936⟩,Z2852⟩,⟨⟨(R Z295 u72 72),Z4327,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1245 84),Z5462,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u106 Z2180 106),Z6548,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R u12 Z568 12),(R Z4556 u100 100),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1414,Z5621,Z1414,Z1414⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3451⟩,⟨⟨(R u84 Z925 84),(R (R Z4821 u72 72) u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u29 Z1555 29),(R (R Z5802 u107 107) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2719 113),Z7339,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4032 u72 72) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1149,Z5218,Z1149,Z1149⟩,⟨Z1973,Z6251,Z1973,Z1973⟩,(R Z2888 u128 128)⟩,⟨⟨(R u103 Z346 103),(R Z4399 u107 107),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1311,Z5508,Z1311,Z1311⟩,⟨(R u45 Z2308 45),Z6656,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z692 u16 16),Z4619,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1469 29),Z5662,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2528 49),Z6976,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3498⟩,⟨⟨(R u84 Z972 84),(R Z4857 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1593 93),(R Z5864 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2769,Z7541,Z2769,Z2769⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5264,Z1181,Z1181⟩,⟨(R u103 Z2025 103),Z6412,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R u106 Z2975 106) 124)⟩,⟨⟨(R Z379 u16 16),Z4471,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1350,Z5541,Z1350,Z1350⟩,⟨(R u45 Z2331 45),Z6723,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z748 u16 16),(R Z4704 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1490 93),Z5707,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),Z7060,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩,⟨⟨(R u84 Z1027 84),(R (R Z4894 u72 72) u112 112),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2787,Z7680,Z2787,Z2787⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z5132 u107 107),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z6124,Z1825,Z1825⟩,(R u103 Z2833 103)⟩,⟨⟨Z259,(R Z4231 u107 107),Z259,Z259⟩,⟨Z1221,(R Z5426 u112 112),Z1221,Z1221⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6485,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u12 Z519 12),(R Z4534 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1386,Z5597,Z1386,Z1386⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6830,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4779 u72 72) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z5756 u100 100) u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7242,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3994 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z5164,Z1124,Z1124⟩,⟨Z1946,Z6191,Z1946,Z1946⟩,(R u64 Z2857 64)⟩,⟨⟨(R Z299 u72 72),(R Z4347 u107 107),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1260 29),Z5477,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2210 u44 44),Z6564,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4576 u100 100),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5639 u107 107),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u113 Z2513 113),Z6907,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3456⟩,⟨⟨Z936,(R Z4827 u72 72),Z936,Z936⟩,⟨(R u29 Z1565 29),(R Z5807 u112 112),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2743,Z7354,Z2743,Z2743⟩,Z3672⟩⟩,⟨⟨⟨Z88,(R Z4043 u72 72),Z88,Z88⟩,⟨Z1155,Z5231,Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z6264,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2892 u128 128)⟩,⟨⟨Z357,Z4415,Z357,Z357⟩,⟨Z1321,Z5517,Z1321,Z1321⟩,⟨(R u109 Z2315 109),Z6676,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩,⟨⟨Z696,(R Z4679 u107 107),Z696,Z696⟩,⟨(R u29 Z1475 29),Z5676,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2551 113),Z6993,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩,⟨⟨Z988,(R (R Z4864 u72 72) u100 100),Z988,Z988⟩,⟨(R u64 Z1624 64),Z5954,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2774,Z7559,Z2774,Z2774⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4167 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1191,(R Z5275 u100 100),Z1191,Z1191⟩,⟨(R u103 Z2029 103),Z6432,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R u106 Z2984 106) 124)⟩,⟨⟨(R u65 Z446 65),(R Z4492 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z5550 u100 100),Z1356,Z1356⟩,⟨(R u45 Z2338 45),Z6740,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u80 Z758 80),Z4714,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1495 93),(R Z5716 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2591 49),Z7065,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3572⟩,⟨⟨(R u84 Z1031 84),(R Z4900 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R Z2810 u39 39),Z7733,(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨Z1834,Z6138,Z1834,Z1834⟩,Z2844⟩,⟨⟨Z267,Z4239,Z267,Z267⟩,⟨Z1229,Z5441,Z1229,Z1229⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6504,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R Z3051 u107 107)⟩,⟨⟨Z555,Z4539,Z555,Z555⟩,⟨Z1403,Z5604,Z1403,Z1403⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3393⟩,⟨⟨(R Z904 u20 20),(R (R Z4807 u72 72) u107 107),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1531 93),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7320,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R Z5182 u107 107),Z1140,Z1140⟩,⟨Z1962,Z6212,Z1962,Z1962⟩,Z2867⟩,⟨⟨Z308,Z4356,Z308,Z308⟩,⟨(R u93 Z1287 93),(R Z5495 u107 107),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z6588,Z2215,Z2215⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4599 u107 107),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1444 84),(R Z5646 u112 112),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2518 113),Z6921,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3463⟩,⟨⟨(R Z958 u20 20),(R Z4837 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1569 29),Z5813,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2750,Z7390,Z2750,Z2750⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4048 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,(R Z5242 u112 112),Z1167,Z1167⟩,⟨(R u103 Z2012 103),Z6284,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u113 Z2933 113)⟩,⟨⟨Z365,(R Z4450 u112 112),Z365,Z365⟩,⟨Z1328,(R Z5522 u100 100),Z1328,Z1328⟩,⟨(R u109 Z2319 109),Z6692,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z711 80),(R Z4691 u107 107),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1479 29),(R Z5694 u107 107),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u113 Z2555 113),Z7013,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3531⟩,⟨⟨(R u84 Z1019 84),(R (R Z4871 u72 72) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1644 80),Z5968,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2778,Z7633,Z2778,Z2778⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4172 u112 112),Z141,Z141⟩,⟨Z1197,Z5283,Z1197,Z1197⟩,⟨Z2044,Z6449,Z2044,Z2044⟩,(R u124 (R u106 Z2988 106) 124)⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨Z1360,(R Z5573 u107 107),Z1360,Z1360⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6770,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3326⟩,⟨⟨(R u80 Z806 80),Z4719,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1499 93),Z5723,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2605 113),Z7107,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3579⟩,⟨⟨(R u84 Z1035 84),Z5098,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1737 u42 42),Z6053,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u103 Z2816 103),Z7761,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5146,Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z6160,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u64 Z2848 64)⟩,⟨⟨Z290,Z4251,Z290,Z290⟩,⟨Z1236,Z5452,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6524,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,(R u124 Z3087 124)⟩,⟨⟨(R (R Z562 u76 76) u107 107),Z4548,(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1409,(R Z5613 u100 100),Z1409,Z1409⟩,⟨(R u49 Z2495 49),Z6857,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3432⟩,⟨⟨(R u84 Z921 84),(R Z4812 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1535 93),(R (R Z5782 u100 100) u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2682 49),Z7332,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4015 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,Z5188,Z1145,Z1145⟩,⟨Z1968,Z6228,Z1968,Z1968⟩,Z2876⟩,⟨⟨(R u103 Z341 103),Z4367,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1304,(R Z5501 u112 112),Z1304,Z1304⟩,⟨(R u45 Z2301 45),Z6612,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3183⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4606,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1452 124),Z5654,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2524 49),Z6971,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨(R u84 Z968 84),(R Z4848 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1583 93),(R (R Z5856 u107 107) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2762,Z7514,Z2762,Z2762⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1173,(R Z5253 u112 112),Z1173,Z1173⟩,⟨(R u103 Z2021 103),Z6372,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2953⟩,⟨⟨(R Z374 u16 16),Z4463,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1341,Z5531,Z1341,Z1341⟩,⟨(R u109 Z2323 109),Z6714,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z724,(R Z4695 u112 112),Z724,Z724⟩,⟨(R u93 Z1486 93),(R Z5700 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2576 49),Z7056,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3539⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z4889 u72 72) u107 107) u112 112),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2783,Z7643,Z2783,Z2783⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4184,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1203,(R Z5301 u107 107),Z1203,Z1203⟩,⟨Z2048,Z6460,Z2048,Z2048⟩,Z3011⟩,⟨⟨(R u106 Z492 106),Z4508,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1370,(R Z5579 u112 112),Z1370,Z1370⟩,⟨Z2382,Z6818,Z2382,Z2382⟩,Z3335⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),Z4732,(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u29 Z1503 29),(R Z5741 u107 107),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2615 113),Z7120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3593⟩,⟨⟨(R u84 Z1039 84),(R Z5110 u112 112),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u39 39),Z6068,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2820,Z7803,Z2820,Z2820⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1057 29),Z5123,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨Z2828,Z7846,Z2828,Z2828⟩⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨Z1215,Z5308,Z1215,Z1215⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z6480,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z506 u76 76),Z4519,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1383,(R Z5592 u107 107),Z1383,Z1383⟩,⟨(R u45 Z2395 45),Z6824,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4764 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),Z5748,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2649 u60 60),Z7207,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3615⟩⟩,⟨⟨⟨Z35,(R Z3978 u72 72),Z35,Z35⟩,⟨Z1120,(R Z5160 u112 112),Z1120,Z1120⟩,⟨Z1937,Z6187,Z1937,Z1937⟩,Z2853⟩,⟨⟨(R Z296 u72 72),(R Z4332 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1251 u72 72),Z5463,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u106 Z2182 106),Z6552,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u12 Z573 12),(R (R Z4568 u100 100) u107 107),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1416 12),Z5623,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u113 Z2510 113),Z6903,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3452⟩,⟨⟨Z926,(R Z4822 u72 72),Z926,Z926⟩,⟨(R u29 Z1556 29),(R Z5803 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2720 113),Z7344,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4034 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1151,Z5220,Z1151,Z1151⟩,⟨Z1974,Z6252,Z1974,Z1974⟩,Z2889⟩,⟨⟨(R Z347 u72 72),(R Z4402 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1315,Z5510,Z1315,Z1315⟩,⟨(R u45 Z2310 45),Z6660,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3209⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5667 u100 100) u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2530 49),Z6977,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨Z979,(R Z4858 u72 72),Z979,Z979⟩,⟨(R u93 Z1594 93),(R Z5865 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2771,Z7542,Z2771,Z2771⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z5266,Z1184,Z1184⟩,⟨(R u103 Z2026 103),Z6416,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z434 65),Z4472,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5546 u100 100) u112 112),Z1353,Z1353⟩,⟨(R u45 Z2332 45),Z6725,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u80 Z755 80),(R Z4706 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),(R (R Z5712 u100 100) u112 112),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),Z7062,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3564⟩,⟨⟨(R u84 Z1028 84),(R (R Z4896 u72 72) u112 112),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2796,Z7688,Z2796,Z2796⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R Z5133 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z6128,Z1828,Z1828⟩,Z2835⟩,⟨⟨Z261,(R Z4234 u112 112),Z261,Z261⟩,⟨(R Z1224 u20 20),Z5429,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6488,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u12 Z522 12),(R Z4535 u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1394,(R Z5598 u100 100),Z1394,Z1394⟩,⟨(R u109 Z2424 109),Z6833,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3373⟩,⟨⟨Z883,(R Z4780 u72 72),Z883,Z883⟩,⟨(R u93 Z1528 93),(R Z5757 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7285,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3998 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,(R (R Z5178 u107 107) u112 112),Z1133,Z1133⟩,⟨Z1948,Z6192,Z1948,Z1948⟩,(R u64 Z2858 64)⟩,⟨⟨Z300,(R Z4350 u112 112),Z300,Z300⟩,⟨(R u29 Z1261 29),Z5479,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2211 u44 44),Z6572,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4583 u100 100),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1440,(R Z5641 u107 107),Z1440,Z1440⟩,⟨(R u113 Z2514 113),Z6911,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3458⟩,⟨⟨Z953,(R (R Z4833 u72 72) u112 112),Z953,Z953⟩,⟨(R u29 Z1566 29),(R Z5809 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2744,Z7362,Z2744,Z2744⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4044 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1158,Z5233,Z1158,Z1158⟩,⟨(R u103 Z2009 103),Z6272,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z359,Z4416,Z359,Z359⟩,⟨Z1322,Z5519,Z1322,Z1322⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3254⟩,⟨⟨(R u80 Z708 80),(R Z4680 u107 107),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1476 29),Z5678,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2552 113),Z7001,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨(R u84 Z1016 84),(R (R Z4866 u72 72) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),Z5958,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2775,Z7573,Z2775,Z2775⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4169 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,(R Z5276 u100 100),Z1193,Z1193⟩,⟨Z2030,Z6436,Z2030,Z2030⟩,(R u124 Z2985 124)⟩,⟨⟨(R u65 Z447 65),(R Z4494 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R Z5554 u112 112),Z1357,Z1357⟩,⟨(R u45 Z2339 45),Z6766,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3317⟩,⟨⟨(R u80 Z759 80),Z4715,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1496 93),(R Z5719 u107 107),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2602 113),Z7087,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3574⟩,⟨⟨(R u84 Z1032 84),(R Z4903 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1733 u42 42),Z6024,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2811 u39 39),Z7735,(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1096,Z5139,Z1096,Z1096⟩,⟨Z1837,Z6140,Z1837,Z1837⟩,(R u64 Z2845 64)⟩,⟨⟨Z269,Z4240,Z269,Z269⟩,⟨Z1231,Z5442,Z1231,Z1231⟩,⟨(R u106 Z2171 106),Z6512,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u124 Z3080 124)⟩,⟨⟨(R Z559 u76 76),Z4540,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1406,Z5606,Z1406,Z1406⟩,⟨(R u49 Z2491 49),Z6842,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3395⟩,⟨⟨(R Z906 u20 20),(R (R Z4808 u72 72) u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),(R (R Z5775 u100 100) u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u124 Z2665 124),Z7321,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R Z5183 u112 112),Z1142,Z1142⟩,⟨Z1963,Z6216,Z1963,Z1963⟩,Z2869⟩,⟨⟨(R Z323 u39 39),Z4363,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R Z5497 u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),Z6592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4602 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1446 124),Z5648,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2521 113),Z6927,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3464⟩,⟨⟨(R Z959 u20 20),(R (R Z4844 u72 72) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1580 93),Z5816,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2752,Z7493,Z2752,Z2752⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4122,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1169,Z5243,Z1169,Z1169⟩,⟨(R u103 Z2013 103),Z6288,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z366,(R Z4451 u112 112),Z366,Z366⟩,⟨Z1330,(R Z5527 u112 112),Z1330,Z1330⟩,⟨(R u109 Z2320 109),Z6696,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z712 80),(R Z4692 u107 107),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1483 29),(R Z5696 u107 107),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2557 113),Z7029,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3533⟩,⟨⟨(R u84 Z1020 84),(R Z4872 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1646 80),Z5980,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2780,Z7637,Z2780,Z2780⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4175,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1198,Z5284,Z1198,Z1198⟩,⟨Z2045,Z6451,Z2045,Z2045⟩,(R u106 Z2989 106)⟩,⟨⟨(R u12 Z471 12),Z4499,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1362,(R Z5575 u107 107),Z1362,Z1362⟩,⟨(R u109 Z2363 109),Z6773,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3327⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4720,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1500,Z5724,Z1500,Z1500⟩,⟨(R u113 Z2612 113),Z7110,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3581⟩,⟨⟨(R u84 Z1036 84),Z5100,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u106 Z1755 106),Z6057,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2817,Z7770,Z2817,Z2817⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5147,Z1116,Z1116⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6164,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u64 Z2849 64)⟩,⟨⟨Z291,Z4252,Z291,Z291⟩,⟨(R u84 Z1238 84),Z5453,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6528,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4550,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨Z1410,(R Z5615 u100 100),Z1410,Z1410⟩,⟨(R u49 Z2505 49),Z6858,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3434⟩,⟨⟨(R u84 Z922 84),(R Z4813 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1536 93),(R Z5784 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2705,Z7335,Z2705,Z2705⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4016 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,Z5189,Z1146,Z1146⟩,⟨Z1969,Z6244,Z1969,Z1969⟩,Z2882⟩,⟨⟨Z343,Z4368,Z343,Z343⟩,⟨Z1307,(R Z5502 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2304 45),Z6616,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4608,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5658 u112 112),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u49 Z2525 49),Z6972,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3489⟩,⟨⟨(R u84 Z969 84),(R (R Z4853 u72 72) u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1590 93),(R Z5858 u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2763,Z7523,Z2763,Z2763⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1177,Z5254,Z1177,Z1177⟩,⟨(R u103 Z2022 103),Z6404,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R Z375 u16 16),Z4464,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1343,(R Z5537 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z6719,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z745 u16 16),(R Z4696 u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1487 93),(R Z5701 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2577 49),Z7057,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3540⟩,⟨⟨(R u84 Z1024 84),(R (R Z4890 u72 72) u107 107),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2784,Z7646,Z2784,Z2784⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4187,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,(R Z5302 u107 107),Z1204,Z1204⟩,⟨Z2049,Z6464,Z2049,Z2049⟩,Z3016⟩,⟨⟨(R u106 Z495 106),Z4511,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1374,(R Z5580 u112 112),Z1374,Z1374⟩,⟨(R u45 Z2383 45),Z6819,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3337⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4757 u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u29 Z1504 29),(R Z5742 u107 107),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),Z7122,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3594⟩,⟨⟨(R u84 Z1040 84),Z5111,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u103 Z2821 103),Z7808,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3843⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26495 ok26495)
