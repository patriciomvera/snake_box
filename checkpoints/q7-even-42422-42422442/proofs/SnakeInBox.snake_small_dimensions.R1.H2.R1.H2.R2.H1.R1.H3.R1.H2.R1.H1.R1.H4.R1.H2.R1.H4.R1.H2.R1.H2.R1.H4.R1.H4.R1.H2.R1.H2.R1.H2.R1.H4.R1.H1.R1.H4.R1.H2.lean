import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s33268 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 132507057856689) (lf 6789068428839538032652) (lf 57349)) (node (lf 156136825651220) (lf 734173610343907344) (lf 936845488106897456) (lf 156136825651220)) (node (lf 516157) (lf 7084360451406527102992) (lf 516157) (lf 516157)) (node (lf 9002984002601856041108) (lf 8855446060660679245876) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 13355835527) (lf 135256306680024) (lf 134150351650836) (lf 13355835527)) (node (lf 3825606665) (lf 864780749256523806) (lf 3825606665) (lf 3825606665)) (node (lf 565315) (lf 7084360455804573614104) (lf 565315) (lf 565315)) (node (lf 778315) (lf 1107970729612066824) (lf 778315) (lf 778315))) (node (node (lf 10671497359) (lf 3375389) (lf 134151425392676) (lf 10671497359)) (node (lf 131403384971407) (lf 918833285130903604) (lf 131403384971407) (lf 131403384971407)) (node (lf 110514274869385) (lf 8264961087021922041886) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 891803996086911014) (lf 1990851) (lf 1990851))) (node (node (lf 954862087250813074) (lf 3178833) (lf 16375611508) (lf 954862087250813074)) (node (lf 93089501971846011145191444) (lf 963882483530252364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855843971214) (lf 8855401020266358947884) (lf 130855843971214) (lf 130855843971214)) (node (lf 110016382146554406048989228) (lf 118756383326216) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1204359) (lf 1675403390463279156) (lf 9396289548) (lf 1204359)) (node (lf 417827) (lf 918841536031588368) (lf 1098979472739041336) (lf 417827)) (node (lf 1400987) (lf 7822284257551779889168) (lf 1400987) (lf 1400987)) (node (lf 135804250415303) (lf 8265105215404137693238) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110511187435657) (lf 16510730430) (lf 9076590799171296296980) (lf 110511187435657)) (node (lf 26941055082509) (lf 1080953531370700830) (lf 26941055082509) (lf 26941055082509)) (node (lf 125907840344261) (lf 7822284261949826400280) (lf 125907840344261) (lf 125907840344261)) (node (lf 761933) (lf 828747553117241358) (lf 761933) (lf 761933))) (node (node (lf 44533509398543) (lf 3326247) (lf 114361021104176) (lf 44533509398543)) (node (lf 3288719377) (lf 918834384642531382) (lf 3288719377) (lf 3288719377)) (node (lf 8560262142083443769540) (lf 7896161313535881281566) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241445) (lf 891820488761327684) (lf 15638241445) (lf 15638241445))) (node (node (lf 118207768879251) (lf 3391835) (lf 8560118002699601379364) (lf 118207768879251)) (node (lf 9002857885867424645268) (lf 1080980471888609364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12396716473473078722576) (lf 8855256906177794457646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906676909) (lf 6494001586253917896712) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 4630618117) (lf 16443547829) (lf 1062926486464200716) (lf 4630618117)) (node (lf 1026915284114751620) (lf 810737553325326360) (lf 1098986069808808004) (lf 1026915284114751620)) (node (lf 4362592311) (lf 8855446040869469945872) (lf 4362592311) (lf 4362592311)) (node (lf 53332287348761) (lf 8855401031261475225664) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 3020038157) (lf 3449251) (lf 127553416003606) (lf 3020038157)) (node (lf 103915728511117) (lf 954857684640227372) (lf 103915728511117) (lf 103915728511117)) (node (lf 12027736550504384708614) (lf 8265105198911463276568) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 12987084341976450695248) (lf 792718756635082774) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 936828446616682632) (lf 3359035) (lf 108864805060676) (lf 936828446616682632)) (node (lf 97318524526737) (lf 918839882200670272) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162573) (lf 7379508371979579588652) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 1108013062084804712) (lf 6912794663) (lf 6912794663))) (node (node (lf 1253401) (lf 3211625) (lf 9076770951952484466724) (lf 1253401)) (node (lf 135802102669479) (lf 7822104113566684741648) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085524113) (lf 8265096203806836424750) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1006706695) (lf 16577781943) (lf 7305649321597894688782) (lf 1006706695)) (node (lf 3288653861) (lf 963877532842246168) (lf 1098992666878574672) (lf 3288653861)) (node (lf 1581121) (lf 7379472332187444281368) (lf 1581121) (lf 1581121)) (node (lf 14564384969) (lf 8855401042256591503444) (lf 14564384969) (lf 14564384969))) (node (node (lf 918828891447050372) (lf 3244303) (lf 8707745990788493377558) (lf 918828891447050372)) (node (lf 25841409253391) (lf 900827139535339566) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933166964745) (lf 7527055295275178770462) (lf 48933166964745) (lf 48933166964745)) (node (lf 843811) (lf 16375570548) (lf 843811) (lf 843811))) (node (node (lf 3556941843) (lf 3342661) (lf 129756331606096) (lf 3556941843)) (node (lf 3691421747) (lf 918844280247222339) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 7896071249239915102252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 7674512142180183867400) (lf 16175145189) (lf 16175145189))) (node (node (lf 119307280507017) (lf 3309941) (lf 891803994274971686) (lf 119307280507017)) (node (lf 35737953558553) (lf 7084324422609508073488) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327403610133) (lf 8265006135112823734324) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856716849) (lf 8560226073697495678984) (lf 62129856716849) (lf 62129856716849))))) (node (node (node (node (lf 90119) (lf 1085498367919390896) (lf 6124994649384040972300) (lf 90119)) (node (lf 1288063580368977934) (lf 783715955024183312) (lf 1062946277673500720) (lf 1288063580368977934)) (node (lf 516139) (lf 7896017190651223769104) (lf 516139) (lf 516139)) (node (lf 48934106587159) (lf 8265006136212335362102) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 7305658333200028598407) (lf 135255501242552) (lf 6789140490831622602772) (lf 7305658333200028598407)) (node (lf 1400875) (lf 900806791725080606) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 7896017195049270280216) (lf 1614019) (lf 1614019)) (node (lf 1810635) (lf 747682759690207244) (lf 1810635) (lf 1810635))) (node (node (lf 11745222795) (lf 3490077) (lf 101166210285606) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 963869282075697204) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502125705) (lf 7822284265248361283614) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315726437) (lf 828759098861748272) (lf 7315726437) (lf 7315726437))) (node (node (lf 1237015) (lf 3424597) (lf 7231871364596804927524) (lf 1237015)) (node (lf 99517816152213) (lf 1080976068271767587) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843418185) (lf 7379508373079091216430) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177963) (lf 134149546344456) (lf 16175177963) (lf 16175177963)))) (node (node (node (lf 1335435) (lf 2007283) (lf 7969732107153134878732) (lf 1335435)) (node (lf 1466531) (lf 963859940119330832) (lf 8707755023276515573828) (lf 1466531)) (node (lf 4362575917) (lf 7822320286348798918672) (lf 4362575917) (lf 4362575917)) (node (lf 135804116164759) (lf 7822320312737077985344) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 900803497552822404) (lf 70926084087873) (lf 7674737328758622568468) (lf 900803497552822404)) (node (lf 90671650296583557193433100) (lf 810742494416699427) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 125907840311429) (lf 7527172385566955733016) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 10403086356) (lf 14832804045) (lf 14832804045))) (node (node (lf 44533509398537) (lf 3506477) (lf 130853695766576) (lf 44533509398537)) (node (lf 62125695688721) (lf 963870381587324982) (lf 62125695688721) (lf 62125695688721)) (node (lf 8560262142083443769480) (lf 8855401012569777553438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 107760730464324) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834823) (lf 3318163) (lf 7305793448880598712356) (lf 100615582834823)) (node (lf 65424767508519) (lf 1080981569252753494) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432081) (lf 7896071250339426730030) (lf 14027432081) (lf 14027432081)) (node (lf 13503521126143666995246) (lf 7674593206973476683784) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 9463472261) (lf 1684411689229664310) (lf 96766553096206) (lf 9463472261)) (node (lf 3691372583) (lf 878301993096364056) (lf 936857582734803014) (lf 3691372583)) (node (lf 4228309023) (lf 6715326495137909162008) (lf 4228309023) (lf 4228309023)) (node (lf 48933972287513) (lf 8855355999663247949896) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 5167751181) (lf 3383707) (lf 135249997512726) (lf 5167751181)) (node (lf 130304812884133) (lf 1008913530458210348) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430036103) (lf 6641602572536254922782) (lf 14430036103) (lf 14430036103)) (node (lf 123709823844560) (lf 11006861348) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 936845489248239752) (lf 3350935) (lf 129755526299716) (lf 936845489248239752)) (node (lf 132503030849681) (lf 954868679756505152) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344827939109294114947084) (lf 8264952087519248678956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 7969624018563054534664) (lf 15638257831) (lf 15638257831))) (node (node (lf 31337759301641) (lf 3244397) (lf 9076843009546522525732) (lf 31337759301641)) (node (lf 135801968320663) (lf 6346391609265000529936) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 8855446057362144362542) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1543626759) (lf 16577650871) (lf 6493929535256949604372) (lf 1543626759)) (node (lf 3825606695) (lf 1080953530968047640) (lf 1098997064925085784) (lf 3825606695)) (node (lf 11806492703664705601584) (lf 8264916047727113371672) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709622493337) (lf 698139315229851656) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 25839664226311) (lf 3522833) (lf 972859991474765846) (lf 25839664226311)) (node (lf 91277957943850287122169870) (lf 963877534318641198) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535120437257) (lf 8855220868584682405918) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3260743) (lf 135254426697816) (lf 46732801155093)) (node (lf 16308936883) (lf 954873085252239432) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 7822320301741961707564) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 82472499068936) (lf 1925227) (lf 1925227))) (node (node (lf 119309428007049) (lf 3309943) (lf 972868787567788070) (lf 119309428007049)) (node (lf 3825639449) (lf 7895981161854204739600) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 7896107282434980642868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084186161) (lf 8707836055084459556872) (lf 70926084186161) (lf 70926084186161))))) (node (node (node (node (lf 548883) (lf 7986913395) (lf 101164465455116) (lf 548883)) (node (lf 105014031999119) (lf 864780748316999696) (lf 8707746009480191049784) (lf 105014031999119)) (node (lf 1548467) (lf 7379517363785671557136) (lf 1548467) (lf 1548467)) (node (lf 65426780905495) (lf 8265042165009354391606) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 4899086345) (lf 16443613405) (lf 9076536755975767752724) (lf 4899086345)) (node (lf 15772000427) (lf 954852741804097566) (lf 15772000427) (lf 15772000427)) (node (lf 1613893) (lf 7379517368183718068248) (lf 1613893) (lf 1613893)) (node (lf 1663131) (lf 891797947766325260) (lf 1663131) (lf 1663131))) (node (node (lf 11745353871) (lf 3440927) (lf 127554489745446) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 1008913530995081268) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455598217) (lf 7527172388865490616350) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 972874286937866288) (lf 7852630117) (lf 7852630117))) (node (node (lf 47830836387863) (lf 3408215) (lf 747687706687225892) (lf 47830836387863)) (node (lf 134702591025301) (lf 963886879429279828) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843418129) (lf 8264952088618760306734) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906726061) (lf 6493992579054663139336) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 7158066364012550996100) (lf 16443662517) (lf 7969786150348663422988) (lf 7158066364012550996100)) (node (lf 29140078338053) (lf 1008913528579162128) (lf 8707800059272789360708) (lf 29140078338053)) (node (lf 499757) (lf 7822338300747308433424) (lf 499757) (lf 499757)) (node (lf 1108004270019068054) (lf 7822338327135587500096) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1006739467) (lf 3219847) (lf 8707908119275567382548) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 819749694678155308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412670170696942895236) (lf 8855337958876459368472) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338079) (lf 792718756500865044) (lf 6510338079) (lf 6510338079))) (node (node (lf 79724190736521) (lf 3195187) (lf 107764488110136) (lf 79724190736521)) (node (lf 35737416605713) (lf 1008913531129298998) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 7084333445201925619756) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 108860242092102) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615985488007) (lf 3473761) (lf 8781532974780047196196) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 1080987063388209219) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16175079633) (lf 7822320302841473335342) (lf 16175079633) (lf 16175079633)) (node (lf 132507192090799) (lf 6789194527430081380360) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 10000375941) (lf 13798700558169410289718) (lf 127552879132686) (lf 10000375941)) (node (lf 100617059360903) (lf 900809545872900120) (lf 1062958372301406278) (lf 100617059360903)) (node (lf 12953575583) (lf 7822131139562495524888) (lf 12953575583) (lf 12953575583)) (node (lf 12691792317210438467608) (lf 8265105225299742343240) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 95117487743109) (lf 3260681) (lf 8781388851895389683734) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 810743593928343587) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535120453701) (lf 7822194193255813709854) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101264080) (lf 13154607172) (lf 15101264080) (lf 15101264080))) (node (node (lf 10109185075051545919507) (lf 3506497) (lf 114362497499206) (lf 10109185075051545919507)) (node (lf 132504104607889) (lf 963877535526600768) (lf 132504104607889) (lf 132504104607889)) (node (lf 130306155323589) (lf 7527091331768779194412) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577781959) (lf 78074452492296) (lf 16577781959) (lf 16577781959))) (node (node (lf 48929945329673) (lf 3162479) (lf 7674638259462424887334) (lf 48929945329673)) (node (lf 9076626847213796245654) (lf 7526983229984559317008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916691) (lf 7822239241346715402292) (lf 14295916691) (lf 14295916691)) (node (lf 70926084202605) (lf 8707745983091911983112) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 4764917767) (lf 16577896633) (lf 96766955749396) (lf 4764917767)) (node (lf 7046897703) (lf 878296495940796446) (lf 7046897703) (lf 7046897703)) (node (lf 106115557171377) (lf 7084333434206809341976) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101272265) (lf 747682759421771784) (lf 15101272265) (lf 15101272265))) (node (node (lf 9961376916589078724614) (lf 3277077) (lf 101166076067876) (lf 9961376916589078724614)) (node (lf 105015240155303) (lf 1080959579020197934) (lf 105015240155303) (lf 105015240155303)) (node (lf 57730333810761) (lf 7822230222052832739358) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131))) (node (node (lf 83418980840614172431630340) (lf 3408201) (lf 134155988795496) (lf 83418980840614172431630340)) (node (lf 1482805) (lf 1008916280780783688) (lf 1482805) (lf 1482805)) (node (lf 14027382927) (lf 7822338316140471222316) (lf 14027382927) (lf 14027382927)) (node (lf 15906726059) (lf 8559964864919107715080) (lf 15906726059) (lf 15906726059))) (node (node (lf 7969822186296669536392) (lf 3219847) (lf 7305739412282139934768) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 7084333429808762830864) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470319301) (lf 7896125296833490157620) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129454063665) (lf 8707908112678497615880) (lf 62129454063665) (lf 62129454063665))))) (node (node (node (node (lf 1204357) (lf 16577880243) (lf 127552744914956) (lf 1204357)) (node (lf 104464276209806) (lf 900799095143686160) (lf 8707800052675719594040) (lf 104464276209806)) (node (lf 1564843) (lf 8264961079325340647440) (lf 1564843) (lf 1564843)) (node (lf 103367511432038939215052822) (lf 8855355989767643299894) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 110511187370119) (lf 16376365244) (lf 7305703368091958116372) (lf 110511187370119)) (node (lf 1417261) (lf 963877533244899358) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 8264961083723387158552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 10403037198) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175854093) (lf 3309861) (lf 11141120038) (lf 26939175854093)) (node (lf 35737416622125) (lf 864791194952532022) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668971721) (lf 7822338308443889827870) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 936849887965347896) (lf 6778560549) (lf 6778560549))) (node (node (lf 84023517546404981246148614) (lf 3277145) (lf 792723702961012772) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 1008922871206674499) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 7527091332868290822190) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 7969732104954111623176) (lf 16175177933) (lf 16175177933)))) (node (node (node (lf 2483101701) (lf 16443547861) (lf 8707745985290935238668) (lf 2483101701)) (node (lf 125906229502117) (lf 711652308504789016) (lf 9002983993249698086980) (lf 125906229502117)) (node (lf 12685058221) (lf 7896161305839299887120) (lf 12685058221) (lf 12685058221)) (node (lf 53332287348821) (lf 7896161332227578953792) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 7453250302387237781643) (lf 3293443) (lf 101165136543766) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 900814488306475052) (lf 130303739125901) (lf 130303739125901)) (node (lf 12027736550504451858498) (lf 8855355973274968883224) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 70925010280529) (lf 10403102742) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 97316510998665) (lf 3506485) (lf 127555697705016) (lf 97316510998665)) (node (lf 7583834161) (lf 900825489529700416) (lf 7583834161) (lf 7583834161)) (node (lf 59928820162635) (lf 8264925065921484406828) (lf 59928820162635) (lf 59928820162635)) (node (lf 7986864231) (lf 1071975468972752984) (lf 7986864231) (lf 7986864231))) (node (node (lf 7896026205551489900690) (lf 3195235) (lf 8560181053094384680996) (lf 7896026205551489900690)) (node (lf 101717107957927) (lf 6641512492847125954576) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 7896125293534955274286) (lf 114912724066449) (lf 114912724066449)) (node (lf 1974511) (lf 792708309798223880) (lf 1974511) (lf 1974511)))) (node (node (node (lf 13221666949) (lf 2023655) (lf 6125057700878335901710) (lf 13221666949)) (node (lf 1035927981531652258) (lf 954852741401444376) (lf 8707836094666878156880) (lf 1035927981531652258)) (node (lf 1564855) (lf 6420241640352802766872) (lf 1564855) (lf 1564855)) (node (lf 14564384981) (lf 8855392030659290234956) (lf 14564384981) (lf 14564384981))) (node (node (lf 774698310208405636) (lf 3244301) (lf 7305739397988488773654) (lf 774698310208405636)) (node (lf 1433647) (lf 864786796906020910) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 6641611579735509680158) (lf 48933703852103) (lf 48933703852103)) (node (lf 827459) (lf 15570526312) (lf 827459) (lf 827459))) (node (node (lf 12013723795) (lf 3195205) (lf 134153707094086) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 1008913531800387648) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121509793800333) (lf 8855256905078282829868) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584161865) (lf 6493920521460625080328) (lf 7584161865) (lf 7584161865))) (node (node (lf 10330573028832560971784) (lf 3482023) (lf 8560118003799113007142) (lf 10330573028832560971784)) (node (lf 35737953558581) (lf 8855148803294062952464) (lf 35737953558581) (lf 35737953558581)) (node (lf 1744981) (lf 7379562419573154644020) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 8560181037701221892104) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11208302727) (lf 16443580633) (lf 114359142055956) (lf 11208302727)) (node (lf 7046832165) (lf 810734798842003486) (lf 7046832165) (lf 7046832165)) (node (lf 106115624304816) (lf 7895990173451506008088) (lf 106115624304816) (lf 106115624304816)) (node (lf 778333) (lf 972862740790706184) (lf 778333) (lf 778333))) (node (node (lf 96216999387275) (lf 3293463) (lf 118758262374436) (lf 96216999387275)) (node (lf 131404458762415) (lf 864790088998453300) (lf 131404458762415) (lf 131404458762415)) (node (lf 99135754527527676485877828) (lf 7084369466302363254814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892515) (lf 90170356400164) (lf 1892515) (lf 1892515))) (node (node (lf 117108257235077) (lf 3391821) (lf 15838740588) (lf 117108257235077)) (node (lf 31339638464533) (lf 954875276826345507) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 7896161321232462676012) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 101164197019656) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 94568939282476) (lf 8707746005082144538672) (lf 1269907)) (node (lf 12953526453) (lf 7895990169053459496976) (lf 12953526453) (lf 12953526453)) (node (lf 134704470204565) (lf 8265096207105371308084) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 1098953084459974664) (lf 132507192107185) (lf 132507192107185)))))) (node (node (node (node (node (lf 90117) (lf 132507057660081) (lf 666609719254876172) (lf 90117)) (node (lf 156136825651212) (lf 711647910458277904) (lf 8560262124484747264048) (lf 156136825651212)) (node (lf 499755) (lf 7379508356586416799760) (lf 499755) (lf 499755)) (node (lf 9003002017000365523092) (lf 7379562420672666271798) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 11208417415) (lf 135256306679992) (lf 135249863294996) (lf 11208417415)) (node (lf 7046897713) (lf 864777994370547742) (lf 7046897713) (lf 7046897713)) (node (lf 581699) (lf 7379508360984463310872) (lf 581699) (lf 581699)) (node (lf 1007699) (lf 10403020812) (lf 1007699) (lf 1007699))) (node (node (lf 11745239183) (lf 3391773) (lf 135250937036836) (lf 11745239183)) (node (lf 105015105872015) (lf 954862087988478004) (lf 105015105872015) (lf 105015105872015)) (node (lf 128107132035271) (lf 8855256897381701435422) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990819) (lf 972868789379727398) (lf 1990819) (lf 1990819))) (node (node (lf 7822230218758660702340) (lf 3211601) (lf 16509829238) (lf 7822230218758660702340)) (node (lf 93091568025198314593337364) (lf 1008918477656555596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855441318030) (lf 8855446056262632734764) (lf 130855441318030) (lf 130855441318030)) (node (lf 13429734148749316948012) (lf 127552476479496) (lf 13429734148749316948012) (lf 13429734148749316948012)))) (node (node (node (lf 1335431) (lf 1675403390463148084) (lf 6125057699778824273932) (lf 1335431)) (node (lf 1351843) (lf 954852740864573456) (lf 7674737355146901635140) (lf 1351843)) (node (lf 855787295240175770) (lf 7896071233846752313360) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441649815) (lf 8855401025763917086774) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 684626317392527492) (lf 2015422) (lf 7231952420594004721684) (lf 684626317392527492)) (node (lf 59926672416805) (lf 1080950779504255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 7896071238244798824472) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 882790748645785614) (lf 15101305045) (lf 15101305045))) (node (node (lf 26939175837705) (lf 3375405) (lf 118759067680816) (lf 26939175837705)) (node (lf 7583703087) (lf 954863182198366262) (lf 7583703087) (lf 7583703087)) (node (lf 7969930299079227113608) (lf 8265096195010743402526) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443613413) (lf 972885282054144068) (lf 16443613413) (lf 16443613413))) (node (node (lf 87421443301511) (lf 3473755) (lf 8707691955289546227748) (lf 87421443301511)) (node (lf 1499191) (lf 1008923975214694486) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 7379562416274619760686) (lf 14027432137) (lf 14027432137)) (node (lf 15906480301) (lf 6789149491433807593480) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 2483200005) (lf 16443416757) (lf 82472901722126) (lf 2483200005)) (node (lf 1026919682161262724) (lf 810731500307120152) (lf 7969930297422576746566) (lf 1026919682161262724)) (node (lf 4362592303) (lf 6346391613663047041048) (lf 4362592303) (lf 4362592303)) (node (lf 48934106505241) (lf 8855446067257749012544) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 5167521805) (lf 3482023) (lf 129752439291926) (lf 5167521805)) (node (lf 130304812916909) (lf 963864884029186092) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430052551) (lf 8855401009271242670104) (lf 14430052551) (lf 14430052551)) (node (lf 12987084341976450662480) (lf 1044920335768289302) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 7674638247921714299016) (lf 3391803) (lf 114362363281476) (lf 7674638247921714299016)) (node (lf 132503030849709) (lf 918841539252813888) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928551661581) (lf 7527082324569524437036) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 1108016360619688046) (lf 16040927463) (lf 16040927463))) (node (node (lf 13745439023113) (lf 3228009) (lf 972867688056160292) (lf 13745439023113)) (node (lf 135802102669463) (lf 7895891089861657165840) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178546321) (lf 8855392014166615818286) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943791) (lf 8560117987306438590472) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1543577607) (lf 16577650871) (lf 8560027918612425900046) (lf 1543577607)) (node (lf 3825524773) (lf 1008895936929988632) (lf 8707908156658962727000) (lf 3825524773)) (node (lf 70922862534705) (lf 7527046284777389129752) (lf 70922862534705) (lf 70922862534705)) (node (lf 119311441666201) (lf 8855446078252865290324) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 918828891648401540) (lf 3408145) (lf 8560226081394077073430) (lf 918828891648401540)) (node (lf 61026049777679) (lf 918829992434565166) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259986953) (lf 7822203200455068467230) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 16510050422) (lf 942187) (lf 942187))) (node (node (lf 5704425491) (lf 3162439) (lf 135253889826896) (lf 5704425491)) (node (lf 92487031301390908245950482) (lf 918844288233209928) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 8265006130714777223212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638241481) (lf 7969660047360073564168) (lf 15638241481) (lf 15638241481))) (node (node (lf 119309428007063) (lf 3211639) (lf 7969930279830390702118) (lf 119309428007063)) (node (lf 3825655833) (lf 7379472327789397770256) (lf 3825655833) (lf 3825655833)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186217) (lf 8707800026287440527368) (lf 70926084186217) (lf 70926084186217))))) (node (node (node (node (lf 548871) (lf 1085498367650955440) (lf 90169349013516) (lf 548871)) (node (lf 1288081174635470870) (lf 810737552788455440) (lf 7674728341350577111096) (lf 1288081174635470870)) (node (lf 1007679) (lf 8264952072126085890064) (lf 1007679) (lf 1007679)) (node (lf 65426915254343) (lf 8855301946572114755638) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 1122313) (lf 134155989614776) (lf 7969732111551181389844) (lf 1122313)) (node (lf 3154485291) (lf 900827138461597726) (lf 3154485291) (lf 3154485291)) (node (lf 1630403) (lf 8264952076524132401176) (lf 1630403) (lf 1630403)) (node (lf 1810587) (lf 792718755963994124) (lf 1810587) (lf 1810587))) (node (node (lf 96217938911367) (lf 3522845) (lf 107763280150566) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 963877534721294388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147913) (lf 7896071241543333707806) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 828759096714264624) (lf 7852597349) (lf 7852597349))) (node (node (lf 17044108140563) (lf 3473749) (lf 7969741127546529169444) (lf 17044108140563)) (node (lf 103916265447589) (lf 1080976071694614604) (lf 103916265447589) (lf 103916265447589)) (node (lf 44535388905489) (lf 7527082325669036064814) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 135249057988616) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 1597579) (lf 16443662549) (lf 8560027917512914272268) (lf 1597579)) (node (lf 1351717) (lf 963849490866397200) (lf 891820486949388356) (lf 1351717)) (node (lf 532541) (lf 7896107262643771342864) (lf 532541) (lf 532541)) (node (lf 135804116066455) (lf 7896107289032050409536) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 900803498022609030) (lf 211114890362944) (lf 8560181044298291658772) (lf 900803498022609030)) (node (lf 90673421238059478307651620) (lf 810742501865848876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 7822320290746845429784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810645) (lf 9933119508) (lf 1810645) (lf 1810645))) (node (node (lf 10035389090457605750796) (lf 3359023) (lf 134152230699056) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 963877534855512118) (lf 4362477613) (lf 4362477613)) (node (lf 8560262142083443753096) (lf 8855446048566051340318) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 972886381565771846) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879239) (lf 3375457) (lf 7969876235535350530084) (lf 118207768879239)) (node (lf 65424767508503) (lf 1080981565829988419) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101206729) (lf 8265006131814288850990) (lf 15101206729) (lf 15101206729)) (node (lf 1648378493627318318) (lf 7969741112153366380552) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 10000343173) (lf 1684411689229533238) (lf 101164599672846) (lf 10000343173)) (node (lf 30239724199943) (lf 864780748853870616) (lf 8707836089169320017990) (lf 30239724199943)) (node (lf 4228243487) (lf 7084261376612771282968) (lf 4228243487) (lf 4228243487)) (node (lf 53332287234073) (lf 7896161336625625464904) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 81000834017446539126980612) (lf 3178761) (lf 10067378198) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1080958479508570156) (lf 130303739076749) (lf 130303739076749)) (node (lf 15503777927) (lf 6715389548831227346974) (lf 15503777927) (lf 15503777927)) (node (lf 123709823844560) (lf 11141341222) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 1204243) (lf 3375425) (lf 134153572876356) (lf 1204243)) (node (lf 106114751766673) (lf 954870336271843392) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082885) (lf 8855247897879028072492) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577847527) (lf 8559919828922833928200) (lf 16577847527) (lf 16577847527))) (node (node (lf 48929945346057) (lf 3260781) (lf 1044925282094219300) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 6420178585559972954128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 7084369478396991160372) (lf 5839167571) (lf 5839167571)) (node (lf 1958063) (lf 7674728314962298044424) (lf 1958063) (lf 1958063)))) (node (node (node (lf 2617368583) (lf 135805189939383) (lf 7674521155976508391444) (lf 2617368583)) (node (lf 3288653833) (lf 1080947480969371672) (lf 1099008060041363564) (lf 3288653833)) (node (lf 11806492703664705568816) (lf 8855211858086892765208) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 14564368585) (lf 698140414741495816) (lf 14564368585) (lf 14564368585))) (node (node (lf 25840603766799) (lf 3358995) (lf 8707908120375079010326) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 1008901984982138926) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57730333745221) (lf 7084360459103108497438) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925349) (lf 792723704772952100) (lf 1925349) (lf 1925349))) (node (node (lf 3556941829) (lf 3293511) (lf 14496563288) (lf 3556941829)) (node (lf 12282388627) (lf 963880277192015939) (lf 12282388627) (lf 12282388627)) (node (lf 14027415751) (lf 7896107278036934131756) (lf 14027415751) (lf 14027415751)) (node (lf 7449976939) (lf 7231799291609604079624) (lf 7449976939) (lf 7449976939))) (node (node (lf 828746454143238280) (lf 3342711) (lf 8707908129171172032550) (lf 828746454143238280)) (node (lf 4362543129) (lf 8264916043329066860560) (lf 4362543129) (lf 4362543129)) (node (lf 102762974726246480931749908) (lf 8265042163909842763828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129722499121) (lf 8781623031379431981064) (lf 62129722499121) (lf 62129722499121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896691) (lf 107761535320076) (lf 77978150488493595035746308)) (node (lf 855771350710796430) (lf 864770297789153296) (lf 882806690624864312) (lf 855771350710796430)) (node (lf 1548459) (lf 7527091316375616405520) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215151174) (lf 8855337975369133785142) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 4899151881) (lf 16443613373) (lf 6494001592850987663380) (lf 4899151881)) (node (lf 11745452171) (lf 954849988058832926) (lf 11745452171) (lf 11745452171)) (node (lf 46734412161093) (lf 7527091320773662916632) (lf 46734412161093) (lf 46734412161093)) (node (lf 120960373571738) (lf 936833944040112140) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 6420178585566483398790) (lf 3473695) (lf 130853024677926) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 1080962877555081268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 7822320294045380313118) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1044931880975925296) (lf 7315693637) (lf 7315693637))) (node (node (lf 47832447000599) (lf 3424599) (lf 6789194542823244169252) (lf 47832447000599)) (node (lf 103915996881045) (lf 963886874261880899) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 8855247898978539700270) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177957) (lf 6789140484234552836104) (lf 16175177957) (lf 16175177957)))) (node (node (node (lf 1089541) (lf 2007269) (lf 828739305840508940) (lf 1089541)) (node (lf 55528894341157) (lf 1080953530431176720) (lf 936856483223175236) (lf 55528894341157)) (node (lf 12953559221) (lf 7896125277042280857616) (lf 12953559221) (lf 12953559221)) (node (lf 1108004270018969750) (lf 7896125303430559924288) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 5033287691) (lf 3227907) (lf 90170020102166) (lf 5033287691)) (node (lf 97318390292645) (lf 864785697394393132) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172895966150788) (lf 7822338305145354944536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376054815) (lf 828747553519894548) (lf 6376054815) (lf 6376054815))) (node (node (lf 97316511015049) (lf 3375413) (lf 108863999754296) (lf 97316511015049)) (node (lf 62126769446957) (lf 1080963977066709046) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925323) (lf 7379481350381815316524) (lf 1925323) (lf 1925323)) (node (lf 7986815079) (lf 1044949473161969744) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782210711) (lf 3490145) (lf 9076680879959936892964) (lf 118209782210711)) (node (lf 93696104730989123407855638) (lf 1080987068958376032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101206673) (lf 7896107279136445759534) (lf 15101206673) (lf 15101206673)) (node (lf 16175194343) (lf 7674638242969750470664) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11074117765) (lf 2023667) (lf 129751902421006) (lf 11074117765)) (node (lf 127005875364007) (lf 900803493190197272) (lf 1071965571556163654) (lf 127005875364007)) (node (lf 1581247) (lf 7895918115857467949080) (lf 1581247) (lf 1581247)) (node (lf 12691792317210304249880) (lf 8855401035659521736776) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 112709673787525) (lf 3326217) (lf 6789149499130388987926) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 878300895061114926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166964805) (lf 7895981169550786134046) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 13288824902) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 3522881) (lf 118760544075846) (lf 10134659219)) (node (lf 864788446912544912) (lf 1008911876090232867) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724033677) (lf 7822239236948668891180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781927) (lf 81372987424776) (lf 16577781927) (lf 16577781927))) (node (node (lf 48932092846101) (lf 3244399) (lf 7969786164642314584102) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 7822131135164449013776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 7896026217641687826484) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 882780302345797640) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4765048839) (lf 16577798361) (lf 101165002326036) (lf 4765048839)) (node (lf 7046750217) (lf 783715955963707422) (lf 7046750217) (lf 7046750217)) (node (lf 869299194305118384) (lf 7379481339386699038744) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101272217) (lf 828747552714588168) (lf 15101272217) (lf 15101272217))) (node (node (lf 9961448974183116652550) (lf 3162391) (lf 107763145932836) (lf 9961448974183116652550)) (node (lf 97318524477583) (lf 819754099167117364) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933703852041) (lf 7896017198347805163550) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925351) (lf 972867689868099620) (lf 1925351) (lf 1925351))) (node (node (lf 99516071190675) (lf 3424585) (lf 135255500439656) (lf 99516071190675)) (node (lf 31339638579221) (lf 1080973872671359048) (lf 31339638579221) (lf 31339638579221)) (node (lf 16040730767) (lf 7896125292435443646508) (lf 16040730767) (lf 16040730767)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850667656) (lf 3416479) (lf 8560118009296671146032) (lf 972878684850667656)) (node (lf 12953526455) (lf 7379481334988652527632) (lf 12953526455) (lf 12953526455)) (node (lf 134704738771141) (lf 8265060178308352278580) (lf 134704738771141) (lf 134704738771141)) (node (lf 111225898279995991998988336) (lf 1044909888931430408) (lf 111225898279995991998988336) (lf 111225898279995991998988336))))) (node (node (node (node (lf 1335429) (lf 1108019665060905138) (lf 129751768203276) (lf 1335429)) (node (lf 1335331) (lf 900827137522073616) (lf 936849886153408568) (lf 1335331)) (node (lf 1564827) (lf 8855256889685120040976) (lf 1564827) (lf 1564827)) (node (lf 103367511432038389123694614) (lf 7896161326730020814902) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 84122371432581) (lf 15839494332) (lf 7969786154746709934100) (lf 84122371432581)) (node (lf 26941055131685) (lf 1008895937332641822) (lf 26941055131685) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 8855256894083166552088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 794717) (lf 738675560569667598) (lf 794717) (lf 794717))) (node (node (lf 44531361898509) (lf 3326245) (lf 101166881374256) (lf 44531361898509)) (node (lf 26941189365777) (lf 864791188510081078) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311039013001) (lf 7896125284738862252062) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906709733) (lf 972878684984377400) (lf 15906709733) (lf 15906709733))) (node (node (lf 84023517546408279781031942) (lf 3293529) (lf 7231952429390097743908) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 1008922877850550356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396716473473078755400) (lf 7822239238048180518958) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175177901) (lf 8560027915313891016712) (lf 16175177901) (lf 16175177901)))) (node (node (node (lf 4630585349) (lf 16443547829) (lf 7969885229540465754124) (lf 4630585349)) (node (lf 125906229436549) (lf 878288798956634136) (lf 972885280242204740) (lf 125906229436549)) (node (lf 1548469) (lf 8855391997673941401616) (lf 1548469) (lf 1548469)) (node (lf 48934106603593) (lf 8265096213702441074752) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1155085) (lf 3318163) (lf 107762206408726) (lf 1155085)) (node (lf 103915728511141) (lf 918828892922937388) (lf 103915728511141) (lf 103915728511141)) (node (lf 12027664485213765386246) (lf 7896161310237346398232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 106390194929471084095537232) (lf 10067337238) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 114908697043081) (lf 3359031) (lf 134152767569976) (lf 114908697043081)) (node (lf 7583703057) (lf 900825483422752832) (lf 7583703057) (lf 7583703057)) (node (lf 42336231399437) (lf 8855220876281263800364) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 118757658722392) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026202252887867526) (lf 3260771) (lf 891802894763343908) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 7084234350616960499728) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 8265060175009817395246) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 7231952413996934955016) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221798021) (lf 2023639) (lf 6493992582353198022670) (lf 13221798021)) (node (lf 1035923583015338118) (lf 954846689523949592) (lf 972891877311971408) (lf 1035923583015338118)) (node (lf 12819226783) (lf 6641602569237720039448) (lf 12819226783) (lf 12819226783)) (node (lf 119311441764505) (lf 8265105227498765598796) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 918813498284261508) (lf 3293453) (lf 7674674279463350894614) (lf 918813498284261508)) (node (lf 26941189316623) (lf 864786790463569966) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874311) (lf 6715398556030482104350) (lf 57729796874311) (lf 57729796874311)) (node (lf 827427) (lf 15838961772) (lf 827427) (lf 827427))) (node (node (lf 14161207443) (lf 3227973) (lf 135253218738246) (lf 14161207443)) (node (lf 1080969475564880016) (lf 1080969474624847936) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 130305886822541) (lf 7379562415175108132908) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282160193960349040712) (lf 6789068426640514777096) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 84122774184073) (lf 3195253) (lf 828753599491670054) (lf 84122774184073)) (node (lf 3825655861) (lf 6420241635954756255760) (lf 3825655861) (lf 3825655861)) (node (lf 48933972369429) (lf 7527136372163099492404) (lf 48933972369429) (lf 48933972369429)) (node (lf 62129856913457) (lf 8707754990291166740488) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 13355786375) (lf 16443580601) (lf 118757188632596) (lf 13355786375)) (node (lf 3825508361) (lf 878300893987373086) (lf 3825508361) (lf 3825508361)) (node (lf 106115624272048) (lf 8264925054926368129048) (lf 106115624272048) (lf 106115624272048)) (node (lf 761939) (lf 1044920334828765192) (lf 761939) (lf 761939))) (node (node (lf 9731956875) (lf 3326231) (lf 127554355527716) (lf 9731956875)) (node (lf 131403519221903) (lf 878307492533633076) (lf 131403519221903) (lf 131403519221903)) (node (lf 99135164195684672269221896) (lf 7379517371482252951582) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990891) (lf 792724804284579878) (lf 1990891) (lf 1990891))) (node (node (lf 117110136316053) (lf 3440973) (lf 135255903092846) (lf 117110136316053)) (node (lf 64325255864357) (lf 954875276826345539) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855844004038) (lf 8265096202707324796972) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129722712141) (lf 107761266884616) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1269899) (lf 734170311808974864) (lf 882802292578353200) (lf 1269899)) (node (lf 12416622745) (lf 8264925050528321617936) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 8855392017465150701620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 78074720927756) (lf 132507192074449) (lf 132507192074449)))))) (node (node (node (node (node (lf 155653) (lf 132506789224625) (lf 82472767504396) (lf 155653)) (node (lf 1279072875734794252) (lf 878288798419763216) (lf 8707836077074692112432) (lf 1279072875734794252)) (node (lf 1007677) (lf 7527082309176361648144) (lf 1007677) (lf 1007677)) (node (lf 9003002018649834291348) (lf 7527136373262611120182) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 13355901063) (lf 135256306548920) (lf 9933160468) (lf 13355901063)) (node (lf 7046832137) (lf 878307491057238046) (lf 7046832137) (lf 7046832137)) (node (lf 614467) (lf 7527082313574408159256) (lf 614467) (lf 614467)) (node (lf 12765696389844770111562) (lf 9396248588) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 96217938911371) (lf 3440925) (lf 11006902308) (lf 96217938911371)) (node (lf 131404458746023) (lf 954862082686738484) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455614601) (lf 7379562407478526738462) (lf 114912455614601) (lf 114912455614601)) (node (lf 8929278100447367282850) (lf 1044926383417786406) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 954862087049461892) (lf 3244369) (lf 6494001601647080685604) (lf 954862087049461892)) (node (lf 101716973740197) (lf 1008918473160097859) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 6715425586424339398702) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 129751499767816) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1597575) (lf 13724904574675183108148) (lf 6789140486433576091660) (lf 1597575)) (node (lf 1368227) (lf 954842291477438480) (lf 7969885260326791331908) (lf 1368227)) (node (lf 1548349) (lf 8855301925681393827856) (lf 1548349) (lf 1548349)) (node (lf 135804250415255) (lf 8855446061760190873654) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 7379382255801213173892) (lf 1949886) (lf 7674674278363839266836) (lf 7379382255801213173892)) (node (lf 59926672416781) (lf 1080971123556745246) (lf 59926672416781) (lf 59926672416781)) (node (lf 125908377247941) (lf 8265006119719660945432) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 1044920335231418382) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361882121) (lf 3391789) (lf 127555160834096) (lf 44531361882121)) (node (lf 35737416622097) (lf 954870335600754742) (lf 35737416622097) (lf 35737416622097)) (node (lf 8560226109437932765320) (lf 8855392005370522796062) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933))) (node (node (lf 100615985504407) (lf 3490139) (lf 9002839860469435924516) (lf 100615985504407)) (node (lf 31339772796951) (lf 1008923970718318659) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 7527136368864564609070) (lf 15101206733) (lf 15101206733)) (node (lf 8855504637150434525356) (lf 7231871349203642138632) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 4630683653) (lf 2023543) (lf 90169483231246) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 878300893584719896) (lf 8560226107782356140102) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 6420178589958019465240) (lf 4362592287) (lf 4362592287)) (node (lf 53332287332425) (lf 7822338331533634011208) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 42334217707533) (lf 3514795) (lf 130851950936086) (lf 42334217707533)) (node (lf 130304007577741) (lf 1008900885470511148) (lf 130304007577741) (lf 130304007577741)) (node (lf 127008023060679) (lf 8855446045267516456984) (lf 127008023060679) (lf 127008023060679)) (node (lf 12987084341976316444752) (lf 1071941933532561430) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 936845489248256140) (lf 3473723) (lf 118760409858116) (lf 936845489248256140)) (node (lf 106114751783057) (lf 954868679756480547) (lf 106114751783057) (lf 106114751783057)) (node (lf 100344827939109294114947140) (lf 7822230229749414133804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 76974940848136) (lf 16577798375) (lf 16577798375))) (node (node (lf 31337759301653) (lf 3309929) (lf 8707908128071660404772) (lf 31337759301653)) (node (lf 135801968418967) (lf 8264825971336519286800) (lf 135801968418967) (lf 135801968418967)) (node (lf 132506252353681) (lf 8265105211006091182126) (lf 132506252353681) (lf 132506252353681)) (node (lf 1958119) (lf 8707691939896383438856) (lf 1958119) (lf 1958119)))) (node (node (node (lf 2617319431) (lf 16577880279) (lf 82473304375316) (lf 2617319431)) (node (lf 2617548809) (lf 1008889885857701912) (lf 8781695132953935151192) (lf 2617548809)) (node (lf 11806208975238779568176) (lf 7822194189957278826520) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14564384921) (lf 8855446079352376918102) (lf 14564384921) (lf 14564384921))) (node (node (lf 1171471) (lf 3440913) (lf 8707800033984021921814) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 954858784151855150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933703852101) (lf 7895990176750040891422) (lf 48933703852101) (lf 48933703852101)) (node (lf 942147) (lf 1269888) (lf 942147) (lf 942147))) (node (node (lf 3556974613) (lf 3211591) (lf 13959692368) (lf 3556974613)) (node (lf 12282405043) (lf 954873083104755784) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 8855301941074556616748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 8559955857719852957704) (lf 16175145161) (lf 16175145161))) (node (node (lf 101715094446217) (lf 3252619) (lf 936839990548758566) (lf 101715094446217)) (node (lf 4362543157) (lf 7527046280379342618640) (lf 4362543157) (lf 4362543157)) (node (lf 102762974726248130400632900) (lf 7527172400960118521908) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695761) (lf 936823497874341896) (lf 62129722695761) (lf 62129722695761))))) (node (node (node (node (lf 155659) (lf 1085497268139327664) (lf 91268860657676) (lf 155659)) (node (lf 1288081174635470862) (lf 819744752043212816) (lf 7969876246530466807864) (lf 1288081174635470862)) (node (lf 11585104751533025017898) (lf 8855247882485865283600) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 48934106488855) (lf 7527172402059630149686) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 1677860873) (lf 1007731) (lf 8707601874500905631764) (lf 1677860873)) (node (lf 11745468587) (lf 918823944785068062) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 8855247886883911794712) (lf 1663171) (lf 1663171)) (node (lf 1728715) (lf 828747552983023628) (lf 1728715) (lf 1728715))) (node (node (lf 10671480967) (lf 3359007) (lf 114360350015526) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 1008905283517022260) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311039013061) (lf 8265006123018195828766) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258181) (lf 882802294390292528) (lf 7047258181) (lf 7047258181))) (node (node (lf 47830433718291) (lf 3539285) (lf 8560036937906308562980) (lf 47830433718291)) (node (lf 101716973625493) (lf 1080976068271767619) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 7822230230848925761582) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 9127854088) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 1335443) (lf 16443662517) (lf 8707601870102859120652) (lf 1335443)) (node (lf 3557138469) (lf 963877532305375248) (lf 7969930296323065118788) (lf 3557138469)) (node (lf 4094074925) (lf 8265042144118633463824) (lf 4094074925) (lf 4094074925)) (node (lf 1108004270019068102) (lf 8265042170506912530496) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 900803498022609028) (lf 3162371) (lf 8560226080294565445652) (lf 900803498022609028)) (node (lf 90673421184014633310388236) (lf 810742495423397932) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7822338331541218279556) (lf 7896107267041817853976) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810637) (lf 738675560972320788) (lf 1810637) (lf 1810637))) (node (node (lf 10035389090457605750792) (lf 3440943) (lf 135251742343216) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 1008906383028650038) (lf 3288702993) (lf 3288702993)) (node (lf 1679563) (lf 6641611587432091074604) (lf 1679563) (lf 1679563)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845))) (node (node (lf 118209782161559) (lf 3408225) (lf 8560172045895129923620) (lf 118209782161559)) (node (lf 65424633159703) (lf 1080981571400237142) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 8855301942174068244526) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 8707610875103090622472) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 11074084997) (lf 13798700558169410289718) (lf 108861181181966) (lf 11074084997)) (node (lf 56628540203047) (lf 864774695835664408) (lf 972886379753832518) (lf 56628540203047)) (node (lf 12953575607) (lf 7379409281792660979736) (lf 12953575607) (lf 12953575607)) (node (lf 12691792317210438565960) (lf 8265096218100487585864) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 95117487743115) (lf 3211529) (lf 7231862349700968775702) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 1080958476085649452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 7084324430306089467934) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101296856) (lf 11812429872) (lf 15101296856) (lf 15101296856))) (node (node (lf 1543675923) (lf 3408193) (lf 135253084520516) (lf 1543675923)) (node (lf 132504104607917) (lf 963875884313002048) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713566560397) (lf 7084369473998944649260) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911047) (lf 8707493781512778776584) (lf 16040911047) (lf 16040911047))) (node (node (lf 48932092846103) (lf 3309933) (lf 9003074047650059616292) (lf 48932092846103)) (node (lf 9076653869361651925158) (lf 6641539514444890226704) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150867) (lf 7379517383576880857140) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)))) (node (node (node (lf 4764852231) (lf 16577896681) (lf 90169885884436) (lf 4764852231)) (node (lf 7046832167) (lf 1080971123154092056) (lf 7046832167) (lf 7046832167)) (node (lf 11806492703664571351088) (lf 6641611576436974796824) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 119311307448473) (lf 10402988040) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 25840603750411) (lf 3195157) (lf 91270471270436) (lf 25840603750411)) (node (lf 97318524510375) (lf 1008901980485607470) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933166948361) (lf 7379508364282998194206) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885))) (node (node (lf 5704425477) (lf 3342663) (lf 129757942218856) (lf 5704425477)) (node (lf 16308953267) (lf 963880284506996808) (lf 16308953267) (lf 16308953267)) (node (lf 14027415695) (lf 8265042159511796252716) (lf 14027415695) (lf 14027415695)) (node (lf 16040960235) (lf 7305586267904576503816) (lf 16040960235) (lf 16040960235))) (node (node (lf 972861642219094152) (lf 3449251) (lf 1044926381605847078) (lf 972861642219094152)) (node (lf 101717107974297) (lf 8855211853688846254096) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311307530437) (lf 8855337974269622157364) (lf 119311307530437) (lf 119311307530437)) (node (lf 70926084153425) (lf 9002983960264349253640) (lf 70926084153425) (lf 70926084153425))))) (node (node (node (node (lf 1106053) (lf 16443662547) (lf 108861046964236) (lf 1106053)) (node (lf 87421510402190) (lf 878307490117713936) (lf 7969930289725995352120) (lf 87421510402190)) (node (lf 1548443) (lf 7822239221555506102288) (lf 1548443) (lf 1548443)) (node (lf 103366625961301253300994070) (lf 7896125297933001785398) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 79791760533807327459983364) (lf 16376496348) (lf 8560036929110215540756) (lf 79791760533807327459983364)) (node (lf 15772016811) (lf 954870333990141982) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 7822239225953552613400) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810525) (lf 1044920335097200652) (lf 1810525) (lf 1810525))) (node (node (lf 1187857) (lf 3522847) (lf 134151559610406) (lf 1187857)) (node (lf 1450033) (lf 1080962874132160564) (lf 1450033) (lf 1450033)) (node (lf 119310502109321) (lf 7896107270340352737310) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564549) (lf 96767426166832) (lf 7852564549) (lf 7852564549))) (node (node (lf 47832447049751) (lf 3539287) (lf 7969786163542802956324) (lf 47832447049751)) (node (lf 134702322458773) (lf 963886881576763476) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 7084369475098456277038) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 7231862342004387381256) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 872488965) (lf 2007253) (lf 7305793435686459179020) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1080943082922860560) (lf 8560262135479863541828) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 8265060158517142978576) (lf 12953559213) (lf 12953559213)) (node (lf 1108003719927611542) (lf 8265060184905422045248) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9597722763) (lf 3260675) (lf 91269531746326) (lf 9597722763)) (node (lf 130304007577771) (lf 864785690951942188) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 7896125281440327368728) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297))) (node (node (lf 114908697059465) (lf 3391797) (lf 114361557975096) (lf 114908697059465)) (node (lf 62125695672337) (lf 1080963973643788342) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663115) (lf 7822203208151649861676) (lf 1663115) (lf 1663115)) (node (lf 7047274567) (lf 114359612211280) (lf 7047274567) (lf 7047274567))) (node (node (lf 6715326495144419672198) (lf 3514795) (lf 882795695508586532) (lf 6715326495144419672198)) (node (lf 93696104703966975552176150) (lf 6346364587667236257808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948497) (lf 8855337970971087274030) (lf 16174948497) (lf 16174948497)) (node (lf 16175194343) (lf 7969786148149640167432) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 13221601413) (lf 16577880279) (lf 135249460641806) (lf 13221601413)) (node (lf 127005338427527) (lf 918817891968114712) (lf 1098987169320435782) (lf 127005338427527)) (node (lf 12819292335) (lf 8264852997332330070040) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509781) (lf 7896161338824648720460) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 112711552868493) (lf 3178765) (lf 7231871356900223533078) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 819750794189783086) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 8264916051025648255006) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 13959913552) (lf 876645) (lf 876645))) (node (node (lf 12013707411) (lf 3547567) (lf 127556637229126) (lf 12013707411)) (node (lf 1080969475564880044) (lf 1008911880586788928) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130306155323533) (lf 7896026213243641315372) (lf 130306155323533) (lf 130306155323533)) (node (lf 15503777959) (lf 6051198663690790535176) (lf 15503777959) (lf 15503777959))) (node (node (lf 48932092846089) (lf 3285391) (lf 8560081975002093977638) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 7895918111459421437968) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 8264961099116549947444) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 7674737322161552801800) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 9597689991) (lf 16577798329) (lf 107762072190996) (lf 9597689991)) (node (lf 3825606693) (lf 783713201077731358) (lf 3825606693) (lf 3825606693)) (node (lf 869299194305118384) (lf 7527055291976643887128) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14564270233) (lf 882790748243132424) (lf 14564270233) (lf 14564270233))) (node (node (lf 9961448981879765196806) (lf 3211543) (lf 108862657576996) (lf 9961448981879765196806)) (node (lf 131403519221927) (lf 819754092724666420) (lf 131403519221927) (lf 131403519221927)) (node (lf 57729796874249) (lf 8264952079822667284510) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990887) (lf 1044925283906158628) (lf 1990887) (lf 1990887))) (node (node (lf 117108257235091) (lf 3457353) (lf 15570305128) (lf 117108257235091)) (node (lf 29140480991253) (lf 1080973869248479299) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040681671) (lf 8265060173910305767468) (lf 16040681671) (lf 16040681671)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 972878684850651272) (lf 3383707) (lf 828759097049808944) (lf 972878684850651272)) (node (lf 12416639129) (lf 7527055287578597376016) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 8855355988668131672116) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107241) (lf 1062924287440945160) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1597573) (lf 2007157) (lf 130851279847436) (lf 1597573)) (node (lf 303139) (lf 918823943845543952) (lf 972878683172438072) (lf 303139)) (node (lf 1466539) (lf 7379562399781945344016) (lf 1466539) (lf 1466539)) (node (lf 119311441748167) (lf 8265096208204882935862) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110510650499205) (lf 134156258083004) (lf 8560081965106489327636) (lf 110510650499205)) (node (lf 26941055131661) (lf 1008893184392585246) (lf 26941055131661) (lf 26941055131661)) (node (lf 97926681115943859833552900) (lf 7379562404179991855128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6241820749) (lf 747682759824424974) (lf 6241820749) (lf 6241820749))) (node (node (lf 26939175854089) (lf 3211559) (lf 107763951239216) (lf 26939175854089)) (node (lf 62125695688749) (lf 878307492667850806) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035209) (lf 8265060166213724373022) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 1044936279022436408) (lf 16443580645) (lf 16443580645))) (node (node (lf 87421443301523) (lf 3342681) (lf 7305739405685070168100) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 1080980469741125716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396644407632368042000) (lf 7896026214343152943150) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057627309) (lf 8707601867903835865096) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1409392645) (lf 16443416757) (lf 891789700623810572) (lf 1409392645)) (node (lf 810742502000967812) (lf 774708756306296856) (lf 8707908145663846449220) (lf 810742502000967812)) (node (lf 1548461) (lf 8265105194513416765456) (lf 1548461) (lf 1548461)) (node (lf 48934106603545) (lf 8855392024062220468288) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1140957195) (lf 3326211) (lf 108861718052886) (lf 1140957195)) (node (lf 97318390243469) (lf 918841537910636588) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027736542807803314182) (lf 8265096191712208519192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12986944728738600517712) (lf 738675561106538518) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114910844559501) (lf 3424567) (lf 135252279214136) (lf 114910844559501)) (node (lf 62126769446929) (lf 900827140743299136) (lf 62126769446929) (lf 62126769446929)) (node (lf 59928820162629) (lf 6715425585324827770924) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 118755846742104) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551489900678) (lf 3309923) (lf 8560262117887677497380) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 7379382255796850196496) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 8855355985369596788782) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194287) (lf 7305739390291907379208) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 7231862348606289805445) (lf 2023607) (lf 6789140487533087719438) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 954870333587488792) (lf 8707908152260916215888) (lf 1035927981061849222)) (node (lf 1564847) (lf 6715389545532692463640) (lf 1564847) (lf 1564847)) (node (lf 15101272279) (lf 8855401037858544992332) (lf 15101272279) (lf 15101272279))) (node (node (lf 7527046280383705464964) (lf 3162383) (lf 7674728322658879438870) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 878307492130979886) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453641) (lf 7084333437505344225310) (lf 44535120453641) (lf 44535120453641)) (node (lf 942183) (lf 15973179502) (lf 942183) (lf 942183))) (node (node (lf 7748434236364146507923) (lf 3260741) (lf 13288603718) (lf 7748434236364146507923)) (node (lf 1080969475564863632) (lf 1080969471201927232) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 130306960629901) (lf 7527136367765052981292) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145191) (lf 7231790284410349322248) (lf 16175145191) (lf 16175145191))) (node (node (lf 101715094462613) (lf 3228021) (lf 7969876236634862157862) (lf 101715094462613)) (node (lf 31339772813337) (lf 6641602564839673528336) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327403610181) (lf 7822284277342989189172) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202577) (lf 891787501600555016) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 10134610055) (lf 16443449529) (lf 127553281785876) (lf 10134610055)) (node (lf 7046897701) (lf 819741998096760862) (lf 7046897701) (lf 7046897701)) (node (lf 106115490054320) (lf 8855220865286147522584) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007709) (lf 1071941932593037320) (lf 1007709) (lf 1007709))) (node (node (lf 9731956871) (lf 3375385) (lf 129753378816036) (lf 9731956871)) (node (lf 96218744414351) (lf 900818892459933748) (lf 96218744414351) (lf 96218744414351)) (node (lf 119310502125765) (lf 7527091324072197799966) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925315) (lf 828753601303609382) (lf 1925315) (lf 1925315))) (node (node (lf 810731505810817156) (lf 3457357) (lf 15972958318) (lf 810731505810817156)) (node (lf 64325255864341) (lf 954875284275494988) (lf 64325255864341) (lf 64325255864341)) (node (lf 114362766901390) (lf 8855392013067104190508) (lf 114362766901390) (lf 114362766901390)) (node (lf 62129722466349) (lf 108860778528776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 156134677839884) (lf 684626312694005776) (lf 891809491833110576) (lf 156134677839884)) (node (lf 12953526425) (lf 8855220860888101011472) (lf 12953526425) (lf 12953526425)) (node (lf 8117540287063797563540) (lf 8265105214304626065460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 81373255860236) (lf 132507192074417) (lf 132507192074417)))))) (node (node (node (node (node (lf 548869) (lf 1085498367919587536) (lf 6051207673089068548108) (lf 548869)) (node (lf 1302559) (lf 774708755769425936) (lf 972874285125926960) (lf 1302559)) (node (lf 516147) (lf 7822230214356251344912) (lf 516147) (lf 516147)) (node (lf 1761367) (lf 7896071254737473241142) (lf 1761367) (lf 1761367))) (node (node (lf 13356032135) (lf 1108019664322756792) (lf 6493992585651732906004) (lf 13356032135)) (node (lf 7046897673) (lf 900806791724818462) (lf 7046897673) (lf 7046897673)) (node (lf 680003) (lf 7822230218754297856024) (lf 680003) (lf 680003)) (node (lf 1810643) (lf 738675560435449868) (lf 1810643) (lf 1810643))) (node (node (lf 10671480971) (lf 3473693) (lf 96768163708966) (lf 10671480971)) (node (lf 131403384938639) (lf 954870335466537012) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906183) (lf 7527136360068471586846) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 954862087250813060) (lf 3391829) (lf 6789149506826970382372) (lf 954862087250813060)) (node (lf 101716973740181) (lf 1008918479804039244) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 7084360467899201519662) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148748914294828) (lf 130851011411976) (lf 13429734148748914294828) (lf 13429734148748914294828)))) (node (node (node (lf 1204363) (lf 1675403389523623988) (lf 7231862344203410636812) (lf 1204363)) (node (lf 1400995) (lf 954870333050617872) (lf 8560181070686570725444) (lf 1400995)) (node (lf 4362575925) (lf 7527172381168909221904) (lf 4362575925) (lf 4362575925)) (node (lf 118211661586583) (lf 7527172407557188288576) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900799099506311300) (lf 16510730430) (lf 7674728321559367811092) (lf 900799099506311300)) (node (lf 59926403915789) (lf 783720904101576748) (lf 59926403915789) (lf 59926403915789)) (node (lf 117111747289221) (lf 8855301930079440338968) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 1071941932995690510) (lf 1843421) (lf 1843421))) (node (node (lf 44533509398541) (lf 3457325) (lf 129754184122416) (lf 44533509398541)) (node (lf 62126769446959) (lf 963870386754863158) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262138234951729288) (lf 8265105202209998159902) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676901) (lf 1071964473856475204) (lf 15906676901) (lf 15906676901))) (node (node (lf 118208171548823) (lf 3539291) (lf 828752499980042276) (lf 118208171548823)) (node (lf 31339772698647) (lf 1008923977362178134) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948557) (lf 7822284274044454305838) (lf 16174948557) (lf 16174948557)) (node (lf 1957999) (lf 7305658325498614562824) (lf 1957999) (lf 1957999)))) (node (node (node (lf 4630814725) (lf 1684411689229664342) (lf 91268994875406) (lf 4630814725)) (node (lf 1368103) (lf 819738699561877528) (lf 8707800060372300988486) (lf 1368103)) (node (lf 4228309039) (lf 6641539518842936737816) (lf 4228309039) (lf 4228309039)) (node (lf 53332287332377) (lf 7896125307828606435400) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 3020005381) (lf 3547567) (lf 134150485868566) (lf 3020005381)) (node (lf 103915460010125) (lf 1008900880973979692) (lf 103915460010125) (lf 103915460010125)) (node (lf 15503909063) (lf 6420241643651337650206) (lf 15503909063) (lf 15503909063)) (node (lf 123709890961617) (lf 11007123492) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 936845489248256136) (lf 3506491) (lf 127556503011396) (lf 936845489248256136)) (node (lf 132504104607919) (lf 954868685058244672) (lf 132504104607919) (lf 132504104607919)) (node (lf 100344237589254090412032012) (lf 7896017206044386557996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863))) (node (node (lf 48929945346069) (lf 3195245) (lf 8781695104366632828964) (lf 48929945346069)) (node (lf 105015642742935) (lf 8855121781696298680336) (lf 105015642742935) (lf 105015642742935)) (node (lf 8855446076609772716176) (lf 8855401021365870575662) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040911023) (lf 828737106817253384) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4764803079) (lf 16577781975) (lf 6124994653782087483412) (lf 4764803079)) (node (lf 7046750245) (lf 1008913529116033048) (lf 1062968267906056280) (lf 7046750245)) (node (lf 11806492703664705601592) (lf 7895981166252251250712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101272277) (lf 698136016694919176) (lf 15101272277) (lf 15101272277))) (node (node (lf 25839664226315) (lf 3457297) (lf 936831194455736342) (lf 25839664226315)) (node (lf 91277957880799342247591950) (lf 963865983540813870) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57729796874309) (lf 8264925058224903012382) (lf 57729796874309) (lf 57729796874309)) (node (lf 106994141370981130044981282) (lf 1048699) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5704458261) (lf 3227975) (lf 127557845188696) (lf 5704458261)) (node (lf 12148170899) (lf 954873077803057219) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 7527172396562072010796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110461640) (lf 9002677715489687502856) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 119307280490633) (lf 3277175) (lf 8707836071577133973542) (lf 119307280490633)) (node (lf 35737953542169) (lf 7822194185559232315408) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762089264516544363790356) (lf 7822320306140008218676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 8560262102494514708488) (lf 62129722695729) (lf 62129722695729))))) (node (node (node (node (lf 286739) (lf 1990771) (lf 96766418878476) (lf 286739)) (node (lf 10551960982613777367054) (lf 878301992559493136) (lf 8560172056890246201400) (lf 10551960982613777367054)) (node (lf 1564861) (lf 7084369458605781860368) (lf 1564861) (lf 1564861)) (node (lf 65426915254295) (lf 7896107283534492270646) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 40133852274697) (lf 1007723) (lf 9002749779680795328532) (lf 40133852274697)) (node (lf 11611234443) (lf 918821190502998046) (lf 11611234443) (lf 11611234443)) (node (lf 1728707) (lf 7084369463003828371480) (lf 1728707) (lf 1728707)) (node (lf 1728667) (lf 882790748511567884) (lf 1728667) (lf 1728667))) (node (node (lf 11745222791) (lf 3408159) (lf 118758396592166) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 1008905279020490804) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035269) (lf 8855301933377975222302) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 891809493645049904) (lf 7047258149) (lf 7047258149))) (node (node (lf 30238650343447) (lf 3359063) (lf 8707610890496253411364) (lf 30238650343447)) (node (lf 134702591025317) (lf 1080976073842098252) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 7896017207143898185774) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 1597587) (lf 16443662549) (lf 9076536751577721241612) (lf 1597587)) (node (lf 6778363941) (lf 1008895936393117712) (lf 8560226106682844512324) (lf 6778363941)) (node (lf 499765) (lf 8855337954478412857360) (lf 499765) (lf 499765)) (node (lf 972895731106496662) (lf 8855337980866691924032) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1138699) (lf 3195139) (lf 972858891963138068) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 819749701120606252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8412634141899923931268) (lf 8265042148516679974936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 747682760227078164) (lf 6510338135) (lf 6510338135))) (node (node (lf 10035389090457605734408) (lf 3457327) (lf 11812208688) (lf 10035389090457605734408)) (node (lf 7583703085) (lf 1008906378532118582) (lf 7583703085) (lf 7583703085)) (node (lf 15772262603) (lf 6715398563727063498796) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455))) (node (node (lf 118208171532435) (lf 3440993) (lf 8707745998485074772004) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 1080987066810892384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 7527172397661583638574) (lf 14027399313) (lf 14027399313)) (node (lf 16175194347) (lf 747672313524437000) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 13221568645) (lf 1684411688424226870) (lf 114358739402766) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 878307490654584856) (lf 8707908146763358076998) (lf 88859811120685952352403462)) (node (lf 12953575599) (lf 7526983234382605828120) (lf 12953575599) (lf 12953575599)) (node (lf 12691760790363645214744) (lf 8855392028460266979400) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 112709673787531) (lf 3227913) (lf 8560027923010472411158) (lf 112709673787531)) (node (lf 8707709976289488486564) (lf 1080971124496269356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646665) (lf 7527046288075924013086) (lf 1646665) (lf 1646665)) (node (lf 15101296848) (lf 12349300792) (lf 15101296848) (lf 15101296848))) (node (node (lf 3422740499) (lf 3440961) (lf 13154385988) (lf 3422740499)) (node (lf 132503030833297) (lf 963875879145463872) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510062301381) (lf 7379517379178834346028) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911015) (lf 630578723212591112) (lf 16040911015) (lf 16040911015))) (node (node (lf 31337759285257) (lf 3342701) (lf 6789194543922755797030) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 7084261372214724771856) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16309199059) (lf 7527091336166825705524) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946281) (lf 8560172030501967134728) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617434119) (lf 16577896665) (lf 91269397528596) (lf 2617434119)) (node (lf 3825524745) (lf 774708756708950046) (lf 3825524745) (lf 3825524745)) (node (lf 106115691389105) (lf 6715398552731947221016) (lf 106115691389105) (lf 106115691389105)) (node (lf 14564368537) (lf 738675560167014408) (lf 14564368537) (lf 14564368537))) (node (node (lf 25840603750407) (lf 3227925) (lf 96768029491236) (lf 25840603750407)) (node (lf 97318524510351) (lf 1008913530592428078) (lf 97318524510351) (lf 97318524510351)) (node (lf 57729259970569) (lf 7527082316872943042590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163))) (node (node (lf 5704687637) (lf 3375433) (lf 130857453863016) (lf 5704687637)) (node (lf 8929043885775664726162) (lf 1008916278633300040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040730823) (lf 8855337969871575646252) (lf 16040730823) (lf 16040730823)) (node (lf 15906726091) (lf 7674521149379438624776) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850667668) (lf 3187075) (lf 7231952435987167510576) (lf 972878684850667668)) (node (lf 12416639157) (lf 6641611572038928285712) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771155) (lf 7822338320538517733428) (lf 134704738771155) (lf 134704738771155)) (node (lf 70926084153393) (lf 972852294893371400) (lf 70926084153393) (lf 70926084153393))))) (node (node (node (node (lf 1138821) (lf 16577880275) (lf 114358605185036) (lf 1138821)) (node (lf 104464276209814) (lf 900809545336029200) (lf 8560226100085774745656) (lf 104464276209814)) (node (lf 1564851) (lf 7896026197850478526480) (lf 1564851) (lf 1564851)) (node (lf 103367511432038939215151126) (lf 8265060179407863906358) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 84122371432583) (lf 16376496316) (lf 7231916391796985692180) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 963857187447791646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926090784102505085681668) (lf 7896026202248525037592) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 1071941932861472780) (lf 6510321749) (lf 6510321749))) (node (node (lf 9346855575561) (lf 3260709) (lf 135251071254566) (lf 9346855575561)) (node (lf 3288719405) (lf 1080971125033140276) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 8855337962174994251806) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 882806692436803640) (lf 7852564517) (lf 7852564517))) (node (node (lf 84022336846697872777953286) (lf 3211609) (lf 8560081973902582349860) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 1008922875703066708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843385361) (lf 7379517380278345973806) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 7305649318299359805448) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 1409359877) (lf 2007221) (lf 7969876222341210996748) (lf 1409359877)) (node (lf 99517413499013) (lf 1080971122617221136) (lf 8707836088069808390212) (lf 99517413499013)) (node (lf 1581245) (lf 8855355968876922372112) (lf 1581245) (lf 1581245)) (node (lf 1777753) (lf 8855355995265201438784) (lf 1777753) (lf 1777753))) (node (node (lf 11476787339) (lf 3285391) (lf 96767089967126) (lf 11476787339)) (node (lf 130303739125925) (lf 900814494413422636) (lf 130303739125925) (lf 130303739125925)) (node (lf 56630687899719) (lf 8265060162915189489688) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 1071941933398343700) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 114910844559503) (lf 3424565) (lf 118759604551736) (lf 114910844559503)) (node (lf 4362477585) (lf 1080971125167358006) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 7895990184446622285868) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1044953871208480856) (lf 7047274535) (lf 7047274535))) (node (node (lf 7895918115861830975622) (lf 3539297) (lf 7969885242734605287460) (lf 7895918115861830975622)) (node (lf 93696104730989123407757334) (lf 6420151563962208682000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178579145) (lf 7822338317239982850094) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 8560081958509419560968) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 11074183301) (lf 16577880247) (lf 9530507278) (lf 11074183301)) (node (lf 819750800901554310) (lf 918841536568459288) (lf 8560262142076933308496) (lf 819750800901554310)) (node (lf 12819292319) (lf 8855148807692109463576) (lf 12819292319) (lf 12819292319)) (node (lf 119311441764553) (lf 8265096220299510841420) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 112711552835717) (lf 3195149) (lf 7969741119849947774998) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 878301994572759086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 8855211861385427648542) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 14496784472) (lf 942181) (lf 942181))) (node (node (lf 14161191059) (lf 3178821) (lf 129755660517446) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1008911876090257472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841))) (node (node (lf 10330573028832560988180) (lf 3457393) (lf 792724802472640550) (lf 10330573028832560988180)) (node (lf 1515577) (lf 8264852992934283558928) (lf 1515577) (lf 1515577)) (node (lf 8929188018558074372242) (lf 8855256909476329340980) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202601) (lf 7969885227341442498568) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 10134560903) (lf 16577667257) (lf 108861583835156) (lf 10134560903)) (node (lf 3288637449) (lf 878297595452440606) (lf 3288637449) (lf 3288637449)) (node (lf 106115624304824) (lf 7822203197156533583896) (lf 106115624304824) (lf 106115624304824)) (node (lf 8265118743802991411352) (lf 891797947497889800) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 87420906365067) (lf 3277079) (lf 114360215797796) (lf 87420906365067)) (node (lf 105015240155279) (lf 864790095440904244) (lf 105015240155279) (lf 105015240155279)) (node (lf 57730333745161) (lf 8855247890182446678046) (lf 57730333745161) (lf 57730333745161)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547))) (node (node (lf 99516071190661) (lf 3539273) (lf 135255768875116) (lf 99516071190661)) (node (lf 64324987412517) (lf 1080973874818842696) (lf 64324987412517) (lf 64324987412517)) (node (lf 13624729743) (lf 8855355984270085161004) (lf 13624729743) (lf 13624729743)) (node (lf 1071986469458493610) (lf 96766150443016) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302683) (lf 3342721) (lf 7969876242132420296752) (lf 1302683)) (node (lf 106115288703129) (lf 7822203192758487072784) (lf 106115288703129) (lf 106115288703129)) (node (lf 134705007206597) (lf 7896161325630509187124) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107217) (lf 1071931486695702536) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1138823) (lf 1675403390463279188) (lf 135249326424076) (lf 1138823)) (node (lf 319523) (lf 918813493921603600) (lf 1062950675720011832) (lf 319523)) (node (lf 1466523) (lf 7527136352371890192400) (lf 1466523) (lf 1466523)) (node (lf 119311441748119) (lf 8855392018564662329398) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 110511187370117) (lf 2015470) (lf 9002803822876323872788) (lf 110511187370117)) (node (lf 24741897609229) (lf 1008913529518686238) (lf 24741897609229) (lf 24741897609229)) (node (lf 117111747322053) (lf 7527136356769936703512) (lf 117111747322053) (lf 117111747322053)) (node (lf 761941) (lf 792718756098211854) (lf 761941) (lf 761941))) (node (node (lf 44531361898505) (lf 3227943) (lf 108863462883376) (lf 44531361898505)) (node (lf 4362477615) (lf 900827140072210486) (lf 4362477615) (lf 4362477615)) (node (lf 128107668906121) (lf 8855355976573503766558) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241477) (lf 1071957876786708536) (lf 15638241477) (lf 15638241477))) (node (node (lf 100615582834835) (lf 3359067) (lf 7969822192339821985828) (lf 100615582834835)) (node (lf 9002857884217955877012) (lf 1080980466318344259) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716465226405969936) (lf 8264961095818015064110) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 15906676941) (lf 738665114269679624) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 2483134469) (lf 16443547861) (lf 8560262104693537964044) (lf 2483134469)) (node (lf 1026919682631049378) (lf 878297595049787416) (lf 1062957272789778500) (lf 1026919682631049378)) (node (lf 1564735) (lf 8855401004873196158992) (lf 1564735) (lf 1564735)) (node (lf 53332287348809) (lf 8265105220901695832128) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 3020005387) (lf 3350935) (lf 118757322850326) (lf 3020005387)) (node (lf 130304007577765) (lf 954857684640038947) (lf 130304007577765) (lf 130304007577765)) (node (lf 98531217821732469624815622) (lf 8855392002071987912728) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12987084341976450695256) (lf 747682760361295894) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 114910844559497) (lf 3473719) (lf 12349079608) (lf 114910844559497)) (node (lf 106114751783085) (lf 918839888039215168) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388872717) (lf 7084360466799689891884) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 1071984265065775208) (lf 7986798631) (lf 7986798631))) (node (node (lf 7896026205551422750854) (lf 3178857) (lf 8707836070477622345764) (lf 7896026205551422750854)) (node (lf 101717107859607) (lf 7526956208386795044880) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178579089) (lf 7896161322331974303790) (lf 132505178579089) (lf 132505178579089)) (node (lf 1958123) (lf 7674674271766769500168) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1105927) (lf 16577781975) (lf 7231862345302922264590) (lf 1105927)) (node (lf 8486322024707295297670) (lf 963853888912908312) (lf 1062963869859545168) (lf 8486322024707295297670)) (node (lf 1564831) (lf 7084324427007554584600) (lf 1564831) (lf 1564831)) (node (lf 123709622509721) (lf 8855446073854818779212) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 918828891648401546) (lf 3211535) (lf 8560172038198548529174) (lf 918828891648401546)) (node (lf 61026184060943) (lf 900815587818102830) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333745223) (lf 7379481342685233922078) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 16375832692) (lf 843843) (lf 843843))) (node (node (lf 1220629) (lf 3293509) (lf 127557308317776) (lf 1220629)) (node (lf 1466419) (lf 1080971125838446656) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 7822284272944942678060) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 7305577260705321746440) (lf 15638257865) (lf 15638257865))) (node (node (lf 101715094462601) (lf 3277173) (lf 882796795020214310) (lf 101715094462601)) (node (lf 4362543159) (lf 6715389541134645952528) (lf 4362543159) (lf 4362543159)) (node (lf 48933972254741) (lf 7896071253637961613364) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202545) (lf 7969930263337716285448) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 11208351879) (lf 15638143161) (lf 129752305074196) (lf 11208351879)) (node (lf 7046733833) (lf 878301993499017246) (lf 7046733833) (lf 7046733833)) (node (lf 1597507) (lf 6715425574329711493144) (lf 1597507) (lf 1597507)) (node (lf 778323) (lf 1098963530357309448) (lf 778323) (lf 778323))) (node (node (lf 96217938927759) (lf 3424537) (lf 130852890460196) (lf 96217938927759)) (node (lf 131403384971431) (lf 900827139937992756) (lf 131403384971431) (lf 131403384971431)) (node (lf 128106595147973) (lf 7822239229252087496734) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925283) (lf 882796796832153638) (lf 1925283) (lf 1925283))) (node (node (lf 954846693886673028) (lf 3539277) (lf 135256305746036) (lf 954846693886673028)) (node (lf 64324987297813) (lf 963882476215304259) (lf 64324987297813) (lf 64324987297813)) (node (lf 130855844003982) (lf 8265105209906579554348) (lf 130855844003982) (lf 130855844003982)) (node (lf 13429734148749317144620) (lf 114358336749576) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 156136825323532) (lf 878285499884830736) (lf 7969930285327948841008) (lf 156136825323532)) (node (lf 864792845495992472) (lf 6715425569931664982032) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9003002018649834406036) (lf 8855401024664405458996) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 6051198665889813790732) (lf 132507057856721) (lf 132507057856721)))))))
set_option maxRecDepth 524288 in
private def p33268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x256624081d312b14ede2408958a76b0894954499b8cca07ba302c1db0151180630086870c0925662ef80450c9e265c4cd89f1135225644f4849b0dae21329d9c8570e0926760a685df0332193c47d894913394ec643186328963122425853af897a4eb607988e112cd4eae346862ca73325644f8807327314ea602285df029a126c0cc895711e727bc47953a78a5a15fa9d2c76b0f014d9e3a3848b0a0e4d9a9d1c2f325b9156637b86f9006115362ac854d0d250bbe39d84bc856b0bbc15a80b7052d0e8635383a0a743214c382539f80ce4e1a9cec4ff0ecd214639e848326da18444b58851135227a24afc22504b922ee45d895ea7374c9c382484f909e02529ccc96526654e269c48094a72f009c07053958eda1e929c9c3c104b94e2e244938aa723240c48753278a661dda427d32712b1212e42786dd10954e3e01d9378a71701649c5538d8e924b8a9c5c51309614e26469894912da4cca9c3c4830e7a182c25f538585ea4b729c1c1e901554e0622f82168be7005401287290be612c29bfc5f502fd4df69558964a6f70b142ad80dca6f3120438a85dd09354c86245850126414dde32d93758b9a18c2409c8130e521c129b9c5df09354dbe240807109aa18449b6936f03314dc639485f3264549f6244927ca6df23dc4b4536d8e7a184425f536b83c201dc05443d38ea201ec26643d187a2105c1e948e193ca23829b4c7010dea4d9e31184cca6cb00540db48f793aa23da9b1c51f01550e862d986ca873b0e84208839ca6c3130c31652a9810e4aa29afc5b10d9d4d763dc889ea56b117495a535b88b2228a0dec0490146007c06e41b9837a00840dc52df90ba4b7a9acd35926b643ec13d9138a6b709fc14390f0a6b33e0c7bc827d1ee54d5e7a98f8906fe3dca9aac22300a608f29a9c3e907b60f9464753518a5a15f29a7d34f20f644dc0e290bea69f4d3c83981cd20c94d3e0e981c721714d360a9817ca6971b3428d86cea693103c452492793b2249a9a3c28b05d14d1605a80d8843310542078218a687041c018534188aa0f2a99fc153036d4cf605a8112a51b07dc946869284bf08943a9825ea6771a242bd493d93da24f295bc45b256d4ce605a80daa66f173c40d49db93e2276a147c227051e00c299ac0230e094cce3a084bd890612f2998c48300e612fa4efc9d513bd4cbe0f092eaa65b01640bf532b844a1d3c382461f82b6187c2eb53298e9e01e412d532793e223324b1c96313de232a4c4c9ed13114c96089857ca647122428a9321809e12c2952c21d254a08d298fc42b08cd126624084988973120c25c531d93de258a98dd31b263a444413090faa63b09e413690eca63743bc8928267220d4c6634586910ac14c5e03b80a4a62b01d4989c07b0af94c46043857ca61f120438684e709314c362968560a6172054349504fa616049c08c904ea6173fec0909016a613210c44c530782a605fa071c45f1149037e06f801701c54c162c7812aa4ff115c93f52f9a5f21afa981c86911454c06224818f04154bfe22992e8a5fb20fc4178704a5f71b0497cc46925ef26cc4da8950842f07dc10b46bb8d2e191435d52f58d5620d444e52f388a62292978c61725df230448852ed8d5a226a23ec5330f7e229420c8776830f226444d88130e461c120c0c1810032061a23dc223009a1cac1c78242815b11f4207847a815702b400a80aaa5d701dc05548b180b212b2457c013116222ba974c853114523fe4f688fea5cf117445352e58e3e12aa971c225077e0972970c3f511114b7e22c88a08bef17c42fb8692a5bb08943a4825aa5b71aa42b252d9907a221a4ccc48b0a061d1c26648b7916e266432752d389124b4a96bc4890446016c01852d58b9a1a4a969c4b30b4612c22abc7250aae12aa968c6a90d2523b64f888ec93a327bc4e848bb91762782313c56b0c4e1a4a753cea70d254b3e396805b095d4b364d4895ea59720141ad491b8c0e193a0aac155084522fe45f891a817307ec05c42ed85e20bb421152c993aa266295fc6a50a5a16942b048c7922a1b0446389b6921b4afc48652c784be1d3c3a988a6a58b1d4c12e52c3844a097a960c15303694afe4fa89aa82eb05d40bc8030a57b1aa42fe52bb8ae615e48a852b9a24241242b8911ea56f07dc0888218a56b1f2c45252b3844a1d5412f52b192b623664f288d8a55f10dc23c52ad82e22574478c9d511e127264f289c8a55727c44ac52a98eaa0972953c9ab131f27d44c74993920626b2492c9f3124923064608992a54b257c4d48918a5471ab42b352a192b227c44cb529f926e27b4482529d92b227c44e04bf3867a0c9c5f949d7851a0c2a461c8c313ad4a6e113822908454a6614682d2a52f10f43d1889ca52b099c881528188824a02949c8c311ce04aa948c94d120727cc481528f82160862946c15b042d24d64f98934a51712342478692a513172c30b5287870a4a0a942c36525070a3421c8422919323244c786169b2f110c2208d96a5030d841d9527f83ee069410b527d8e5212c24a9c8c712a524be4ec892e925727d4495527b82a600c293cc1f7043149de2e685fea4eb252c939c9f512192426221842b063211a40608951040623164628908a4e30304101926f825611b648189f311c511ae236840108d549b634d842b04011b16358844504151b0e36286790d85) (ReplayFast.packedGroup 6 0x43c4836837d220140a6803860d20514f5e30684bb1c56394c4b4833911ee4f5c843543da86250f40f290f7283a4fec8158c2b012e05142c09443251e43b2a21d0f509064ccc4b2944180d6087c836900b2166053401e80b1115d50f687b941d28624feca1b8079287a50fe9638144a87b40ac615cc2b287743d4a1cd0f90c1a42caa1bd0ed286b43c413890faa8671c949f745f98bf249f2a18c07b28421334374804f274e12baa17c8350bfd508e03d89f2a7f7013ca11871f096219bc9fd542d8e8616029fdd3fb00f64f3c87b53fba846013c38f84b10cde508c9fd90f6a8571c7ca14c9b30b01508e87b942300f65002a11d0f728465002298c531017150967788692a847013c81590f7099a0f4c37484b1284607a4a0d54238cde07bc2fc8886a81b14fc24c46d38da61262815d02b2849418638d87f50ecd40ae8308077205627cca06804b0092013ca1190f6a0c301dc81589f3281a013c00c90f723520784938505fa0c2134482f5427915a255aa12c077281a0064938542383c2026ca05941da08a046c805540b98564a14a0289f10bfa30b4614863921f140aea06801900ee49c403b81df281643c248fc91f049d409e81584e7204d46b627884e523595036a068077283950863a684cca0c7418c26d9060a83f418c273905ea31346342739188a83b02a40ef90f0a83743ec27890f8a8331fc43f091c6a82f14fc987540d87ae01dc87b80a926d6076c87c940b13e6160494293cf280a27c4a0689b321de441405686b908c638b2a06d06d21f20f5c38f871d21e617f41ce91010bbe0df46f3540ba1f650342c0940b251e505614190eea82700f42ef853f092d504601e88aea81f1ae4882540d93ea43eca05c27121d950260a99270a80b1a342be540393ea500687d84db21e94fee4f993cfa1f2136487a53cb8d4a1b3a9d4c489006214d42be5373a6e6465c134918ca6e709c41419184a6db4ffc36552c78b024a3e17a91b78e9e096a8d4d1a9236e13448d551a989ca13648d4528188be49e2938c1b70376115c93c49f58eaa13324f9c747099927c694286ca93df071c9d44771a5161dc24cec1c7133927b6041940493cf10c493849e58a264f3a428c07110a1276611292c693ab1224a0449bd80fe500a4ddc049280126d603a93fa93671d0c9ea49a98faa4f2a409c4891025269e241936c846b087411a44958902125224bc481092d1276240849c934b0f64940424f843e093a25fc483097d268e22d928e8983120c260495589d64dca48ac9551229242e4aa890a91d325544744943936a250a4a4c9b5136522f64a488bc91a7252446948b9935222e24b5c9a912d523e64d488f891b726a446d497d93b225f24bac9d912e9239e4ec88e692e727b44b9493793da24da498c9f3126122d64f988b492f327cc4bc494593ea25120a8c9f502a124ee4fa893a934327544f3498593ca26121b1c9f106c5235e4f888d6915b27bc45646e7937a1b9a4cfc9bb0dcd1a164d38684928f268c3424945933e1a124a1c9a50d0924c64d08684881b251c20648eb928a103245ac94308190d8e498836282a323ac0a84013916a004a459c8b3002522b64568012917322e400948bd917a004a177c06d05dd4da60429368a6c707a49b143d389160f4a9cfc4e1273d4ca611293288c3f123c30f533380e64cca458c4891161155e2448556a5cb1224972415d83f2057214bc227052d096e112825a84b3089412c424584460912121c223048508fe111823e8483088c1204257844a095a256c489095912ce24484b2899b122c266436f84520dba2ebc48f0bad08f6111823c842b07dc10a421383ee084a257c489095d12ae24484aa8793020c1e449eb8ea227aa9c6c08327190ad611382b4a74701fc9d1530388b24c0a959c08725654b3e24492cea52f1ab494b54098aa612baa03c41d08320f32a02c225037203fc12b52eb82664baaa01c133014d500609c80a281ef03dc01842d780f20894179825a85a30b4420982d6a7ff1a242bf53fda6f24a8432953fb8266028a9fcc7cf0eb54fde0999382a6e701149b953f58a12122c31083d2a50b1a242be430588aa4a1217fc1590375097603c822526521d3c17f830504b94fce03c939292432524490425d84ba4fc61dc8422a7df14b42b2536f829a4dba962c74b0eda1c121e4c22507924b129f6c8af12c94fae3468634a7d30b6407943c1844a0f043a98258a7cf14b42bd53e5844a097412d83b905d94e4e1129392a7c726b44c3c9f3130d4dce240870d26e54f869488464a7b7120c9ed4771a6161a4c0ad85d68937120424d42b58ee20ad29efc73509794aa611292a8a7bb042401853db8c1a12fa954c3bf25514e4e3a99392a7b31f2c97353d7829a071c0cc53c783ca4f1a9b3c08526cd27ae24580850c5613324dcc6a90bfd23ee00680f2801f1ce43b5884d13c627ac4f88949137223ec373800f03314f563fe8766938f27c44e353d38a5a1a4a9e8d3850b014f3e027871f264619bc05453cd8e2a178c41248dd93de23724e9c9e513a54f2e15287130a864e929e4c1e7278f012c054538b8e3e4e2a9e2c10301554e2e2fa938a928327d44a0840ca787114c23c53c1829a071c2ef804502e14efe9d682eea7774eec04a53bd8e361db43fa87a48da71b4c25e53bb91a625244b684bb890612ea9dcc43b072d)) (q (ReplayFast.packedGroup 6 0x42cc30686089c1f503c32986510bba177c305908f10da424268ad06d2826402a601c51721e5247e00680b30d6f142c87a40b38d6e02cc00690f71a2a43b42678c0321ea4ccc98e89bf21f643cc386891f0eb5345628a90f88d6f1adc8224a87a70e182c72846b7a1da003405986370a42300ca1a86b721f5294e35388948d6f1adc00684cf21ee294c0278115283a028c87a801f26664dec98e90fd137e0eea529d0f7001a133c35b8a87009e18dc67d90f52666259c4b48985259216842ce87e50a6e50ec87e8a530c9933eea0790f6995b240c9364a8780ee26eca0e90f509064ccc4b2896711c22a1a626c5d909661c94394908d0bc24732543c06b043e402c05880f1040e06dc99f814b282241b2529c7250bb212ca35bc00d03be1ada47bc70b0eb51ade0e08637099e43dc87a943b266625a49648609a81e19421ddc7090fca1d6a059d0ed016641121dcc3bb037502ce0068509286a43e4006807b099e43dc30480b31376507487d900b01ea14fc4ad8985281e16720c6c3910bf502ce00681df03ca43ec035821f0382120426790f7031a02ec8598ec920da01144aa85df029a255c4ae88ad11e24b2405983b8831b133c87b90b3201606348364609801a1404879418d808a02c429f818c87734f04329864f085e1a6c10186b70c122514480418d890205342ef88ad12ae125a0c5d31d2665025e83690f103a643e2006c00d00f2025c05580a9009227d4a1f40f58082505a006d04521da003404b902b077203d4859933312da24843a0806d031a08540cd83a303151fae38a849a831b32b40c681950317093c16d90ee801b0034a1190f481eb43b4815809707720034a1190f500da43dc0558139022a4ccc4b289672556238407a818b042a066c397c85d26b5066e0cd8d15031e383a0cdc193032233ea0c5ccad0c221834881887321f103d680380b101e60b8c86889b30e0e1c7c866804128190036822931b21da40ac04b83b9031602ac08a872f027243d43f580692666259c4b488e111ee50dc52980f101ea00340588249033640a43088877205d294e1dc90f72666259c4c290fb0322402c2c0891f0b3e394c2a087f921f9247e3f691048fd732b4308860d286e440c43b90f88e5f40ac859418d842a31320c5c3b9012e40ac87b807b284202ac05481150066013c024804b042a42cc034872f03163454544818d150e02c4805418b80d243ec876818b0322402c879821f16d602c4a13472f80d2294c876900b21fe510405882e311be03ca1dcc09721ee1cbc1dc905900f227d43f5905e87731cbc1dc809721ee247c43f872f21ee025c48f942320be1c7c82e82692852416a48fd063283e01ec3f5472f812e1cbc03c89f5123e01e4054804901564f440a2491f8e5e01e4a0190f6916722cc079472f923e0ee443f872ea04f013c6d9c71f095d1cbe878891f0e5e43b46d990f7285650f2615c12121dd300e39b87412371247e87b94010e5f025c81590f700f60f4c4f99421099a1cbc6018069015202ac0278049022a462481380b118560b8c84580f3075a238448f508ba392139c8d94c2ba38e139c8d84c03a19e1fae02780a8877343dc9e7807b13e6506a04bc09703d2079ca2293fb180640ac1dc90f510f20e74859906d22021fac1be90f08fd737a4308887322050ee60f480492896510c09c9414812f41141dc944527f6300c8158c2b012e04e4845874904b643d485990f921ee18342c087bd1ca61d9c87787eb0e3643f2845cc0320564feca228c2b02720ee484581e521ea42cc87c860d250a46b4725887b20da1784880508ba1da43c46d9c26921dd0ee68228db320564feca2280791856300c09c941527e60794112804903821604a02874f2652257c3de83a307720fc4859815d00d24ea487a93d7211646f48e0936f23555056878941521f536ce6d990449ca325a496486509b6751149fd8c03205630ac09c931a985743dc2c089f1042a30aca2680eb287636cc72887bd0b32394aa27c45704255136a1d8d14a89707a4a1b544580f627d44f98c03288a04e487d90ed04da43baa22c07b2873012405353fba1ee4feca1c943d21ed510e03c80a6a6e7306c0ca8c3ea35b501443d85fea3434dcc8d0918704da464a601d00b21ee300c8d681e9288a512c87994430a7e079c8799285280a4c3443c906d0c0644042f18e44a887402c87b8c03235a07a4a22944b21e614fca215427a84e505aa21d0f7283a1604942930d2886309aa25c07b13e627d4a1b4a8781e22a1c4595445a87250f687a84d121e550e603d89f321e6139c87d48b391c222ca867d0cf09ce43328d6d1ad2089502e35485fd0d1a15828d6d0f72816508c60191ad20564a14a02943d0e3a17ec87c90f521e64404a1c85dd1c9550c62ef8c28a817502c0f290f7283a511460191ad20561604a218c2aa817300ca2290f7283a46b48158581281650c40a2944985ea4ca2a23c98512b55116601902b00f627d4a1881e5286d50c685990f900d243ec83690f3201643b44aa814d007a1204058821f284d46b68d4807b13e646b48d584e72379300e82293fb28621c7ca11944503ce07a49b890f7283a16044d9814518055116a18871f27f650f687b941d284640ac2c089b3028a30aaa18d3fb286250f40f381e926e2160487b941d1806510e04b8145251e50da601c39d1806) (ReplayFast.packedGroup 6 0x335aa0ac721047d504e22683f108ed4c1606280eb0636083498288e712254cfe0ed933ea8231c84a07c04d04815036a04850b035a02a2a04c50b28454e7638f939ca4f701f493d48eb85d224bc47554038ff61d9a3f5c5e30fd50c1e03f8306a80300dc2769058a7671cb49d9531780ae4c5a9fdc05103094fb6396805b20554b8e04192e28727015c1c9934c872b015c395839504854f6e02a84aca7af1cb402d84b28eeb1dd414b53d18d26055c2eb529d85e64a729e7c38f04854ece02d84b0a7531874349537b8bea22c24eac71f0a1e27529b7c05b205d17e602c85f893ab01544ea535b8e3e46da994c5770d254c5e390930f871a090a965c71909314b1e38c940ca563201428787668a5f14bc3bb52a18e8e1d9a94ec13706ad062e0c588caa39b021c9f251c9827a20141ae51c7810640ba8e0d1b927ca1ba41218241070a0acc1768423077a095a8dcc2bb071608f28dbc4ff095d46ce3aa825aa3630acc21142f785ee11bc96551ad806a045c8c4c06105de43d64b18094858f0e2c16350d180f202a2867c1e1262d433628f804d26d542461b28455079d423e21c9298a117067c147506380ee077c054505f809a01e4817505d8e42090282dc6a927dd41662ef849a858f0b1c11e44bf8c1a136425f502f8e921c84815c95f04b6090c1828240a05320143b350078e5a0902764d4490b01394e15e82409ca3071c707c84d0c1a22de45b8968989b0534058803d1899345603b81df0145313624193ed109930ae026823c980722f4543c96d098127c603c80a293870f440e683a7192d247e03d850b014d15a60278517014d158e2b186890ad103de0a980f7267d0c1e18391b6832f05340e28196909b01c49ed484b90521c12369c81126f221344d0895c8007000c82240b3808214fc05946538d7e24c44d640b38b3e260c4c092ab263a1b4a04bc06d05de0b7c9d6400d8ea6096a002c68d0afd000e001806d21ee02cc03c800d000a025c9f984cf21f2440c28f851503d21cf487d90f3097a1c344b2931d255626fc07a875b20161fc44dd90ee8b371a442be414ba6fa0bba04bc005000601b487b80b3001a01e426790f121f2147c28a90fb21e61cd438684bd05064c7487789bf251e194c3ad4005800612d40598079001a133c31b8005092214843a4895f0746052c04b93f31096440a0a5c003096a02cc87b8079258e30aa04bc00d0166000c25a90f700f218dc00284910a421d244af825b00da089426790f1281e025c88183c90b3642cc05081cd0295025e8788637150e07040e68097281242ca425c06d270e182c4b489a11095052e2c089f10f86299c0a5459b8b0227c43e18a3102971d8c9d94005800a0034879851721f5001631b800300da43dc25a80b300f2003426787570e6a148425e804f12ce25a498e8985259226fc1dd814b27e6001408a941d014643f4881855b038207943058c4d0c9d001687b800d099e166c059807921ee1fc40028733896a16020a5c73500da12f498e89bf0776052c08a8c2b283a43f42ad82c501bd052e0a5828321e1052e39a806d097a259c4c2814b0fb2166ea0785a0829701e487f8005a51e43ba001c003123e43d2001c003180643d2001d0f521ee00143f881210166003426785010b36000c2d0898513860a0c879870d0eb61ccc87893f32205000e280875500f24ed412d84550746122c3f88121062a089476390f300061ef414190f125524fcc12e83f32166440c307843d1b020cac72040038e1a0b642678e0f21fe0c3c024873105261d6c01889c1137e052c95588dd11e625548369409216601a407980030936191c68a459b816600149da828307ea43c2002c00d000a166c87a491f801a166e28490f8800b02cc03c800d099e43dc48f81151856507487a928f1376142c2808755276a43fc0e090fb21e6096c1d187310fb21c3416c875b138226fc4e192ab13a226144aa87a920da1dac0ed90fd21660b1403480050b3614dc06f40058b1e1c344e089bf255623cc9878495000a345631c8198923f43bc006891f1a2a02cc03c89bb21ee00340598079251e383e26790f50a0243fc879900b0fb2167607a853f0b39247e0598079251e247c2c08c039806003268ad0f51807142c87d491f801a02cc03c928f123e300c03484cf21ea140487f90f321661cc438681db20da255467dd29d0eb5300e87b800d016601e4947891f013e028403c84cf21ea14043aa90ff21e6096c398870d05b21d6c4e089bf13864aac46e898501ea03cc2cf900b015e14dc06d491fa1ee194e3ec90fe8167411487690f7016630ac329800d099e247c28f851721de43cc87c806d26660b6c4b388e101e6000c4b292ab26f209a4878887b2201247e48f826d21f5247e05990ee8d6f1c4c0588041054a032c95884988ca7003435b80b32635193629e930e8c134c3c2ced4470b3d02ce05990448723194c9508496816743b4059891f001a147c87c90f7001a087c03584cf266625a49648c030c12259495584830a16147c1c8859d013a04e48058d150162010429f88af092e052c2ec817e8723507402489bb004201dc859943b281e194432681cd038e17642ee90f120da060c1c891008b3b43dc00684cf2666259c4c28c030c1233ec2ce85370a7e14f480590fd037b0b140de4609899e147c87c933312d24b240e08e0f03b6))) (q (q (ReplayFast.packedGroup 6 0x3a541508ef48c130894aa08e8f03f207ec7628e91091600c40198e87024e0a8429f8ef528321822743ce8704f23a52744c6912a1a0b6c210841b0e92096c4af830f1d1215ea749ce93054243da747d5271d1d3a2620d841f2812142c9e283f5035a54c2004c53f00112df676382751d9d0b6ea868ecd1d3a2df416d950b29ae1c6ca7694090a1652dc3b342db85b654ec7444e918d221a2c3478e9105425092744c5791da50b6e20a842116fa0b34a868ecd1d3a3a2416d94d70d221054345871b277a4c64aa1857c9d133b34744841b08420c24a9d841516fa0b34a86868b2a7e1bc455382a101923bc457193192a87520c990553faa1a54fcaa0c1f903f612240278030aa7f3b34210841516fa0b3474e86910d161584a6b93bd0afd3a265be8ecd1d120984743553b896a2df4766950b2a76535aa9ecc2701922f8aa9dce9d082a10845be82cd2a1a1a2c9de9319009e145ca41946eaa4f0a847774b7d9daa07ec0fc92d70d221a2c2b082232a1a013401895271d9a3a0c0fd81f90446013401892d71da21a2c347853f09a22d8c765826d04d23b64767851f262e17f476b8ea90bbe2df2a93c48b1da53b1625a950a930707e40fd951b25ae549a004c4d10082167c05989830012235c0654ea39e4e3a8c1838efe892f4e347624163a55622bc0b18496aa731c6c245876d2656107c34793b510ae54de414881aaa6b0894a97553388362292a98c863079d54be38d841f0d1e1db4382887b10ea206aa96c7052a5720a444c552985023c72a93c03500763a3a45bc5df116d548ea91952517c20c74612552586320c9c5f6552397b62ff41998bf0aa43105420f941529ba015c1cd551f90f62262a8ed51d09c2135c791551d9e4213b4795551b807200d4743550daa1a544c76c551990de2262a8bc41b11454ebe05893aeaa27106ca8988a2aa2b28b431c8a26aa271054345951190da2262a87c0c917b5543676682851cd94e563929394aa171a442bd40978162046404b550980da4eba9a6c05926994e562a89394aa0f07e402b817eaa0b1db4995550384ce3baaa80c63703f21a2c34781fb1e1a063475885fd0bbe071c52e8a59006106360fc868b0d1e05fc0c6817ca9ff1c94a7854fd8eda2292a7dc1f903ee188c0db54f9846e0b32a7bc06700ca018c7878efb25523b02a7ac28704fe3c249878eeaa9e71c9428694f18aa212ba2acc1f903f61562a77c7430af553b634887430e8e15eaa71c1f90836107c0fb81b7037e078c1e644918922133ca7192a5093153ae093853f17c953a65f180c31acd539e1f7895ea9cb02c408c80ca8137539c027804d00965394a6b83070136318c0b281671a8620f46b8409b8136413c5f254e7809e0134025887929cb1054345841f0d1e0e7c3018d4302de35c2a71c68b0d1e05bc0b28d7118c619b42fe46b78a861adaa70c9cd259a1262a6fd4df00b6013c73754df9cea013477754d583f607dca6a4f078c420f3a74ec4150d16226a16dce9d05be0b6c7834e9d8d221a2c3478e9d05ba3a9aa6ec1f903f6090411186ef0061536e2228466a9b3535c28b94d904c209dc73854d99dd209ac73754d7a9ae09e41368ee8a9af3bd41308f04a9ab04d408953098d5610ec98448b78c1622dc9c354d38eaa534604393eca99f0e3c11f54cd8192080a3cac78b0f2a1c12a65c7250e4617ea4a7c93d129d1dce3b98692a9931a6ca1f54c78f261e2438248319062210438254c5865a023409741a7834e085a0d8c4570362084a2b3c7990acd530e34d94aea9831a6ca5789930d7d52fe34d94af13261b02a5ec8e9136d52ee10682b1921a1afa156c2b108060ab29f5d3eb0b0552e62d393a6a95f10c40608202a45f48bc7f084d724894e563fb9394a38b172c31e85e8a31f10a418c94ae9f3b3e748e28273231d0c4642d88a2861b0c4420c830ca96f216c9ae54b590b64f62a59c081099952c618b94af85160abaa56c7990abd52ae3dd94a6a953254c34254a788ba22929afc6a726bd52963a98258a93f1de4a4f415d8baa0572a30c4370d4e518444c54a387fa11daa50c6a7293f10dc44d549d88660fdc23b549b80fe095aa4cc31d05161df406482aea92f4ed42c0549588a611da05cc5350171524e3938240a923205c2eb429b85360e02a47c837073152361fc8476a9171c9c11f54898b764f2aa0fc6a3283d521e2d48144a90b24a44628204a90720d444c548185160c74157547f8a5a157aa3ec837113151ce29a947284a309449a0478d8f2e1e34382547b8b621b42a3cc34b28b503461a693c2819b03440665477851a0d0408187cb08ba0c3aa3ac673074103360668030a8e703ec05c5471906a51b2a37c725096151b621e946b8d4e2262a34c17b0bfd519e49e8910a8cb1d3c12c47bd8f7a0c2aa31c26523a92636485898ca8c3114c23b8871114550ee21a833f2875517e2e6862ea8bb131c38243b184920ec2a2dc3fd015951662d986cea8af19cca2ac6a70d99514e353943ca8a305ec1cd544d80fe00c2a25c5b3288f1a9c367544590fa2262a20c44d07e611daa13c45b284d50fe0b282008d0311cc20c82ce8a931a042a4543d8cba1b32a1dc44f08f150de1b08940a83b50742a35435885a1a74064816f040950ae3339422a84f03fc93c54238d461b32a0fc6550d9950764be8906a8371cac11f54178192) (ReplayFast.packedGroup 6 0x2ac001809b069a50ec9a5825b01563b1c1e9851f1d11026e05584cf002a012416d804b009a013c3fa835b05b23a0c04d83d30a12147c28d8ed31db2539c76a80710e6a3a6408d93ae87a73aa4768868b0d1e17f44388ed70a0a177c0e38ed5178232fc2cc8cbc81373aa47688ec7082a1a2c20f868f01361c8c1cf86031dbe0dfc2f18671190e071c76b4003813a017c0258049009a013c00a80030fea0f4a001c0ab03f607dca1d81131442141428591b3098a000a510c1f703f6044c16d80ab1442146c2cd4a2181561a445108eaf1d5a1474a774a2183ee07ec08986912892160a1e9c0ab00be005402482db07a60d6a438c68f031218bc34585fd1da63a7c76b43d380be012c026804f002a062420d841f0ebe0f4c43883ff04a60f52438c415083e182641b839e87a71d449c988770c11027602f801500920b6c09f809d02660d2c1a0834f07a628840c4841b083e21c441b83ff07aa1d542cd43d380be012c026804f002a062420a841b083e096c749809b0e460e7c1ff942507aa218c1e986099d5a3aba04dc01b003a1054345952c80bf062434884150d16017c777809b136a3bcc05489bb01463bec3fa8f030ac218243d283412a3e156412d8e891d8d18260fc81fb0c113c0e34785170a2a5504280862f044a000e74480029e03105434587a50e46226277dc1f903f61bf437f80309de701ec04d89b500be166a744cecb04ce3b6204dc05f1df63bcc777805f03121a3c05480a3013604c47448ef10a16147c317818d1d5e000c13095011e213a2634881f903f608947444ef39dde017c77d80a92a8208947794efb8d224c52778d4d71de13bce28b94d91de33c4ca818efa9ddf017c34887271dfe0904165931505b5017e02f813b027e0b6c03c84150d16547ca6e4e9f9d5254c4768405f89220624345868f0156028c267851b0a3a141402f807500f218bc0c685fd1d5e3ab43938eff04820b2c74f8f251d6a3cb4a988f369d3f087c39b826d1d3e3a2c7888f0f189a3ac2756c68f0d1617f40c4862f1d5a3bbc77895311de6099c79b4ef19e5a099c7784eef9dde099c7924ead9d6a099c7564eff857e524a757c68f0d1617f40c4862f1e063c0477f8eaf2a6318342ef81c719754f3e39593ceaa5f1c848145527884210540fd80db01be014c167550d89ae12f2a85c69127464e142c15439827650e2a79c1f903f608940438030a9e34a3c2bf54e78d2207ec0fb811305f615ea786c2f300fe4a3c34894f28feb1a443fa8f0d29ce200ca7882f329e74c4c2bd54f1a9ce3c3440094f1026653b473654f19e1a539c40081fb03ee53b476c8ecb1cda01d408983431d1e099c76354ed9db209cc76554e79e1a1fd4a7354eba4ea119aa73c2db01021a442bd82db00fe01d473687ff28313c6678984e31e1d3c363fa8f1910061ffc2d694e70b6a0b6c00a94eb1cda3c3476c54eb892201ec05581e90b393c3627784f7050a3c34a798f10a9cf108420d830f1d9a3a647418edd1db209b404b8ecb26263b4aa6ac4ef09ee3c8a989c08723653c6678c87f5a9aa1fd43fb87f905b61a449898e6d26225062989c691262553767668ed904da3b2aa6ac7f90fea0b6c03f8075283239b29bfc1f926fd509620d841f07fe21dc1ea5419a8323bec1428f04a83309ac1398f129e431a2c3674f198d2215fa762c023004a1d0ca97453b8a762512751c9ab0d793a763b6874f0836107c38d95352656215c1e74e938e361d9a748c85b0c593a1e16d8ecd1d0604640918e9900ea39b2510c4150d1622622ceca210b3a13542758f2a94433c8479284df1e4516762ce8f2c8c131bbc378803089231c94027851129e10b6e16d8ecd0922088c11294d689235434304804d09223a4c76646098922543476681f903f600c4141827904da182405186ef144118262488ecd03f607e4018826d05061bbc2ac809b2a1a3a7421084151d0e182416682431d9e539c7654e8784da09e414180a9144315647638ecb1d9e090c1f6895e8c131bf437785c30b721e922cec4d31e6d124676c82db8136543474e86910842106c38d87ff0a3a1d9c3a187490e8e0c2ca6a858281373a7416d8609013612447488f328923543416d809b0c121d3c7668e9d12be1244393804d04860a0c1f78f188923026c7438ecc8137543416d82252a82026c762849109b6139c79044919d8a026c16d86090e9e096c16c8ecd1d06049c3d3950d044a550412384911e423a8c39a806d275d12460fd81f905b6089424880311d9a18241838e83024e1a44345950d2a82158429f814514411246766809b0fe23a7416d950d044a55043048e911d06049c2ce84909d8b3b3404d82db2a1a08940fc81fb091600c40268e9384f23b1a248c04d1d25026e74e82db0d221a2ca8682252a8215843048e91060e3b34741842103f210540fd8f250a7e01042cd848b0062013402582cd1dea3ad415087190922026c6b384e51e6d3a4618386912a7215f2744c031091615f2304ce892a1a0b6c1128ecd03f207ec3048f332a16122c018804d1d0f09e487b4609aa1a0b6c112869103f207ec304804d1d211826766950d05b63a2430486910d160894aa085610842105420d82cd2a1646cc1878e871d26040ca754e939e4a09e47774e918062122c2bd460985323a3c3048e929d1f0134a6e4609844a5504747860909ce)) (q (ReplayFast.packedGroup 6 0x1a2c20f868f1ce2063473580331cd2071c0ee8e731d5a0f2c0f88263074e3bfc45d94df0bfa177c64a41dd9cd639a473c81c71ce2106c20f868f10ea18c41ea8e81075a183c0f68c968067000c0c68e6b1ce2141c73c841b083e1a3c0ee8ead10ea18c41ea8e810e7e0eb430780330b3a3b144534033800621d474085071cf200cc02c8e750fea1b4a0c6c0031ce20ea40c68ead03bb015c77f418d8006141c73c81f903ee21d498b81dd1d0239bc39f88dd074623cc73a818d0fea011c00a81b70c0e1b4e43d86d31cfd23ce0fc805907de05f246ec68f03ee4b040dc80850c590ea600184150d160ea445d951f1d5922ee02d8efe8753000c73485071cf239d43fa88bb10f63ab477f801510da39cc73881f90836107c0fb83cd1d0206fc1d4873f0c0e256245dc7f50006141c73c8e690bbe011473f871526f225744ef88bb10ea3a04408881e9177000c20a841f1d5a0e6c427c2bf28291fd600185071cf2133c269809b1ced0f0e76d8507000607e40fb884f0fea08ac3938eff057e015ca678015006608fc1b888bb29da537c73d8e791cd239fc38684eb20b2177c4ae88f12592277c9e093cd1cd6204474083c3036a06fc0e0891a91773b6c3fa884f1dfe005420d9393251e229a3fac7f51dad04de786807f026d1fd6001898311761fd400a807f1d36237408a81170ab23a5246ec507109e000c4c1899d1d7a22ec79b87f5010e3cb430684e11dea00e40e5806327751fd6283884f0006260c4ce8ebd11763bd401c8f370396018c34793931e8218c43fa88dd1196025426784e113ea3cb246ec60f0396018c98e88dd11e64e7c7969313276a0b6417983a31d3623ec0cc47f58006260c45d81150fea3a6c08b811f1d2a3ccc162855501bd26760fc868f03ee020c1e483bf255218b40df4137826e1fd245dc27f1d8d213e001884f1176267474f48bb9ce62c9c73d484f80062df42838eff057e015c02980150066016c94788bb10064a74736800316fa3a847578061109e3cdc78e8e951e4a13b40ea80b1022e02548c488cb1e5a23749f49312909f0184a6a82871d663a3478b8f1b03a2255408b884e91772df400a928f1d1d141e0018415083e22ec74985070e4e3bfc15f8057047e0e6c43c8b7d1e1a3afa5becb7d1cf639c41388e729d7f1a4445d85071dfe0054a784eaf9e3e0a1c79f4ea19d4a0a1c75045079d2622ec00186911d5a3c347578e73164e141c73d4eaf9176000c7498ead1e1a1a4475785071d3d3abe45d80031d263ab47868691133a141e43885070af93ab67578e6f1ce2098c7394e939176000c749887f1d593a4e20a868b0e4e3a4a756c69113063c34a7886912622260a2acc1fb0ab13a4e15f94cf11313a3e3488f0d0afd3a2602c937e93073a4c7448e7a91773a3c2d78ed51dae3a3c09e8ead0e4e3bfc15f8057117621fc43c9520917708fc1b881fb03f24b5c4c18ed11db23aa4139828709de3b2c7679393299e3b8c76f88110fd622ec9e64ead9dae3ab475f8ed69dab3b5c00a8eff1da93afe43f8ebe9d373a9413f8e9a9d7b3b0c13f8ebc9daf000c7364e8f800639b44018ed50e4e3bfc15f8057047e0d741fc8415083e0e6c43c8ecf050e3b625becb7d1d1d3b56756887f0a323afe4388eaf9d5e09ec1378ee89d5f3bf41328eec9d5b3b1c13f8ed89d3f3c7413f8eec933b0a1c4ce4e939d263c141328ef49d2709cc13f8ee89d1f3c741398efc9d1339c41338e6e96fb0a1c1378f04964f09f41438e6e933b39ec13d8ef490e320043a48e928feb07ec0fb82f302251ce60ed80a28ab30b1406c43d38e4e0b2c120405f82de2c42001c7f50ab2000c03b81f903ee20041e9822507921d24a2495411dc6257c7498edd1da21ce41d184cf0a3e142c02f8ed71da606dc99f860b03824edc75440038ab21fd44388003133a0f4e1e98eca933b131402581f9082a106c345841f0d1e089403c87492a82257c1e7886d10e60e642fd818490e3000c20d841f0ab23ae41e98ecb044a01e43a4954112be0f3c3fa88011d2621cc28581ef10e11fd61e98ecb00f2000c76682db1d1e2df21e9c0031d9e09a413183d28b3b07e40fd8b27165600c22acc0031d9e3b6413e828307a73b1c2628ecc80071a3c00181c103ca07a40ef83d30fea08949c995410c623a242ac89f50b3a3ae47698ed71d523b447718071116d1566112954103be07a40f281f903f6133c04f85590062257c24583a31d723b4c75480711da23b5c306899c9d131d24510c3f512bd1fd63ee87f487a701d403c807b07a61fd6a6e8e89098a3b1a1e9c6910fe9000e348800307a63a7c03a807900f601dc75f8ec104da288274fc3d3000607e40fb82db009202a42ac8e8f1d3e3ae40db81b50786017a74fcef125c63af476082791d853a3e1658e8e94433b0c3facec50b051f7620a868b2a3d0f4e262800303f207dc75c8077036e06d41e183bf1d8e0f4c74444c5809a3bfa1e9c68f00be026c43f862c80bf1a3c285851f0c59000e02f801500920b6c001876d0096013c1e987f50d221a2c2b08e831da23b54790853f1dba105434588991dca1f7472f86b910fa3b5a001c05f0092000c3fa8691009e1a2c024804b002a0b6c1e985611e010f4e09f80ab0a361414438409d90021c6c3d2409b90021c6c950400380be005402482db00960134027868b013a) (q (ReplayFast.packedGroup 6 0x411444493030f5a1ecc5be83cd079e19d41d4932b005e06da4ebc3431de6275a958d29108d14a8693a820ca53b06240f852878886111467351cd8376085a4ecc9d900fe49e2777c6611ddd46de192833d1b9146ce1cd83992a0e108a660ccc1032a31528d8c41d08260e62710cc991c42064468050f58cea222a82cc36910353a061cc839b00ae09025d7cac515921c121e4cbaf17661c12088c45d114e0a340888e8107920c4a828c85b25cd275e146843913ae0c3c84782cf044a02d403f9527046e40ac94186f7209f0d9c018504787be2cc2822c83b1105409e21c928325360da43824efb8d52127c77d85faa00f457c87b826722193d0e823904504ce41427a0c4450882340279fc325066234e279cc05320b93c962218f249e6f01fc4af4f339b560c848248f2f9b563824a4d8f2d84920c848834f27a09e403c890811b2091202e3b2880a9e4b11046cf4f218912122c2904f1f8fba395a78ec2910e093c6e93a84649e3310e41c291b09e2f009c0dd4f139eee441c788c07904ad3c3e146843900064a1c1664f0d86b244ba784c33d0662360a453c45f114d1f1e3e387049e0b21749ae4f038d660832780c4570845394e0298e529dfb0654359820a9df71a342af4ef782f6180277ac3eb08d5218611582ac8f6b215c43087048f5f1ebc3da87049de710e41a182391de30a341674eef898618ca776c7b10f6e1c12775c44b260902ce26880b28ed3010c3b445598a3a1562774c75523993b7e03693be9cff14b473f4edd88a239a264bc6af192d1a4639886908b3b3ab42ce4ed9864a549276bc43729451ade08c86b68acf1ab42b34ed5885e50fa765c71f256112fe03884be9d8f00fc96343b9808a41621b1c1590771088611083629d8b10c474d4ec38876269a48dc6a512351b4e03d86d29d83011c9654ebf810a53ea75ec43729293ade3a3939c9d6b13b49c747eb808a1faa759c077267d0b1e02982c69d63114493c4eaf8faa1cec16f876b0f51268e0fb89a29d5b122ca794ea780b6401a752c517204d27d604389f49d43114c97992c511453a7e22881a69d3b1a642c686c09d371a84a664e978d424f84a664e958d42119c94894cc9d2710ec0bd884307351e5642b88610f293a3e29685a50afd16ee35285bb0d913a36214833108c93a2e34f94ae8fbb1a843ee4e8188b604441094e7fa866158273ec85d079d39ee357869b0d7d1eee3dd80e29cef06cca274e758d4a16943644e73a5e2082a738c3df08d539be3598191041539ae32086c293cf0cd44f34e69869611e2733c10124f1325e31c928896fb117c4514b27907a51a24f2d2f70d8106960d284570795269e41b8896933b10dc22894a293331ee4071498386160c3c05a944c92b31f1442c889e923714b42d2856491f7164409548f390b6221246ec85b113d097e03f825e91af1a942d286ce916f1e8c97648518f7e1c123fac5a727dd1f7606182028f5711743dd88a0880f21649d043b788be038c45187b327410ed61db840707691da62f0837f02e11b86028939727f51b4e282943885931c9c16482408d231c249fc468f80f227922d1d4090a161c7c990855b204d167638f84ff236e021c25889f30ab71aa429692d48ab31d24a2185bf0ecd141e03b815303b606ea24bc0790ea64fb21e9c0850c46538a1e1c5a326a10f0603e81be8753009499a41dd8a1e53fa09bc4150d161db409b418d82de059c5dc4137830e545a01ac70d0931000e76d80032a263b5ca0c813700660b6c04395131dae04dc01982db283201fc01a4137826e3c4c13f8eea826f0a1413b8ef4806b3b5c34885830eda544c20f868f28321d3c09b92e3031a0a1413b8f2d1d4a3b0c77a848300ce0474393803305b63a540128015006a02c4995824304820e341c782991d6a206c0e1814d07820b6407988df11c2235c4578967119e5394370950d012a14dc79284cf259d0636a8981371e323b047878f1329ee09fc39a8eeb097a1c9c019896d05b63a1c74588d3002a00d404a94f503863ac209bc137050e0a147844137aa523c4a019c05307a5000e76d8003078600cc09b87dd1d5904de20a868b11321c6c15f8837047d00ce348813710e21b4c019855903b900ce36983a90066211443a886d031a3bfc15f80152a4107761d486d31e5e000c283887103ba3ce434881370d161a3c75384cf0066156ca8d8ef70b3a09ec0e584971e3d1b4e3a4928f05ea00940418e9d04b116760308e971e86045c87a93868ab71c6c3a48871099e04dc348868b0d1e3bfc15f80571176005411f938512be0fbc7538f391e5e3d0c75b8f271e3e01840ea88b687531e9c43881370d220ea42acc5030afd0ea609b83a883bb07ec16281dd027a148c02a855b01c10ea634887a70b050776162855901be01542aa8522831b3bdc7a1827b10ea3c7a019c71b0006107c3478033044a04dc43887491cce133c0c68875271a21ec7408e6b103601a40ee83a3276a257c12c8e77004a3b1416c873d134e1c1473e89670ed2274c3d541dd8006063443a8e81006621ec73f8811271a39ac283868f0c6221c4267813703ba021c4288e76831b00cc4388003026e141c347818d1cd6020c1e4936103bb4e14a858691133215fa0c6c0330e9204dc348818d276a096417a8582831b062420a841b0d16107ca8883ce8067000c2838e790836) (ReplayFast.packedGroup 6 0x10ac12a869f1e3d0ae699e80152671094615c803f29da0ea43cd82cb106e44ac3d187a10ef210e41b8845d1e1e4c2412842cb866e0b2a1d4c2b9051a00fc21c82cf071e225a165c33b1c850ae6a7694f91d861e8c41b912b0f4200fc21c837107de4c244ac8259220e32bc12882cb05723702165c419044e4ba442842b9887253dc16694f52239094614c82b9059653dc877911d0e2e011c11a891713be208441388110bba44b443b9122834738246d58f2f1e663cb407582571a1a043e0d1821481af035c8cb94631f6d035e7c8827304fe461201fd4ed01ae20ec0878251087220dca71889725ce44ec767829906e21e843c882bf058a0e7487890110e2e00fc11a891713be208441388110bb244f40bf801d0096409c3a2935884ab10ac78f82010fba059c65b425184aa268c1284255906e0a3421c836508aa0e648d982bf25e90946652825129b1043e06b810f1075094621c8250821f11749738837259653b41d48b5516b20a3421c8841112e537c3c882c5083e409c08782549077035ca7681150f0e0d6a3e4c69f08561e5e0b3820088e7099c884425581721f240188255062508de33a929c81af10e411b80d704a30c1434580030ef220dc44e40d7822a08dc12880d708e653b43cb89a3066e446a3cbcca5289e3822239c28d299a01d403c830881af094411b94ed07522d645aa80d729da0ea45ac823704a24b9c1468115106e4a5c96584730f36275c84795270f2d11ce71a80c316aa2d6408a8e430676403c06d89832672007c3e4895f0611094622e823681af0d9406b81a904a108dea76843929f253f4239911b1d9a0ea4a0a8f1325360d9441b933510760e641cd95010f6a08dc97a9307079d540621c8423056e0e62a7fcb7d01c61d2c73154fda9da53e488d84591e2553ee41b92969e273c4c1d489a29e2753e46d58e091e263cb2a7cc337064236aa340c79b0d0153b61fc94eca24b3ee48eb826523313e8621c838522493e467c882671f4153de25993d700aa0b32a7ac38f071a44ac2f19070a9e70074017817ea9e3114423b54ef8f8a20c2420c43910821e8444b54ed815a10e423b94e3882e537e21c88371d860afc1cc54dd818607faa6cc3e31c1120b62e98855105a41629cdc78d2735535e2e58e72a99b10e43db94cca9ab199431954cf89aa3f52a66d4f90145528e249923aa24b0adc211508b842e01f493c4caf95de3cb459847b78092028a3a9c4c30af511ce3db843908e636ac5ac81150642446c7668f1306ca108c65783cf0ea6096c03f81b1209203ac6864cafa2363c4c1b2808304b61d24892827d050e43bc7bb8237211632ba789c24704b23c4c3a4828722491ede21c84731b5610e42398b59022a0c84796911b1d9a441c704826f06ca0f2c7bb8077195e067c3db4ff39fe63ebaa49c2491c4951a62bc915ca89f02341f18f7890a3256442888a4a89b513413d826f21d951367ba82631ee550fe49d8900995f10e403b8caf01453a1e8ed8faf04f646420cec217033a49e2657c237195d035e08a830525ce07ec0018e8700621de406b9526a623020c94747b78872108c9888177051d1ec603c895e8f2f1e5c3d887b7204d50ce0af839ea84b21745be54198bba484a779c63703b11e5e3cb8ef2a82b0fac53352898c7a4a229fcc86303660f3a9f5c18f076546de0c48216a253020c9f55051a80a18ba7f9cf9f04ce3fca79fc44107c2119a657c04b072d268e1f583df193121860468091195d202e22e89a3042e49e40dd82fb20a1200e1b383988fdb10eca3e47878f363b0a3c1d3e103f91b563c386d50f051e2e3c5852e8faf20f40bd839c87534ad41d4419d833a4c121d4c43b106e0fec08a8ec311321a2c35691b71e7e0ea41ac880302e605dc405912f0fae4ef444591250cea19942e388610fda44823ebcf3f225e0fec41b843b1d862264356880302ee229444f9129082e216c1cc88610fae4174892480b81c6117c93c876d25364c1437787a490070e741cd8727082e53f43d243a9822a20dc21d88990d5a46dc06f8f3f0d121a1c76187930f124fe480787b926ba256440594b7100615ec42983a9099946de41b843b11321ab43438ec307f6045496587a10f361e44a0a93f9236d505616580db073200a40158417080e228a8dbd1b7022a0d6c80753f981862e0c5c38959080e416438243b781c61eb41db53ed8b22396a993c295264d4fa6071845f27bb49e42b99164a77f130c29148619b9221847328d2b121e3c0a9cbd2b10fb9398e945818690c32494481843b1e12360c73180c1272e210c0bd8860a76f10ac7128e5f08824ebe9f087dc9d1721149ec4e639b063a2c73153978d5a1aac9cb4e1d86b2446a430c89d073a1de44304dc19b82092470e49d988be2762937c0c324dd4e8620c82d4a73f21149ae539d8f7222929cbc42b1e3e1f747458d74a7271e64976538f88561f729c3c1e3042d4dfe2618580a697240c1989342845708ac1ce5343929a11a299fc229209d04463e58110a66b0a44211483b887208e441d8398a65701d4053531588be039493c53118872108c1cb8237051d4a4e9498912a60b04349a152f188960832087c10f27b94b9e0fc836725054b2e11b817707393c0e075844b1e05463e8c792c7924e241a405c7b90b5a0d4c40552c58106096a822c45906ca1d9497492df10ba))))) (q (q (q (ReplayFast.packedGroup 6 0x11e623c8e20878312bc300415982b2108a013c027078111e63e38cc0878b524c6e4436f851623aa19fc45f284a0c440dd4159878a0562165c7e31fc50ae6220894e8347218423c82cb067e00fc1b7843d116e4ad415c872f292e446c1ff8d0103453cde8078f77022e412223cc0e316fa1d2c22f81f710c20b2c19f803f06de5094a4b8f37087a519ca318479223621d498d4d2783be085a430c33f06de114ca94447990c211e420348618dd64cd4a6b8242804f009c0108112867f045419f92b506b50f56114802d004606dc1ea4479803a090a19fc45311460dbc19f84531a4e0fcc1eb8861062210d401f884510a611e4a338115292a5504428549590a2550c57554678f4249de419889688f32a7c5888aef16622e9c225847890c3114c188836f067e10d408a81f716fa038ca1289d91a4e21dc43a83fd2502422c10b85730af206ec1b180190846028c159852910c1349e1b7843529290dbe1b78d27022a00fc1ae872f292e49dc88d86ad2a0608fc95a895904b24c6c43a887b23ab228c20788989e6f117c79b9278903307dc94d91d488f30d84a33436f88a610dc23c81152ab105660ac881906dd55761b0955b8892519aaacd2b506ad555e35585faaaab114410b5553845a360aaa8c1672109553ea0d948b112d54b621b844d2a5955361b09286aa9710dca41554990aa174c316410fa60a043c01851c582d24712aa3c28b085a22d29f5c36107ba4faa1bbc3dd07050aae49288b506ee0aaaa95c43d2a5555161ec8f1aaa7f49d4a715463887a4a6a9dbc43d08454dde0f08216929f0f644a74f1fa24215cc94042b9807e364467a80eb20920454a9f82b89a03520c78f872f1a024eda943c42f28c53406943842f007e241c48188e7129a11941ec8d011b3e385c0759376a8c7518ca765543a5362a6c0758e98aa8300a40118112a86f117c0fb929b286e226a9bac85b26e953fe9c88ed487670f741d954378f2253fa9bbc0c311f524e62239436926710bc49989391282231433e8ed4a53f4a7c76a486990d24ddaa9fc0c31be522de21e88b691f70ca447d4f1f885e53b478f42b98572403a9cbc42b272d4ebe19293aeaa771e6c16753b79c4a0f649db5539a52253b2a9ac3e7070e3b52a98c573042554b61f98474a9071aaca41546382de518a9bac65926e954a621a8478aa4b1e6444a5521906a38eaa8fc19103ad49de08a9276aa37101ca81c6ad2a05537e41a94deaa2719bc0f7551181c60bec940550d81be403a0a8c16102a1542e9c99507881e4e72a81c79f25db20cc44a484b8d5a4bb444c878f0f3e212aa80c3d71d79370635687990a5a3702a77c83529dd53f641a8894a9f305940b78cbc9d3752049638e9a86eb0dd415454f7a4ea3bf2a7ac66f0bf5340667a83d91a01409e8138904a9af2064a6b54ef8cde222a180c2fb06b102de18080b6853724044828941126e0a6a45ec16102d622f2779c08b1de520ae390824285d70db4415933685cf0bac20482e69d9b08b476649a5835a4dda4a7c9a5129e119241cc839111553b6217869f02de0802a71c44108cd3bf62248efca9bf19bc44254d9920a24dc1c05467832a1acc1d994670415535e00c836ea99b53346ea83e9193153361f183db1915525ea4b8dd507ca3822a4bc3db07be3782a31d29f070544e6014801b01b511ce2399138807f4ad401f482782ce3d4a411c43b29191b5e41386d71045517621482aaa89f10a41575415906e275a9fcc01502fd4c1e983855ca6b30e6c02b839881bb007c00a80dca67b3c4c44b53398056007406c529d8876210c355889ca52f0124a21499592162652828c44108c93c2626190509a4f3c246b183351c851f1e0c9818f1a4d0a4ea4b830c81730a4c05c430b844e089418547758a664b52395d467075d15761cb872b048111b63e187c6807f00fc2368115253a4a5c1ac855d201e1dd4965c6ad0fd9157601f81150ab94a5e94e843b007e11b408a929727261dd41a9900ea53b10ec01f811508a64a7423c4f758d524b52430c8611ee73e0c7ba82671ee54a769ce8356a52f10ec9c980de8feb1ab43cc87f4a4ef037c3ba900e8abb20dc21d8ec31132157406f47758182030c6ba40b7816e1dd28eac6ad25da1e3ca7f51b38492424a8cbc5d50d2544ee2148468a11f2444813c8ff03ad3ede2bf85810a6651727c8c45727f13cce5c18b8700611cae1cb872b07353cbe04281ba9e030d947804f2d8d6618f4a6b4f1387321c9c7404f0fa58e0aba766c0c11ce70a2c1544e3b8cb249da115c15f045537069f7855f195f01549a249d78cea1d9444549a78a7a3b024d1c6a90abd245e2cb812e91c7114c9ce484188a611d241dc27d23a91e2e3d6878a9017241c49382ac8f2f07d40f58665037d11b6190832d1a710e1e948846686cf172c12ac6b31ce509463df94ee807f53b408a803f04a21e5c3bc879b06b6000c12a838708ba4a0a12ac03f29da09443cb879b0f460b1415f83fb106e10e41cf8367062a11b4215880b129a240c984825490170454a768251007e1e5c3cd835b0ef21e8c1628003060a0c541eb83fb106e11b4232880b1e8111b608a8ca51c8638d404685910d42030c0978f4508da405c47180ab0a22146c300890302be53723cbc439134d11b66528e431c7638d404681670b22030ca6e846d025d0ea634f879684ab) (ReplayFast.packedGroup 6 0x38d41168645232a1c1e95a83548dc71b8c2498ddb1c6a08b432291be8dc748dc8d7864510c11b8681295a10e361c843b186e31d8624b494b95031bb238a46ad8e2702de08b4064877d211a1b8481646e390e621b443a87630e421d8438d871f204a350438383e50dc61e148cd822d252e22543538d6c8f0b21cc43688750e0e1d8c39087610e361c7c8128d410dc624b444a86a71c991b8e1f283390d6a22a490e92212426487c8d391f52112011c116849b12b625744e489df103e1b8c3c285370b1a150c90d9033027a171a6f5c22d233535066a088a91d86294c6f5519ba34a466c2ee919e9a833b0c49692972a06379c6a08de50efa48fa8ced2b124d94096ad0871f0e361d84390876310ea21b44399024a1d349344f593b521d20e9c8f45089a8324882812cec3125a4a5c44b9503112a1a9c8128e431c6e378c6b28e2f1c7a124c1168645235540968ce8ded1c9e35bc72483e502de08b406490890dc240928ced19d07ca0f7c42e8dd6a33b467422095ab2b5e56b4aa986451bf556be8d2919b0bba35f4ab78e58ab5748348cf95ab045a35f42498d76ab5737ec2498df4a33b4674906885d2b55554eaa98e00ab57387c2498e18a33b467470f86451c49467643195ab233a56b46ff863f1c0156b611695530c8a35f2ad5c40f082227ac4fa83caaa7354e423255a18e3621b4ad0519da336134c8ce4fa7a3c2134c8ef4fa59f76134c7de4f979f4e134c7d24f959f2a134c7cb55a98d1a1a242fd55a7a9e202b421a8356a4d749ac6178587186d49ae2ca858f1c9148fe91f926aa54b4b3424e5261a54a1272613c5930b32309a90dd0f724c20dec90d55a5827e02b2ad1c9f510c64ed29fec5dd27f94fe68e1827b2439499e01093f8a47f499c2ee923ea36b46ec26991b4ab4310dc44b559f831e1124158559d9daa4e4473745ab8b561b2aacdc333227551461b283ed28a1546e4968b7d0f1e546aaccc4372725565e3cc892ca9bb1e7c41f889ca99310bc100546780fe4b72993c6a129b941161f79044a52f10f4a33420f8892083a76ec139252d260e21a8edc821310bca6440b9821202e23e1c7c3264d108621080030ef2105416941638902058a185c30b130531360368c4c81ef01f407b49ef890227ba74bc4311d2d04de37a813699433284714864719393286325864519415656431862ca9af188ca6b55938862080aac8c52d0abd563eac58b6d0c722da2ac6c6750cca13323ebc3fb0fad562e31f8645172947467628d4c9f673ecc13291d0ab131114737531f888a4c7a978c0eb25e1535e04284cca737525c3604f518d6224044819273135a083409086c09e6f3cdca6b8f5102463fea148c70505224e6aabac42b25f53f9e7e695751fcd561e37484ccab0b1a3434485feab0710c41005581a56e0d4aabfc417081e0e62abec15702fd3ea613082771f510b3e11182ceaaf719d42944f0183ee3c0274ac4311d2955e605d95778856080a167c227059d55d626a8fd6aae71a6434b8e30aab71a6434b8db69ccf399c19b955aaae34b3c25588b10e520e72a31d463183d38e6ab88ca10c8238e2ab8c6470c72328aab7c43106563a5aab6d19523a609947da455f8d5a157a259c7930f3212ca7d5d56d1f5609847cc556d84ee09ac8c5556b81822aeaab4cbc91d8a2f42ab3cefd1699559668395639d8a3332ab0c0d30061503e393940eaabf1114234555b97920cac733447388e643c2aacc017002a044aaa1c58f1c4d54a64c385e4a9fb240c76254f98e4a12aaa6bc11d02323d1216dd52705b5412e825913502364042a66c11b023e3d12a5dc07b293f01340535497921a082a158c6b10562082a99ac6af0d7d4a469489334a92b133437a85d6a927098c877546397ea0c645f24dfd9b523bf46ca4d919bfa3642827d29b209e108a99acccd19ba0c6c5e74d919b2234c41968bf09bfb0cdc6fe4bcb97960cdc99a4bcb97960c7c5e7533586423372948d291198e0c945e4529186320cc45e54f17a40a40c415391949d371ac422286c11cd324341064e67999a0cb45e74e218d621114a5d4dfd863e0cac5ed46138d5e184a6eac01f1e2d3646190831717c133d6343881a983353b4605d3911df908262258208841f1acc0ca820e97af14b406a85a925b524fe76292912275206622f8818925b1aaca7e480b81921df44058ec4876b25641da878f08f9212e22b8e668f8f040494043b59096546c20788a2876303243be8e9a853705bc14d94ec85cf4ad417383b1078a0ed46a443c588a6302a1dad2b51b224bcc3d3845311461cbc6ea8311127633d4225824917ae24b449e88451bfa0654a8083b487634ad4173893b08a61cbc1d888a306223b5c42294cd037211e43e38323078a42e423890b6878b06e423c9483030253e483243b1a56a372497982e7127634ac2258453114621143d3872f1c4a0f141ed8361076224fc4978bd71b06302e21a8e6897af0c5c71042e7834631045fd83231816114c451884525e61e9c3978c1907b60d842238249076224fc49782e505ce0a2414580e517d610d499a8bd706c2556c1888c3ca66b07dc0ac82129c430a2c1724d018d16527c0014cc1845a0cbc8cc494f82de5364a76493b88a2399a104d2731276250410482e1075d23ae111931a90c308b46f047238e361c8c44147c79b22339c6cf955d1b89)) (q (ReplayFast.packedGroup 6 0x183c8ad460b8c1a182c8644f4f9e9e41d42ee90809e9f17842ef914a9e7719bc3004f35a59e03547534ee1906a3b8278ec6a30d95269e2689399134d3c5628b871f13653c1e023849a8f871a9c3e148138ea2204a756c05b1d5a534a4dccb2713713be60f480a8892b125495589c107751ce603b87389ddb141409f94ba816701b408d80b293db0efc4f64e9f80da4f7a42bc04110ad00064e089bf25564c740004e87839a383a6e8d2a70d7935b69cc87ea964f015c98749cb827e02aa4cbc743280524863ff87668f031dac3e7878090c32484127485fa76a3c1c4fa48578a86126242ac85f0c591f4e0e9864e892b1c442ee853d09291f0e21b88988f3b1e7426a84df206d1e7681a84eb20751e1603c949e8e8b1b1c9d444bd82fe52740c2400189a214f438984bd0002126238bc7d30ed60a9c3c046dd97da0cac612468d9ee609fc13990ec8c0b27d42b592d484131114213836108ca08244a5459d82ce409c1d4440388860c9c234840305d1159622286b125f514be21d86a728f9125e22988a288eb063c98083dd211d0c3629692d0846b1c64930404380861c5c11a42959c1e183436e864f104a276c4cb409b80ee012c302400d899e1b84436874510e61d9c006801d002a006c04d8059009e11d4ad1825b12be0c343da87ff0ff60a5429787772b0a4b9223acd6d001a026c027887500b60772186c30d08ea493426e925a88eb13842799248861b3fbc7f284d91fb90776743826f10ad026e006801b003a1b843a284cf0ece35b443a886d10e6026c2ce804b009a0774a0495a310aa218c3d782911f6e1c141868133100202ac3e195591d3e0d4a186c39d0c021e1418689cb099e139493490af238643a41bd85e31ba10c36900827521ed07763c2924924561394926409b801a1b843a284cf0ece35b44398805013601340ee95a30d1a09d418641dd801a026c02486e10e8a133c3b388050ffe01341688873003600746b681dd0aca1a32186d20723fa134c8fd41dd8dc21d143b387fb100a1ffc6b68875281215c442a830d0b6a15ac38287770832104c23a8d9123ae098c8cc409b8dc21d142678767100a35b443984970f3900363708745099e1d9c439800d01361674402886d1ada07743cec79d10c2568c4e584ed23d209ac90349cba3be09a48fd4861a45613b4926479d8dc21d143b388051ada3f747dc82692b463eba2cec59d1fa63fbc2728fe48b3b167427984ed2465167691d84e924b5026e439874510da1b846b6800d03ba026c7f7924d0b3a09bc8f4409b899e1b84439874510da35b400681dd013613cc3ce86e1095e1d143b38d6d0b4e0a04900479d8e8a35b476592490b3a09bc8f2409b8dc212c425786a90e8a35b47ee859d1f5e1e74765809b27de409442bc2631f3d1e762ce8faf1ada09a47dc41dd899e1d9c3e68497091212c425785d90a6e1e7426c84e11ff23f944ea81dd1d961fec7a78ff51f723fdc15287110ed61e044e589df04ea3e7c111882b04820dc421c882505a6203c78e479d9fde13742d3925a892f125c7f784d72475125e26984e11fa50036439800d092e45ac3cac4d3229d1e163c2923b09a2496a3c2c4b509b22182346d1b52385159613182751f4e474a24bc00d10e615948ae86d3092d159600686e10e8a133c3b3886d10e61e14915924d24aa40f438a84e50bba01044308e4d0ffe1fec8fe925124a626a42a192a51399125e8b5914f09ca4592006c6e10e8a133c3b38d6d096212bc3548497001a15942df879d28221e549f7880104ea1a323cec79d17ad159637084af09621d143b38d6d123e510c05591e10aca504413187948acb35b4354874510e61e7413182690f2a47f44158ecb0ac90036267849700191a368fe8f150b4500364ea86e1095e12243a287671ada1a3409c80d5001a50443ca827504c6475a3cacef90b4646ea346c91f288647841318269237640948fe4497892e1a3426c89d522c91a36439916a892f133c37084af09621aa43a287671ada21cc24b868d0f2a20049f7479590e635b424b8b27240d003611280790f62003442b87951dda2022593cf3b04d209d48f4905f23851a367268559240e09a48f44497899e136481486e11e6a1d143b38d6d205a43dc24b91e50d1a2c9c1349200a05b098c13a91e5240201e4a21834900192c9e25a813328511a3637084af09621aa43a287671ada21cc055826904c6480487b8801105615962b2868d164d40a637084af0e8a169c3b35025857a3a9a7a4c1cb0c1a193a79cc2bd1e710dbe223836e9c9b14748144deb8e824cc26b6c875227d35062a1804129c226a2430d23309a649223c2c85b28111c1e878910904ca3de2371c04704691b8637090252b421c7c38d87610e421d8c43a886d10e63b0c49692972a06225435386e306721c1c3c288611a820f946f54d419be603242c484930efa40e491891c923f1218619c85931152191491f925b240e470c9fc82a72392171c09f8f488f0b0ce43c28def1bf203242c4877d1152410492f91c924111e161f2822d2346469c3be88a91cad1c1e3838d7b1a8a22a41f2913e8e0f1c1c6ba8d43115219141f2921c8e0f0ce4249870707ca3524454864524751c1e249870723dd1b8e3718d3f1abe358c6ae8645092648e4906837b23551b8e19786e31bba38c4116880a8dc70cbc371877d1bb6) (ReplayFast.packedGroup 6 0x2c427f3c48b0912431c8a5915909aa18448b8887322fd3f7e7e6866f173605bc7ee479789ae452a2aec55d1f9a057c0178025003a19d41fe80ad06a2029c21b899d28261e5a2aec55d1fa7068c518455d9f9a057c00e866f1736017c21983f7293a02b420b834b0ab93f361688b7102be3f5c5cd816f16220fec7ee8fc1814207d27dbc6ab0bf93ebe3b2880c801b122c8ae800d09aa45d27d2cec513261b0a7cccb9b02ce299a7cbcf8d04ca44627cad16b229e177c8424f63a89a1c1a78bc48b004a1234015858517034ad49924abd85a22af424584890d7e1b042c285232b1e122c2448585206e3f4a567c6b10d5e40a255ecb6d2b1e4cd2510c1890d8916b634a879d16b216b45af86ad0d562d0c5a5858d1442422439786af0b962c7435e89ab24e6263c77e8a8508be2df442291b70c2d28863ce8b590d562d2c31c90888b5b0b442d68b3c8fab123424494ac8f3b0b443ce8e7516c61e7416883a11436007401585370186036c7418abc8f3b1a9c2d545c5891a123c2e2477fa0421fa480746e38ae61b422e2c1f70d250b4624482d10efe134c26f91470faa007426780250dc62884052813f0f3a17140564a218f3a1f5437186f70dde2884726945a94430b44510877e957b1a9c9454a5d8c7e192c530479da8aa1e543ce82d08eff1f543ca82d114ba1dfc2d2879d957a2d623bfca5d0efe1e545a18fd70f39297652e86e30faa171437786f71c9a133c012801d2b4a516c0524a5d94ba1dfa55ec6451fae2d2a52ec2d109d62af23cac2d10dc6133c2458025003a12243ea80a7027e29742e28795159e134c899846388c6447a567d13108c644722e2c4cf0dc600949e3801d20c6029c16886f70dde122c244876710f621d42e286010c6642f255ec48b22a91e56168848b09121e548ae4a5d9442122c3bf84eb22a9288624484d309be451a3eac2d10faa122c26984e522a11f56245848905a2450c26c91408f3b124c5a542d1899e1bdc377801d05a2090c120879d0f0e1d9a3cec489228a1e7426a91668f3b122c8a942d18916454c00e8025099e1b8c05384890f3a0b445c0813f240613548fb42d18f3a007401284cf0dc6029c37b86ef091a12243b38a210faa133c37786f70ece007401286e3014e1224a1c813f124216fc168903123ee3d8c9024a21899e1bbc37b87670f3a007401286e3014e2884a1c813f12423c5a510c6e3091a12243eac7d502661ff42bf47d5a3fe13448fb479d899e1bdc377879d0faa248451040d1886a03423eac48922ce13548a2479d862a009437184cf091a12243ea8b8128720b443ce8acf246a498c81f854325462af23cec48b0912297426a879d054a48da52ed1bd0546498a3eac7d5099e1bbc4cb8a21803a009437184cf01521bdc2458489144213448d48f9504c20fd44af91dc94431bdc01290f704c209d48f18a2124291f563ea8a5d062a20227cad1ab04ea483252ec4cf0faa00740128a5d0dc53d8e2a18abc8fab122456783150dc6133c37b86ef004a1d9c5c087d528720b42567c4d504f246aa3ead1bd24c6499415187d5159d2e065c0922d09aa495a5c0c4db09a248d252ec5b5014d273e58e88a9166d22fe0c7819315311b8e7ef86e309c240f23fdd54b14b91dfe245848922811b8e5c087cd1f5e1bbc017801d09123f5c7ca8fcd1fce1ffc40287fb1d863fa47da8feb04860614389876b1f323d8c151877f139e22fc371827506fe3f0443d8fec9f2b3e5424584892082134c26f8fce9f2b51547eb90bd17023ebc37b86ef0916009400e8489091e1ffc76182431f2a18b47db887512be3e941318f969faf20d48cc4faf9f5e3f5a11ac04704693f9e24584891fcd39e6017802516fa1cbc0df4b819fbe2e0484094550916134c2758fd910da20d484690bc970351545c086071fbe466485e4b81a10243a473c91991d222e542498b8123371ab494551998912123caab50e98dde1bdc267848b2102134c27587671fb142f6ac58ba70c762e6a846c48b091e18b2844ce9116a142062448f7aa0833f242758fd8a07b122424584ed22813f7e2458489228a454c26b8f809faf122c244903d1f9a3f5c2688fdea07b122c244903d09ba13a4912503d8916122491684d7248539e624584892a3a39e281dc48b09121d9433a80a10a4d40e63588449273540de3b285209f6f122c247959488ff116c93c400f891207a41419130801b122c8ae8fb7099e1bdc377847f004a007426b84d322ca45ac7c6800d10f221fc8c19181227e1c5440889971242029c054936b22fa45e409a81c12196415c03483ab0c22003a81ac48b091240d48a084db228d40d626884e722a93f560b3907a9f5f3ebc24584891fa940ce27794ce9fab3f547e484d91f953f5627284d31fa93ebe2768fae9e432b5c53b8efd06222ba22d6c7650b5a3c82748c48b091e3a42816c0a10a453fbe2d78feea053122c2478e9115313fe6061941c9fef25f42a24fef891612347f74ff5920a26242f34fef820215f27eeca31007e2c427e9cfdd172a2eb432385991fa629827eec6390c822e8452e85991fa70284a8a4fb98f7215ea7dbc489229d3ebe245848909e6138491147b78eca029a24ec5e3093903d607a84e719f50ef61de93f0827704ec3db4fa78dd21bcc3d24f9f80f24f1a42bc5e30fd60df4956460f8e26215a305c60b217a))) (q (q (ReplayFast.packedGroup 6 0x2db45458b6915fe1cbc60c8b1e943702b45d68ba1154a2c5c60c872f166d2636337869b126618dc486848b091a16a42bd857d0f96039450d86af0d7a26ac4d692731206263454a94ed259629ea4c6cefd041a112c4c64a1b95322ba4358844b1cd21af2499c6750cde18dc48680ad0d6a286c4998ac90b8e1a6c538919b15322e5434586b10d7a26b448194ed0fda2c2a538c6af0c6e1af44d589ad24e6240c5388efd153e1cbc5074a7194e22812564c48b004a12340158b8094e3530c45b8a70953f26ac9398a9f1e061cbc53f4a9f953e217495a8ad6953f4f644c6c72f15ad24ce33a928101c615cc4c680ad1436117c9bb8933121a2db4357866f16d2171434a8637042e06245be88451ba2325a50dca1b146e16545bb4a1b8b32164c50d4a67a4d61634613493389161224499922f09aa28c62718fca931b21cc5be495f87ea078a499c48b0912488c81992448c070f8485c401d805e0074244848f0d5620d4301490d8cca3a423eac97d13610b4e32082d32b1102b6a55848b004a123401580ac8f2b4bdc2334701a9fa26b22c1c0c9204102b63dc8583015a266408946fd8c8e1af44c983a88ddf117c18840ad8b6a02b22b3c44b15ad157e0b48474868b1af44c9810885a7243435e428988965672122c1930b3907660b281d6815b122c2468fb880bf20f43378ef6801f07645188fdd068a299c02f800f091a1224056842f16b21bbc1f382d3129a240c0fe87dd0176159c5c341d9868a299c0568b5903b20f5c1f38289048a2c420ecc1d9015a2d64377801d005e00ac012805f0abe3ccc1a8956f1591180e984817d0c050d4621e879b112d07660ec80ad16b20d1453383d7106e0d4414441d9801e02b45ac842b003a00bc015802500be157c79986a10402241447f834514ce20d40ec8b9a8ddf24cc02f455f8b7e1ab43ea434580be00bc012801d00560d145888fdd08761e1c984939315922e6c056869f1e662d64762898d0abd0d1602f86ef106a0d145cd45e9a9da26342f446ef8dde2e6c33791988ddf017c1a2c42f001e0dc41a883450402240c4a68905131202b45ac89330abe0f94169c0ad16b20b4c232455f80be003c246848920762dc43ca86370cca2e9c2e585e709262e1c3cc85bf0abd0b4e18a80ad16b2017c37e86f70dde0074380802b14620c947468aef175e0a3445b843d0f36036c16941d980be003c245848903b22dc42e187650a4a3bcc29041d98c92024c0ec49338886111457787bb153d18462499142868b122424786a10d3e2e1c5cd866f25790916017801d0689017e017801d048a017c1a883fb068b4c240bf4245848a0d441a2872f16610d46017801d0912123c0c2817d106a1aaca7a4345815a2d645d98345088210ac00787ed0d2a0804481894d08ca0c9c95a8aee868b0e8c8234245815a2d64122872f208d0a261f083e716622c441b28462848b003c839405f8e021bbc37b86fd079202b45ac842b07ae09141f783fb1662299c19c844108ca253448183a900be2e6a122c24510f621fc24486011736003c7a7907a848b0914007907c848b1c0437786f70dfa0f2400e8243015a2d6419c8245091612243ac8b7105121484293813f1fa50a260568b5907ae10ac31b866b0cea19845cd8a6707fe2e9c2ce8191284a2a7a122c00f0dee122c01290872132091484e875904ce09fc5b890931eb24fcc4af92e3214241a43088ba70cc24ec2122c00f0912425c43d887f213e180484d85dd173502b600786fd0dee1bbc0178025003a1c0473c834515de02b41a8824507920ff41f9817d04b62cc419191b2848b02b473c802f003a09141fe817c848b02b473c8b1107e62cc41b083fd06a202b41eb834515de39e4588842f001e1bdc012801d048a0e041f9825b16620924849827704f23d5c84a87650151091653380ad068a2bbc73c8b110dde00741f9824316620914223828912650916122843506a254ea122c351015a0d1473c86ef003a09145648aef1622003c37b802f004a096c1168317230a421c124817d07e22cc21a8c0ad068a2bbc73c8b11001e1bdc377802f004a00742388ecd06a20d34121825b14624ce4564822d01823ffc811817d04923a02056c0ad1d9b39e41734e81a8262cc2056c0ad062a0d145778e79162210bc0078351069a56645188ac9170e3b3406086a129090d1673c86ef003a0d14a1d80ad159209141fe8e791622003c017801d02fa0d1e116906c868b0d141a38fd29cfb1e6c7784e799cf20fe421983710dde52747ee80ad082e0d2c41b8e809cf3552c017801d14ce05fc1fc8433001e41cc1f1944116611e5e22888228abb0d449e1400f801e299c2ae816516211576007815f00be3e620d3c45f034d118e41b81eb88760e6a0f1c36508b239f202fc489091e210c3558602801f078c7ef855d16b23f3424586650cea19bc5d38b711736017c0f081eb206a003c2498b87001a118c26a85a922bd118e8999151027e118a007c489228e450c007813f223907ae245848910f221cc7f385e321764504308914c80bf3f3433a8b710cca078c0af848b091207ac02f91411ef6138c8a388731cf1017e7e6867516e219bc5cd85e30f2e20dc02f41e383c63f323cbc48b09123e243cb915883c73fac1b881e30dde007424486650cea19bc43e8ba716e22e6c7f382430bc60dfc8794feb87f6) (ReplayFast.packedGroup 6 0x20dc99e474b887a54ac94b889b0f221c120c3c74b11361db40c348f58e8641821d2c7190bbe3c1a110c76d0e9a1c120ccd16320aa047c7c5414f829e0e9411088f503312a6642e92e0952b1a5c35f4a8b88be4a32542c6a50b7a1b3a0d4c19f0352033a53fc6b1292e1af2299c5330f7e15fa490c71b12410bd63a782f5077a0962006c00d24f529ee006951a852300341484a77801a4cfa538c00d209d0ed600683b4821f0034087446d801a11b2128c00d04a11ebe00687ae90a30034428419d801a0672536c00d26090ede00683b6861700341854407801a101a3c6c00d0f191ed600687b494c300347504137801a04da0bac00d02e9297600694c69063003441840cd801a033207bc00d01ed0a3e006828e94af003497e4187801a061a382c00d0e0900c60068030949f14b49674135826a4caa524c04f00f6140426693210ab612ba522c057205d08460418211078e4b0251fc04d048528ee02784ac946f1f6407a4a2d87b2538a513c341014d285603c93c8941f04e49c14a05888a10ac34d820312063d449a141ff82ce07fa4ffc33d0b324bea4e7cd01084526360588ede855b08b415640cf801a033cab0497ba1723de40e1907292bf00343939504926700649b2490d87ca0cac23548bf87da424241dc98912f51fee65689ac861f0a341a0830e8f3b4e1ca7846fda22e45ec17190548def063c81c463588620ea22bdcff304ca09fc8f645679f2e44121b1c36308450ec68d083b104ea09e413091d887630ec4131883a891b1c4c6a0448b89b613d47e44489a1ee3ea47d94475a30e464c1358f928763473c13391f285a33c6cac441e38a7e14f480d412d82ce3ff2017c585288d003e222959a801b003c017800c815b110c234402f8d4e29c2015c167264d009621883b0801f1e74006c00d001d007619e812c801b003422f8311001a5094006845f05a200bc01291cc801b0b44056802f004a00742b3800d0e5e06d40f186f70d6200ac5368b37162e2eb4320816508e900ae37b802b149e22a431a402b8dee1ac4245848d0056243c4899273120624bc4a589ab091215f42bd80e502061e9c0848afb15a622a420146f7815a2a9451d8a7f14f62a141ee84271152538c4a68903021118d65248a4514c217161ec84272a7e3bf2247c69b068900361688567015a00bc012800d07ae0fbc0da81e3091e1bf42e2930929e62d2c0b390648b8b0094168802f036a078c37e80ad0b8a22a45d693090c822e84215859c8b8b0094168802f036a432a247ca6d149e28ec5248a6111520ce4a7b8e70801b0b440068417261253cc23141e38916123c42d8634801b0c4495a88a3004a1bdc168802f036e078c96182d1005e00940db81e30ace0074056848b091a4c243f694f30d361ab400685af0afa03943fd8a6d14ae16342e247fba69e21cc37e90b5217209c486046fd917e2cac0c88a7e8b8b29b45278a3b11523a6a015d3010056111458e4567804a1bdc168802f08a60c440db872f256a4b0c2b38a3b14fe29dc45f954b152a53cc0b3824920cd159e24b8845256a1cbc229831105a21bf42e284490acd1bf65308a491dfa065448888c1192e1fea2e2c6b1092e211422983110056244449e88c11046171432081910c2e325c33d959d2a962c1a2e2cb2b27d62c2a244c5850b5e1a6c35e8a5d0c822db2015d3011cde2caa00ec2d109121ac478b8ac9003a114c979872f092e0c442b988450b8a112c01589ff141e28b4980818f0c820954939867b1d45171600e8497108a4ad422983110e5e3c5c24486b105a2263451f8ae915ae49cc3208191089226ac35e867b04a900ae78b86b101d6112c10692731356009401781b509163a64826904325161a5435e860d14c222fc595401d9e2e007424482d1005e00940158a15149e1cbc95a81b5163a044c56e818f01d6410a00ec2d109121ac405685c514da007434d842b0dfa2e822e2c2d1115217144ff801d29e6554451345c59152122419e85ad8d3610ac2b2448989122a140568aa511520b4451d801d29e6554454a4489815a2a94502859905a228ec229831115321abc320869b068a208c53d42d192660b4448680ad0b5a2eb45bb86af0d363f5c5d0863914362d7c21584890b8a1ab45c7895f0d7a26b448194ed24da1f7458b815f146e0fec7e0495f971e163c7f78a36891302b448685ad175a24cc7eb8ba10c721a6c35782d116ee122c2448aa512be1af42c2902d1e2d257e05685ad14362d7c4998fd7174224345d689ab135a49cc4818efd0d8a53b459b818912be2c5a2d6ca1b0b592636229872f256a3c822d6c9331fae1a6c48685ad172a2d2c21586af11522af44db833912a639c42348b25088a509454a45ad92663f5c34d890d0b5a2d444548339131a273c481894d135a39c455e8b2b284a2b3a4e7c48929da49b458585e10bbe20dc92045ad9266273c2d685c50fda2a1457d8c190e5e2c724e7c639131b24cc454916a9267263449987c70cea19bc4868a1b001b02b4017802509124ad439781bf15162b842c9800d139e22a45428b5116962a7c5a14ae1805e00940df8489175a2e845528b8f166e2a7e0ca849321750036244800d229d2a2e34d8b7715162d8c59e8ae10b1a22a421583270ac929c6945841b082a54644514a1b88a63b5a4c6c66f12661f1c33a890d131a1ab43f68a1b0b26)) (q (ReplayFast.packedGroup 6 0x2bac1a98ba11e4e3cdc2db80a695d7089c111843d0f360b5219bc1152a820894111900d1ff6402c5e580eb066e2baa5e5c223201655047fd8225201a29cc5e582e304ce403c80e87fd20310cde0758ad9088a1a6c215833704c64f841014e91844a088c805900d04ce40625c5cb8b116e2b2a613c0c3184d3a36215919c9d070c946134e8195b22a045ad8329184d39f65a38645167139e60608aae836f06dc5504e71920626b474e4af3885e1f72238c47115ee0f7c5794e698452088c9dc4acf89862b3a552c0c101862acc45b8b3e904f1644937938e859b17b430f40db803600a418a82cd104e2a9406d431386260d62046c52f01190b361138223062a2e04413843d059935063d182d4995b16642d64c27970e03ac9494bb3885611a44a5894d24e6240c10186790d362a6c57592f1145d2ebe1128223222643fc133916e975b077c0f48630974f10ac35082008f7b11743de43d587aa0fd41e64ba18182030c55d46e3873e21f41cb42a590ee21bc1ce42a38ce61b8a0d2c2a52036069480582a3201d2e6e3589300972b0c642324b0383ee2c0a1c3c42b070e1f225c8c6ad2a492d9643b8b7c9607117c94d4a5996062d9452c4b0382ce059458148279722209c503833314652e465088b5b066a2aca5c7c22504460c5c124822d23092e1e35892f09703114c1138229086e273a5bbcfb104ca473a5b8c37f16052a963d1843d059d2a465488aa48bd3172c2f44aa5844a088c7b14a91952221ec11282230d192a465528a9096cb05bc5204aa5844a088c7b18223044a1a3443f8aa52202178487c4aa5844a2a9488a82651f112a9611282230bc21a3443f910f04ca3e02548c225044641b483782651ea529463398e748d1b1a347b9911104ca43ea413c331067a2b2a0dbca3301d62bc2046d44b0119060e359819115f50236a2a8667003619c401686730306008c05281b714a22a9450b808d1ea506dea2a8673005a199c338801b004602940db86f90cba133437884b10306088c4138a4102de2a42413c223104e05a4548ca9120ee135c83a4a919ebe3d747aa84d51eca21fc43c8f5b06f63d9a413ca0b011e209a0dbd4550cce00b432e801b0ce6060c33886a70046088c52c8b0316ca06dc54882b5168e0f9ca2c80a51446023c9ab887d1ef106de5c88a59004600b43538207032206dca2c8b6514b2006c01180a51446023c7b44b6d925a20d42a886008e0f006c014860d81b222dc89c45638dfe1bc4a41892d087a1e92238c3db07ca2c62227d56716311136a768b4687e310bca9a4343868639f219dd137227e1ae489a42f986b2403a089c11502260be422683a307e62acc19b833b07e228f4046844e85f30be40898115089b006c01480d906410cb62b18b6c86430894111900b201a098c80842f98226045437c86f1044a006c011822307460be4805900d1d060cb419d826704ca11341ae90191e8a247c2b48e4d100240548099017134e406a17cc115003600a406c42a5834a43f41509126834b0a9c15290ee82270be406081150036008c19081a502260fc40518a3d011a39b4227844d889a11c494d444f844a088c00d802301463dcc1ae87fd25bd0fc608a83f1256a0d4a0d2c115044a006c01182290446113c38381a50145113e22b81f7022a4a6c2389580864304541d18b6d06420cee1129107044643bc112931b0036008c1328f771a2a4d8c05380a3123e15a485b9123099e079488f911d00de1834838871913dd0c861128227066e0c8419d8ab3154e2b2c22787bc96db089411182fba1e24424130911a85f30454112801b0046088ca2680a70182030c55d82f92636158c28e812704d2443217cc1150036008c1118225289a029c05d82fb022a006c0118223044a513405380bb04c609f417c91108ac708941119493220d0bee876827121f60be648f85690a3a158c40082f927cd044e05d8115044a006c0118223005243c488484730e0e098448f8569014e446c898851d209644d4089853f05f64f9cab543b386c20eca5b4c3d92ab91dde3c488a5081e106444d86890eed219e433889e96c70f64aa64b5f96be3dbc86d81cf20d52d7e5af8f61039242925afc1c503863efa1e1c4c307850ad6228908b2aaa3ac40fb843729424abc23b82b506c52d66a75820a87db0d941f6839a96a3110c18c893e952b110ca138da088d7191c358846b25ee2a525a5c5a927dd2d0e0c8864105612cf60808214966f114c1884b318c821afa595c18711452c963578a9490cb219c4328704963f190473d4b1d81823c3ca614b17885603049a5959296231ab4a6e81f7061a173c296857f26a22c4411085f111392c46296857f26a208844d1462f898618ba4afc85b10522b7444f430f851a0c3c1a083092532257c1664afd88962bf2585c5ff269a17ea583c18915ff49cc36247d58faa151257ed2b51b412bee2228aefa11e082a574c6a71146061c45245e98d3e05bc2f44ae183223cb256ec7c50f7e1c121dfc3bf1e212b4e0d18a2e85f31d0c38d88f51c9a142c17c8add00462b84569929a95c3539c2cd4add8eda1c1497f835b06ba0bec942874a85f30be4229835a95af226434588a32536101a569c2c3086e0d72567d40526c1218e43181ad29a92b2639a870d09aa1d6a24dc04109352af615280ca80a302d4028800c954b059457e4a9f8876) (q (ReplayFast.packedGroup 6 0x29a578d3a3225a145c5784b038206519a578c2771f152a86550913c95970984896856915952b4e0ea81cf22d24e2c841456980ea04cc2b44acb84ca3e2a555c87f22792a962768aa190fe45a254dc87922fd27c61438f8a8f0351248bd8731227a09f488184c522ee1f3c3c085150a12146c8a6915b22c600060008ac88f0309f488184c522ee133ca24917b0ed614448128ea70d22458c80f8299138215044e387808ed745a43ab84cf229a1dac8ad85210e6a04fc3d49117289245ec4f8913d04fa440c26291770d2227044df92ab263a255442690830e7243224f8d44922f61cd44f8804b210625544ab931d109a0bbc864905505e60efa4f8c9f11a2a07040f290c91c1e177c8414a9180f201348e047a98e6a099c1389103227a0134262847b1a2a45dc8bf90c90bba21347078965038e4aac841860f071a407c15e8c2a8ed7133c28291630ed6445c39b826704e2440c89e84c508f645dc24a917e8ed701ec3869449262645ec16c87d90e6203d43ad901f138226fc4dd92ab13a225543d490830ed607948bb913d00662a3613e9102950f01f4040860a88231aac41a892d0f261e2444c888108221d7499b87049073173c18646e18dc220e22a7c4af0962153c2a58a818bda1a4a539c019002a06ea537c04d21a129a63a1872127a926e623d89b886db04244c98b1e861f1154208836b06da03341874a3f88564be2519c42b1296253493989030d8a071c10041bf862a06fa0ffc69f03fd1276022849c8f031c243c04a2989ce40ca434c1ad10d11a061a6868094031ac4775434388760d0a4fcc6ab2a411ce60258738916b147c50a489389b63a7a021c37f00851f5e3908a3e853710c414d42ab885a0aaa0b1c04502c50a463d782908573109c15c4681887a1a02381c43d286d04de38181368b3716a42ad859b03f607e426480cf0062129c98c47b790ca228a3cac43708a61a2e59592f28c23211424b405f8fae3a9c02f44bd8f2a1afa1eac229044a0f52227c2cf049710f4125444d8f7a2a9a1e4c2252232088c88282dd05c644bc82b813304ca3e321d6c19521950e6627184f522ba15bc8b242e181420b821a1c2290446523a170d483036a006c0168229044605fc842860914b10b3e0da8225044644648828261225d06fe112822308ea098413b8fa2836f089488c41b5836e06d406d822504521f1c5c082cf081e109421e843b06222acc57b869b037e21741ea41bf969a2a04011802d04462c640df844f08920d840ca890f1d7642cc48188b5053e080a167c1b5036e036c3e38b81059e2a04358801b005a08a41119483253610fc22e845915b22c641cc8b47044a006c0168af7030a10bc226836102de24044628eab20de49cc20682e104190b3e540868b083610543f683110e5e520c57b8b4d163230645a341b7836a02345c08b54836b036c37f86f90de21c0c0da81b728960f220dbc1b501b608943e38aa1088a1ac43978b33036e2ea4188885b081e520c5ce82cf120249cc1059301031229a4a6a866509862dcc322910f075a45a2167d4ed0f9249b45898a6902be0fec73441b781b61f1c550872f16664ad45788225004600b43038195037e092485a41b581b622a40db87c7153606d41888ba308560b3c21e843b158a2c3419983370e5e2cb219bc4452a8a3bf2167c31117461bfc3788ad7106e1cbc4518b0d165a21145b441b5953608a4111840f08b2520c5968b9708561a7c0da8ba31dfa30644878b0d120620dca198200836b103ca418b9708b22cb406d801b004600b442d889f059e0cdc5b784c30cc218cc31681b50d0e02843f6818515210cdea4186f10036133c2588b9706862e0c35683368687162430842cfa9062e5c59680db0de2006c011802d005216a4969856f0b5e3ccc5b78493059e19943168687066f1fb444c8b0d060320745b142cf965a2a6c011802d14c606d40c790ba836f512c06dc0bd14660cdc50880db11520b3a06dc0bd066e036c50881b706862c0c21e928101c60c048974343817a10ac1138229044628042228469129a1c1c88290211dce3b94211843d0876281c505829f054e45e41558893230106de05e8337142210ac06d843f08be11645008a0d08d2252c93980bd1dfa28a4112808d10b628bc88c81b723050cde05e801b004600b4aa58ebd08a6288c1fe84bd01462a42167c08d145d092e3cd82ce84374a5488b41b7875a1b12089c42b088a1ac42d6846902364a8205ed2b506862e0419b80bd02262d6c2cc8aa51d01044e08a80bd2a820d0c19b811311521c1c0db8ffb018603045c54113817a0d0c08a8b81066e036c0898443068602f40468b81066e045406d811304361a6c1138223272e2ecc58b8a8d017629bc21e8d4084370454aa080eb20ad044e5788cad14e502f61a1811517020cdc06d82250036086c014869b16064a04212843d087603941ac80d90226441c8078e79018202f45538acb13f22acc5558447049a092c454859925f6467445e92b90d5e2a1a1ccc83707320e7c1fd817e868704540468ad3066f088c19b834317962e843db4bcb866e088c1a18115003600a406c87f48f7b089411387bc8f6f088c08a801b005203648058225201a008c13282671e8a1edc80c460d845a402a1a1c43d068516de1ec8e96866f266408a801b0052183408a95411702023400d8023066e) (ReplayFast.packedGroup 6 0xdc881805b0e5a46e4a6991c11ca609048ad807f0106407c15984e320aa432417a81170386233a287c147222e048425f8f8b010209fc8b944bf809e14540f490d0828f02048b9929500b6047c8968eff0e5a0904090808122e609cc7c5851526464e0c5eb92ce824302048b98ee302423e2c0a3915b097e440ca698273222d12fe0409173024212e613f8f8a89231cdc398911722f6021c947414782423e2c0409173028e0a56143913c828f02048b98735210645a40908f8b09ee047c8968ee304fe440c02d93cf22fe178472882732192445c04191c0824345a40909103028e456c04091730e6a0a54387811f225a09f489e84b912d627143ad8267222e51248bd87d90d22458c2489176897302048b98735009e047c896884d2192418c68a851102660bde8b1889320a9051e0909103010245cc08f912d009e14040a382f704fa44f217bc07b014e04cc0548267222e51244fa800517590a56027811f225a02048b984cf09be13c48ad9163028f01ec09f80a6824345a408f912d010245cc09084df09e2456c7769162824345a408f912d0242456c77685010529048608f912d098a45dc3968e53203e04840278241053202048b9814722c61f9439a87090eb627044e386d4852b047c89684c50e5a394c9d9905b259d051e04091730e6a1cb408f912d1ca6407c02790830a2204fc09a8785014e415488b8077043e313486441218a6e1504967851122c5047e040917305ee440c08f850f22b61cd40908607028e45a426f82950a22458c3f884bf09710a560408147023e0bdc881872d00b64ecc96782951372144a0a3c14720aa047c03a82f72206016c040870b22e50486040917305ee440c02d811f028e415403a81210e1714542f8c283160512fe4b589c511ee45fc23d8710824302048b9811f0be214448b187f10a1e456c8b484df0e6a051c82a82f72206016c399847b22fe1c2c3ad89bf263a12fc8648d1503be27b40904733a2e61c46141913c8be30bdc88193b3259e1aa414a942e8a274b64121429585ee440c9d985d90a1e456c040917322d2137c0a39055023e01d4396805b0be245fc385888720c6090c05490c906e2070414a450f823e0bdc881872d010245cc7718a490eaa048208fc11f1f150bde040827922e5051e0409173028e06a613c9102828f1cb402d80e5062a02048b98ee3023e3e2c0a380791d5a40ac8ad874f00da45ec0d484cf27be025c4b3901f13a600cc757917683534b3c3c28f35290d051e0409173024309b488b411f81020a148b940819dc6047c896808122b6168c7c58b0d1dc6168c7c58087162e06a2040c11f225a020482a90830242458c4ea850f203e00f40a38ea5259e3e2c0d4c2772205051e4ea901f01620464287871f0a6e15448bb8abd11aa27444cb8eaf22f50486040905500da047c896871f2106161409082f70e86144c0a3804f1d4a12c429b85d90352445c130910328221f5c3b388f505320dc441e87cd22ee45fc36b86d5139227720d4cea5009e06a20a3d083023e44b4040905500da04842898f8b09ba09ac88b814710fe1a3e140913c828f020408f8585028e3e2c89690550242420c771916903a209dc5de910303da016c8e34513896a3b8c26785170a263e2c8b4803704d6074488b809511964c7425d860b01064e349b7913d04ea440a17bc0810b0a1cca0d4c68f28860514a2180790e9208943d880a907ea06a40f7411f81021c7c77182f70a261c4408f8f8b0b4650a208fd08301020bdc388916320aa00dc08f880522b61374a1685130e3e21fc3b3913d0ffa2b4c467d18922f52016771874710fe44f4137827b222e5344881471190fe44f43888f8b1d961d2439dc26f222d1c46289871f264619bc4e542f78102415438f90831dc645a417b8f8b0b46013c28b8ea51366456c8bd848300da1cec2d089d50ab204fc80f9117014e00f4058821f00ee4324305814d1805168677185a30e3e145ca1442f7a2d20204841803703a20bdc270d0550e3e168440289d50a1e265c75b901f22f6456c27091ac8b434154030808b22c606642798095119e2614388915b1d6e1f342d088ef8d72460a388c061012a232c98e93332312445c9c2917a85ef420c8b481d1006e020482a806101160bdc86480850106456c88b84e10e2206649c447118e3e27542878997203e46b48bd42f7a10645a40e880370102022c0c481ed22d2022488181410317099488b4141a0aa01840458749010e3b2c8ad860b033213849dd4089802a022c8b490551e72407c08b818b011218cc305874917863b2c0a0418b9e723bfc3a384ff26b63b2c9d98a4f25b50206841818b002a01f403a808100fe43247c5915b222e070c0a680371596440c135912d20ba20ac3889169150e138417b89631bd51c4600a882b06e2417414c8eff22ee144c2f993b3259e29a48bf91830bb214dc8bd87110fa205c49d289c911dd062e5789103031645a428993b3259e17b4771830c96073be489e418b9dc62bc48818b1722b64dbc88b805b21062c0c7c5803703a21384589912d20ba20ac0c582f79e72407c0328ee304de025489e8115024a3c6417b9162962f016c27f89f326b6156c9d94b1395e2440c5818f8b1dc64dbc586c26b222d2c0e31b805b0a2e02a43eb93b307f620f44424af19596445c58193a3225a2bc413b8f8b009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407c8b18037229a14fc18a82a129ca051446c827512b644f4763936309ca45a2021c037229a011428e892122ee150c1538081225a539402188db22b627342b789a922f5020628e8037229a272c72683f50e3a44f48bf83790bc608d2021c2a7006e45342a180450d6e539426988db22d2246443c804322fd0026023901f006e4534771905f22061c6403c92dd0e921ec401c908327460c1c896917b0012458c28e85711242456c8bb8543091a26a426989cd22d24b3443c849d22fd00261508037229a049c3f0800922b6502428593c5134a040c040916903d209d489e408189ca50c2023c037229a3b8c82f91030e3201e496e87490f6211541d180392106012402b804727460c1c17e81310616247ca2180a322b6133c28f819f22d24324038808080af1474a1c4047a0aa012403c87490f6200e48b1804700ae456ca04850b01520fd44cd4057a19201a401b914d1dc6417c88187190e921ec41d180790072420c25a84d1010245a428f8ef900ae02a2040c60b13dd015e771905f220600e4841913d03de015c54d4047809200dc8a68ee320be440c38c87490f6201e401c9083271a44f4a06915b09a202040f09169008e0ee2040c9bb0111015e01b914d09a21fac023c95704ea4c7489682ef289245ea01cc749044a00e430380471f1622d403c87b1009650248b492dd08aa182c0ed87391d6603dc93c4047808e458c01b914d1dc6022c01d84e901024324031805722064c5c5228395227a01fc8bf81c903321c5404a88cd2556126429e853f22ee00cc80f4057808e458c13d8057227902063a48080808f00e43a480471f16047c28c850301f245a208fc0471f161d2408f916902f6440c98b952f028244f20bdc27b1555047e0238f8b0072181c4fa874901f3182c040d38d01024b12023c0390c0e22d428e940922d2026c30540398072011c07c8f8b0a3a3e7a07cc037229a4e3486480af12ba4b2443f887b22d245fc27681cb0bba193a057c037229a21fc43d91691d6a45fa023c037229a00e498b9103008e4e3486480af1f1622d47cf9169099e142c8ad807109762594955937901e721ec8bf40af80724c5c881916300af00dc8a684e9008e4e34864887f230621ec8b486b922fe072c9fe40398e9244f401c8f8b01e6415405791630332015c01b914d09d2018401d9313258a456c86481c9277502be05780391f1644f43a4827b0502440ca97912c81e700e47c5913d00ae519a057c0391f1644f4057915b00ae4c4a057c4cf006e453401c8f8b007644f43a484b500ce02bca3392dd258a096482a90c9036207240798199277503ce28c81f30c6631e462980eb0b5e2f0a057c0391f16020689e80579dc609ec1409103225a015c82e882b05e20e249414039844a01e402592dd05b200e404d81530e72133c2858031022a03e48ad80af20aa01b49d684ba807301e496e82d90e921ec422a8ee320be440c45a9169009644f411290c921220f3c0e6836b006202bc01c84cf0a3a142c8b1915b00e2020482a93a3011309d48964081806e453425d896512ce25a495588e125923b04079858f0ca100e6025822500f21d243d8836b0062107496e8ee320be440c45a9169006e4534a2180a901f20c3c01c915b281226949fd9472807312d426986331bd208b46b540379dc600dc02c80391f1602248ad808122e61c7c9c585171d4a45a42fc917f023e445c3a4905f0ab23e7c03c825b0f62440c8b1913d0152026c45f886306f613643058de8823f00dc0409173271645a401c8f8b0a2e02248ad824700e61d0404d90c90c16047c89685691e2a168437e89cb03ca130489e896d074e218208fc037010245cc1309103262e09a489e408180723e2c0408511011205ec08f910304f244b40c58ec9222d062e08f929482f7047c88180391f16020413c912d006e016403a82670266445c05181e50f01047e01b811f072a45fa08fc081099e02248ad873500723e2c28a9169023e4324426896b138a14448b188f707761fc48bb88bb2259047e39680391f160204267808922b61cd401b80591dc6054c03b81db25ae02bc08f9117014609041218393022a0a3c1c48423078e0844788905505b2542208fc03704e2047c89e408980723e2c77185a30a0202048b94039806e05ec8b9803922064c5c89e8ee300b2022486491c70e75022601b817b22e64e2c8b4803922064c5c89e81d501163b8c0c481f304de445c522807f01120506140912c8073062c01b817b22e64e2c8b4827b227a00e49c690c9039609dc89693a3028213820bdc17b006e0a5404084a10a1a45a413991170576456c39a84cf0e5a124459393d7010644f42ec8e872191128614a8273222e0aec0408757011600dc294827f0bea4f5c8814295810200dc250827f22062c9c14a449189220a148964491806e0164771828704fe44f48e0910285773b8ca69817b84fe440a090c285251e44b2040c037010244f408f910304fe099c7c58f9f222d047e3968b26810300dc02c828704fa09c47c59103222e29bc39693b302f6090a01bc08122e6047c8968121006e44f4248828704fa09c47c59103222e013c9b88a6f0e5a4ecc120824300f20aec51394511e21124601b913d024202048b9851513e1051e2f6830c80b71cd4248915a806f048408f912d010245cc8418ee3028e445c25f8f8b0a1e) (ReplayFast.packedGroup 6 0x22fc08190c90c62415403485d513de00c484193fb0171011e0049173009a06a2021c039222e27d4303875500f2089401b914d001245cc3868edd05ae4ed49899055074602e402091690086420c023804d220609f489e92a9219201a44f7404780f208948688031035a0dac0ae40438096026c01881570c61010676e931301720bc416c93b50eaa0b5c82a89f500f208940049173142a188c84190c9029a01a4020913d10be0dac018804d1519010676e901f016200dc8a6804109023b8c54893832206045410e88b2807300248b98037229a1cdc01c9103009a09c4136913d225a11ec262917f22ee010c8ad807b1dda02a48b181e9008b12548b44043806e453401c9103001245cc136912d098a45dc021901f0c1e255c98e804d04e244f483190c90e6e21348b4938327ee04fc17b40438072440c004917304e244f4136912d006e45340218a0f0272456c3d49168808700248b994bb027209b489640398012099c8b94009806e4534004911700723e2c02380452206098489680572106010c0f28063278e02ac4e5807b0272458c8ad901f26664df476340638012445c022910304c244b401c8f8b00ae420c02181e5008e00dc8a6851d0a16458c8ad933312ca269c95591771d823b1c29b901f027206f2021c0450086440a02bc009222e0114881805704c644f202bc047008a440c01b914d10fe45a41d2895d13be177c43d917f06fe1b5a022c05722d221fc0224061829645ea022c0391f16015c8b490cd21920184841814d006e45340228047227a071442b8a9a80c300e47c5805722d24334864851f2822011c0049117262e079c89e83d101560e9c64883eb04d2380c1a5912c80af00e47c5806122b6504411180470012445c01b914d0c6e015c8419317072a019c8bf86070c661c542ee8deb00ee054c39c8965019a4aac04c4057806e45342ef80630e8645ec004911700723e2c030915b0e8201340238e51219201dc032806f0a3a04d402b80a720aa1bf480f81151319019601c8f8b00c2456c0238009222e00dc8a6847b0101018e01c8f8b00c2456c0238009222e00dc8a68063262e11ec040908280c7018c032863700723e2c030915b2822088c0238009222e00dc8a6913d0112181c3198deb12ca25a495592c9012a420c1ca81530e7245fc06687150bba026624d901e812b177c3e9408980723e2c28e806700de420a040cd6d22fd01be89e81d322c6002488b806f04d244b2037c037229a177c02280391f16011c79c84c503c623bc1c84067a27a002488b80391f1601848ad874128221f5c21c8047006e45341ca917f0bba3a1c86485071d66501c780406580723e2c31b806122b61f5c1b880470012445c01b914d00ee0264864860b0c664ccc4b288ed2782420c98b89c32279018e390876700723e2c3eb8787282101863eb94110e42088ca0487470a161d9c4168290808f00e47c58037229a133c023916909ca134c8b1915b0e8e01848818721297616d43b3406180723e2c01b914d008e45a4269915b09ca458c369901f099e1d1c49091770a86002488b8261054e44b409f8e4d123e1c74025917f1e9e420c1bf8234808f133c01c8f8b008e440c026806122b601ec3a3958d01510186004911710fe44f401c8f8b008e440c86690c9074e01bca088299009a1c842678037229a13443a09163132e04d48bd86fd049e24744e38269225a3ce4262901f230645dc2a187130fa24e92023c87f008744f40048263222d00e601b914d008644f45528047007244b2023c009161900e60049117008644f401c931704ca440a01cc009222e011c01b914d00c245dc38990832802255c98e806504ca440c79c901f007607444b088d3012a045c82a81250072458a030c0470c6e010c89e8009222e019401b914d007609941359103225a4c5c0198801109e0afc841901f071e177c0e8917f0c021fac4b088d3012a030408a8c6507ee0d72023caa10087002439d40398ae24ccc8ad400980123e2c023910300ce011c881804300123e2c01c9083271a02bc43f887b219225748b4917f029a23c43b44047808e00247c58ee300c244b4091811d203e4154029807f205d018602380091f164e8c79c9055022e407a023c047008600247c58037229a00e484180450e92018c9d1905500c2020446688d125564b24057913d04f6440ca9784cf0a32140c8b4915b0bbe3d248c490c9262245ea040c037229a025426784ed2a5e45a40bd910280cf09ec89e4063808600247c58037229a00e48418045225a019c82a806100c625844698095050213b4550406380c644b2033c047008600247c58037229a00e484180450ae2456c26b8067012a2334955806380123e2c057868e808f00247c5916300c6011c89e81410072420c01b914d00123e2c8b184e900c6011c89e827b2206010c02293a31e72415480f8061016214fc04a88cd2556126436d816280c7458c7c5812903324e8c896404780123e2c9c690c900c600dc8a684e9008600e48418045012a233495587eb01e5010e0048f8b0072420c0e781c3227a4e348644009806e453401c9083008a1d24771905f00f21ec488192dd05b2011c80f800920aa02c402191630a7e046c040912d289245ec04480cb054e45dc43884cf0a1626348ad40898a7e1c6446d88d9139a256c38b8ec722ee133c4384081a0aa)) (q (ReplayFast.packedGroup 6 0x14fc0378aba80e3089411190f32216099c8a3406f844a088c57182e321da4444885822f0e6203d2033c0610dfe0894111809d0d19018e064918f1d890186356930c808b0104112822300de018c022813905820b14030807710f6225a031c06700821be43788225044604fc2d7876700c1011611282230ace0114296804100ce1be4378813300c61d9c28b850b250a1582022c06f008a0b0c03386f90de2089411180630ece01c42b3407783ba476c8d382651f8d01c61708040808b08941118077008a3a94038407780de088c11382d5087201140208067044a088c099807700e301c488240778df21bc400d802d0ece0284285851f02fa4a14a0290850bfa2962037c06700821bfc37c86f1003600b4022813f026604e403187670142142c28b9285261a1e942b18ec302fe2964842406380c601ba038d17504ce4462037c2232209019e03387f5008204e40224067805201041a7801b01c24084020834f0692019c55380c915c5018e03181b680cf01041128223223244141e4826722fa1ff48ba40659566032459f406384ce45d2030c57b1fe6464413991ca80b71ee4a5c40578ce216aa029c0c12041013630f8692808b08941118566808302340268045044a006c01182230082028c7b1404d81b6011405e801b044600a43409599140e036450e80c9064101161138229008a10dc23789ce808b036c112801b0046088c02280a3009a1a341a988750f5501363838aea808f116c9db4045817a284406d8315008702f421583d707ea0fec5068a0b0e0e11045758465140e2534ab78903143a53b4acb8a22808302f45178a11044a006c01182231ec6029c02080bd1446010c1a18a0a8087006c016837107ca05bc0c290728083088c1128f63017a1be437882291d2619b450583e508e6393419d403b844a088c23a81bf16ed00e62e68659098e215201bd31b10ea3d8a01ac6ad113900cea3294a5113d007e0a680691159002603480b11165000601b914d001245cc00084cf09aa139c27784eb22b6458c7c59169003e44b40208eed0435007e0049173006e453400084ef1f1613548ad807b09d645a42678056802f15bc2934001806a00248b98037000245dc00f917b002e3e2c01987db0fb244b48b1851b0ed5005e01c9117001245cc7718285050e09fc896913d002e440a019c00122ee00e488b8035001245cc01b914d00f200cc881827904fa44b489e876b0a12146c0f4915b22c626ec80f8ec70166255c82a931d05e64f7c1df8071219100ce00091770072445c03c8035003e45ec00491731dc613140198727009a503c896901f048640ac16482b705061d5489e915b1f420ef404b8f110606415201cc00922e609cc133826d1f16440c262912c803f00248b9801f225a00e488b827304ce3e2c26291028073007c896800922e63b8c01c8017289212e4881401f801245cc771828504da09e41418f8b222e440c89e804d05920972000c00922e600dc8a6801f225a0a14136827905061f9c7c59117220644f4000901f0d6e123482a830722f5000623d917f00f200d40049173006e453477182c704ba45ec398800122b61414284804522c5000600491730e6200d401b914d0002458c28d813b22d207040ef85dd1c1e4322000c00922e61cc401b80012299007e01a8037229a00248b9870d003e445c139826704e23e2c881913d0ed6013423d81e90a12146c4da917f22b6458c82a87e50a7a224c0598965203e4aac15e9355093a0e34841401f806a00dc8a6800922e61c3401c801f0086440c13f8f8b0ed601e4a2481e91376146c8bd901f22c61f3c07a401f806a00e401b914d001245cc3868ee3003e4a3c8bd87310f9e4704029901f19f6183a01cc00922e644f43c089f0803f00248b98037229a3b8c00f801500fe01e404390551f16456c143913d237200e415e82b3203e0bd4030860e807346e411e8241070a1ba437582ed04b20a5c1de4035806e453400491730e1a3b8c01c8f8b00760a14143827304fe44b489e91172206010c0239163002e45dc02d875b13824aac01a860f0a6e407c02982bd027a03748e0405b9dc600248b98285225a0a1c89e8273222e09fc881801722ee1f8c8c140178e4e0afc77f823f002e00541c5838527ca0bb43798297077a095a023c00922e609fc8818273222e0a1489680470fb21f948bd91770242005477f404780b6456c0049173050a44b40218037229a00ec38680f51592407c4e08047255619348bb405b801245cc143913d050a44b4021827f220609cc88b8037229a1c3477180871dd20484163917b146e407a023c00922e609fc01991028087002402d91728073010c8ad8039222e00248b98037229a018c881827904fa44b489e94491dba45ec80f806522d207a49fb89cb008d019601c9117001245cc031910304fa44f47cf908304f244b4a24917b0086456c39a8037229a25544ab931d109a0bbc864905503be4baa031c04322b600e488b8079001245cc01b804d00c644b414185f1227a45a423d90631f3e182c3008f4f0c66392a031c785009a00248b98037229a512476e89bd027e45ec80f8047a0aa458c3ec80b2808700e488b8079001245cc021912d008e015e13c85f1009a440a023c043225a45a40238039222e27d43038079044a00dc8a6800922e61c349da9313074602a405381ad134a) (ReplayFast.packedGroup 6 0x120c09784fb12e623920b1c04f00f60292017c1ad28aa06740db802f02c506de31b815d036b061c0a08b670caa2daa0cec6a7035a515431b84450b12058c0a0819d036a19740d4c7ed161106760d694550c6e16240b1818702821a8422283f10cba2c249848b9282831acc0a092ef2b11058e0c581ad0d4251540ce86b302c6120c0db89fd14be1a9c0d485b3249218849d48575113d06de32f944b145506763509455033a058e35381ad0fda1cbc339865d1486291c0b18a5e833b062c0d6842b0d42515431b844502ba12042438483090a3b9c4988947129a25c44be959b08d2151419387e709f206720d6c18b037a06b422f81be835b062c0de81ad036e51543398a38837f229424192bb24f106f60ae858915121f1c50c41ad88561a842408485037a103c21f845f08ba29d43538327113606b423441bda8aa18dc350815d0902120c24280d70e5e229421e843b037a25dc4bf854701922ae427d839909f106f6215895312163b145588a2d155906de0ae8a890b1214bc3978a7914fa11040da41638902121477e8045121e1fa40b141b58d4212042428ed50362241c3f48ff6836310ac1f393e11da906b64a6877902c506a620d841501ad06963248186833f0cf49cb419d95be2864a3b8ab88333061c549418b8b2205ea0c3c481090e061634f81671fea1f220bec3651f2105ee2408485271e1a847fc417594aa39bc5bf416392f215120aec6a700ad054e7628ac28297240c3e4414990b64d820a2c5cd0902120c261945f1e56489434981ab0342128c29a80288283121c24181910c2904f619388a90b5904ee1b281ea8273264c57941359daa50fc1d941338d5220d4ad485fb1346173c3c7802c82631a9c43e887723a904b6353812925da12aa094c55129f104963dc85b5069e1e6c404411f88a610dc356811e824716949a84121824205940b78caa8243320c0b38de68037006c208411f80361a2a08ec01b0f29046e00d87b6821f006c2cd40518036014207cc01b162103de00d822081eb006c56e40f380362192070c01b030d037600d874a81b7006c4af40d780362ba2067c01b019d033600d8812801b006c00640cb803629ea05ec01b052102e600d83b48167006c08740af803611b2054c01b04a1029e00d87ae813b006c428409b8036067204cc01b14d9025600d83b6811b006c73140898036101a043c01b0f19019e00d87b480cb006c5304043803605d2020c01b14b900ee00d88308063006c52b402d80361c12014c01b0061008e3b284b08037006c02082ce803700a4020824b1702089400d80230452088c03280a900ee00b40f481e1076221cc1e8847105f500b6032804104962e04021808d16aa00b40118029003602a401d8e7d0de212c45a38ab3045201dc57b822d167202f45088225044646548c591ab04d2124c8cf8089167d00ee378801b106a565c33783c0805b02f45c08043142200a400d802d00ce028401d817c80cf01041258b8100862acc01482250036008c114822301524f1c04d807715ee08b4033831715b24d0423890f080870104021824b010e019e020832c80870104125808700521bc4112801b0452088c03381e503d201dc02180a1011212bc98d90ef224641c488e887b0bbe44ac3008b7081131ab43cc85bf101a21ec44a40438082092c043804280cf019c01440878656029a033c023003602a4032c76500820894475403b803600b41148223011100a6020824b170202f4112822300ca00a450889fb013a0fac06b803b011a1d9443f8a2f142e192c04c402980ca01041258b81011a019c01480871496006c016822315ee08b40be816520d900a6020824b00ca0234033822504460cac06b8765012a00a45318b6f01263dda04ac04104522a7c01d83eb07ca2902014c223044a010406b9125049601940468067003600a443f80990d7212242df87ff01c2025204cc041044a088cab6406780822e04112822315662b140538a3d01ae0fac3b2803b156e21fc049864b1f690196020824b044a019404c87bd00ce2a9c5578249220d0266020824b017a08a404c87bd00ce01dc5048a0d171e282a04cc223044a010403280d7013202bc3ff8094815f01040a480998036088c112804100ca035c3b286f1013212c4125802901c21ab43cc85bf28fd0196020824b011a029c19580650082092c5c082250452088c5aa807715ee08b4059826904d609b40df80af1f3502ce11282231f1e0a0414281bf231a02be43f87651cfa3eaa032c04104964c2404c80a72b2e0192053c04117022acc18f844c80cb2e04112822306562bdc032822d1e8e09ac811409d970228441958a0681330104125801b0052565c070409790b6229a04ac04104460692044c43b261205fc30440878082113c525801b005a00a421d9309272605fc5a380e100ca04b2040c6a328b1019e22c806680ff3e7403f91eb04ca3fc203fc27f04ce3eb203cc16f068d01de1fd8a9e80cf4c0c42e942507a9011621383368083019c0208045003612cc038d39d00df103ca414045808a010603380410b6a1ee49ce935d100e103c436889680c30f94ab74045808a010403085b5036901860208061069e019a030c04100c204e4112822300ce20043464067836a0112030c0410dfe1bc4033813300c21e9404e87cd06921fe411282231e863a445d7900700e2))) (q (q (ReplayFast.packedGroup 6 0x25424b8b5c82831cbc0a0419d8062220c3b082eb0059050604a8b1b11c62cd204ac0a911520254220844502822cd4a128aa2828311042218445028229f43dd8ad48283509442e87ab03b5025604a80a91152050442d94b714d619940ce8b15042320dc128419d812a02a4454814104ca52dc535866506224c0c59a840f04ce2d8c322881d16ea05ee44c8687029102560ce80a91152121c241809517562e7c357863904ce2c543f68ec30e5e1ab459a8b8d02ea2a8c5be80e3108a1db4309808913224a5c4818ec5159902560ce80a91152050434d8211012a1ae4136817b17262b0ca768351120a20744c4825a82f702540548639158222dc5bd817b024a289204ac26f0152088c357826904ce2ab494b80950e5e29e40ba8af484d302a43578ac1252e02543978a9302ea2c8a111cb9304ce2c22108c26f04d609b41348b0904de088c9ae80a90d3612042438483108a214c42c8613008226441088894844702a4357848709061ab43978b0115ea3b140ba8901044629e2137c7ed1d8610ec41b86870f261e2456b8089082e206c44f87b3008109a61368b9304d22c1448087ed1d8a1ab45bd426d815208fc1368b93160a18fc1fd883713ae2d9a136c0a90c7219145848b6b07f65052135c0a90d3609ac5c98a5f29da099c482864513122dac12d881d1722275c5bf83d72add09ae21580a904d618dc11f863f0c722d9c3b28a9916460f641368901120649cc4a68efd08ca08d418c87bb15c909b63b280a929863b145128b7b0b7202849c98b912a061e64abd84131052201c3a6878b005909ae133826912023b14a858b7a84d302a42438483131e4e7c3094267815253b40b78905131208a20cec0a911520504a4180712612103c5358bab162a4ba4337819d29be1b8404e419d80e2520c21e8acd07ae0fd459a956f06562e3402280cb154505060c38265033a02a4243848300e24c245d58b150c8205040848aa3044624020cec187038202a45cf823f033a26640cc42658622237420794830f722e7a00dc01b0f261e2407941878152191c0c342638b524e9a130c20104bb057c4fc40a9803a0984132801d01522e941318a9d0d6609745cc8c1902ea2c3c31b863d106e22141fd8a6484cb00740548ba504c62a7435984870906211442e824f165d098e00e8b7d10a6117c05c809d13324ad45c2929717622bb40128ac684bb00740388bb12a962d5ca41843d158e0ccc35587ed161e02a45d2825d153a0114130c72f165d097600e80711762552c5ab9483087a2b1c19986ab0fda2c3c0659425170a2cbc22085b68153216c00e88a3113e105c207845308ba2d5c57680a9003a226434386ad10362e1444b801d0ef2018c56387a101e902a600e806f1732216c451845316ae4c0c597889f103a2d8c0548b0e80df216c03788a2811b2294a99840f011a1a4c3b7889a84b71204243816f0bd506b635481ac84a30fec442424f832a3bf4977861a84971aac41a87ed161508fe1258647047d092e52d86411725091e54986451511090e24084850d3216343ea8e9c848309043238641166e2e4a120ca5b166e08fe31c8a5e846b2a5c31c8a92845f2d3c31c8b4883bf163c0ef42298902121c34b85e6844f110425e4123890e12143588652821f156c08781fb03f23b4407e8122844b4e045be86250c564932111c98f0c2621145be422191f227a44244175890e120c0ba421d933a2a4a10dd3931545084640e952883df121c24286bf03de26ac202894483d307a418641f38902121c2428f290ca507be2438485097a102c32941eb927628920f4c5d10131079eacd8ac083c72d2408f8b7a82770fbc09d41dd803a2a742c688e3154506f624384830c264a9c592415d83124e02096c481090e12140ee401da8c200740969457149904b600e9453169e078c34f81670902057459d863b090e179c4c5897503821764a2394550b0a06f4509872f0a5e04c42de8b1b15f2060409683dd2145078e00e94611692199ca30801d28462d220efc93b1455077634e85471076179a0eac481090a030c3508546836b25fc4858ec4834b06942ad41ad8a5a4b542e681fb03f206b40d584c928bd06b60218029094e17f20d2c1f903f612042418f2b1e461324091c4a7005100be1938468803b515c00e8123150a16cc017815d16c206b40d28b7a835b199c78e419d8282061c5c94175832a3bf49778614824700740178a8514a9007601781230c6e0074339866703be295200ed4890039048ea3d801da8aa515c017801d0172295200ec63703ba057400e81b5151100760ea863703ba06b419e945702ba165c04781bd033a25bc4bb80bb24e623a400e80e502ea169495f812302c63dfa0bac02f151e1974222817483bb0754a2b802f017229540ee86370cce077e0c38b7a83bb00bc52a815d16c2077432186ef16fd07760178a5502ba077c5b041d5805e235c50f41bf88be026a0d6c02f171a29440ae8b75037e199c0d641bf805e39d45c6402f805e07740ae8b75037e28d40ea83a0835b2e7c0d6864914d507863dc935d0b624db4364933b0ea252ca0efc1150902120c0478f81228a058c8a941dda8f607569af81d483b7110c2228a748333066451c41d58c6e00bc3398667035906fe2c5817a837b1204241808f09f506de25684ab002a561a0d6ca6b030e2e7a0cec08f0902) (ReplayFast.packedGroup 6 0x27e435581a8821f00bc00589511292007404a80a9149a2c7c5a793750b9a1964125402f801625444a480070dde007404a80a9047e39ec5c98b4f030e297a005c94d1206252c4c78007012a02a434d84870906121400580e316fa211401786af0c3625140c48f310af20852017c0070dde038c22f801d01522e4c5a794ed24da2c240d4815f07f620dc761843b0d5a0e743b68ad704720502005c94d120619bc04e4007800e02a434d8487090a00bc54b86af0016252c07bc2231289002e003801d150610ac04a800b14fa0f7ca71400b800e02a4005802f152e18fc54486af046a18dc34d8487090a217407b825a8077240404e402f8076001c00e8a8308560254a5b94b5154629d40ed802e81ef002c31b8007003a2a0c21580950902120c205846707ae3cc479484ff111100ee4a68007003a2a0c054890324da002c31b80950906216c04e82471526227c4ac84c302de17843df8a7900764952005c007001603dc54b400b800e0074541809501521a6c372800b090e1b7c24186af1cf607bc4d589ad131e240c30a861324da0eac110819681ef001c054810f0d56046c07b865b035a05145478587151103de00380a9012a043c08d8483147203dc54785871512130c8ae411b821e001c00e8a83012a02a436189ad12060974936410f800e2a4c1338a79087600745418199012a02a408786c302362a242c9858704362a3a087c007003a2a0c9818a7d0882099c53c842b012a02a434d8481090e26b44db8903130e254c93685e508ce057c40e83d70736105c188401d8246001c087801d08c22cdcaa58a97043a05741338aa304de29e2091c007021e02a459b954b0469046e04a84830cc6130c926410f88a649e404a848328d2038a07bc0070902120c2ad81a5021e195c5018a891da63b4404781631cd90076aa580f7000e0254054801d0236048c08f86c314aa28e449d89ad13fa25e40ea401d81ee0254054869b003a121c24184850ca607cc79e8f3109fa2cdc33b412388c2001c04a80a902361b0c4d68979130e048c54981e303aa07aa091c1530151046e08f800702360774547411b823e02a435780950906046c11281de823702a449d8999143e16645c640f7aa96053a070c71f01e9001e003812d01c202a434d80950246101435886bf135a240c13040e1800e04b42e686ab0c6e0904a65811b113220bc070889f10ce0232070c0e101ee18b2120c5cd0d56225444d883f0237103c20a811b0ee62292096c0a9012a1a6c0968ee7024504b604a848322ba0254240914f000e130c096414f848202a2096c0a90d361ac4242848704461a144858953122a250c0038607012a1b94005822f025a10c4762820104d2564c22284670d8a09940e9829d081a0dcc0a74269815209a432281e284d32cec08f8b6084cb0254aaf422f887a22dc25594f90e52225a0bac729095504b60548ac10c8a2ae2003c0951dce09a41328007015205d411f86b1012a1a6c24384850d0a254c117844508ce11a41f2833907be09b458a8b35106e04b2117c0a9000e05d4117823e84d3001c054817504d208fa132c007015205d411f826504d310ac117ca1b045d09960af80a90d62025434d8487090a08044808ee7128905d6003863701521ac434d8487090a05d412dc6851216027641a80a90d36520c496840f084a08040af809d0c01088e04a8ee682eb02542409483125a3ca4207809d8e4a0046974809c800f02a435880950d36048c35f89ad1206001c35580110352042479e866f14bd004600385d901521a6c04a81230d621afc4d5898f0dca121c36f86d9090605d4309884913c6276c40f8ee0800f02a434d80950246101435886bf135a240c100840b130e26ac4c786e5090e1b7c2418223168605d4309884913c623b44ed800729da1cbc591400781521a6c37284810022001c24386d902e220842f24223812a02a434d848304461fb476181f31e623cf427e855684a302a4357825a84531aac018889482a7059c114414182a62dfa096c43b07d9025604a8141025a2cdc18888dd10b6105c22e8adb12b202e45a08025156a4a5c06e824f81b633d407a412d8152050404a825108a60994aa58b93049e088c3f68ec307f220dc97486ad00ca1c9c5bf9297073a1634561815f019204b2127c095028202a4128954b08a6093a132c095028202a4128845302ba552c127ced7047d0576127815d015209942c6872f01722a3c0ba8b2084cb09440ae861104b50946127815d169e2a0c12881750e5e2c6a128cb4f0152120431f822f16764c24a41892d15f210f4a458ab5045a0cbc4058b41093e43ca127c15d01521a6c240848516fa21141278b4f04a2096c11786ab125a032c381877916822ad40da854484a302a42c680b91681093e5be884502ba0944127425b81521a6c24384831ba2184a128c0a90d36121c241899d023e552c1208613118226bc35e85990b1a24ec50f424f81521a6c4ce811f2a96297c1208b7f172616340b386bd27c608a20aec0a90d5e1ac40ae8a97169e117c08f92ff256a02745bf8ae7252e0094561415d966e1bbc541414182ba050404a8999296e238c9ae8b4f15062114127415d82820254054869b090e120c2428b5d166e2eac3578251108a093c551815d0c362644aa5899d120624c45cf8a6b080a0ea2127c0a90d5e121c241824e84a3)) (q (ReplayFast.packedGroup 6 0x9962cc858f1c6d05f61f7817c84c348bc5148a312445097e3af8763005904be36194bd025d09762ca954284b7174c40d41ab884e28b20d0c1ab034102962cc8df480eb029486780750429094612483ae8497161c35d41a1834200a2123c6b1118e2e1a121d29700ae114c00841bd9986191c7304127837a049c73241e3995e51fa02bc1e326be015a120c3e702ca1e0a11fc3871af1015e02b88d703c5079e0128c66834b10f4a414057a56a015c0f1803b03ce069472e8dc7088610ac9c78903129a11942978dff04730f640eac72f1c4506960d281e30076015c0f38db908860754a2b8cb483ab14bc6f8842b036205941f3869f08ca39544a68835120651b40ee81fc834b075402b81a903c614bc01d81e70d4e1cbc05481a50472363c69b85b71b3908e6075882683ab078c01d81e70d4e1c0c1ac81d480af4ad402b41978042133202bce4103c638cc01d81e7018614bc6ef8af3120e239c35394571946065c02b41e383c601063dc939d26ba25643bb840f10a602240209276846b4a5c04440bda52e0d444148959017908ce06f81dd204108c6492842708860a2c1ba9546837708c411981ba844b117409641eba56a36a20f1c0b90076078c0f580df03ba403c95a83588447214c0574221818a1df4157421d902e056c2eb41e38076078c95a81e683c74ad40f141f3935649cc980872f1c0d078e45b821d03de00ec0f181f311520d6c897421d834600ea10dc7a10f2200b20f1cda91a16078c45b8e3283e7371c72e81e31a5107be22f812c83d707ac19883351c8107ae6b0833d1b01079e0f38da9067a371a0f3c325065239020f1c58f184d062e221818a83ab037c0ee900e837706ec0ea41df87fa569a0eec0c3018235ca0dec59927d9048e41289df0379007e09184b0800f001c00f4009800e00220edc0071179004e003801283ab001c37341bd800e267a0ddc007117106b600388ae835311142218ce4834b3394694802519a5067e0b281671bed06661a68840832f023c48b405780ae38aa0c5c4411b39061e1f08d9c82c74b9c18281ba824f16642c78e5c823304246ff40878b0a021a089ca05022604640938e9a82bb114ca464153a72204220a7ced51ba505060c78a7e8223114c957410f8ef2018a04ac43d01ad00ee01d80f7012a308c215803b0e5e305c2208be902820c540888c0907b23a5c2328c33129a240ca768c39021e0d640a2c45d294e1f044519503011105063978c17012a308c220811118120f640a08bf908ba52aca5387c1114630fc04483332a063a5c6194141812a308c01d872f182e0f641b0842b08820c641458e9708ca30cc4a5894d1282240c33e8f0b29da53240988c3902be2db436841118a5e00ea04ad461007700bc61e803b012a308c4548c3f00e209bc7828351187230241808c16812b114c096803b987a00bc5f484310076308c4548c3f00e209bc7828c391812305c0b794ed16c611041ec8361120a240c40e8937129a2e441c0846501be0a6c1508e84807700ec0888c3f004a0252088c437290630e4218959904de3c146198c09182e3b140b78361045a0f6ca6c402f805e2f5422f811117d204b694b8010824700642eb4111805e2f540918c23133230fc08880b9186624fc3be80c91d8a1024963944e82230ccc1938be902222fe2091c02f17aa114408d8c3d25e6047c4cc8c33187e16349ee411b88a210dc15a879d28a9043e33385ba813b0c9c22192fa805f00bc04e86b101ee30f204ec02f013a03de35380a992b2037204ec03b187a00bc45b8c330152308c04e8c3f01a3163409e409d81523b9c61e802f116e30cc3508c23085611143cd809d125a45e474684690b5a4be461c85390bb652a2054c02f015200bca308c3d116e30cc0688c3f1d3a163419189ad1362240c46192f32a961e9c61c87f329da1de47618c08810f4d743dc885312b2021c05e8761100d02a6a1d8bf8813b0b649ce87b926ba11648be82df05ba415c12f911880774ad45fc402f8076308c2228be9005e30fc199893f012b02e4619402faa0e2fa49c9802e80772fa4a308c3d0d62238c61f801d023e30ca017cc3301be160a00ec7011d39002e22f92790546038a003c0070dde00bc00e8095015200ec04e884501ee002c5a48123169d03de04a80a91646048c594400b88560274422802f0016025405494e307b2043c0918b0501ee09bc5cf40f7805e0254054809d108a10ac00594e307b2043c091844103ce0254054809d108a043c09180f7005e046c45b8b7a824718e40de411b812a02a42c6824304a21de431c8ec31609043e07b809501522c240d48ec304de1ab43bc8bab04862dfa07bc03b000e007404a80a90d5e2d3c59489990f8e02e42208bab1456067c5bf409d96fa001a01dd425000d00be01781c1000e07dc04a8481090624b403886ab284a032c07186ef0e061db43d28725245615d42bc8693042a1744797402f800e1bbc04a80a9005e297c357892d00e200ec3bc824314d500be017803b8016001c00e8095290650940659309084a2c845a08a2d160100be003801d015200bc3578b4f13322eac3e3818b145500be054869b090a121c07b866f0075002e08d894d120602a4087926d02be00bc00589511292025404e89f90c6e39ec52f411b929a240c054810f24da057c01789511292025434d8b1f1daa) (q (ReplayFast.packedGroup 6 0x1634720408783721a6404380ff81fe064c86540878d32021c1974083868a006c141808281ff365418b8cf881071a641a4833502121abc320828d08ba0d0435f89ad12060cdcacf82c503ee03fc10a830901060bfc9db434980ae0db460041098d320cd4357864106a21afc4d589ad131e240c19b8193034a2df442292890212377219bc1091b950cd634c8e07069224049398b9b03de342a141d43b0505053e34c8337135626b49398903029e4c0419a428380360d6c32084350d320f141418b7d2a9606040c690af10de08d43c8889685075404141435b878a00ea19bc6991d3a0cdc35f43518d5e190435f89ad1206042467583171b0d0d1622c812c8677172c1d481ff02ce0d12141c6af0c821afc4d788ff135a240c1418ed517990a0e18b828306750d3676a8cf686933b546ef4347837a388cacf8d28827720dc09d425187c609421a2c5e7080a14ea1a1c437288108ce01d824304650cee320951e865f342c37b8e06855b0cbc15641ad835a237a19bd54b03790cd676a8cf280cf1e4c3c48066865b22241e783cd0eba4b1218bc44b16850ace1f38316839b10ac34d86b1088a073435f84bd05660ac2190c5931c4d0c5e1f08dce861f1664a5f430d9daa18d46f742f78efa0ccc17b430b866624fa183ced517b90bde214893f08120bda01cc03900610c167628c6a8607174ca9b42ef82d60584004429b81be0bba00dd4b50035074e4fc8cd0839b10ac0e9829b29b624040e68afe83a749b4215829b03a6536a167c9b712a626b448189ab24e61a6416082cf0d890bd635882f485f7063c22482fa86033b547628cc880372cdc00d42e38d321ac435e89ab135a49cc481930105c50bf621b855c85f7059c57742f79d8a032478742f58c8e157a179c5870b1e2f8a178ced51a850bbe061902085db0624175c5af1e110b8e7628d2e85c3105c78942d385a6408216fc82900590b767628d5885af3b145f642d59d8a335a169c0c32a1d0b1e2c6858f178d0aee65f802518c90ad668f85931a210ace0e287fa854739641f0859c803752dc00d4221866a088214dc69b14650a06151827b822a0a6a12fc42f0501096e31c8b248487093c121415d88660572129c715093908261ec8208829311145ac406f88622c72036c6b305a5006e0a4806d003601bc35c88a91972093c98183110dde35dc70c840f1a3e10a41f0818f2906167472c406f829201b400d858510b6093c46e80db06221bbc20b840f00de096ca41889704a603d4a7c93bd0e46453c8ba83d709ce39242c98daf1a223914193846a84a732a42c98cb882f7110c2228ce08293006c2c6858700da0524a5b8cb11b6a110c12793031ade384c18c83e11d2d052600d858500dd0506221844519d103862208a9481470f8415d406f89861984aa4885b02923bbc9d58acf0baa1d4c070807d0f7e097c13d802901f6028a036d4b700360c44207806f1c6e161c0368e2e80df0c4420785930b1a389c036c0db0cc205ea00dc06d00de22a400d86ef26060c44207843f2906556c0a082c70d62094c13782b30c8e366c16b8d8c85671ac453f86bd031e26b40a58d9a84a7370c32382d482830c44207948311ba4c0c63e8c6f18ee09bc1598c6c80df006c3778da518e2337434c93031b2a11240c78a7f0c8e01bc6d3401b80da1bbc0a088a900360ad4a5b825285af53fc98042538622103ca41885b2606110c16b82d50c6e192c3238e4f01b6094c9b042d78d321a5c72c42d58d6229fc35e818f135a052c70f42b5a96e0c442078cb9049e036c635810f112d006e00d94b70622103ca4193030886340c69283e1029625341278cd708522e5200dd30318ae312446e8311003609bc2078c51188e0ace0c08b6302de207483c87f7112d050616a844b05664c0c188840f290655cc15a8e05028238c215ac44b0622103ca419303056a1a1c44c80db9066036a15ac2b50d6229fc35e818f135a240c12791d085ab1bbc68382b30622103ca418d090c8e23749818cf90d32059c16a8ceb058a06041a283dd120a41e47ea90730cfe26242b7866110fe179c83b8d0509aa41f216ac26f1a1e00941278ccc8567327c1598025049e317a167c42b24da0714a6d42c7a96e33a2036c60710b6237400091650ae615bc82b915d00da1cf426089691342211c407881101ea20cc8c0401391e2004a162ced519d50b0e18c8c6a85833b1476a8d3e857f0c7c77a42bd88860c6489d42bb8856538a00dc659003624b215bc5c31f5d0ad631b814919410acea5b8ca685470a8c6d683351a610a8e194831b1ac9031669880c51b490a6e19e8ed9066234ea001c003053610820a0c64702810a860c09084850705945f741a183420a0a14ec44914fd094e3438898835f094c0d7429b8ef2549a14bc6ab25a90a562e68fb6835f21ac1e84099842e06bc04c4291a6fa3b02147c1c91ea50a1e37686f50ecd05560fc815484af4acca4d946504ae529489442858b32163c6de42838cc618ba140c36102ca0dda127c85b0622237420b9297049e02a213ecdad170e343a015cd09189600ac683427b8a42013c294427984363b0a056c325015909de22083f082271a6c08942759a1253b46754047851a011a138c79b125909b6a768c0084d707e48cb418d831a2f040b28c0681c3130c3a993bf01c214a2134c325067a31f2133c18f15f5) (ReplayFast.packedGroup 6 0x53c08082330c3104663e48ec51af903fea1286410d5e2df4422845f0d3210ac08c858f04424ad4096814f03fe038413383e1026a03fa133cdd71b420b046ac4221a84a2df442281a5125a1de495a814f03aa110409a8d4b00c6364a0eacda1037b018c6ac414f8312064c10a81011835046621586410d5e123c1508dd7034a0f840c980ff8b3a37ea041c00d003600c4020806d16fa211422f88a908c2015ca128e2301c20f8404181092ade3602041c6991bfe03fc09a406d8036003401880411152046432081bd26121cbc0368d031a4a10ac0a7406d8062010400688a90036046403681bd26121ad434c86af0c821cbc95a81b9087656240c8890f122242fc481893d0cee1184abb87c90176387c0418dc2837b190434c806d0b0e4ad43978141037206f467b8dd71bda064421583e10b3a42fc3358dfa837b1904ace834d1a0624140c988ff03b101b634c806d0441046669486b102324c2439781bd1cc2388c0b383e104cd046635881d502310b161f3842708c90b0618c81b085030f84122c42908862e520ecc3e703b1053e1f082448063053c00d82c50062163434c82810d5e190435e89ab135a240c4c382c11d8a0cec9848d5e80630b140a780bd00821a6400d8e411aca1abc3208ec51202240c4c789ad0d7a16142c3858f1c5e309408080e316fa14cc10a87c5108a062430b86192512172425a8e3d250a4c24018866b16150b160f780bc853724044c78c96829f006c05e81f3029d07fe61d82d7183624040c9898f251107ce228812c82a7260c0a7408388920f8c124808300662bbc86b90d320120d7c0af866b07fe14fc37193d721a902f6020801b02a607cc0ff80bd1a1d07fe0ff858d0d621a64140864103221af453f89ad0892240c18342819ac200940f541f38082054c34c801b03e6343c685858d0d5e190435e81a5135626b41408d0883e7010434c801b03fe163435881f30c82064435e848f14fe26b421f840112060ea408481a51bb907ce35881a51c7207cc35e41ff8d323904320829b256a36b422582891cde378c48793091206261c71e81ff0b96059c29f85e68537064432086b10d321af42478a7f1356378c2259309061236b20a9c01b058a054c14d80bd8b1a1a6416a86af0c821af44d589ad1206261c1808ec5067602f216accd3004a4ad4672429b8d32335c69482d5282e08842188641120e24144938989256a552c6748d250b96059c2f3853d2961054e162869902a619040c8829b0b1a29fc225872f256a0b8a14dc1530d620b14397829b121e240c16e84492a963b146be861115c1054e00d82c508a60b842c6954b0e5e208c34c815285c31ac46c08ec503ab2404939930103a90b16229812c8443190435786990d7a123c4d589ad19ee240c4c3930904410afe95a8d9282a70afc3238e1b1bee054c5cd42bf8d621af424789ab1ba649cc5cd42a18d321af44d68903091e3b146a5429ba6022bf4737428d82ca409a140c903130e0cea13ec4332881066621a819884a3064c0c88cf8833b0d9422c885d25be41141f787ab0f5a1ecc0ce8677065908fe1708ec2846712d4942418b8d5e2cc20c3c4290b1a0ccc2b2413f8502548a015cce90666331a006c02b001a1a6400d842b00824ad4397813f0d5e2c7c4d689b71206254c7628f3f1ab234bc2c6809c827f062c1f8813f16a2061c74a413f9aaa351c1f09309047d02f69848cd0810f1634128801c8057003434c801b00561abc32086bf135626b493989032b120694119812d256a117c3e48ce28057118405e86b500ae51dc0d2872f025a117c015808703720c9c2c690cb225e459409f85af1f1a19dc0e5916a84671a6432086af0d7e26dc4a982be84430cec6924087839a34a2015c1cd19c90036006802b0b1e4fa2015c00d0b1e045434c82330d5e190435e89ad1206021c01595630056003408a80870d3208cc320858f0d5e1af44d68925135649cc7818b43081210fc20092b51a6208849ce827c8057003404386990b1e0454119828d087a190435786bd135a240ca41802a851b1a64006811504662d0c21f812c810f0454043829a8467006c1194087822a090c320843505190036006801b010e0b1417f82a10d321abc32086bf135a240c762843b0d321abc32086bf135a261c48189ab0676520c6af43179dfa3532184c98f1c7a3a2c64b42ff858a021c006869900360bfc35786410d7e26ac4d692731206558c77e83078e5e474217fcd0b1ac21ac400e826f1c810b3e7628be6858b057404342a18f8e00ea146c453092e11dc43b916a810f003434c801b010e00ec35786410d7e26b44818ec5060d021e3e3808684a31df42a4414f88be422c9c0928103ee10dc9798ebd016e0d8a043c00d0d32006c043814f04a21abc32086bf135a240c16042519a16390435882cf1d39053e34c814f256a0d420a7cddf02ca01c41504087801a006c47180870d32190435786bf135a261c48189ab1d8a0cec76a954b1a89021e34c92b52a961cbc1a3814f0d62334c0128ce48107111c128400d868a020c0ae84390d32006c0438057181e1abc320959f163e2f3c4d589ad03ee117c94093812116240c4c38dd514e629dc19d800d1842210c94e839f1f420e6a043c0870507117c084c439106e3b0c94b879115ad03fe0c48b3c810f006ca3b81b90d32021c07f8699065e))))) (q (q (q (ReplayFast.packedGroup 6 0xf84232894d12061f249848e5684630ccc21580b91e4a36ec6f982b31c2e09141b0816501e703cc4a6422baa06520c3378835125a103c974878f011200b44508743110105b60a6816d0011083e481959303fa19f411840f3926a240c10081fd07020e0c33e82a7053e0aaa067c6ad0a5a16a49d3935104d614cc26480cf1cfe03d407985d32a2e1a4a09ac1030269082623081b1817203b209ac7cb04c5036e230853701da036c6c1813508c214dc07694251c4a03841f0956e826b360c7628903129a24049398d2b088a39bc7329303296a38941408dc881b7118429b80ed01b61a8421581b1284a1bbc5be8d571afe211422083e1032604d46a493091af6081631e859c836310ac0e08cd5088a1cbc6ab83e1031e08240d882050fbe1fbc3f48d39296a06e486190c1277a43120d8c465036225346a4890326121f246bd40db8f8e1184397820f296a216c46e8311082e103c18180db01ea225c38d872704ae0d5498d420f88c214dc07681c1066606e423c90b7256a11841aa4209870e0fc46bd93091a91081619383191b05019e1fa892d00ce537a046c5b526ba00149ff85810ea20232076c0ed040a1f1c68e420581524ad40768dbb1c6a397c07b8d75066610a4145872f046a385c72d80451dfa37cc48787ed106e3b0c1fd8903124a1a543bc8201045651720edc32b127d03b607b820901524ad407640efab0a15fa076c2a10e5e38241468dab1c86358c3be8b5304ce1a842189481124624a493988c5040a057c11a88ab1c7e27dc10780ef01da076c6f0883707f63b0c231839d082e1c9c00842a18f8e3432146c72f1c12358c7218dab063a0d54124803323ad082605487c701ee1cbc11a820884f324b4a4194ef081e4ef4452417382e605dc01442779ac60094a5a8daa846b0c4442d88dd01b619942078881277a225a096c66305d502a694b843d12b204b40548417043611f416f889684371a1c3c8821b112208d440d4209841235fc7328025256a3712104c2091b0634ac1348e2484134ad41048d9f1a7209a467342098856009466a8d571dfa49cc4a5820884d3302c76242678192358a127c24f0586329a127c327063a317a119c43b01ad049e3538126844f0f7c1f28c7e8413110c18f83df08c903de02080f7041208860ae82e6841303dc10481a3178908263e380f7194a33141108c6918aa4ad412789590e5e02a463d81b908f2326434383271d760824645883704f2214c82c422181ee331465b92b5004a31ea07bd46101ed049ea1e811a81ef03dc0938cb9194e31ac297872f191a326c22083d9060a3a5c4808331063249cc5e38c7d284e52d462b8efd1985077618c8044824f4ad409381d9993e31c40c5c02518bd049e95a812718c631d4214828b088614bc642872f19260f641b082451296253448194ed128232cc33e8667295e1b442d98bbe824f4ad4297812718b2316c1938443084e1cbc62e83d908ca25344818ba729da057c15d9483106a24b4333860126924e543684127a56a0ccca258359024e54320bfc72f1925058e29587470a450556191833918e1053e0a78c7104d22eda0a7c32706522eea093c0c301922ed2025c1b9075900c6017800d003600c402080650c821a6c397812708be2df4422814f115210ac70c819307c2012c2ce8df502a74c2472c414f8d36190470281930096376c98481091c62357464b89950c69049e006802f0062010400d872f0d36019432081ff0096049c454842b1bea386498482a2824f003434d801b005e0194320872f03fe012c3578ddb1c0a341c98484491c62059c08ec3e315dd019671988a91cb9012e76a890511fe02b40ec8e048063058c08e869516fa2114aa592f311c6054c21b8453001a006c35a9425024e07cc97f8031106e3b0c1fc80650e4a1c6c39391b111160e7433b815502fe29cc02582152a6215e429240318c821abc01889011206263c4d686bd256a053c0c58193088e04d464b8dee8317304c2cc8e18824f006c006815311c61ad4121803b024e35cc0ee94c3120e239ca62416382a63af4229800d00361a6c1f981b903161abc32088232a96058a0c5c2430076346c70a80df03ba063c8024153801a006c0a9954b0d361cbc0c586af0c8205740b1c1ff02c604640568cef08925404577418b9a36395435886471c2a0f8c68d8e1505f639520b1cdcf01ff0fa405140ad87ba028e1468ed4805f02b4017801b01fe01b4006818b08be015c32086af163e26dc4a980a3183e53040848d5c815b03fc22f806d001a062c84593810036015c32086af03ee00bc3978e05182610ac58f94c1136e35444a98163015a36620cfc67b1191062e3e380ff80da1cbc006801b0372088407f406d82ba00be119872f001a006c017822700ad00be036800d0466006c34d954b030200bc0c589ad120607cc018402f805e090c0cf81dd01be400a119c72f001a006c03681530466089e32086af06da373c6ed869b08560acc11342339c2a1a6c6f882771c6501b6397801b03720034036822183fe432a036ce151a3637c417a806d01fd07fe0c9819119f9053e1428bf4823305940b38dee81ff38cc0e68d1a8107304c0608d5080db552c72a4031861a0bc2006c00d00620104454806d08be2df4422808301fe509498481090fda046432086af0d322404481898f135a1af42c2858f03fe) (ReplayFast.packedGroup 6 0x363415b8d8b1b1212ac32294a2833b01bc08482430d3600b466c84450d62029c6c5817d8b1a0ce4aba410980de05f46c781091b0e00b466c804b086e552c6c6825b135649cc77e94131b0905f60378109166e361a084c06f1a5a01bc0168cd9088a02e40ed8d8a80df057402580bd00dd02de12d869b088a1ac44d589ad24e6240c05b40bd87f6022205bc6c5041a02dc9364089906e1fb40848ec3252e105c3c8821b0112220c3a1889e80df4c24025802d00de02f205bc16d2aed01be037826f1d861de421d883711321ab41fd80b7115234ec6de872f02aa3b140ea8c0b1b8d02de21d883711321ab41fd8d311b4a3b14480872f02aa49cc6fe406f84de02dc22288370d360fec965872f02aa05f40378d351b860bdc6db406f8c72096c15889b7032a01ba0becdc71a6e0bdc6dc41558cca23ca05bc6b11b5a4b2c05b40bd99ba02f4454826f19d102f61378cc719d20bdc9658ce0814b1634052406f92a601ba05bcda5003a34c2025c0b9016e11840258c6d005a02f46c540b78096361c05b814f915201046c940b7805a012c66c8d87039a31b2025c15d009608c463888a904de31f2025c02d0442053c62286b5016e31bca5b804b18f1053e110802d188a31c422286b118fa053c965801b18ea08fc00e8c590872520a0a7cc7102aa095a05bd303033901be0378d94814b065481c406f9b42003c697402d8f8e01bc01680a5016e26746c340b7933a0a0c5f892cb1b4a030c06f826f027e0be2052c06f016e31b4052800d1b15029608f80a4816f0574052c06f005a361c1318c71001a3692039cc8d001a37d2037c7c703de01bc039802d014a267460040a580de00b4039899903be34fc6f1869b0b324c544f340998b1e0292037c1ef00e600b40378bb91802047c018406f805a01cc0378c8118b6530c48388e3124e323408e80b680df00c44cc811f00e60264016872f08be0c4469f83591bc601bc060928127021dfc5399344816f047c642409986520c6c6a5407380e6117c1fd843b106e004444b8727029e0e72039c7c702ba01ca04bc305197101ce1419281020e117c8459381133207dc1ac813f00e6038c39780b714e610ec5384073a502117c303801b02fa025c416885b013214dc4ec80f50af215cc00084a90476441c88f9121223a43bc39f80730982134414842678c725302016c7c70059098e21d8818847f08fc32086471b7d08fe63b863918f108a605f806a837f10a418c8e7280d70b94174821f00d505de1ac813f225d052e2cc858f197100b6054814b08c206fc3e688a9027e05dc0168bdb17de0bdc9658bf4805b22a42308443005a2f7415e895112921bbc02b825b0616301c0658c04805b0fec41b843b088622a4746815f073a0e6c1b480e316fa3b0c42c876d0e4e00b20bbc461037e22a40a5859902ee09ac2cc84610f9a04fc1ac88a9045105de221846102ee1abc377805684531ad41fd843b106e038c40c8ec324024ef487a85c6837f06fc1148bfd04de2fba114c1bf045226646064229887609bc5f688191d86043c61b41bf837e08a44cc8d928453118434d86ef00ae1abc1378d3b2986240c4d687ed26121ab46e18285047d06fe0df83250886118437780571332352c14594c300de50940718b7d1202240c3bc8dd70f4e1f143df88451256263c4a6822905ca09146fd83a7192d08fe31c86bc837f1fb435680df1d861de4192846100de09bc1ac8d770186403a037c28b00dd05de454869b085627fa0a7c177037d052e054823f0f9a11840a5814f11523c320a5c23f115200bc356814b04c61fb45f74263847e22a401788b7064e22a43e684611e19052e11f88a9005e16641338263048610f43d194fb1cd64bd44d6814b1b19098e133823f0b3222a4230826304d734b437780570d5e52fa133c443047e0cf445484610dde015c357864104ad098e4548220847f08fc4cc8c8d18fa10ec761845f103204243bc8cb900c631aa12bc69b147d08fe05c803084631fb4356803084434b2c0174209888a0b420ebc2992412522c660415983ee117c0718b7d250205649c041cb86c2092477e81950e5506c615692c70405056605b8158835b14cc044935c81e341ec83281cb1ea5035602c84ae81a73fa4931827323cd01ae03581ad01e101de0548076814f03543d181b0811b1ee404640238f321ab444a88292b2e540c2df87f528fe029c0698023100d01de020807681db0624080821281b705940eb80ed014501de104807701b6067c721420980ee036c1738e4283631ab45a5419f87f210dc4118837047d0476218949880ef1f1c03b40ed833e23f203bc11d036207040768823082e01da076d2cb01d906c608e82e7038206c20a2c5b90cda3bea08ec0db028a08246b18cd518d2114c9848d7b02ce1cbc6ab811d062235fa08ec18f08921acc31e811c8413088439780db1a1a08246d58231026a38d2118c0db1c1211246528ec5120249cc13b8e6f1c7d082605c80db004a38d20a2c0b901b605141738d62828b036c0a282e71bc105161738e350efa099c7628907124e0ab2079c441085203ca06dc14501b602e472f4145828a036c05c8d74828b0514a138230828b082406d82310e5e0ccc21581451e82347470b83e108ca252c9398e6f296a396a079c165058a0d84079423184120ccc21580db0e5e08c49658f251c2e)) (q (ReplayFast.packedGroup 6 0x8041778202816b111403789b712a644ec04dc32b0672352a045c08d0116005c03780f90136005ca768903129a06ac05a80cf8e5e332a05ac0b505ee1cbc68140b58e5e33f204dcd2519a20bdc68c408b80b6045400b809b016a109c09a802b0b524e9c3d3808b19a2338c15e828b0886252c4a68e8d1256083c0b581610451022e31c808a816b01bc67886390c8a33cc1e18cec8137005c05a81350056026c73d86c30116349469085930786344a045c16f1d1a033c0d4402b811600aa05ac06f199204d402580b50d5e033c67940b3811a02cc05c869b0c6e005c03781070d621afc4d68903028b04e46af813ba9da34fa09ccec5039a38c40b78dda820f333468382311a1d02ce04680b90d3618dc05986b1088a3884158805d0c6e1a6c35f89b712a626b4481811500de036412b926d2aee35145548d4b064e05b2059c0b90c6e005c083809b1cf61b0c05994ed1206253495a810d199e163466b410d857a338417b8ce8820f01bc07cccf719920bdc67740b39a4a34842c986631a25026e4d689b71206254ca76890d19a1017622286b1084e0f9425e401781f2266400b4049a3a2381200bc0b30f8e037c024801714ce01bc22f9281021a041c021866d0136027c02e4011906a24b400887251e75005e02487c701661ad495b8359027e005a02ec4a30c02506c02e40178cde117c13c80e316fa24b49008d2710ea4e5400b85c6826704e436040f9aa960122059c0490a5a1aa40fb88350d2604cc2e881e9013602cc09d840f01f104ee93c840f08324bd42aa8530826705e42538f3a816b110c05a40d9ab363b146fa40b58632095a028c8350cde02840a2849f0b72058c3cf813280931f1c02486af034e067a024c13b256e012469a927f13b2354c124911880931f1c09d92b7005a05f40ae845f01825304187863704420ff410b9279204202d406c8051009207d2110c9991c7905765f38c21085a49fc60a8ee706c205720bec1a7256e00b4213813b0f8e067c357817d17ce34d434d844313fe26646be417d8d5e05f434d830f121226646e1417d97ee2d4405c8c308277069c22f87c70442067c357825b135626b44c7890329da04ec0be422184421a5c3e3846100ae1abc31c825b135a240ca76842b298200b4037927f0f7634f46a5844113fd088622f87c700de00ec12d89ab135a263c481822104da04ee10b8189027508863e3803b04b626b4481822129da00b2110c7c70076096c4db8953135a240c03794ed17ba088493f8bfe84431104acd87bb1819067e4ce805682fb01bc02b8c0104ce34fa0aed27f182a4a04072945b01c60c54a8887a706de2fda09dc611192d029644193bd113d01be09d815d033e02941b881df07f64ad404486af005a01bc96582210d7e18dc0be4221935a26dc4818953057a55920cfc371256a01bc052802d02ba333422180890d5e10eca41826f19a2022c31c8256814b029409dc6950fd902961b892b5011201bc0cf80a5027618dc0ef83fb02fb20dc21d92cb1d86222c9de88a5082e55fc9ac905c8277112c35782b10d7e06544d689b71206254c15e95831d8a057c09d80b91c09029641b837103be0fec95a8089044218fc31c80a52612275c6b440a58e5e4b2c1b892b50112088431c819f0c0e02949848d7d02fa35c2110c26f25960dc495a80890d5e1afc4d5927300de112c1588195033e1cbc3038d511ab205f4110423f9dfa49d415e40a59aca35346ae80a51ac108ee6af86391ac108de5e882f717b108c62c68fa484430c5c6b0421b9c6618e4718420b818603046674149832a05220f8c2cf1861020e061808283df324c7628c5c83bf0dc495a809683b7313c7628c4283ab071414741cd88621a6c100414b858e052c5df409782ba010404b418b98963bf46474097815210ec04486af0c0e012c01692cb106e1cbc018889703721de40e6844b03aa082c865890f1206025c454818b193d07560ca8c9318ba009464d41cd989e312c0318c42834300c465a408982ba02220a7c31b268d02261378088825f00bc65a40898096053c0d0812f1c824b2c76180650ef2018c6c0808907f600c466141a1915204bc9658065033b00940548d60829f012c097814f1c824b2c72e819907f62d440448d80833300bc661414f825e012c01692cb0332015c0ce81a107f60c9c22586b1085604f4746825708d216342c9815f0c6e252c0a78e46834300bc0688cb4833b38cc05b83fb004a02246b041999a3606641fd80250112334a0ccc02f18a5053e0509273144207c2097d2cb00360fec41b81548213166412340b7805e328a053c5cd098616bc05085230946068429a80fb0af902462c683208117022c193831919ad022e687831d1999012e037804b0116286c6c3408b811601bc0a7408b80de012c08480a71b0e0ff40cc947900de2fbc0168cd90d62364c2cc819d1b163a744d589ad24e6240c03780a71b0e00b466c80b71dfa361402583fd0d62552ca968d8d062a18e406187dd264e04bc200815f0116024410582371b11067645b8108816f012c03780a71b0e0424a3c8242814f01bc0538d93039a04540ce810915a200b466c8271016e3632053c06f039a00b466c810902fa029c6c5417d8d361114358817c839b01bc5f7806f005a044c66c419d809601bc6c786650212090c0ce8d9304e21e6c1a788b7252e) (q (ReplayFast.packedGroup 6 0x49cc4a58051085611a4489892f12061a6c74d801329da016c481803d24d9016e6be858d1ae101464818ec5001e0af40258dbd29da06ac6db80671b31004e0378d4b00961f842014007808202e4215869b000a005c03780f9020600ac0038ccf19ae331c2c68443013a3a34357815f02de074c6694007802e001405c806f01f2040c086894d120649b4a768ec502be004468c4005802e01bc00380050d3602e40098ccd17c2357469f86b10b1e04ca009c017000e001405c80df00de004c3588051018252fc7fd825d0b1e53346ed809f047a1832028c0df0b06307a009c0df00262f3a004c06f001233345f08d5d1a7e35943588e7115e5002600486b100a20994a5f4051983e007461240098d36021c5e7897f121652ba002c005002e001c08980b90416037c81040058d36001c03780510d62016c030800517ca2f7400486c10b0a0bcc3dc937f0076171496f8bde800b0184003805b01be014422286b10d3601bc03580090d8216140028319256a0b4ca314005927e3a340b78005186101ae6028b5100d34ad4025406180b60144358800700de01845f28bdd17da002474e4061800e018419986dc80c3016c003805100de0184222893f1d1a057c0b780111861018660682f71809016e02d800700d22fb419c806080d30cac030c00700a216b42c293a70f9605da028c017000e2f2405c80df0b062f42009c20b2041002608989ab135a26dc939890312a61b1493694ed263e06240af81f107ae544a003c009000e16d4002c7b927fe001433781ad0ec2532c40340078012001c00986b1017201446b28e370d363b14480890324e626b435f86c10c6e161c71780a71c823bf402ec72f1c15014605c92b500261ac4003800900de1a6c0288d5d1a7e3a7421789ad120600f410040518d6201bc00e8da5063a376c496877906aa075a01ec15f0023520c20780108027001c0048017199a1a6c1158d07036a021a003c00900de00f431b80510d62004c34d80071a9608ac6bb805d1b0221a40538d591ade06ac2c389e480bb01bc6a585c50e5e3562003c009007a014495a8013088a18dc115800700d601745a882bd1cba02844a5405d9b7a371c74a886907b23682003c42b088a1ac408a806f0c7e017418c8b51057a16b47468df51712252c4a6859f02d649cc10789810d8a083405f800680bb111402585c50e5e0182009d2b500a200f431b80090bb2070434d808d0456004c02e80b500d202c205ac69b0d62164c09e86c11a6e26ac050cb0726e9017631f85c5016202842d7805d0e5e3542058cd6701a234ca046c009007a014495a869b088a18dc19982f7001e16b4746894b129a16142c9815f24e6240c3629577031202ec04680b1016a161472385cd28be18c414a85330d5603342ff40b18b0a3bf405880b581420572058c72f1c19023634d800f129a240cabb80bb088a0ccc746815f0b5a161431b86a9281612942968b4b0afe03d409b883880d71a6c358806f1bea02d46ff86c10b0e029c6f6406180c23862034c0a1014e16bc6b9805d8d361ac42c68e9d0b5a26b418a806880271ac40378d430b1a3a7474d89ab135a49cc48180130d89014601e8009002e4ad4015805d19ae050449f8e8d1a3e057c02889f91a510176115806f002e03e4213869b00ba333c663858d0886027474686af02be27e4669405d845601bc00b80f9084e1a6c08a810d05ee252c4a68ce102f624ac107828b1d1a031c05f815f02c201ac3d3805d0c6e1abc04e8585106a03ba028c63f00a101a64819579028501764fc8d1a807b00f4004869b00d2111435886bf135a26dc481895300ba4c7c1f2806f01b2352a02ec0690d621afc4db8953135a240c22282b11c4217640e0959b00b901a600b806f01f201a466b8d1f1d8a240c4a689ad035639ec68188691a5101a6037801701f201a4667858d0d8626dc4a981ab019d01a6037801701f20bdc4868951129239ec3618d1b056a196c053405d80ba004a01ec22b0011004e034806f155249b4abb803d029a05c4058801280a3014468b4009811a0022059c01700de342413a8903135a096c68580b9046900260048017256a02e408e86b1016638f46af801d1c6102ce00b8009256a02e408e86b100de041c31c80b3120626b409682351c8104b674e8235043504766668d0f1a0e009466e41078172002434d801700de041c35886bf135a240c0594087999a343c68380c9010d02ce09c813a813750d4963811c80130234004408b87b20522004c08b0d6202cc05c869b013600240968d771afa53b4480890324e626b4362825b049606246c082eb1add04b621586b1022a04b46b88abf1d3a16344d589ad1d3604f49398903026a1b12096c44502de0ce474640098166022c05c869b01361114004812d00c23962096c69b0136111435894ed02de24044818e8d24e626b418c86c50d7e096c0c4864502c636d40968dc682c7111434d809b02de3a34a7689030d6226b43608585062a4f643e5885d0525002604d842b088a1ac408a800f05ee0ccc4a5894d0b5a3a3493989030b0a164c0b7816b02c21b1410682031c8a2de405d800901420b640aec3550285026e215806f02ba350c6a5858d013615920aec6b100de02d435f86c102ba37d46fd8b510c72012ca5a8dfe82bb003c17b8593129637bc6f292730c721b141768df0826b) (ReplayFast.packedGroup 6 0x4c06f811d06b204fc02b900f018a03ac8248027216e06540304037805e01040068c2517e200ce05c80a9183e00945f0402f81524ad40068041005710dc1ab93c28047111c1b0842f29860304145831b1202241c49c892b124e1a0c446888f029e0b9415480e501ce03a410f824d042a06ec0c48150803b006c6294011884e4142006c0b900222cdc006801d00461a6c00781a11986077c644802b0152319a015c42f01921df40d8402391c6004200eca1b00230044009c0b9015208d400d4011808200340098011115237fc95a80228027003402080111152004c05c80648027004c95a8dc68027004c0548d808027110c18c82391d2d004605c8041001a3904032819d03d5003695a872f002200bc00e800d002631fa006c01d001a0044aa580130096111c017806d190e065431c861106cd00760068011005600cc00e8c6f19b619040c8869b01fd0076aa5801d188a306463b4033801a0044017954b030210dc0158ebd02220d2caa78033006e190400781650d5a511483d403798ba01e464a4033801a00441eb954b06c20074024805b00a2314200ec69b003900ae49d800c8023286c006c011001a22a405480b9001e0762009c0b9001d0036008804100261cbc017802b034a00cc01b80b9001a01ca01bc69b18fa368400e804a801b003c0068c9b049e0112019c02d01c2032c0078c7d1936093c63585b7197100ae01580b9001e021c006402b805a2df422f8845005603b4033402b8d3632fc70f801d8c820072009c011005e01046538de31b5a190434d8289003a343ca128e0a8023004c45480410f8e02e439780a9002e24b4a41801104f2103c0bc81e511460b241aa8033006d005e0a0806b002e00ac02e8ec3106e0fec3bc80630c7202944228367032a06f470c40639afa018c72c405d9bea375c1348d4a805701744808907120649cc493894d1dfa38646ac8e1f01920914038837b037d005e0158d1f002e335a038c6390bd101ae6748da1009630646e1405da9da387c0ee8d7c805710ac0a08d031a4a00ac67b83d92a71005e0878ec280271cbc00980410f8e02e44ac80a9023a005c02e892d2906004413c840f02f2079445182c906aa096401b405d8c0e017431c821b047600946d3405d8d361abc35e858d00d636947188e050cea112c2e58195183209546ed88450421004e020805d00821f1c6878efd121e240c0388e370152004a038c22b259638f4a768de280cf0a6ca76404987b6012202dc06d045a310a024c44b0395010e4d589ad24e6240c04481da803b064c0564017935626b493989031dfa0122006cc57001a347a004c00900e21ac4033801b002e10dc02d81df290600740218cc3191232ec74e899329d9007600484372906019c0ef805b00e2005c0418087003a1ac400b80a91d3a26ac4d692731206022677e81ee810f077c0398c9b183232fa041c3430011016e17e8008803b32146498c191965002600b8067001201c4103805b193e1ac40208ca71d3a26ac939872f0315002695a806703be01c4358801b002e007463c8c890086109c34c80830012330a041c12516a2319a00ec06703be01c400b80a9010600746428c8d18b61a640c3401d8d62005c213808b02fe1ac4213808b0d62005c00e8b510e5e3172041c0a900ce077c03880171e0a020c0258c5b047e31fa041c06700e23c143588017084e020c0458c92810701c43588427011602a400b80671e0a31bc5a88c5c80e3019c04180170036314c3578c4f03be311c038808718ae3a744d6890329da552c628408791c601c2041c93b00e3019c00b8083189601c46228067002e077c623947703b6310c481894d121901c603381df002e311c213801b18a61abc627869b00e2002462b407180ce005c6278b5118860d3c0384083a56a266400b806700da02a40418c9f18be31c40128ca6810702a4033801b002e020c63c8cc303ce010a041c45f00ce005c21380a90d5e0074127844308d22534481810104260624a128b7d108a0ae40f7401d802e31d463e801d18b100262c6800880e31e6c03381df0036005c35a827103020adc8428677045e04848b58f950c7e32ea036c02f005a311a035c0911c6e161c717406781520012030c1150105016e00d80b680a7006c0cc4051885e253a023c14b01ed010e00d812e807b0704036403183ee011a017c371012d008e1b88088802f0704017400d8a6e0032007c1c100610026454809c800f14342a740059436001407280070012003c00b80710d6201bc0a2890124e6083421f939c802f002400380710165003e0048005001e008c00440139d8a3592004c005002e001c05c800901fa03ec0378103023a1ac40728013089608344878903028a010c00840139b4a34c400e8dac801f169c6e04007800a039400380130d621114089820d121e49cc481894b007a3b1415e800f256a2fd201ec0130d6200140728445041a49cc4a5931f0226001c03783e517b9003e00980070d361ac400280e5088a0834939894b121e240cabb80bb085611a4089800f0fea1b72009c017000e0014072806f0172004c6678cc91792030c579858f120e239c733812a8027005c00380b90d3600f40288903129a4ad4948801280a352bcab4403d81be005c0298236802744ec15e84411e0a336a003c00501ca001c05c810300821ac4222820d121e)))) (q (q (ReplayFast.packedGroup 6 0xd0c01340378a5e51846ec40318a5e049ca2b80050242060401b8dd91c52389c02d80670d3a2bcc0618905131201b46d1808d024e14bc6ec946d005600c440e835f0116471494380271c560f5c0d981ae80db0104093805b0a5e376457989051312241c47380c30d3a38bc04d88fb1ab60394a36881d011647140138e771c5500de2979457030204840339457000a1a9c39794550e062d94013803701be0f84800406b83260f84102405b80ce3072028ccff002233c2025c06b0009011e4bd81d500b900fe1f18dca807b00f401f816f008d00f60b2803c806f020ca7440278096512c025802728c2380a013c04b0a5e373460894571922009c0548d4e804f05942138331018207f403689070812365c49382af004e1de44198a52804b02e40288025256a016a012c089004a02a401b408d81be3ff203ed38100fa4a02045d29f04bd0226020801b001a014a038c07103fe3852043c6a527a5020e14c80c12a79005e0b28016807b059c01e4081844e4d4c6404079881e4e82031c06304c228a42454077a18601dc7c240399d7e00e203bc1c320fd01ce86081c320f901c60ff818f1a3501be2d9801a80d703c403581c303a242fa035cf81038e3da2032c3a10035018e130806309d213447ec40639f9e13749134035a8de12b493e8034806700cc03194611c6d018e019945300ca347c2228e5d00d600140318053006614bc00b806f1aee0304198806c80df00cc297801700d600140d2946d1cb2207431e85e880cb3974215806b000a018c02980330e5e2df470c884507c2064c1028e590d46019400b82b906621c0c6bb4065885601ac002872f1c320f8472e8193040a054a031c06f00d6001401980711a3e19743338e5d1cb2018c032407180de18dc0358005006610ac4258e1907c22cf40c4859d0cce3962037c3a1006501b6215824080d7515c019405380a601ac5ec806d0c0e046c61280711876117c4518233108a005ca12945718362f1c1f0863d032601ba036c06d007501c6038945500a501c6333805280df036c33c80a280d7014c0359457178d01ae035806f184a0f9c213806d00760824038843d0db901c60378c2500d6018ca418c3a80df5184029406da8a6014a035c0170a5e014a034cc2f1b6a0c947174067a896006a031c63d00c50196297801680c70f9c0b4818280c3169435281e31235017e7c2901b022e414a02ec97b1ed2073c83240399d5239b40e18eb8805b15ac34940178072005c67b802d024e378a016c039005a515c646402d805a37ec01c86a7287a1b346ff86370ce2172c6f681850926235c6fa402da85600e200bc039002e514c6ff40178d66005c606802d1bc600e402e890f12064e3c6fa93cb121e240c9c78df50b4a00e202ec017181a4bc415f4017805a378c2228039002e323402e8dff1cde243c48187c9010237ea02ecc8d0072507c6fd818102ce197401c86d120f617043248dec800b001407b405b800a2fea029c005188101460028c34809700147084049800a348a023c0051979010e0028e2c807f0014645403d800a37e201cc0051c0100de0028bea8067001472f402f800a30b2016c00528c23802009c0131c75009e01393d880571a9c06e40278446529a011c005007d00762bb93a88037001403b4017800a51d403b40138eea00e2007c55327b5003600281a2801320542eb40058082003400492b5000a00340548176800b4ad4006801311c60034002803d116e00aa002c00f009600b408f80a9001a01bc0028c5b190a311c5008bb8801f0dc421b800f03e60562007c00d002e0034007800981720022007c69b11c6003408f801b001e090c002401b823e1a6c471800d0d5e286c02386c1068602a40214017823e00f2009c11f0011003e006801b00a6007401d810918f10036011800f25963b0c41b81df017a0fec0528853001a00b40719281277a02bc085810511161c9c0b982a4801b0034017800f106e004c454804103be0fec0aa8057017a1cbc98492cb00a1003e00988a90082003c011803719ed004e95a8013008200bc011802d004d004e007802f0046003401b8bce801f4ad402080330092016c2c78599040e00bc011800d01721cbc0548013001e026465c805f002e015a02dc599005e008c13292cb1bc5012601986b9008200bc006805b2596077c53380bd256a19d41ac813f224500ce0208207005e003405c804903be0fec01988a90e5e4c2441b80bd02aa015c028d2b5002d00ce0198041040e00bc95a80268093008c02080b9009222a46fa803301860172024c041005e008c01980b9040e009c6ed822500a234fa019c041005e008c006805b0fda1cbc98488370d2a077c1fd815500ae012495a88a90066012a02ece8300d1016e0178023001a30344548c0080a3008c5008068809330ec60d93730c720a7201bc0e30f9600b2008c3d90021008e95a802f0082003401b88a90092014407180b901520d6413d80230b1e3c7a011c0e30f4e50940208dbd1c32008c6bb4051809200dc454802f0082003405c872f0152004c06f835904f6015c807820b0186011470c4049806e22a40178041001a02e40548c3701be0d6409f8bed0192403a01bc02f0082003401b802701c601242cc80a906b204fc78f4049805e010401b802701c61e9ca128dad1c16008c0548d64804f003405c872f0152) (ReplayFast.packedGroup 6 0x14b404a81472752035a009cedb002615ac8a4804300620a5c07192e5003a2202018d2cf00a5004e00980332462012c018923d26ce43840418005039221fc01e4013806600c476d801300760a5c45892e524ba029c0608073016d00ee76d81b70076033492e8693014e17b49314013a59e004c029c9f5007601fa009c689006600c4263801329ae03649bd80b725ca42c40e190ea80273b6c009808124b9004e972806d002500ce0188edb1fa23fc438f8033095612bc066801513e64b5406c856b01b500ce38f8edb00d6021c02a84b10bda037a018c03100663f42021c1750ad617da00ec0cb0ad627ac14b88b1003900ce0218fe9011a3f8c06580431fd202347f187571db64b3c01980cd0c0a01fa019c0431fd202347f18065001e3d3402280b500a6030c01940438086188c048937b00ee02da048c0430c3a3b6c04340438eae3b6c07b89f5259e01fa018d149006202443ab80f9008627d406940438122023c07c92591db6010c13f91be81f33b6c05b80f90c3a021a07ccedb016e03de0a380d780d6021c02a84b10dda1ba40cb85d6816f001406b80b681eb031c9b4856b01961a4c00280d70c3d02fe05f8f60804f019c9c14025804e0092079c0a5013e3d82078c0cd150100e601c800481df3dbc7b580a91ee103b60ad85710c4e49c2064c0af019101a671e8027006500de034803681d751ac01b4087810e00da030c061006d03a6a238036805700ac01b40e794a600da072c7c3006d038e3a2803681c33a3c01b40df9cea00da06ed46d006d036e365803681b3195401b40d78cd200da06ac667006d034632f8036819f197401b40cd8d4600da065c5a5006d03263668036818f1b1c01b40af8d4e00da04ac6a5006d020e33980368103029c931406b923600da031c671006d01162d88036807f1b3c01b4023807e0202005c0af0046002a01dc9f3002a36ca012c5cb0c7a0612011c063015e014a005c083004a518460f804100a6002c5e880250e5e01ac609803b18320114618833328e22f92005c0250016049c60f400b88be0094005809517c9002e4cc805308be002c0118c0481070224602400b86660094005800501061cbc60940c59ef221fc7c0403f87d600fa04bc097018902c68f88fb1014a47ca057c0af016200ca062d231248e026c7f14097818a025c0508fd0818b48a40568fda8183023c02592e524c502fe7b2809f1ebd02f683c907d011e3d4a051c0bd014602b40548fc2817b482c7df80b3242d028e7dd808f241d01ce8af80730142188c8aa405fa1c602b486f405b9fd20284925403d807a4862028cf852292026c8ab404b815a029c91b403d9f8a02b49084017817a3dfa008c1c103020464a7c8a3b09561ba401e804b0022010400b401180c600441658fe4802300440e180a500a21f8c873925b29ae4922028d259248e535c872404b807a28ec9ed94f925ca04640188050807b28ec972804b1f0612ac39481c1007a016ca7c86c71129016e0258a3b27b653e40e0803d0b6616c40c6801700b615bc2b8805f0f9e3e1a02dca3b1f02028c7be404b838200f402585b3031901460288ff0802307440088091014e429c97290ac80374c2c441400d8082016c00d800c807f02049a9803e817b457c0599142813302f47bd8f8301323df205dd3f5017502f605e91470136455205ec0a50166450205dc9f507a102de33281b680a33f842a08f4a8093014468494610091014605b8bd3017234649c78903129a02ec397808900a102ee05b8bd3067a0c9469294ab19c502dea258048802313b400840b58eb20042059c4ef002102c62c58010815f165c00840ad89d20042054c4e70021029e2798010814b138c00840a389be0042050c4dd0021027e26d8010813b1364008409b89ae004204cc4d50021025e2688010812712dc008409189ee0042047c4f5002102362788010811718a410e40238466008a044c52f0045020e1f080f280db1c7c06a406ba8a600de00d803700490036006802480d3199c36393d08097023c008401d83da012a004d329003a17bc00440638b120042011c01b0045010e96793b30a963dd2018c093002100be29280630021008e0118024804f124c008c06900d600440178043004e19cc0188c9c80d7004401788d7008501a6008802f2856010a017d46111c600ba01bc00d0f9a0222008c03728960042013d455006d004601b9455006e01a4297872f004e01ac95a8bf30f9a1184339813100220f840548e1c8023110c03492b517e61f342308005190622dc00883d906c20d64630894d1e16551a035d2b5006e01aca2b8c7280d74ad40368cdf08be00dc2308b7d10b6217406b942b00ae009c212806b1b6101b601b82070e5e5154098865d010501a603692b5006e118439780271b2e10ac0458069012200141f0808d0cce197402b806b185236c49d78e44811b00dc0468068812300dc339808da96e0782034c08b256a00dc397802700da11840348c2f00664e3c481894d002214bc6f6408b885600dc397802700da11840458e750cce19743398e4f00ae01ac658408ba91200da041c1c1004e06e40cd860280db00dc2d99447006d016e46b8004806f0104017c01b001a00ba018c0310a5e00dc7148de71c8a1f0c350805a806f1a9c34f92b5006e01b46828da3051250f4715406d8d3e1f0c02dc81d0116)) (q (ReplayFast.packedGroup 5 0x44003800d001e032c0028a3b008d003e0638933096212b4376854b0099003600880c70016018c06780d5001a115c10b9279001e007c2a58052803f15b4019400f80c6035401d400d8022018c06a803b0106018c008806f003e002c00380d5001e04a400693b30012033c011802f14e6085c023807900c20012017c011018e018c04180d5095a152c545938100fa0cfa011d279042a086423f841700f229cc9838d9106a6008c058401f809e01d2008c06301aa004401e92e48023020c03180d5003e013c02c80b90021007e03180d5017212b2005c00b082a07dc03180d5019e020c00f89330069007e20a841b083e0f3c43780ea801b018c067808313ea003420f841b1d7e0f2c005400d819e035403181b7001a0054a3780d6801b033c06a8063036e025426694210dea1ba4070801f2651002e03180d52766020c7448415083e0e5c00480231d9d002603180cf01aa00bc00580e5036e02542f9927d284200640708d010011002e02a80670082002c02880630096019c020800b00a2020c006806301aa03940448879014607140e4818116be3d740548f64805f019c02080510062015401740318062015643c80e48063018c06a93b300ce010400580510106003401885f903024cb421988028083018c04180aa8017020c031800b00ce02aa005c08300a2018c06a804100aa019c0c0800a80b741d483b809b1ea5014621b8051019e020c23b944108a206e202ac0cf01061e5c13e81b880a301bc041806301560354041800d008e010e0448180803b3afc00e40318062010c5af81c3039e028486c40438062010c5af81c51ee2027c7b64031817e014485580a1215900460029571002202f2005c0b9000a002c0188f7e80a71a4c3b8808b1105014605f80f3011e42a200bc72f019e014400b80d5010629cc256946f00d5014600b80d500aa4f6c25886ed0c3e033c2a681f700a1005e033932f005e188c06a93690c3e27d44f583d3010e0104005801680a3020c0dc404b81de017c059808f21b9010e7df8fbd013e3f0a01ec095007d00c683c81cf2269004e0098031007a02848b040138026455a01ec03d012a00c401f403d802600c404b803d1fb63f8c04e805b01aa4b9201ec031002600f47ed8fe3013e3fc201ec03d011e0284927403da4ba0294923403180263e1401e8042800f031c9bd80590bea152c00386930dda00c40ab80d10bad010e8ab80a522d900f601e801300a100f6496803b8e3e032c2554033818e1a4c07882cd0dda12aa018c0592af90076063808501ea00b40e080ec8027004c057856f2692226a009cf85002602b48b040139db6004c06f80cb2b22) (q (ReplayFast.packedGroup 4 0x1140658005000221f403180cf0006008426680dd1f4e039a001c063018e001406a8083019e000401380cb0006001c0169495099600ac06a80cf00c6031c00280030196020c0008027000e00b42eb86fb0dda011443e87a501cd001e0fd81f90072499c0144003808a15ac065806f00320054a4a84cd0d261ba437982db00061e92002c06f01aa018c000887f0082026443e812901cd000605c80af001e001c0008083000a002403180cf01aa00fc009801100160032009c00500de015c0c880bb0ae208540248071004a0942006c03f001e001c0008083000a011c00680119d9e0724736400f80c6020c000801d26ce005a003c0010106001403180cf01aa001ca0489f324ce0172005c00100c6033ca048083000a011c2b58045050e00da003c0010106001400380630016012c0238eb9001b031c06780d50ad600b401b81572922006a005c0630002033c03d942127ea227a000c00d0022020c0318007000a03a4007809910f20024067806f00ae016c0e78f891efa3dec049804510e60004408837d279a278496682530bc61c54041800510f2018c06a83eb00162d1403480130ef6048a008c063000e03a400780990c6e44c4899809b0189003e041806300de02aa006c08301aa010a005c71b0ece03747d340078016018c067808301aa) (ReplayFast.packedGroup 1 0x6480e9000221f406e8003008a00142b7857100c6033c4fa80c700de000443e944501ca103c20983128007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33268 : (runProg 6 (evenMask 217) (s33268,get4 s33268 0) p33268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h63 h80 h103 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33268 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2879,Z6906,(R u1 Z3 1)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z3982,(R Z7666 u128 128),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1468 29),Z4827,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2186,Z5643,Z2186,Z2186⟩⟩,⟨⟨(R u65 Z127 65),(R (R u124 Z3099 124) u128 128),(R (R Z7199 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u20 Z1006 20),Z4210,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2303 45),Z6022,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3451,(R (R Z7408 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1190,Z4435,Z1190,Z1190⟩,⟨Z1848,Z5253,Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3689,(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z508 u78 78)⟩,⟨Z1328,Z4600,Z1328,Z1328⟩,⟨(R (R u103 Z2028 103) u111 111),Z5495,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2757,(R (R Z6786 u16 16) u80 80),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2968 u60 60) u62 62),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4016,(R Z7731 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),Z4852,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2223,Z5693,Z2223,Z2223⟩⟩,⟨⟨Z185,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7236,Z185⟩,⟨Z1107,Z4238,Z1107,Z1107⟩,⟨Z1750,Z5005,Z1750,Z1750⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6126,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨Z363,Z3506,(R (R Z7426 u16 16) u80 80),Z363⟩,⟨(R u20 Z1207 20),Z4479,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1865,Z5292,Z1865,Z1865⟩,⟨(R u113 Z2552 113),Z6534,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z542,Z3735,Z7516,Z542⟩,⟨Z1359,Z4660,Z1359,Z1359⟩,⟨(R Z2055 u39 39),Z5528,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 Z2778 126),Z6806,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2990 126),(R Z7030 u128 128),(R u1 Z42 1)⟩,⟨(R Z932 u84 84),Z4070,(R Z7767 u128 128),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),Z4894,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2249,Z5739,Z2249,Z2249⟩⟩,⟨⟨(R u14 Z261 14),Z3333,(R (R Z7301 u16 16) u80 80),(R u14 Z261 14)⟩,⟨Z1135,Z4343,Z1135,Z1135⟩,⟨(R Z1791 u39 39),Z5042,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2459 u16 16),Z6246,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z401 u80 80),Z3589,(R (R Z7444 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1230,Z4519,Z1230,Z1230⟩,⟨Z1940,Z5433,Z1940,Z1940⟩,⟨(R u49 Z2591 49),Z6666,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z565,Z3794,Z7550,Z565⟩,⟨Z1395,Z4744,Z1395,Z1395⟩,⟨Z2074,Z5567,Z2074,Z2074⟩,⟨(R u127 Z2828 127),Z6832,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3034 124),Z7086,(R u1 Z89 1)⟩,⟨(R u20 Z990 20),Z4100,(R Z7816 u128 128),(R u20 Z990 20)⟩,⟨Z1606,Z4956,Z1606,Z1606⟩,⟨(R u124 Z2276 124),Z5839,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z298 u78 78),Z3385,Z7357,(R Z298 u78 78)⟩,⟨Z1160,Z4384,Z1160,Z1160⟩,⟨Z1827,Z5226,Z1827,Z1827⟩,⟨(R u49 Z2498 49),(R (R Z6339 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3641,(R (R Z7463 u16 16) u80 80),(R u14 Z465 14)⟩,⟨(R u29 Z1255 29),Z4555,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,Z5458,Z1972,Z1972⟩,⟨(R u124 Z2665 124),Z6756,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z600,Z3848,(R Z7604 u128 128),Z600⟩,⟨Z1419,Z4802,Z1419,Z1419⟩,⟨Z2152,Z5603,Z2152,Z2152⟩,⟨Z2850,Z6857,Z2850,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z2890 u128 128),Z6919,(R u1 Z8 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z3994,(R Z7681 u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1474 29),Z4832,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2193,Z5658,Z2193,Z2193⟩⟩,⟨⟨Z139,(R (R u124 Z3103 124) u128 128),Z7204,Z139⟩,⟨Z1042,Z4215,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4985,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3456,(R (R Z7412 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1195,Z4447,Z1195,Z1195⟩,⟨Z1853,Z5261,Z1853,Z1853⟩,⟨(R u49 Z2523 49),Z6450,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z512,Z3710,Z7491,Z512⟩,⟨Z1341,Z4605,Z1341,Z1341⟩,⟨Z2042,Z5511,Z2042,Z2042⟩,⟨(R u126 Z2762 126),(R (R Z6790 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 (R u124 Z2973 124) 126),Z6952,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4026,Z7736,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1502 29),Z4861,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2231,Z5710,Z2231,Z2231⟩⟩,⟨⟨(R Z191 u84 84),Z3284,Z7257,(R Z191 u84 84)⟩,⟨Z1116,Z4317,Z1116,Z1116⟩,⟨Z1757,Z5012,Z1757,Z1757⟩,⟨(R u109 Z2360 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z372,Z3533,(R (R Z7430 u16 16) u80 80),Z372⟩,⟨Z1211,Z4491,Z1211,Z1211⟩,⟨Z1869,Z5299,Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z6567 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z546,Z3756,Z7522,Z546⟩,⟨Z1369,Z4678,Z1369,Z1369⟩,⟨(R u103 Z2060 103),Z5536,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2810 u39 39),Z6810,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3021 u60 60) u63 63),(R (R Z7070 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u20 Z941 20),Z4076,(R Z7775 u128 128),(R u20 Z941 20)⟩,⟨(R u29 Z1565 29),Z4925,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2257,Z5757,Z2257,Z2257⟩⟩,⟨⟨(R u14 Z267 14),Z3341,(R (R Z7305 u16 16) u80 80),(R u14 Z267 14)⟩,⟨Z1139,Z4352,Z1139,Z1139⟩,⟨(R u103 Z1809 103),Z5209,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (R Z6295 u16 16) u80 80),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R Z405 u80 80),Z3613,(R (R Z7448 u16 16) u80 80),(R Z405 u80 80)⟩,⟨Z1237,Z4527,Z1237,Z1237⟩,⟨Z1948,Z5438,Z1948,Z1948⟩,⟨(R u113 Z2605 113),Z6724,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z573,Z3813,Z7555,Z573⟩,⟨Z1406,Z4769,Z1406,Z1406⟩,⟨Z2083,Z5577,Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6839,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 Z3044 127),Z7176,(R u1 Z99 1)⟩,⟨(R u20 Z994 20),Z4106,(R Z7831 u128 128),(R u20 Z994 20)⟩,⟨(R Z1630 u16 16),Z4961,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2281,Z5962,Z2281,Z2281⟩⟩,⟨⟨Z306,Z3399,(R Z7382 u128 128),Z306⟩,⟨Z1172,Z4400,Z1172,Z1172⟩,⟨Z1831,Z5231,Z1831,Z1831⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3647,(R (R Z7472 u16 16) u80 80),Z475⟩,⟨(R u93 Z1287 93),Z4564,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5466,Z1976,Z1976⟩,⟨Z2681,(R (R Z6764 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z611,Z3856,(R Z7617 u128 128),Z611⟩,⟨(R u20 Z1427 20),Z4807,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2159,Z5611,Z2159,Z2159⟩,⟨Z2855,Z6864,Z2855,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u49 Z2895 49),(R (R Z6935 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z767,Z4006,Z7692,Z767⟩,⟨(R u93 Z1485 93),Z4839,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2209,Z5667,Z2209,Z2209⟩⟩,⟨⟨(R u20 Z160 20),(R u126 Z3201 126),Z7213,(R u20 Z160 20)⟩,⟨(R u93 Z1077 93),Z4226,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1712,Z4992,Z1712,Z1712⟩,⟨(R u109 Z2326 109),Z6066,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3463,(R (R Z7417 u16 16) u80 80),(R u103 Z346 103)⟩,⟨Z1199,Z4452,Z1199,Z1199⟩,⟨Z1857,Z5268,Z1857,Z1857⟩,⟨(R u49 Z2527 49),Z6466,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z519,Z3718,(R Z7500 u128 128),Z519⟩,⟨Z1349,Z4650,Z1349,Z1349⟩,⟨Z2046,Z5516,Z2046,Z2046⟩,⟨(R u126 Z2769 126),Z6794,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2979 126),Z6975,(R u65 Z34 65)⟩,⟨Z900,Z4032,Z7743,Z900⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4869,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R Z2238 u111 111),Z5718,(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u1 Z195 1),Z3320,Z7278,(R u1 Z195 1)⟩,⟨Z1121,Z4323,Z1121,Z1121⟩,⟨Z1762,Z5017,Z1762,Z1762⟩,⟨(R u45 Z2386 45),Z6186,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z380,Z3555,(R (R Z7434 u16 16) u80 80),Z380⟩,⟨Z1215,Z4496,Z1215,Z1215⟩,⟨(R u109 Z1906 109),Z5420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),(R Z6599 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z555,Z3761,Z7527,Z555⟩,⟨Z1382,Z4695,Z1382,Z1382⟩,⟨(R u103 Z2064 103),Z5544,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2817,Z6818,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3025 u63 63),(R (R Z7076 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z979,Z4082,(R Z7790 u128 128),Z979⟩,⟨(R u93 Z1582 93),Z4930,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2267 u60 60),Z5774,(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z285,Z3355,Z7316,Z285⟩,⟨Z1144,Z4369,Z1144,Z1144⟩,⟨Z1819,Z5215,Z1819,Z1819⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R Z6310 u16 16) u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R Z429 u13 13),Z3618,(R (R Z7453 u16 16) u80 80),(R Z429 u13 13)⟩,⟨Z1247,Z4532,Z1247,Z1247⟩,⟨Z1962,Z5445,Z1962,Z1962⟩,⟨(R u113 Z2615 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z580,Z3818,Z7570,Z580⟩,⟨Z1410,Z4775,Z1410,Z1410⟩,⟨(R u109 Z2116 109),Z5591,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2842,Z6843,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3082 124),(R (R Z7190 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z998 20),Z4196,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1643,Z4968,Z1643,Z1643⟩,⟨(R u124 Z2285 124),Z5978,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3417,(R (R Z7400 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1179,Z4406,Z1179,Z1179⟩,⟨Z1835,Z5240,Z1835,Z1835⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z483,Z3653,(R (R Z7476 u16 16) u80 80),Z483⟩,⟨Z1307,Z4572,Z1307,Z1307⟩,⟨(R u103 Z2010 103),Z5474,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2714 113),Z6773,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z615,Z3868,Z7634,Z615⟩,⟨Z1445,Z4815,Z1445,Z1445⟩,⟨Z2170,Z5619,Z2170,Z2170⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2934 113),(R (R Z6940 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z4011,Z7707,(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z4844,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2214,Z5676,Z2214,Z2214⟩⟩,⟨⟨Z176,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z7229,Z176⟩,⟨Z1095,Z4232,Z1095,Z1095⟩,⟨Z1735,Z4997,Z1735,Z1735⟩,⟨(R u45 Z2331 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z356,Z3495,(R (R (R Z7422 u16 16) u80 80) u128 128),Z356⟩,⟨Z1203,Z4470,Z1203,Z1203⟩,⟨Z1861,Z5278,Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6502,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z536,Z3729,(R Z7511 u128 128),Z536⟩,⟨Z1355,Z4655,Z1355,Z1355⟩,⟨Z2050,Z5523,Z2050,Z2050⟩,⟨(R u126 Z2774 126),Z6799,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z2986 124),Z6996,(R u1 Z38 1)⟩,⟨Z927,Z4055,Z7751,Z927⟩,⟨(R u93 Z1531 93),Z4883,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2243,Z5732,Z2243,Z2243⟩⟩,⟨⟨Z244,Z3325,(R (R Z7296 u16 16) u80 80),Z244⟩,⟨Z1131,Z4331,Z1131,Z1131⟩,⟨(R Z1786 u39 39),Z5025,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2452,(R (R Z6234 u16 16) u80 80),Z2452,Z2452⟩⟩,⟨⟨Z391,Z3569,(R (R Z7438 u16 16) u80 80),Z391⟩,⟨(R u20 Z1219 20),Z4514,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1927,Z5426,Z1927,Z1927⟩,⟨(R u49 Z2586 49),Z6638,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z561,Z3767,Z7533,Z561⟩,⟨Z1388,Z4738,Z1388,Z1388⟩,⟨Z2069,Z5553,Z2069,Z2069⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z6828 u128 128),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u124 Z3030 124) 127),Z7082,(R u65 Z70 65)⟩,⟨(R Z984 u84 84),Z4094,Z7798,(R Z984 u84 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z4952,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u124 Z2271 124),Z5798,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R Z294 u78 78),Z3375,Z7344,(R Z294 u78 78)⟩,⟨Z1148,Z4378,Z1148,Z1148⟩,⟨Z1823,Z5222,Z1823,Z1823⟩,⟨(R u49 Z2493 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3633,(R (R Z7458 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1251,Z4536,Z1251,Z1251⟩,⟨Z1968,Z5450,Z1968,Z1968⟩,⟨(R u20 Z2647 20),Z6752,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z591 u16 16),Z3830,Z7582,(R Z591 u16 16)⟩,⟨Z1414,Z4780,Z1414,Z1414⟩,⟨Z2136,Z5598,Z2136,Z2136⟩,⟨Z2846,Z6850,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3092 124),(R (R Z7194 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u20 Z1002 20),Z4203,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z4973,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2297 45),Z6002,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z329,Z3428,(R (R Z7404 u16 16) u80 80),Z329⟩,⟨Z1183,Z4427,Z1183,Z1183⟩,⟨Z1839,Z5247,Z1839,Z1839⟩,⟨(R u113 Z2514 113),(R Z6398 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z500,Z3672,(R (R (R Z7482 u16 16) u80 80) u128 128),Z500⟩,⟨Z1321,Z4593,Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z5488,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,(R (R Z6782 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3915,Z7647,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1452 124),Z4820,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2182,Z5633,Z2182,Z2182⟩,⟨Z2870,(R Z6882 u128 128),Z2870,Z2870⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2882,(R Z6916 u128 128),(R u1 Z4 1)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z3983,Z7667,(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1470 29),Z4828,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2187,Z5653,Z2187,Z2187⟩⟩,⟨⟨(R u65 Z128 65),(R (R u124 Z3100 124) u128 128),(R (R Z7200 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u20 Z1007 20),Z4211,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4981,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2307 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3452,(R (R Z7409 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1191,Z4442,Z1191,Z1191⟩,⟨Z1850,Z5254,Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6422,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z509,Z3690,(R (R (R Z7488 u16 16) u80 80) u128 128),Z509⟩,⟨Z1330,Z4602,Z1330,Z1330⟩,⟨(R (R u103 Z2029 103) u111 111),Z5499,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2758 u62 62),(R (R Z6787 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z2969 u60 60) u62 62),Z6946,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4022,Z7733,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4853,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2224,Z5694,Z2224,Z2224⟩⟩,⟨⟨(R Z188 u84 84),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7238,(R Z188 u84 84)⟩,⟨Z1108,Z4239,Z1108,Z1108⟩,⟨Z1753,Z5006,Z1753,Z1753⟩,⟨(R u109 Z2356 109),Z6130,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z365,Z3527,(R (R Z7427 u16 16) u80 80),Z365⟩,⟨(R u20 Z1208 20),Z4487,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1866,Z5293,Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z543,Z3738,Z7517,Z543⟩,⟨Z1360,Z4674,Z1360,Z1360⟩,⟨(R u103 Z2057 103),Z5532,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u126 Z2780 126),Z6807,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2991 126),(R (R Z7053 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),Z4071,Z7769,(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),Z4922,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2251,Z5743,Z2251,Z2251⟩⟩,⟨⟨(R u14 Z262 14),Z3335,(R (R Z7302 u16 16) u80 80),(R u14 Z262 14)⟩,⟨Z1136,Z4347,Z1136,Z1136⟩,⟨(R u103 Z1796 103),Z5043,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2460 u16 16),Z6270,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z402,Z3591,(R (R Z7445 u16 16) u80 80),Z402⟩,⟨Z1231,Z4520,Z1231,Z1231⟩,⟨Z1943,Z5434,Z1943,Z1943⟩,⟨(R u113 Z2602 113),Z6694,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z567,Z3795,(R Z7551 u128 128),Z567⟩,⟨Z1396,Z4745,Z1396,Z1396⟩,⟨Z2075,Z5568,Z2075,Z2075⟩,⟨(R u103 Z2829 103),Z6833,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3035 124),Z7089,(R u1 Z90 1)⟩,⟨(R u20 Z991 20),Z4102,Z7818,(R u20 Z991 20)⟩,⟨Z1624,Z4957,Z1624,Z1624⟩,⟨Z2277,Z5843,Z2277,Z2277⟩⟩,⟨⟨(R Z299 u78 78),Z3393,Z7371,(R Z299 u78 78)⟩,⟨Z1167,Z4386,Z1167,Z1167⟩,⟨Z1828,Z5228,Z1828,Z1828⟩,⟨(R u49 Z2499 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3642,(R (R Z7466 u16 16) u80 80),(R u14 Z466 14)⟩,⟨Z1278,Z4556,Z1278,Z1278⟩,⟨Z1973,Z5459,Z1973,Z1973⟩,⟨(R u124 Z2668 124),Z6757,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z601,Z3852,Z7605,Z601⟩,⟨(R u20 Z1421 20),Z4803,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2156,Z5604,Z2156,Z2156⟩,⟨Z2851,Z6858,Z2851,Z2851⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z2891 u128 128),(R (R Z6932 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z3998,Z7689,(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1476 29),Z4833,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2197,Z5659,Z2197,Z2197⟩⟩,⟨⟨Z141,(R (R u124 Z3104 124) u128 128),Z7208,Z141⟩,⟨(R u29 Z1044 29),Z4216,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2317 109),Z6054,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z343,Z3458,(R (R Z7413 u16 16) u80 80),Z343⟩,⟨Z1196,Z4448,Z1196,Z1196⟩,⟨Z1854,Z5262,Z1854,Z1854⟩,⟨(R u49 Z2524 49),Z6451,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z513,Z3712,Z7494,Z513⟩,⟨Z1344,Z4606,Z1344,Z1344⟩,⟨Z2043,Z5512,Z2043,Z2043⟩,⟨Z2763,(R (R Z6791 u16 16) u80 80),Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z2975 124),Z6953,(R u65 Z30 65)⟩,⟨Z883,Z4027,(R Z7740 u128 128),Z883⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4862,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2235,Z5711,Z2235,Z2235⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z3287 u60 60) u62 62) u63 63),Z7259,(R Z192 u84 84)⟩,⟨Z1117,Z4318,Z1117,Z1117⟩,⟨Z1759,Z5014,Z1759,Z1759⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6175 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z377 u16 16),Z3536,(R (R Z7431 u16 16) u80 80),(R Z377 u16 16)⟩,⟨(R u20 Z1212 20),Z4492,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1870,Z5303,Z1870,Z1870⟩,⟨(R u113 Z2557 113),Z6574,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z547,Z3758,Z7524,Z547⟩,⟨Z1370,Z4679,Z1370,Z1370⟩,⟨(R u103 Z2061 103),Z5537,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6811,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3022 u60 60) u63 63),(R (R Z7071 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z953,Z4078,Z7777,Z953⟩,⟨(R u29 Z1567 29),Z4926,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2260,Z5768,Z2260,Z2260⟩⟩,⟨⟨Z270,Z3351,(R (R (R Z7306 u16 16) u80 80) u128 128),Z270⟩,⟨Z1140,Z4354,Z1140,Z1140⟩,⟨(R u103 Z1810 103),Z5210,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z6298 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨Z406,Z3614,(R (R Z7450 u16 16) u80 80),Z406⟩,⟨Z1241,Z4528,Z1241,Z1241⟩,⟨Z1951,Z5439,Z1951,Z1951⟩,⟨(R u113 Z2612 113),Z6725,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z574,Z3814,(R Z7556 u128 128),Z574⟩,⟨Z1407,Z4770,Z1407,Z1407⟩,⟨(R u45 Z2084 45),Z5587,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6840,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3045,Z7180,(R u1 Z100 1)⟩,⟨(R u20 Z995 20),Z4107,(R Z7847 u128 128),(R u20 Z995 20)⟩,⟨(R Z1631 u16 16),Z4962,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u124 Z2282 124),Z5966,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨Z308,Z3401,Z7383,Z308⟩,⟨Z1173,Z4402,Z1173,Z1173⟩,⟨Z1832,Z5236,Z1832,Z1832⟩,⟨(R u113 Z2507 113),Z6354,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3649,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u14 Z476 14)⟩,⟨(R u93 Z1292 93),Z4567,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2004 103),Z5467,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2682 49),Z6769,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3857,Z7618,(R Z612 u80 80)⟩,⟨(R u20 Z1430 20),Z4808,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2161,Z5612,Z2161,Z2161⟩,⟨Z2856,Z6865,Z2856,Z2856⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2921 113),(R (R Z6936 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z771 u80 80),Z4007,(R Z7696 u128 128),(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),Z4840,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2210,Z5668,Z2210,Z2210⟩⟩,⟨⟨(R u20 Z161 20),(R u126 Z3202 126),Z7215,(R u20 Z161 20)⟩,⟨(R u93 Z1082 93),Z4227,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1723,Z4993,Z1723,Z1723⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6070,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z347,Z3464,(R (R Z7419 u16 16) u80 80),Z347⟩,⟨Z1200,Z4454,Z1200,Z1200⟩,⟨Z1858,Z5270,Z1858,Z1858⟩,⟨(R u49 Z2528 49),Z6470,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z522,Z3719,Z7501,Z522⟩,⟨Z1350,Z4651,Z1350,Z1350⟩,⟨Z2047,Z5517,Z2047,Z2047⟩,⟨(R u126 Z2771 126),Z6795,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R u124 Z2983 124) 126),(R Z6991 u128 128),Z35⟩,⟨Z901,Z4034,(R Z7747 u128 128),Z901⟩,⟨(R u93 Z1527 93),Z4870,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2240 u111 111),Z5719,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨(R u1 Z207 1),Z3321,(R (R Z7293 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z1122,Z4326,Z1122,Z1122⟩,⟨Z1763,Z5022,Z1763,Z1763⟩,⟨(R u45 Z2395 45),Z6190,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z385,Z3563,(R (R Z7435 u16 16) u80 80),Z385⟩,⟨Z1216,Z4498,Z1216,Z1216⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5421,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2577 49),Z6606,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z557,Z3762,Z7529,Z557⟩,⟨Z1383,Z4696,Z1383,Z1383⟩,⟨(R u103 Z2065 103),Z5545,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u127 Z2818 127),Z6821,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u124 Z3026 124) 127),(R (R Z7077 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z980,Z4083,(R Z7793 u128 128),Z980⟩,⟨(R u127 (R u93 Z1583 93) 127),Z4931,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2268 u60 60),Z5775,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z286,Z3359,Z7321,Z286⟩,⟨Z1145,Z4372,Z1145,Z1145⟩,⟨Z1820,Z5216,Z1820,Z1820⟩,⟨(R u49 Z2490 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3619,(R (R Z7454 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z1248 u84 84),Z4533,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1963,Z5447,Z1963,Z1963⟩,⟨(R u113 Z2616 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z581,Z3821,Z7571,Z581⟩,⟨Z1411,Z4777,Z1411,Z1411⟩,⟨(R u109 Z2121 109),Z5592,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R Z6847 u128 128),Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u124 Z3086 124),(R (R Z7191 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z999 20),Z4198,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1653 u80 80),Z4969,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 Z2287 124),Z5986,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z323 u39 39),Z3422,(R (R Z7401 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1180,Z4422,Z1180,Z1180⟩,⟨Z1836,Z5241,Z1836,Z1836⟩,⟨(R u113 Z2511 113),Z6374,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z488,Z3654,(R (R Z7477 u16 16) u80 80),Z488⟩,⟨Z1310,Z4574,Z1310,Z1310⟩,⟨(R u103 Z2013 103),Z5475,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2719 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3875,Z7637,(R Z616 u80 80)⟩,⟨(R u124 Z1446 124),Z4816,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2176,Z5620,Z2176,Z2176⟩,⟨Z2864,(R Z6873 u128 128),Z2864,Z2864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2942 u125 125),(R (R Z6941 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z830,Z4012,(R Z7711 u128 128),Z830⟩,⟨(R u93 Z1491 93),Z4845,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2215,Z5687,Z2215,Z2215⟩⟩,⟨⟨Z178,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z7231,Z178⟩,⟨Z1096,Z4234,Z1096,Z1096⟩,⟨Z1736,Z4998,Z1736,Z1736⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6114,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z357,Z3496,(R (R Z7423 u16 16) u80 80),Z357⟩,⟨Z1204,Z4471,Z1204,Z1204⟩,⟨Z1862,Z5279,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6506,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z538,Z3730,Z7512,Z538⟩,⟨Z1356,Z4656,Z1356,Z1356⟩,⟨(R Z2051 u39 39),Z5525,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u126 Z2775 126),Z6800,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z2987 124),Z7002,(R u1 Z39 1)⟩,⟨Z929,Z4056,(R Z7753 u128 128),Z929⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4885,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2244,Z5733,Z2244,Z2244⟩⟩,⟨⟨Z247,Z3326,(R (R Z7297 u16 16) u80 80),Z247⟩,⟨Z1132,Z4334,Z1132,Z1132⟩,⟨(R Z1787 u39 39),Z5036,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2456,(R (R Z6235 u16 16) u80 80),Z2456,Z2456⟩⟩,⟨⟨Z392,Z3572,(R (R Z7441 u16 16) u80 80),Z392⟩,⟨(R u20 Z1220 20),Z4515,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1931,Z5427,Z1931,Z1931⟩,⟨(R u49 Z2587 49),(R Z6650 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z562,Z3771,(R Z7538 u128 128),Z562⟩,⟨Z1389,Z4740,Z1389,Z1389⟩,⟨Z2070,Z5554,Z2070,Z2070⟩,⟨(R u127 Z2822 127),Z6829,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u124 Z3031 124) 127),Z7083,(R u65 Z71 65)⟩,⟨(R Z985 u84 84),Z4095,(R Z7802 u128 128),(R Z985 u84 84)⟩,⟨(R u93 Z1593 93),Z4953,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2272,Z5802,Z2272,Z2272⟩⟩,⟨⟨(R Z295 u78 78),Z3378,Z7345,(R Z295 u78 78)⟩,⟨Z1154,Z4379,Z1154,Z1154⟩,⟨Z1824,Z5223,Z1824,Z1824⟩,⟨(R u49 Z2494 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3635,(R (R Z7459 u16 16) u80 80),(R u65 Z447 65)⟩,⟨(R Z1252 u84 84),Z4538,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z1969,Z5454,Z1969,Z1969⟩,⟨(R Z2649 u60 60),Z6753,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z593,Z3843,(R Z7587 u128 128),Z593⟩,⟨(R u20 Z1415 20),Z4799,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2140,Z5599,Z2140,Z2140⟩,⟨Z2847,Z6851,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3093 124),(R (R Z7195 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u20 Z1003 20),Z4204,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z4974,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2298 45),Z6006,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u103 Z330 103),Z3430,(R (R Z7405 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1184,Z4428,Z1184,Z1184⟩,⟨Z1840,Z5248,Z1840,Z1840⟩,⟨(R u113 Z2515 113),Z6402,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z501,Z3674,(R (R Z7484 u16 16) u80 80),Z501⟩,⟨Z1322,Z4595,Z1322,Z1322⟩,⟨(R (R u103 Z2024 103) u111 111),Z5489,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2737,(R (R Z6783 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3974,(R Z7651 u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1455 124),Z4821,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2183,Z5634,Z2183,Z2183⟩,⟨Z2872,(R (R Z6886 u16 16) u80 80),Z2872,Z2872⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2885,(R (R Z6917 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u14 (R Z696 u13 13) 14),Z3984,Z7668,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1472 29),Z4829,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2188,Z5654,Z2188,Z2188⟩⟩,⟨⟨(R u65 Z129 65),(R (R u124 Z3101 124) u128 128),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u65 Z129 65)⟩,⟨(R u20 Z1008 20),Z4212,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4982,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z6043 u16 16) u80 80),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z340,Z3454,(R (R (R Z7410 u16 16) u80 80) u128 128),Z340⟩,⟨Z1192,Z4443,Z1192,Z1192⟩,⟨Z1851,Z5258,Z1851,Z1851⟩,⟨(R u113 Z2521 113),Z6426,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3691,Z7489,(R Z510 u78 78)⟩,⟨Z1335,Z4603,Z1335,Z1335⟩,⟨Z2030,Z5509,Z2030,Z2030⟩,⟨(R Z2759 u62 62),(R (R Z6788 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2970 u60 60),Z6948,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4023,Z7734,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,Z4855,Z1500,Z1500⟩,⟨Z2225,Z5698,Z2225,Z2225⟩⟩,⟨⟨Z189,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),Z7240,Z189⟩,⟨Z1111,Z4240,Z1111,Z1111⟩,⟨Z1755,Z5007,Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z6146,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z366,Z3528,(R (R Z7428 u16 16) u80 80),Z366⟩,⟨Z1209,Z4488,Z1209,Z1209⟩,⟨Z1867,Z5294,Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z544,Z3739,Z7519,Z544⟩,⟨Z1363,Z4675,Z1363,Z1363⟩,⟨(R u103 Z2058 103),Z5533,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2783,Z6808,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2999,(R (R Z7068 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z934,Z4072,Z7770,Z934⟩,⟨(R u29 Z1556 29),Z4923,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2253,Z5754,Z2253,Z2253⟩⟩,⟨⟨Z263,Z3337,(R (R Z7303 u16 16) u80 80),Z263⟩,⟨Z1137,Z4350,Z1137,Z1137⟩,⟨Z1799,Z5047,Z1799,Z1799⟩,⟨(R Z2461 u16 16),Z6278,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R Z403 u80 80),Z3594,(R (R Z7446 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1235,Z4525,Z1235,Z1235⟩,⟨Z1945,Z5436,Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z568,Z3799,Z7552,Z568⟩,⟨Z1402,Z4746,Z1402,Z1402⟩,⟨Z2076,Z5572,Z2076,Z2076⟩,⟨(R u127 (R u103 Z2830 103) 127),Z6834,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3037 127),(R (R Z7173 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u20 Z992 20),Z4103,Z7819,(R u20 Z992 20)⟩,⟨(R Z1627 u16 16),Z4959,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 Z2278 124),Z5853,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z300,Z3394,Z7372,Z300⟩,⟨Z1170,Z4395,Z1170,Z1170⟩,⟨Z1829,Z5229,Z1829,Z1829⟩,⟨(R u49 Z2502 49),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u14 Z471 14),Z3644,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u14 Z471 14)⟩,⟨(R u93 Z1281 93),Z4562,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5460,Z1974,Z1974⟩,⟨(R u124 Z2671 124),Z6758,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z605,Z3854,(R Z7611 u128 128),Z605⟩,⟨(R u20 Z1424 20),Z4804,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2157,Z5608,Z2157,Z2157⟩,⟨Z2852,(R Z6862 u128 128),Z2852,Z2852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2892 u128 128),(R (R Z6933 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4002,Z7690,(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4834,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2198,Z5663,Z2198,Z2198⟩⟩,⟨⟨(R u20 Z158 20),(R u45 (R u29 Z3124 29) 45),Z7210,(R u20 Z158 20)⟩,⟨(R u93 Z1070 93),Z4218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4987,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3460,(R (R Z7415 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1197,Z4450,Z1197,Z1197⟩,⟨Z1855,Z5263,Z1855,Z1855⟩,⟨(R u49 Z2525 49),Z6454,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z516,Z3715,Z7495,Z516⟩,⟨Z1347,Z4607,Z1347,Z1347⟩,⟨Z2044,Z5514,Z2044,Z2044⟩,⟨Z2764,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z2976 124),Z6954,(R u65 Z31 65)⟩,⟨(R u20 Z894 20),Z4028,Z7741,(R u20 Z894 20)⟩,⟨(R u29 Z1505 29),Z4863,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2236 u111 111),Z5712,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨(R Z193 u84 84),Z3317,Z7266,(R Z193 u84 84)⟩,⟨Z1118,Z4319,Z1118,Z1118⟩,⟨Z1760,Z5015,Z1760,Z1760⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6178,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z378 u16 16),Z3539,(R (R Z7432 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u20 Z1213 20),Z4494,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5418,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z548,Z3759,Z7525,Z548⟩,⟨Z1380,Z4680,Z1380,Z1380⟩,⟨(R u103 Z2062 103),Z5538,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u127 Z2815 127),Z6813,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3023 u60 60),(R (R Z7073 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z954,Z4079,(R Z7781 u128 128),Z954⟩,⟨(R u93 Z1580 93),Z4927,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2263 u60 60),Z5769,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z276,Z3352,Z7310,Z276⟩,⟨Z1142,Z4355,Z1142,Z1142⟩,⟨Z1815,Z5211,Z1815,Z1815⟩,⟨(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z6302 u16 16) u80 80),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R (R Z2484 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3615,(R (R Z7451 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1242,Z4530,Z1242,Z1242⟩,⟨Z1957,Z5443,Z1957,Z1957⟩,⟨(R u113 Z2613 113),Z6726,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z575,Z3816,Z7558,Z575⟩,⟨Z1408,Z4771,Z1408,Z1408⟩,⟨(R u109 Z2110 109),Z5588,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6841,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3080 124),(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z996 20),Z4108,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1632 u16 16),Z4966,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2283,(R (R Z5970 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨Z314,Z3413,(R (R Z7398 u16 16) u80 80),Z314⟩,⟨Z1175,Z4403,Z1175,Z1175⟩,⟨Z1833,Z5237,Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3651,(R (R Z7474 u16 16) u80 80),(R u14 Z477 14)⟩,⟨(R u93 Z1293 93),Z4568,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2007 103),Z5468,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2708 113),Z6770,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z613 u80 80),Z3861,(R Z7622 u128 128),(R Z613 u80 80)⟩,⟨Z1442,Z4809,Z1442,Z1442⟩,⟨Z2164,Z5613,Z2164,Z2164⟩,⟨Z2857,Z6866,Z2857,Z2857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2927 113),(R (R Z6937 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R (R Z772 u80 80) u111 111),Z4008,Z7705,(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1487 93),Z4842,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2211,Z5674,Z2211,Z2211⟩⟩,⟨⟨Z163,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7221,Z163⟩,⟨(R u93 Z1083 93),Z4228,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1733,Z4995,Z1733,Z1733⟩,⟨Z2329,Z6078,Z2329,Z2329⟩⟩,⟨⟨Z353,Z3467,(R (R Z7420 u16 16) u80 80),Z353⟩,⟨Z1201,Z4455,Z1201,Z1201⟩,⟨Z1859,Z5271,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z6490 u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z531,Z3724,Z7505,Z531⟩,⟨Z1353,Z4652,Z1353,Z1353⟩,⟨Z2048,Z5521,Z2048,Z2048⟩,⟨Z2772,Z6796,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R u124 Z2984 124) 126),Z6992,(R u1 Z36 1)⟩,⟨Z908,Z4035,Z7748,Z908⟩,⟨(R u93 Z1528 93),Z4871,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2241 u111 111),Z5720,(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u65 Z221 65),Z3323,(R (R Z7294 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1125,Z4327,Z1125,Z1125⟩,⟨Z1765,Z5023,Z1765,Z1765⟩,⟨Z2435,Z6210,Z2435,Z2435⟩⟩,⟨⟨Z386,Z3564,(R (R Z7436 u16 16) u80 80),Z386⟩,⟨Z1217,Z4499,Z1217,Z1217⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5424,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2578 49),(R Z6626 u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z559,Z3763,(R Z7530 u128 128),Z559⟩,⟨Z1384,Z4736,Z1384,Z1384⟩,⟨(R u103 Z2066 103),Z5547,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2819 103),Z6822,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3028 124),(R (R Z7080 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z981,Z4087,(R Z7795 u128 128),Z981⟩,⟨(R u93 Z1590 93),Z4932,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2269,Z5796,Z2269,Z2269⟩⟩,⟨⟨Z289,Z3372,Z7322,Z289⟩,⟨Z1146,Z4375,Z1146,Z1146⟩,⟨Z1821,Z5217,Z1821,Z1821⟩,⟨(R u49 Z2491 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3620,(R (R Z7455 u16 16) u80 80),(R u65 Z440 65)⟩,⟨(R Z1249 u84 84),Z4534,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z1966,Z5448,Z1966,Z1966⟩,⟨(R u113 Z2617 113),Z6750,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z585,Z3823,Z7572,Z585⟩,⟨Z1412,Z4778,Z1412,Z1412⟩,⟨(R u109 Z2122 109),Z5593,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,Z6848,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u124 Z3087 124),(R (R Z7192 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u20 Z1000 20),Z4199,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1654 u128 128),Z4970,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u124 Z2288 124),Z5990,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R Z325 u39 39),Z3424,(R (R Z7402 u16 16) u80 80),(R Z325 u39 39)⟩,⟨Z1181,Z4423,Z1181,Z1181⟩,⟨Z1837,Z5242,Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6378,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z489,Z3656,(R (R (R Z7478 u16 16) u80 80) u128 128),Z489⟩,⟨Z1315,Z4575,Z1315,Z1315⟩,⟨(R u103 Z2015 103),Z5476,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2720 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3881,(R Z7642 u128 128),(R Z617 u80 80)⟩,⟨(R u124 Z1449 124),Z4817,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2177,Z5621,Z2177,Z2177⟩,⟨Z2867,(R Z6877 u128 128),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2946,(R (R Z6942 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4014,(R Z7717 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1493 93),Z4849,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2217,Z5688,Z2217,Z2217⟩⟩,⟨⟨Z180,(R u126 (R Z3209 u125 125) 126),Z7232,Z180⟩,⟨Z1098,Z4235,Z1098,Z1098⟩,⟨Z1737,Z5002,Z1737,Z1737⟩,⟨(R u45 Z2334 45),Z6118,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z359,Z3500,(R (R Z7424 u16 16) u80 80),Z359⟩,⟨Z1205,Z4472,Z1205,Z1205⟩,⟨Z1863,Z5280,Z1863,Z1863⟩,⟨(R u113 Z2550 113),Z6510,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z539,Z3732,Z7513,Z539⟩,⟨Z1357,Z4658,Z1357,Z1357⟩,⟨(R Z2052 u39 39),Z5526,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2776,Z6801,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z2988 124),(R Z7008 u128 128),(R u1 Z40 1)⟩,⟨(R Z930 u84 84),Z4062,Z7754,(R Z930 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4889,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2246,Z5734,Z2246,Z2246⟩⟩,⟨⟨(R u14 Z249 14),Z3327,(R (R Z7298 u16 16) u80 80),(R u14 Z249 14)⟩,⟨Z1133,Z4336,Z1133,Z1133⟩,⟨(R Z1788 u39 39),Z5037,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2457 u16 16),Z6238,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z395,Z3575,(R (R Z7442 u16 16) u80 80),Z395⟩,⟨Z1221,Z4516,Z1221,Z1221⟩,⟨Z1936,Z5431,Z1936,Z1936⟩,⟨(R u49 Z2589 49),(R Z6651 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z563,Z3773,Z7546,Z563⟩,⟨Z1391,Z4741,Z1391,Z1391⟩,⟨Z2071,Z5555,Z2071,Z2071⟩,⟨(R u103 Z2823 103),Z6830,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨Z87,(R u127 (R u124 Z3032 124) 127),Z7084,Z87⟩,⟨(R Z986 u84 84),Z4096,Z7803,(R Z986 u84 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z4954,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u124 Z2274 124),Z5803,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z296,Z3382,Z7354,Z296⟩,⟨Z1155,Z4380,Z1155,Z1155⟩,⟨Z1825,Z5224,Z1825,Z1825⟩,⟨(R u49 Z2496 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z455,Z3637,(R (R (R Z7460 u16 16) u80 80) u128 128),Z455⟩,⟨(R Z1253 u84 84),Z4539,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z1970,Z5455,Z1970,Z1970⟩,⟨(R u124 Z2659 124),Z6754,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z594,Z3845,Z7590,Z594⟩,⟨Z1416,Z4800,Z1416,Z1416⟩,⟨Z2150,Z5601,Z2150,Z2150⟩,⟨Z2848,(R Z6855 u128 128),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3094 124),(R (R Z7196 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u20 Z1004 20),Z4207,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z4975,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2300 45),Z6014,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3432,(R (R Z7406 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1186,Z4430,Z1186,Z1186⟩,⟨Z1846,Z5249,Z1846,Z1846⟩,⟨(R u113 Z2516 113),Z6406,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3675,(R (R (R Z7485 u16 16) u80 80) u128 128),(R Z506 u78 78)⟩,⟨Z1323,Z4596,Z1323,Z1323⟩,⟨(R (R u103 Z2025 103) u111 111),Z5490,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2750,(R (R Z6784 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z3975,(R Z7659 u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u124 Z1458 124),Z4822,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2184,Z5638,Z2184,Z2184⟩,⟨Z2873,(R (R Z6902 u16 16) u80 80),Z2873,Z2873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2887 u128 128),Z6918,(R u1 Z7 1)⟩,⟨Z724,Z3990,(R Z7672 u128 128),Z724⟩,⟨(R u29 Z1473 29),Z4831,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2189,Z5657,Z2189,Z2189⟩⟩,⟨⟨(R u65 Z130 65),(R u124 Z3102 124),Z7203,(R u65 Z130 65)⟩,⟨(R u20 Z1009 20),Z4213,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4984,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2314 109),Z6046,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3455,(R (R Z7411 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1193,Z4444,Z1193,Z1193⟩,⟨Z1852,Z5259,Z1852,Z1852⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨(R Z511 u78 78),Z3708,Z7490,(R Z511 u78 78)⟩,⟨Z1336,Z4604,Z1336,Z1336⟩,⟨Z2041,Z5510,Z2041,Z2041⟩,⟨(R Z2760 u62 62),(R (R Z6789 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2972 u60 60) u62 62),Z6949,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4024,Z7735,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),Z4859,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2230,Z5708,Z2230,Z2230⟩⟩,⟨⟨(R Z190 u84 84),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7249,(R Z190 u84 84)⟩,⟨Z1114,Z4314,Z1114,Z1114⟩,⟨Z1756,Z5008,Z1756,Z1756⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6154,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z369,Z3531,(R (R Z7429 u16 16) u80 80),Z369⟩,⟨Z1210,Z4490,Z1210,Z1210⟩,⟨Z1868,Z5298,Z1868,Z1868⟩,⟨(R u113 Z2555 113),Z6554,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z545,Z3741,(R Z7521 u128 128),Z545⟩,⟨Z1368,Z4676,Z1368,Z1368⟩,⟨(R u103 Z2059 103),Z5535,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2787,Z6809,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3020 u60 60) u63 63),(R (R Z7069 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z936,Z4075,Z7771,Z936⟩,⟨(R u29 Z1564 29),Z4924,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2255,Z5755,Z2255,Z2255⟩⟩,⟨⟨(R u14 Z264 14),Z3339,(R (R Z7304 u16 16) u80 80),(R u14 Z264 14)⟩,⟨Z1138,Z4351,Z1138,Z1138⟩,⟨(R u103 Z1808 103),Z5208,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2472,(R (R Z6294 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z404 u80 80),Z3595,(R (R Z7447 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1236,Z4526,Z1236,Z1236⟩,⟨Z1946,Z5437,Z1946,Z1946⟩,⟨(R u113 Z2604 113),Z6717,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z569,Z3811,Z7553,Z569⟩,⟨Z1403,Z4747,Z1403,Z1403⟩,⟨Z2082,Z5573,Z2082,Z2082⟩,⟨(R u127 Z2831 127),(R Z6838 u128 128),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3042 127),Z7175,(R u1 Z92 1)⟩,⟨(R u20 Z993 20),Z4104,(R Z7826 u128 128),(R u20 Z993 20)⟩,⟨(R Z1629 u16 16),Z4960,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u124 Z2280 124),Z5958,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z303,Z3395,(R Z7376 u128 128),Z303⟩,⟨Z1171,Z4399,Z1171,Z1171⟩,⟨Z1830,Z5230,Z1830,Z1830⟩,⟨(R u49 Z2505 49),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3645,(R (R Z7468 u16 16) u80 80),(R u14 Z472 14)⟩,⟨(R u93 Z1286 93),Z4563,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨(R Z2677 u84 84),Z6761,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z606,Z3855,Z7613,Z606⟩,⟨Z1425,Z4806,Z1425,Z1425⟩,⟨Z2158,Z5610,Z2158,Z2158⟩,⟨Z2853,Z6863,Z2853,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2893,(R (R Z6934 u16 16) u80 80),(R u1 Z15 1)⟩,⟨(R Z750 u13 13),Z4004,Z7691,(R Z750 u13 13)⟩,⟨(R u93 Z1484 93),Z4838,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2199,Z5666,Z2199,Z2199⟩⟩,⟨⟨Z159,(R u45 (R u29 Z3125 29) 45),Z7212,Z159⟩,⟨(R u93 Z1076 93),Z4219,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4991,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2324 109),Z6062,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3462,(R (R Z7416 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1198,Z4451,Z1198,Z1198⟩,⟨Z1856,Z5264,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6458,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z518,Z3716,Z7496,Z518⟩,⟨Z1348,Z4608,Z1348,Z1348⟩,⟨Z2045,Z5515,Z2045,Z2045⟩,⟨(R u126 Z2768 126),Z6793,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z2978 126),Z6957,(R u65 Z32 65)⟩,⟨(R u20 Z896 20),Z4030,Z7742,(R u20 Z896 20)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4864,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R Z2237 u111 111),Z5713,(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z194,Z3319,(R Z7277 u128 128),Z194⟩,⟨Z1119,Z4322,Z1119,Z1119⟩,⟨Z1761,Z5016,Z1761,Z1761⟩,⟨(R u45 Z2383 45),Z6182,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z379 u16 16),Z3540,(R (R (R Z7433 u16 16) u80 80) u128 128),(R Z379 u16 16)⟩,⟨(R u20 Z1214 20),Z4495,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1905 109),Z5419,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6586,Z2575,Z2575⟩⟩,⟨⟨Z551,Z3760,Z7526,Z551⟩,⟨Z1381,Z4694,Z1381,Z1381⟩,⟨(R u103 Z2063 103),Z5542,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u103 Z2816 103),(R Z6817 u128 128),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3024 u60 60) u63 63),(R (R Z7074 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z962,Z4080,Z7782,Z962⟩,⟨(R u93 Z1581 93),Z4928,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2266 u60 60),Z5770,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z277,Z3353,Z7314,Z277⟩,⟨Z1143,Z4356,Z1143,Z1143⟩,⟨Z1818,Z5213,Z1818,Z1818⟩,⟨(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z6306 u16 16) u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R (R Z2485 u80 80) u111 111) u128 128)⟩⟩,⟨⟨(R u1 Z420 1),Z3616,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z420 1)⟩,⟨Z1243,Z4531,Z1243,Z1243⟩,⟨Z1961,Z5444,Z1961,Z1961⟩,⟨(R u113 Z2614 113),(R Z6730 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z579,Z3817,Z7567,Z579⟩,⟨Z1409,Z4773,Z1409,Z1409⟩,⟨(R u109 Z2115 109),Z5589,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2841,Z6842,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3081 124),(R (R Z7189 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z997 20),Z4194,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1637,Z4967,Z1637,Z1637⟩,⟨(R u124 Z2284 124),Z5974,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z317,Z3415,(R (R Z7399 u16 16) u80 80),Z317⟩,⟨Z1177,Z4404,Z1177,Z1177⟩,⟨Z1834,Z5238,Z1834,Z1834⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3652,(R (R Z7475 u16 16) u80 80),(R u14 Z478 14)⟩,⟨Z1304,Z4570,Z1304,Z1304⟩,⟨(R u103 Z2009 103),Z5469,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2713 113),Z6771,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3866,Z7633,(R Z614 u80 80)⟩,⟨(R u124 Z1443 124),Z4813,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2165,Z5618,Z2165,Z2165⟩,⟨Z2858,(R Z6868 u128 128),Z2858,Z2858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2933 113),(R (R Z6938 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z4010,Z7706,(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1489 93),Z4843,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2212,Z5675,Z2212,Z2212⟩⟩,⟨⟨Z172,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7228,Z172⟩,⟨Z1091,Z4231,Z1091,Z1091⟩,⟨Z1734,Z4996,Z1734,Z1734⟩,⟨(R u45 Z2330 45),Z6086,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z354,Z3493,(R (R Z7421 u16 16) u80 80),Z354⟩,⟨(R u20 Z1202 20),Z4456,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1860,Z5273,Z1860,Z1860⟩,⟨(R u49 Z2531 49),Z6494,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z533,Z3726,Z7506,Z533⟩,⟨Z1354,Z4654,Z1354,Z1354⟩,⟨Z2049,Z5522,Z2049,Z2049⟩,⟨Z2773,Z6797,Z2773,Z2773⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R u124 Z2985 124) 126),Z6994,(R u1 Z37 1)⟩,⟨Z926,Z4036,Z7749,Z926⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4872,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2242,Z5721,Z2242,Z2242⟩⟩,⟨⟨(R u65 Z232 65),Z3324,(R (R Z7295 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1128,Z4330,Z1128,Z1128⟩,⟨Z1773,Z5024,Z1773,Z1773⟩,⟨Z2440,Z6218,Z2440,Z2440⟩⟩,⟨⟨Z389,Z3566,(R (R Z7437 u16 16) u80 80),Z389⟩,⟨(R u20 Z1218 20),Z4500,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z6630,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z560,Z3764,Z7532,Z560⟩,⟨Z1385,Z4737,Z1385,Z1385⟩,⟨Z2068,Z5552,Z2068,Z2068⟩,⟨Z2820,Z6823,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3029 124),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u65 Z69 65)⟩,⟨(R Z983 u84 84),Z4088,Z7797,(R Z983 u84 84)⟩,⟨(R u93 Z1591 93),Z4933,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2270,Z5797,Z2270,Z2270⟩⟩,⟨⟨Z292,Z3373,Z7325,Z292⟩,⟨Z1147,Z4376,Z1147,Z1147⟩,⟨Z1822,Z5218,Z1822,Z1822⟩,⟨(R u49 Z2492 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3632,(R (R Z7456 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R Z1250 u84 84),Z4535,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨Z2628,Z6751,Z2628,Z2628⟩⟩,⟨⟨(R Z588 u16 16),Z3829,(R Z7577 u128 128),(R Z588 u16 16)⟩,⟨Z1413,Z4779,Z1413,Z1413⟩,⟨Z2133,Z5594,Z2133,Z2133⟩,⟨Z2845,Z6849,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3088 124),(R (R Z7193 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u20 Z1001 20),Z4200,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z4972,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2290,Z5994,Z2290,Z2290⟩⟩,⟨⟨Z328,Z3427,(R (R Z7403 u16 16) u80 80),Z328⟩,⟨Z1182,Z4426,Z1182,Z1182⟩,⟨Z1838,Z5243,Z1838,Z1838⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z499,Z3660,(R (R Z7481 u16 16) u80 80),Z499⟩,⟨Z1316,Z4576,Z1316,Z1316⟩,⟨(R u103 Z2016 103),Z5477,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2731 u125 125),(R (R Z6781 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3892,Z7645,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1451,Z4819,Z1451,Z1451⟩,⟨Z2179,Z5632,Z2179,Z2179⟩,⟨Z2869,(R Z6880 u128 128),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2967 u60 60) u62 62),(R (R Z6944 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4015,(R Z7726 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1494 93),Z4850,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2219,Z5689,Z2219,Z2219⟩⟩,⟨⟨Z182,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),Z7235,Z182⟩,⟨Z1101,Z4236,Z1101,Z1101⟩,⟨Z1749,Z5003,Z1749,Z1749⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6122,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z360,Z3501,(R (R Z7425 u16 16) u80 80),Z360⟩,⟨(R u20 Z1206 20),Z4476,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1864,Z5281,Z1864,Z1864⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z541,Z3733,Z7515,Z541⟩,⟨Z1358,Z4659,Z1358,Z1358⟩,⟨(R Z2053 u39 39),Z5527,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u126 Z2777 126),(R Z6805 u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z2989 126),Z7016,(R u1 Z41 1)⟩,⟨(R Z931 u84 84),Z4068,(R Z7762 u128 128),(R Z931 u84 84)⟩,⟨Z1553,Z4890,Z1553,Z1553⟩,⟨Z2247,Z5738,Z2247,Z2247⟩⟩,⟨⟨(R u14 Z255 14),Z3328,(R (R Z7300 u16 16) u80 80),(R u14 Z255 14)⟩,⟨Z1134,Z4341,Z1134,Z1134⟩,⟨Z1789,Z5038,Z1789,Z1789⟩,⟨(R Z2458 u16 16),Z6242,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z398,Z3577,(R (R (R Z7443 u16 16) u80 80) u128 128),Z398⟩,⟨Z1229,Z4518,Z1229,Z1229⟩,⟨Z1937,Z5432,Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z6658,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z564,Z3793,Z7547,Z564⟩,⟨Z1394,Z4742,Z1394,Z1394⟩,⟨Z2072,Z5566,Z2072,Z2072⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6831,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3033 124),Z7085,Z88⟩,⟨Z988,Z4099,(R Z7811 u128 128),Z988⟩,⟨(R u127 (R u93 Z1595 93) 127),Z4955,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2275,Z5807,Z2275,Z2275⟩⟩,⟨⟨(R Z297 u78 78),Z3384,Z7356,(R Z297 u78 78)⟩,⟨Z1158,Z4383,Z1158,Z1158⟩,⟨Z1826,Z5225,Z1826,Z1826⟩,⟨(R u49 Z2497 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z459,Z3639,(R (R Z7462 u16 16) u80 80),Z459⟩,⟨Z1254,Z4540,Z1254,Z1254⟩,⟨Z1971,Z5457,Z1971,Z1971⟩,⟨(R u124 Z2662 124),Z6755,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z599,Z3847,(R Z7596 u128 128),Z599⟩,⟨(R u20 Z1418 20),Z4801,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2151,Z5602,Z2151,Z2151⟩,⟨Z2849,Z6856,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3098 124),(R (R Z7197 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u20 Z1005 20),Z4208,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1659,Z4979,Z1659,Z1659⟩,⟨(R u45 Z2302 45),Z6018,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z334,Z3434,(R (R Z7407 u16 16) u80 80),Z334⟩,⟨Z1187,Z4432,Z1187,Z1187⟩,⟨Z1847,Z5251,Z1847,Z1847⟩,⟨(R u113 Z2517 113),Z6410,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3679,(R (R Z7486 u16 16) u80 80),(R Z507 u78 78)⟩,⟨Z1327,Z4599,Z1327,Z1327⟩,⟨(R (R u103 Z2027 103) u111 111),Z5494,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2756 u62 62),(R (R Z6785 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z3976,Z7660,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1460 u84 84),Z4826,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2185,Z5639,Z2185,Z2185⟩,⟨Z2878,Z6903,Z2878,Z2878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33268 ok33268)
