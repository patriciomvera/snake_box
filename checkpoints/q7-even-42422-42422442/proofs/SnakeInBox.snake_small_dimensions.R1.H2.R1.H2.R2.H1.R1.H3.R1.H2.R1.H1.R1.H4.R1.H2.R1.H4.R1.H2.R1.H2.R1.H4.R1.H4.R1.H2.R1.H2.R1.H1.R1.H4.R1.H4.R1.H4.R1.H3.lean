import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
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
private def s30721 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3211577) (lf 9003083083436616695896) (lf 548871)) (node (lf 1466531) (lf 9298077831044803428376) (lf 1466531) (lf 1466531)) (node (lf 8117504253868195217548) (lf 1044920335634071572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1621353597059760168) (lf 7969930265536739541004) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2751668233) (lf 3482023) (lf 2751668233) (lf 2751668233)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 8117540287063797563540) (lf 1130511270958104632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329300565) (lf 8560036929110215540756) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 99516071190675) (lf 963857187447529502) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 963870381587218478) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 1153035864219058256) (lf 1827027) (lf 1827027)) (node (lf 1153056760108089528) (lf 7969876235535350530084) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 5972893717) (lf 1008918477656555596) (lf 5972893717) (lf 5972893717)) (node (lf 1026937276964839618) (lf 698140414741495816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1153045214430691536) (lf 7674593206973476683784) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3260685) (lf 8560172056890246201400) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 819740897712652316) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879407054862) (lf 1130531059885998102) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68726792233005) (lf 7305649321597894688782) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674757) (lf 3473789) (lf 42334217674757) (lf 42334217674757)) (node (lf 93091568025198314593337364) (lf 360488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 891820488761327684) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 7969930269934786052116) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7822230220957885309074) (lf 117658683621420) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056381) (lf 117659824472116) (lf 2056381) (lf 2056381)) (node (lf 8389369941) (lf 1130538761970434152) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527037) (lf 9076734923155465437220) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119309428007061) (lf 1135030259721961539) (lf 119309428007061) (lf 119309428007061)) (node (lf 4765294601) (lf 1044920334828765192) (lf 4765294601) (lf 4765294601)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 9076861034940148318264) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3408215) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 116558702215196) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430150867) (lf 936838892849070116) (lf 14430150867) (lf 14430150867)) (node (lf 139654017663206) (lf 7674728318260832927758) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3154239495) (lf 89620398538776) (lf 3154239495) (lf 3154239495)) (node (lf 1499191) (lf 14362001448) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1130534361507938372) (lf 5973401685) (lf 5973401685)) (node (lf 17114783975) (lf 7305793441184017317910) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 1008905279020490804) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 9298167919530025418806) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 6789032397843495747592) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 8707691956389057855526) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269899) (lf 8264852997332330070040) (lf 1269899) (lf 1269899)) (node (lf 7047159817) (lf 936833944040112140) (lf 7047159817) (lf 7047159817)) (node (lf 6778560549) (lf 8781623031379431981064) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 9445777908613570691140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3490145) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856010252) (lf 10603528222) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102762974726248130400632900) (lf 1130511269750145062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105553) (lf 9445795893325266255886) (lf 2105553) (lf 2105553))) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 963870381587218476) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 1071965573368102982) (lf 15101272217) (lf 15101272217)) (node (lf 17249001657) (lf 7674593222366639472676) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026202252887867526) (lf 14362001475) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325151) (lf 139654889193596) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 9002677715489687502856) (lf 17114587295) (lf 17114587295)) (node (lf 2105569) (lf 9002947947960004640806) (lf 2105569) (lf 2105569))) (node (node (lf 999903581552459918) (lf 6715425574329711493144) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 59928820162573) (lf 1062934733740933134) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986864231) (lf 7305649320498383061004) (lf 7986864231) (lf 7986864231)) (node (lf 3457327) (lf 8560262142076933308496) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 9076861061328427384936) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 9298122867041077215256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898083468) (lf 1071938082556829716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288176133265261412394) (lf 9445669791436188024844) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 83572078723204) (lf 3162487) (lf 83572078723204) (lf 83572078723204)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 1130517868027969592) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13724904574675183108148) (lf 9076626827968315326484) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283283) (lf 98966985670696) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717040857240) (lf 14362001454) (lf 101717040857240) (lf 101717040857240)) (node (lf 1728715) (lf 1062968269717995608) (lf 1728715) (lf 1728715)) (node (lf 1007731) (lf 7969885242734605287460) (lf 1007731) (lf 1007731))) (node (node (lf 5972893705) (lf 1144026463994478659) (lf 5972893705) (lf 5972893705)) (node (lf 8412670172895966150788) (lf 747682759421771784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 827427) (lf 9002758780282980319240) (lf 827427) (lf 827427)) (node (lf 3162391) (lf 8560181064089500958776) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 963856087935991836) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663629) (lf 1153059503383511062) (lf 663629) (lf 663629)) (node (lf 16980484325) (lf 8707601871202370748430) (lf 16980484325) (lf 16980484325))) (node (node (lf 10537246859) (lf 3383707) (lf 10537246859) (lf 10537246859)) (node (lf 103916265447589) (lf 819754091852234792) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 936856485035114564) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 8781623037976501747732) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 123158389325868) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 8265060178308352278580) (lf 2056383) (lf 2056383)) (node (lf 8389369885) (lf 1099008061853302892) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 9445705833427346587684) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 972878684850667668) (lf 6641530511643681980440) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7047159879) (lf 1071941932593037320) (lf 7047159879) (lf 7047159879)) (node (lf 1925283) (lf 7674737322161552801800) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 8707755023276515573828) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 139648446742556) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134419) (lf 1044925283906158628) (lf 14430134419) (lf 14430134419)) (node (lf 1958121) (lf 8707754993589701623822) (lf 1958121) (lf 1958121))) (node (node (lf 10671480967) (lf 10200834072) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508519) (lf 1008918473160097832) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 1153029265336860699) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 8707745990788493377558) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171548823) (lf 918834384642531382) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 123158993305676) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 8559928836122088685576) (lf 6510338079) (lf 6510338079)) (node (lf 70927023841377) (lf 7305793449980110340134) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 846763051944411276) (lf 819738698689347608) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 630859) (lf 1062934733606715404) (lf 630859) (lf 630859)) (node (lf 16443613413) (lf 9003056017858387312648) (lf 16443613413) (lf 16443613413)) (node (lf 3408169) (lf 8707800060372300988486) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 918821190502809630) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726246480931749908) (lf 1130517866820010022) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679219) (lf 6125057704176870785044) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 963856087935901724) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 1153030364848939078) (lf 761931) (lf 761931)) (node (lf 17248985305) (lf 9002758795676143108132) (lf 17248985305) (lf 17248985305))) (node (node (lf 1677910037) (lf 15033172035) (lf 1677910037) (lf 1677910037)) (node (lf 614467) (lf 8265105227498765598796) (lf 614467) (lf 614467)) (node (lf 8657838175) (lf 9445408580458776805384) (lf 8657838175) (lf 8657838175)) (node (lf 3260675) (lf 8781623047872106397734) (lf 3260675) (lf 3260675))) (node (node (lf 6509813785) (lf 7527091320773662916632) (lf 6509813785) (lf 6509813785)) (node (lf 100344827885064449117683724) (lf 1153059502846640142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6912794663) (lf 9445471633052583362572) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 8707908152260916215888) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9445840980998586548332) (lf 1597573)) (node (lf 125356406513826) (lf 85764994301980) (lf 125356406513826) (lf 125356406513826)) (node (lf 5436399631) (lf 1130494776001740822) (lf 5436399631) (lf 5436399631)) (node (lf 16040943819) (lf 9076861010750892507148) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3342711) (lf 13624254603) (lf 13624254603)) (node (lf 29140480991253) (lf 9371864810638310735902) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 1044936279022436408) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 8560172037099036901396) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 10939121708) (lf 99516071190661) (lf 99516071190661)) (node (lf 417835) (lf 1008918473160097838) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1153040260453302299) (lf 1663131) (lf 1663131)) (node (lf 2056435) (lf 9002902910864219226148) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 1008922871206674499) (lf 84122774184073) (lf 84122774184073)) (node (lf 126458200121538) (lf 882790748243132424) (lf 126458200121538) (lf 126458200121538)) (node (lf 106994141370981130044981282) (lf 7674674271766769500168) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375385) (lf 9445624779629170049080) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 1409392645) (lf 1409392645)) (node (lf 126456052375714) (lf 8264952078723155656732) (lf 126456052375714) (lf 126456052375714)) (node (lf 15101206733) (lf 828752495148040219) (lf 15101206733) (lf 15101206733)) (node (lf 1135037413930598604) (lf 6789149494732342476814) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758472325) (lf 3506559) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 918834384642424872) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 972885279906660420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975162423) (lf 6789140491931134230550) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 30238650327059) (lf 1597486) (lf 30238650327059) (lf 30238650327059)) (node (lf 1400987) (lf 116560447045686) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 1153059509154873452) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 8781713118765142343716) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1269787) (lf 9297861658262689251352) (lf 1269787) (lf 1269787)) (node (lf 7047094341) (lf 1107970729612066824) (lf 7047094341) (lf 7047094341)) (node (lf 7315726437) (lf 8781541966586139164680) (lf 7315726437) (lf 7315726437)) (node (lf 3293473) (lf 8560226106682844512324) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1105927) (lf 3473755) (lf 1105927) (lf 1105927)) (node (lf 10920940896786378424328) (lf 9298077833243826683932) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933972369477) (lf 1130533259848810532) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906709713) (lf 8707800029585975410702) (lf 15906709713) (lf 15906709713))) (node (node (lf 14026924169) (lf 918823944382414872) (lf 14026924169) (lf 14026924169)) (node (lf 65424633159703) (lf 1135030259721961512) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 972886377069330459) (lf 14564384981) (lf 14564384981)) (node (lf 140204310192311) (lf 7969930271034297679894) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 1135007169977540662) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 123159530176596) (lf 4228309039) (lf 4228309039)) (node (lf 1040479) (lf 6124985639985762959368) (lf 1040479) (lf 1040479)) (node (lf 17249067261) (lf 7674737338654227218470) (lf 17249067261) (lf 17249067261))) (node (node (lf 8117414155484147122316) (lf 963853888912687128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15772262603) (lf 882783600545136654) (lf 15772262603) (lf 15772262603)) (node (lf 16443547813) (lf 9076861008551869251592) (lf 16443547813) (lf 16443547813)) (node (lf 3391789) (lf 8707836089169320017990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 3557187603) (lf 1144001175226777630) (lf 3557187603) (lf 3557187603)) (node (lf 121510599237829) (lf 1044926383417786406) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662547) (lf 7969732111551181389844) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190509587) (lf 810734798842003486) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 1008918473160097836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1130522267685158992) (lf 680011) (lf 680011)) (node (lf 17248887001) (lf 7674674287159932289060) (lf 17248887001) (lf 17248887001))) (node (node (lf 1677910025) (lf 16912449603) (lf 1677910025) (lf 1677910025)) (node (lf 1663171) (lf 9298122900026426048596) (lf 1663171) (lf 1663171)) (node (lf 8657838161) (lf 7969732104954111623176) (lf 8657838161) (lf 8657838161)) (node (lf 3482023) (lf 9076843010646034153510) (lf 3482023) (lf 3482023))) (node (node (lf 158336117080088) (lf 112160387203096) (lf 158336117080088) (lf 158336117080088)) (node (lf 114912724082885) (lf 891794098334777364) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638257831) (lf 8707691942095406694412) (lf 15638257831) (lf 15638257831)) (node (lf 3506485) (lf 9076861048134287851600) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 819740897712635932) (lf 1368103) (lf 1368103)) (node (lf 7449698319) (lf 1130512368188047382) (lf 7449698319) (lf 7449698319)) (node (lf 68726792478797) (lf 8707538820807587446798) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 64325255864341) (lf 9298167906335885885470) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 1130537659237564472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549813) (lf 7969885233938512265236) (lf 16980549813) (lf 16980549813))) (node (node (lf 117108525670533) (lf 1597484) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 1130533264412213352) (lf 6510321741) (lf 6510321741)) (node (lf 70926889492573) (lf 8560226089090658467876) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 119307280507017) (lf 1008923970718318659) (lf 119307280507017) (lf 119307280507017)) (node (lf 1035945575395639430) (lf 1130517864806744072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 9445561702846107680776) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 9445705844422462865464) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 8264961085922410414108) (lf 31338833174565) (lf 31338833174565)) (node (lf 1728595) (lf 882795697320525860) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 9445480641351349747726) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171471) (lf 3244417) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1135007169977434152) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 1062957271447273499) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 8560027923010472411158) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84022336846697872777953286) (lf 954862087988478004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 139650191573046) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 1153055653616320539) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 7231952430489609371686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 221195) (lf 86871619387416) (lf 221195) (lf 221195)) (node (lf 7046995977) (lf 738675560435449868) (lf 7046995977) (lf 7046995977)) (node (lf 7852630117) (lf 8707800026287440527368) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 8707836088069808390212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 11068316684945203691532) (lf 9371900838335818137628) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 64327403610181) (lf 1153059504323035172) (lf 64327403610181) (lf 64327403610181)) (node (lf 1941713) (lf 8707908115977032499214) (lf 1941713) (lf 1941713))) (node (node (lf 1712269) (lf 1008895936929988632) (lf 1712269) (lf 1712269)) (node (lf 93696104703966975552176150) (lf 123151745138732) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384921) (lf 1044943973456347206) (lf 14564384921) (lf 14564384921)) (node (lf 16577896665) (lf 9445705825730765193238) (lf 16577896665) (lf 16577896665))) (node (node (lf 118209782210711) (lf 14228414548) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341871) (lf 138552827412566) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 7674512142180183867400) (lf 17114603743) (lf 17114603743)) (node (lf 17249067233) (lf 7969930279830390702118) (lf 17249067233) (lf 17249067233))) (node (node (lf 86441664369572064459407374) (lf 10200907800) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 59928551710789) (lf 936826796073680910) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167)) (node (lf 3522861) (lf 9076861042636729712710) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13356032135) (lf 3506539) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 100066161770526) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206597) (lf 1130538757541249062) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 9445471637450629873684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 13087522846) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772715033) (lf 1135030259721961516) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 1071971070926241872) (lf 1810643) (lf 1810643)) (node (lf 1153056760913527000) (lf 8781478931584518651940) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 48929945346057) (lf 17047249022) (lf 48929945346057) (lf 48929945346057)) (node (lf 46734412128261) (lf 698136016694919176) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714764496) (lf 9002749773083725561864) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211529) (lf 9445795906519405789222) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 114912724033677) (lf 936830094608564244) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 8707745985290935238668) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 8707908156658962727000) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286739) (lf 3359035) (lf 9445804941206451241048) (lf 286739)) (node (lf 1351717) (lf 9371864807339775852568) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 1044916485665652756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908967) (lf 8560226075896518934540) (lf 1908967) (lf 1908967))) (node (node (lf 9740061028098481635332) (lf 3178869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 891813891691561016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329169461) (lf 7231952420594004721684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 117108257235091) (lf 1008895937332641822) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 1144014369366392878) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 1153059507275825232) (lf 1827019) (lf 1827019)) (node (lf 1153055660596461752) (lf 8560172045895129923620) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 31337759285257) (lf 1008918473160097859) (lf 31337759285257) (lf 31337759285257)) (node (lf 954875284410613892) (lf 1130485978969063432) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 843877) (lf 7969741112153366380552) (lf 843877) (lf 843877)) (node (lf 3162383) (lf 8707746009480191049784) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 10469359644) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879407022094) (lf 1062934734277804054) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 13429720636300764741676) (lf 7674584203072756809742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217805837) (lf 3506557) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 123151745122344) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 891820486613844036) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 8560226080294565445652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230218758660702340) (lf 117653516083244) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564851) (lf 123157382692916) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 1153049058358591592) (lf 6241820701) (lf 6241820701)) (node (lf 139104664395965) (lf 9445669804630327558180) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 119309428007049) (lf 1144037461594194016) (lf 119309428007049) (lf 119309428007049)) (node (lf 5973352519) (lf 1130531058946473992) (lf 5973352519) (lf 5973352519)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 7674737355146901635140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 117658213859356) (lf 57727112241161) (lf 57727112241161)) (node (lf 16309199059) (lf 1130517866685792292) (lf 16309199059) (lf 16309199059)) (node (lf 16040960233) (lf 7674737325460087685134) (lf 16040960233) (lf 16040960233))) (node (node (lf 3154370575) (lf 83567380365336) (lf 3154370575) (lf 3154370575)) (node (lf 31339772796951) (lf 15033172008) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106603545) (lf 1130537660042870852) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783959) (lf 7674728322658879438870) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 12215148598) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 9371954895824997842998) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 8707493781512778776584) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099197104318) (lf 8781478932684030279718) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286173) (lf 9371657641756916432920) (lf 1286173) (lf 1286173)) (node (lf 12101532535098593296452) (lf 972862741059141644) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16443580645) (lf 9445705818034183798792) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 9076861041537218084932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764917767) (lf 3514795) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 1008893184392364062) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 891803993939427366) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153052362330144976) (lf 9445804900524521013262) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10134659219) (lf 10469531676) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 1008906378532012076) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638552) (lf 1130534361642156102) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 16577798361) (lf 7969741127546529169444) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026205551489900678) (lf 14362894422) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 139650796011678) (lf 8265096220299510841420) (lf 139650796011678) (lf 139650796011678)) (node (lf 1144037465621446814) (lf 9445399573259522048008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3162371) (lf 9445669805729839185958) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 98966247473176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 59928551661581) (lf 1071941932995690510) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 7674584201973245181964) (lf 7449927719) (lf 7449927719)) (node (lf 3506479) (lf 8707836094666878156880) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 9076870070726705397868) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 9372080980121890029592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436432455) (lf 1130537656821645332) (lf 5436432455) (lf 5436432455)) (node (lf 16040960235) (lf 8707836057283482812428) (lf 16040960235) (lf 16040960235))) (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 139648580960286) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 972878680487821339) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 7305793440084505690132) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657349) (lf 1335336) (lf 86321931657349) (lf 86321931657349)) (node (lf 499763) (lf 15033172014) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1130533263338471512) (lf 2056403) (lf 2056403)) (node (lf 1007723) (lf 8560181053094384680996) (lf 1007723) (lf 1007723))) (node (node (lf 5973155865) (lf 963886874261880867) (lf 5973155865) (lf 5973155865)) (node (lf 1630279) (lf 1130494775062216712) (lf 1630279) (lf 1630279)) (node (lf 942183) (lf 9445480638052814864392) (lf 942183) (lf 942183)) (node (lf 3211543) (lf 8707755016679445807160) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 1008892084880785436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510223437) (lf 747687700647411739) (lf 6510223437) (lf 6510223437)) (node (lf 15906676941) (lf 8781388847497343172622) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758472331) (lf 3408255) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447573) (lf 12080021544) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 1130517868833275972) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 9445705824631253565460) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238650343447) (lf 139646432993324) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466539) (lf 9298077846437966217268) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (node (lf 9445872513899808129212) (lf 8707908128071660404772) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822186296669536392) (lf 85772107743256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 5973270537) (lf 1130534357481406472) (lf 5973270537) (lf 5973270537)) (node (lf 1990819) (lf 7969885227341442498568) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 9076689904751377694788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 7822338307344378200092) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309182611) (lf 1130531060825522212) (lf 16309182611) (lf 16309182611)) (node (lf 17248936145) (lf 9445624756539425865742) (lf 17248936145) (lf 17248936145))) (node (node (lf 86871016292486) (lf 10939990040) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424767508503) (lf 963886874261880872) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 1153059506470518852) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834823) (lf 954863182198366262) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091037) (lf 138552156323916) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 8707502788712033533960) (lf 778327) (lf 778327)) (node (lf 1729453183866994784) (lf 7674728331454972461094) (lf 1729453183866994784) (lf 1729453183866994784))) (node (node (lf 990878240020267148) (lf 10200875032) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7181279307) (lf 1153059502712422412) (lf 7181279307) (lf 7181279307)) (node (lf 15906676933) (lf 9445777875628221857800) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 9076734941847163109446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 954849988058644510) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400518164) (lf 972868784883023899) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896979) (lf 6789140490831622602772) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 963859940924637212) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 15033172012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1153059506604736582) (lf 761883) (lf 761883)) (node (lf 16443580633) (lf 9445480653445977653284) (lf 16443580633) (lf 16443580633))) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (node (lf 680003) (lf 9298122895628379537484) (lf 680003) (lf 680003)) (node (lf 8657838173) (lf 6125057697579801018376) (lf 8657838173) (lf 8657838173)) (node (lf 3293443) (lf 9445705834526858215462) (lf 3293443) (lf 3293443))) (node (node (lf 6509797401) (lf 7896026202248525037592) (lf 6509797401) (lf 6509797401)) (node (lf 100344827939109294114947084) (lf 1130493676355878932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927463) (lf 6789149493632830849036) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 9003056057440805912656) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 10469310492) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449747471) (lf 1130504671606538262) (lf 7449747471) (lf 7449747471)) (node (lf 16040943787) (lf 9003083041655174840332) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 8265105202209998159902) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254295) (lf 1130531062167699512) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 8781532965983954173972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 98960543219756) (lf 117108257235077) (lf 117108257235077)) (node (lf 417819) (lf 1144031961552699438) (lf 417819) (lf 417819)) (node (lf 9224371956932425629850) (lf 1153040260453589080) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056427) (lf 9076689887159191650340) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 1135023662652096579) (lf 101715094462613) (lf 101715094462613)) (node (lf 117661100425350) (lf 1130511267736879112) (lf 117661100425350) (lf 117661100425350)) (node (lf 1892581) (lf 7969822176946659196936) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 8560226100085774745656) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 126455045701766) (lf 100066027552796) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206733) (lf 828752501791981604) (lf 15101206733) (lf 15101206733)) (node (lf 1957999) (lf 7674593210272011567118) (lf 1957999) (lf 1957999))) (node (node (lf 13758603405) (lf 3539327) (lf 13758603405) (lf 13758603405)) (node (lf 134702322458773) (lf 954863182198259752) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 1130522266879852612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826975031351) (lf 7231862349700968775702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 123156241842222) (lf 47830836371475) (lf 47830836371475)) (node (lf 2056363) (lf 117659958689846) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 1130537662861443182) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 9076861023945032040484) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 237595) (lf 711652306692849688) (lf 237595) (lf 237595)) (node (lf 5436383241) (lf 1130538755527983112) (lf 5436383241) (lf 5436383241)) (node (lf 7852597349) (lf 9445624753240890982408) (lf 7852597349) (lf 7852597349)) (node (lf 3326241) (lf 8707800059272789360708) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 9371864809538799108124) (lf 3154485291) (lf 3154485291)) (node (lf 64327403610195) (lf 1130537657895387172) (lf 64327403610195) (lf 64327403610195)) (node (lf 1941737) (lf 9445669792535699652622) (lf 1941737) (lf 1941737))) (node (node (lf 1712271) (lf 918817891968114712) (lf 1712271) (lf 1712271)) (node (lf 93694038668630720082395158) (lf 100059182383148) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441764505) (lf 972886381565771846) (lf 119311441764505) (lf 119311441764505)) (node (lf 9372058511608756486326) (lf 8560226081394077073430) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 13691543628) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 138552693194836) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 6789068426640514777096) (lf 778271) (lf 778271)) (node (lf 141304359002337) (lf 8707755006783841157158) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1302559) (lf 1008889885857480728) (lf 1302559) (lf 1302559)) (node (lf 13758980235) (lf 1130511268139532302) (lf 13758980235) (lf 13758980235)) (node (lf 15369543845) (lf 9445795890026731372552) (lf 15369543845) (lf 15369543845)) (node (lf 3440941) (lf 8781623065464292442182) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 7717953587) (lf 10603577374) (lf 7717953587) (lf 7717953587)) (node (lf 134704738771141) (lf 1130531060959739942) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 8560027921910960783380) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (node (lf 1515577) (lf 1008922871206674476) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 1044949473161969744) (lf 679963) (lf 679963)) (node (lf 17248886969) (lf 7969822192339821985828) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410071) (lf 16913031292) (lf 3825410071) (lf 3825410071)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537232) (lf 8560027915313891016712) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3514795) (lf 9445777892120896274470) (lf 3514795) (lf 3514795))) (node (node (lf 303139) (lf 116558433779736) (lf 303139) (lf 303139)) (node (lf 130305886871693) (lf 1130512368053829652) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577847527) (lf 7305793435686459179020) (lf 16577847527) (lf 16577847527)) (node (lf 3522869) (lf 9445795929609149972560) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 10469343260) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449665551) (lf 1130517865746268182) (lf 7449665551) (lf 7449665551)) (node (lf 68726792478765) (lf 6125057700878335901710) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957888523) (lf 3391869) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987297813) (lf 9371954882630858309662) (lf 64324987297813) (lf 64324987297813)) (node (lf 103366625961301253300994070) (lf 1130538758749208632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 8560181044298291658772) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136348821) (lf 112163272884268) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548467) (lf 8264961099116549947444) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 1071984265065775208) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658288700) (lf 8707800041680603316260) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 119309428007063) (lf 1144031961552699427) (lf 119309428007063) (lf 119309428007063)) (node (lf 5436399685) (lf 972852292208517128) (lf 5436399685) (lf 5436399685)) (node (lf 1876131) (lf 7305793433487435923464) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 8707908139066776682552) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 9297978754052024352796) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 891802896575283236) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 7674674275065304383502) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603750411) (lf 3309953) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 1144014369366392872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 1062957274601717828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783987) (lf 6789149499130388987926) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517438318590189256710) (lf 963869287243235380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 7896125297933001785398) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 1153055653616377972) (lf 14832738461) (lf 14832738461)) (node (lf 140204310257855) (lf 7674674288259443916838) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286299) (lf 7526983234382605828120) (lf 1286299) (lf 1286299)) (node (lf 7047159889) (lf 747674506507804684) (lf 7047159889) (lf 7047159889)) (node (lf 7315693605) (lf 9445669789237164769288) (lf 7315693605) (lf 7315693605)) (node (lf 3260709) (lf 8781623064364780814404) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856059428) (lf 9371909845535072895004) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933972254741) (lf 828753601303609382) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248886993) (lf 9445777878926756741134) (lf 17248886993) (lf 17248886993))) (node (node (lf 1712265) (lf 89620666974236) (lf 1712265) (lf 1712265)) (node (lf 93696104730989123407757334) (lf 139646432821292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 1130531063107223622) (lf 15101272277) (lf 15101272277)) (node (lf 16577896633) (lf 9076861016248450646038) (lf 16577896633) (lf 16577896633))) (node (node (lf 6715326495144419672198) (lf 14227767363) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341855) (lf 139652339056726) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 7969660047360073564168) (lf 15101321375) (lf 15101321375)) (node (lf 2105597) (lf 8560226090190170095654) (lf 2105597) (lf 2105597))) (node (node (lf 855771350710796430) (lf 954846689523761176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 42336231399437) (lf 1130517865209397262) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986815079) (lf 7231790286609372577804) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 9445795924111591833670) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1122313) (lf 3539307) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 7527091324072197799966) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206549) (lf 1153012772662894630) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 918821190502998046) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638497305) (lf 12080021550) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1130534362313244752) (lf 1810635) (lf 1810635)) (node (lf 1153056760913526968) (lf 9445561718239270469668) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846103) (lf 954875276826345539) (lf 48932092846103) (lf 48932092846103)) (node (lf 97926681115943859833552900) (lf 1130481580922486792) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1153045214564942040) (lf 9076536749378697986056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 9445804913718660546598) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 139648178307096) (lf 1351843) (lf 1351843)) (node (lf 130306960629957) (lf 1130517865612050452) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 7674737324360576057356) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 8781695132953935151192) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548883) (lf 3391803) (lf 9445831962804215513176) (lf 548883)) (node (lf 29140078370853) (lf 9298113859841822457880) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854109071898132620) (lf 1130531059751780372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1908965) (lf 8781587004781436207116) (lf 1908965) (lf 1908965))) (node (node (lf 10268778631) (lf 3195253) (lf 10268778631) (lf 10268778631)) (node (lf 16308920467) (lf 117658348077086) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 1130512370469748792) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 64328208916533) (lf 7969822183543728963604) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 99516339626131) (lf 1008893184392585246) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 13690830894) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 1044953871208480856) (lf 2056415) (lf 2056415)) (node (lf 1024123) (lf 8707745998485074772004) (lf 1024123) (lf 1024123))) (node (node (lf 48932092846101) (lf 1008918479804039244) (lf 48932092846101) (lf 48932092846101)) (node (lf 1026932878448541828) (lf 738675560167014408) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 8560036922513145774088) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 9445615772429915291704) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 918820090991198236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12322920488879004368910) (lf 1130538756467507222) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16980484331) (lf 7969732108252646506510) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887797112474035109892) (lf 3539325) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593222676) (lf 376872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 1130512371275055172) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 8781587009179482718228) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230220957683957892) (lf 123156241842220) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564843) (lf 138550545711156) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 1153059508886437992) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131228) (lf 8560262117887677497380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 828746454143238280) (lf 1144037459110920259) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7047094343) (lf 1062934733338279944) (lf 7047094343) (lf 7047094343)) (node (lf 1990891) (lf 8781532959386884407304) (lf 1990891) (lf 1990891)) (node (lf 3440927) (lf 7969885260326791331908) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3473751) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 123155772080156) (lf 31338833158153) (lf 31338833158153)) (node (lf 14295916691) (lf 972867687720615972) (lf 14295916691) (lf 14295916691)) (node (lf 16040960209) (lf 7969885230639977381902) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961448981879698046982) (lf 83567380381720) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424767508531) (lf 16912449576) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288983) (lf 1107993270875504708) (lf 6510288983) (lf 6510288983)) (node (lf 17114783927) (lf 7969876227838769135638) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301511) (lf 12214362166) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389107741) (lf 116561923440716) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 6051171642093026263048) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 9076626837863919976486) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1946329101) (lf 83565971046424) (lf 1946329101) (lf 1946329101)) (node (lf 12101460473105837752328) (lf 1130522263121756172) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 7969930297422576746566) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 819741997224263710) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 1130512369261789222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1990771) (lf 7305586274501646270484) (lf 1990771) (lf 1990771))) (node (node (lf 12013707411) (lf 13087506460) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 13690830892) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1130537660177088582) (lf 778333) (lf 778333)) (node (lf 16577798329) (lf 8560036937906308562980) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 565315) (lf 9298113888429124780108) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 6051207670890045292552) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 8560262118987189125158) (lf 3195139) (lf 3195139))) (node (node (lf 2080612377) (lf 7896017195049270280216) (lf 2080612377) (lf 2080612377)) (node (lf 100344827939109294114947140) (lf 1130534357884059662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798663) (lf 8560027917512914272268) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 8781623070961850581072) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 9445804952201567518828) (lf 1204357)) (node (lf 125906229436549) (lf 86871887822876) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436432399) (lf 1153002877058244628) (lf 5436432399) (lf 5436432399)) (node (lf 15906726091) (lf 8781623033578455236620) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 7896125284738862252062) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 972878684984377400) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 7674728321559367811092) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339658901) (lf 117658683621416) (lf 99516339658901) (lf 99516339658901)) (node (lf 516147) (lf 16912449582) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 1130537661385048152) (lf 1728667) (lf 1728667)) (node (lf 2072827) (lf 8707755005684329529380) (lf 2072827) (lf 2072827))) (node (node (lf 48932092846089) (lf 963886879429279828) (lf 48932092846089) (lf 48932092846089)) (node (lf 712775) (lf 828747552714588168) (lf 712775) (lf 712775)) (node (lf 843843) (lf 7231952413996934955016) (lf 843843) (lf 843843)) (node (lf 3277079) (lf 8781541992974418231352) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 1134992876326207516) (lf 127005875298439) (lf 127005875298439)) (node (lf 794705) (lf 747687708499165220) (lf 794705) (lf 794705)) (node (lf 16980484301) (lf 9002749776382260445198) (lf 16980484301) (lf 16980484301))) (node (node (lf 112710479093899) (lf 3441023) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973625493) (lf 1008905279020367912) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068487) (lf 972885277557686299) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260727) (lf 9076861015148939018260) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47830836387863) (lf 1335342) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466523) (lf 8265105214304626065460) (lf 1466523) (lf 1466523)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 9003056033251550101540) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 972878684850667656) (lf 7526974227183351070744) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7047012361) (lf 1098963530357309448) (lf 7047012361) (lf 7047012361)) (node (lf 8929278100447367282850) (lf 8560181037701221892104) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211553) (lf 9445624786226239815748) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 10920724715757726105608) (lf 7896125283639350624284) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8929188018558074372242) (lf 1062939679260966939) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105583) (lf 7969930266636251168782) (lf 2105583) (lf 2105583))) (node (node (lf 1171597) (lf 10201096216) (lf 1171597) (lf 1171597)) (node (lf 30239992635415) (lf 1008922871206674472) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385241) (lf 936857584546742342) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421687) (lf 7969885235038023893014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118207768879239) (lf 1008906383028650038) (lf 118207768879239) (lf 118207768879239)) (node (lf 138551150149788) (lf 139651667968076) (lf 138551150149788) (lf 138551150149788)) (node (lf 8523604055) (lf 5534689829625983565832) (lf 8523604055) (lf 8523604055)) (node (lf 211114890608764) (lf 8707745999584586399782) (lf 211114890608764) (lf 211114890608764))) (node (node (lf 990895282651873428) (lf 918817891967893528) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5167996939) (lf 828747553117241358) (lf 5167996939) (lf 5167996939)) (node (lf 15906676901) (lf 8781713103371979554824) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 9445669823322025230406) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 963857187447603230) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 972868789379727398) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896947) (lf 7305649324896429572116) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 1008895937198424092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 16912449580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 972891879123910736) (lf 778323) (lf 778323)) (node (lf 16443580601) (lf 7231952429390097743908) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301653) (lf 16912449571) (lf 31337759301653) (lf 31337759301653)) (node (lf 1614019) (lf 9371909871923351961676) (lf 1614019) (lf 1614019)) (node (lf 6510288977) (lf 6789140484234552836104) (lf 6510288977) (lf 6510288977)) (node (lf 3326211) (lf 8707908129171172032550) (lf 3326211) (lf 3326211))) (node (node (lf 158331687895064) (lf 8264961083723387158552) (lf 158331687895064) (lf 158331687895064)) (node (lf 100344827939107644646129676) (lf 1130504671472320532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577798375) (lf 7674593209172499939340) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 9445777915210640457808) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3375433) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 1008892084880736284) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449698375) (lf 882790749182656534) (lf 7449698375) (lf 7449698375)) (node (lf 9224444023324234301610) (lf 6051198666989325418510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 9298122870339612098590) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1062950677531951160) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549861) (lf 9002893894868871446548) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136316053) (lf 1335340) (lf 117110136316053) (lf 117110136316053)) (node (lf 352283) (lf 1135030259721961518) (lf 352283) (lf 352283)) (node (lf 1810525) (lf 1153059507812696152) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9445624768634053771300) (lf 2072701) (lf 2072701))) (node (node (lf 119307280507029) (lf 1144030862041055299) (lf 119307280507029) (lf 119307280507029)) (node (lf 126457193447558) (lf 1130512367248523272) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 9445669815625443835960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 7527091322972686172188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712333) (lf 828752499644497956) (lf 1712333) (lf 1712333)) (node (lf 8523735147) (lf 8707610878401625505806) (lf 8523735147) (lf 8523735147))) (node (node (lf 112710479093893) (lf 3178881) (lf 112710479093893) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 963870381587218472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1044942876092203076) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390102) (lf 7305649325995941199894) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830836371463) (lf 12080930868) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056347) (lf 123157516910646) (lf 2056347) (lf 2056347)) (node (lf 16980353237) (lf 1153059509289091182) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634616894) (lf 9445795905419894161444) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 253979) (lf 711652307095502872) (lf 253979) (lf 253979)) (node (lf 7047159877) (lf 1153006725885853704) (lf 7047159877) (lf 7047159877)) (node (lf 7047258181) (lf 7969930263337716285448) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 9445669822222513602628) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3539291) (lf 1543577607) (lf 1543577607)) (node (lf 128654337392778) (lf 7896161312436369653788) (lf 128654337392778) (lf 128654337392778)) (node (lf 64327135158341) (lf 1130538757407031332) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248919761) (lf 8560262105793049591822) (lf 17248919761) (lf 17248919761))) (node (node (lf 1155209) (lf 954852741401444376) (lf 1155209) (lf 1155209)) (node (lf 93696104730989123407855654) (lf 376876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272279) (lf 1130522267014070342) (lf 15101272279) (lf 15101272279)) (node (lf 17249001717) (lf 9445669796933746163734) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488007) (lf 13690830915) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 7231790284410349322248) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 8781541983078813581350) (lf 2105599) (lf 2105599))) (node (node (lf 2080563215) (lf 1143997876691861528) (lf 2080563215) (lf 2080563215)) (node (lf 1053954476615417994) (lf 891797947900542990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9003074085041038983332) (lf 9445804897225986129928) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457325) (lf 9445705852119044259910) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 3691405331) (lf 98966650126366) (lf 3691405331) (lf 3691405331)) (node (lf 119311307415701) (lf 1062940778772611099) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 8707601874500905631764) (lf 16577880275) (lf 16577880275))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813353) (lf 1008923970718318636) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608356753915930) (lf 1130531063778312272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248755897) (lf 8560118002699601379364) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972893719) (lf 17046986878) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 698134917183275016) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 8707601867903835865096) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 8781713119864653971494) (lf 3547567) (lf 3547567))) (node (node (lf 319523) (lf 117657945423896) (lf 319523) (lf 319523)) (node (lf 121510062301381) (lf 936830091722448916) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911047) (lf 7674728317161321299980) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 9445804936808404729936) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 25841275035655) (lf 918820090991181852) (lf 25841275035655) (lf 25841275035655)) (node (lf 12322920488879407054918) (lf 972862741730230294) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792429645) (lf 6789140487533087719438) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42334217674763) (lf 3416479) (lf 42334217674763) (lf 42334217674763)) (node (lf 93089501971846011145191444) (lf 9372080983420424912926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151126) (lf 1153059505665212472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 8781541973183208931348) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641530511650192507012) (lf 116553870237740) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1548459) (lf 112162266251316) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 1130534363923857512) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672121417788) (lf 8781587017975575740452) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094446217) (lf 1144031966183538774) (lf 101715094446217) (lf 101715094446217)) (node (lf 5973270597) (lf 972862740790706184) (lf 5973270597) (lf 5973270597)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 9445777902016500924472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 9371765730346996776988) (lf 57727112241189) (lf 57727112241189)) (node (lf 5704933395) (lf 891802894427799588) (lf 5704933395) (lf 5704933395)) (node (lf 17114718443) (lf 8560117990604973473806) (lf 17114718443) (lf 17114718443))) (node (node (lf 3154239499) (lf 3342721) (lf 3154239499) (lf 3154239499)) (node (lf 9002857884217955877012) (lf 13690830888) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130533261996294212) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 8560117995003019984918) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 963869282075697204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074909) (lf 9298077847537477845046) (lf 4094074909) (lf 4094074909)) (node (lf 16980353181) (lf 1153059509691744372) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 7969822193439333613606) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302683) (lf 7822131139562495524888) (lf 1302683) (lf 1302683)) (node (lf 5973352457) (lf 882790748511567884) (lf 5973352457) (lf 5973352457)) (node (lf 7852564549) (lf 8560262102494514708488) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 9445705851019532632132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059404) (lf 9298167905236374257692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610133) (lf 1130504672680280102) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105577) (lf 8781713106670514438158) (lf 2105577) (lf 2105577))) (node (node (lf 114358739894408) (lf 810737553593761820) (lf 114358739894408) (lf 114358739894408)) (node (lf 101717107859607) (lf 12080021548) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622493337) (lf 1062958374113345606) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249001705) (lf 6789149506826970382372) (lf 17249001705) (lf 17249001705))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 8559955857719852957704) (lf 17114587351) (lf 17114587351)) (node (lf 17249050849) (lf 8707800042780114944038) (lf 17249050849) (lf 17249050849))) (node (node (lf 999886538786652302) (lf 1143997876691894296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 59928820162629) (lf 1044920335231418382) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274567) (lf 7674512144379207122956) (lf 7047274567) (lf 7047274567)) (node (lf 3408175) (lf 9445804931310846591046) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164743) (lf 3244397) (lf 22541666164743) (lf 22541666164743)) (node (lf 12148170899) (lf 8264961087021922041886) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 1153059504457252902) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 7674593213570546450452) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 954852741804097566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 1008905279020367918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056413) (lf 1130537660848177232) (lf 2056413) (lf 2056413)) (node (lf 1153056760913395896) (lf 7305793448880598712356) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1677893641) (lf 963882481382768716) (lf 1677893641) (lf 1677893641)) (node (lf 125908377247941) (lf 698139315229851656) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 9445471630853560107016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 7305793459875714990136) (lf 3195149) (lf 3195149))) (node (node (lf 1368227) (lf 7822338305145354944536) (lf 1368227) (lf 1368227)) (node (lf 130305886822541) (lf 972858889278283796) (lf 130305886822541) (lf 130305886822541)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 8781713147352444665944) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8781713156148537688168) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 8265105198911463276568) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 1062934734143586324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 9002947933666353479692) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778629) (lf 3277173) (lf 10268778629) (lf 10268778629)) (node (lf 8929043885775664726162) (lf 123155906297886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 936849887965347896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101522781798452) (lf 8560117993903508357140) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108525670547) (lf 1134993975838007326) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 14227767342) (lf 12416622745) (lf 12416622745)) (node (lf 1826971) (lf 1130531064315183192) (lf 1826971) (lf 1826971)) (node (lf 1040507) (lf 7674737337554715590692) (lf 1040507) (lf 1040507))) (node (node (lf 3825410057) (lf 1135019264605519939) (lf 3825410057) (lf 3825410057)) (node (lf 1026937276495052932) (lf 1130493675550572552) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827459) (lf 8707610875103090622472) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 7674737348549831868472) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 954848888547033116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1153003976569872406) (lf 1712209) (lf 1712209)) (node (lf 15906726093) (lf 8560027918612425900046) (lf 15906726093) (lf 15906726093))) (node (node (lf 9887797121270128132100) (lf 3359103) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322573461) (lf 123151745138728) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 936856480001851419) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 9002947938064399990804) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957885309060) (lf 123151745310764) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564827) (lf 139650057355316) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1071986464089030764) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345131196) (lf 8781623046772594769956) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 972861642219094152) (lf 1144052852273938499) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5436399625) (lf 1130533257969762312) (lf 5436399625) (lf 5436399625)) (node (lf 1925315) (lf 9445615746041636225032) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 8560181070686570725444) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 138548935098396) (lf 57728185999397) (lf 57728185999397)) (node (lf 16309215443) (lf 1130522264732368932) (lf 16309215443) (lf 16309215443)) (node (lf 1958125) (lf 8560181040999756775438) (lf 1958125) (lf 1958125))) (node (node (lf 10671480971) (lf 810737553325326360) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 17046683688) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348761) (lf 1130538759554515012) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 8560172038198548529174) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 13087719478) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 117661435084876) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 6789041405042750504968) (lf 8523620447) (lf 8523620447)) (node (lf 2105473) (lf 9445561719338782097446) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663780156267462668) (lf 810731499300388888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663051) (lf 1044920335097200652) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 8781695088973470040072) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 8560226107782356140102) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 10603560990) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974708232082422267924) (lf 936839992360697894) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913395) (lf 7969669061156398088212) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 14227767340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 1130538759688732742) (lf 761939) (lf 761939)) (node (lf 16577667257) (lf 8707610890496253411364) (lf 16577667257) (lf 16577667257))) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (node (lf 581699) (lf 9371900864724097204300) (lf 581699) (lf 581699)) (node (lf 6510338137) (lf 7969669054559328321544) (lf 6510338137) (lf 6510338137)) (node (lf 3219847) (lf 8707836071577133973542) (lf 3219847) (lf 3219847))) (node (node (lf 6509813789) (lf 100065759117336) (lf 6509813789) (lf 6509813789)) (node (lf 100344237589254090412032012) (lf 1152999578523361294) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7986798631) (lf 8707601870102859120652) (lf 7986798631) (lf 7986798631)) (node (lf 3277107) (lf 9445705857616602398800) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 9076897092324469669996) (lf 1335429)) (node (lf 98967120789636) (lf 8264852999531353325596) (lf 98967120789636) (lf 98967120789636)) (node (lf 7449747527) (lf 1153059503249293332) (lf 7449747527) (lf 7449747527)) (node (lf 15906726059) (lf 8781713105571002810380) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 3277175) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 9298077834343338311710) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 1130522266074546232) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 7969876226739257507860) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 123156241842216) (lf 117108525703317) (lf 117108525703317)) (node (lf 516123) (lf 17046683694) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 1130538760896692312) (lf 2056395) (lf 2056395)) (node (lf 2089211) (lf 8781541981979301953572) (lf 2089211) (lf 2089211))) (node (node (lf 84628054252196339615170568) (lf 963886874261880899) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 127008023044231) (lf 1130504670667014152) (lf 127008023044231) (lf 127008023044231)) (node (lf 942147) (lf 7305739390291907379208) (lf 942147) (lf 942147)) (node (lf 3326231) (lf 9002902921859335503928) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 100066766635142) (lf 98966515908636) (lf 100066766635142) (lf 100066766635142)) (node (lf 6510223437) (lf 1130494776941264932) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590605) (lf 9445471634152094990350) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10537246853) (lf 3473791) (lf 10537246853) (lf 10537246853)) (node (lf 134702591025317) (lf 12214255656) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 972885282054144068) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162455) (lf 9076897043945958047764) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832447000599) (lf 548910) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 16980386013) (lf 1130538762238869612) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 9445777891021384646692) (lf 2089087) (lf 2089087))) (node (node (lf 972878684850651272) (lf 8264843990133075312664) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 5973352517) (lf 1130537656016338952) (lf 5973352517) (lf 5973352517)) (node (lf 1876069) (lf 8707754990291166740488) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 7969930296323065118788) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940896786378440740) (lf 8265060165114212745244) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1744981) (lf 1062939682415673380) (lf 1744981) (lf 1744981)) (node (lf 1958097) (lf 8560226076996030562318) (lf 1958097) (lf 1958097))) (node (node (lf 1171593) (lf 13087473688) (lf 1171593) (lf 1171593)) (node (lf 65424633258007) (lf 1008923970718318632) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288921) (lf 1130517868967493702) (lf 6510288921) (lf 6510288921)) (node (lf 140204310323383) (lf 8560181045397803286550) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782161559) (lf 1008906378532118582) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 6051198663690790535176) (lf 6376054815) (lf 6376054815)) (node (lf 17249067261) (lf 9002893904764476096550) (lf 17249067261) (lf 17249067261))) (node (node (lf 990895282651873420) (lf 954846689523728408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 876619) (lf 882790748645785614) (lf 876619) (lf 876619)) (node (lf 16443547845) (lf 9003074032256896827400) (lf 16443547845) (lf 16443547845)) (node (lf 3375405) (lf 8560262136579375169606) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 1008893184392396830) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319253) (lf 1130522264866586662) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 7674584206371291693076) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 86865915248670) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 17046683692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 972891876976427088) (lf 778315) (lf 778315)) (node (lf 16443449529) (lf 7305739405685070168100) (lf 16443449529) (lf 16443449529))) (node (node (lf 48929945346069) (lf 16912769148) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630403) (lf 9372081008709192351820) (lf 1630403) (lf 1630403)) (node (lf 8657838169) (lf 7674584199774221926408) (lf 8657838169) (lf 8657838169)) (node (lf 3449251) (lf 9003056034351061729318) (lf 3449251) (lf 3449251))) (node (node (lf 1297089471254331416) (lf 9297978751853001097240) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 100344827939109294114897932) (lf 891797948303196180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257863) (lf 7305739392490930634764) (lf 15638257863) (lf 15638257863)) (node (lf 3473717) (lf 8781713142954398154832) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 1026919682161262724) (lf 85764994334748) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5033746447) (lf 1130511268676403222) (lf 5033746447) (lf 5033746447)) (node (lf 1941613) (lf 6051207674188580175886) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 9371909846634584522782) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1071957876786708536) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 7674737328758622568468) (lf 16980549845) (lf 16980549845))) (node (node (lf 99516339626117) (lf 548908) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558540946620442) (lf 100067638165556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 1062977065811017832) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 7969930278730879074340) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715094462601) (lf 1008923975214694486) (lf 101715094462601) (lf 101715094462601)) (node (lf 1035945575395639430) (lf 936833943771676680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 8781623057767711047736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 7896026204447548293148) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843409) (lf 1130504672546062372) (lf 1843409) (lf 1843409)) (node (lf 69826438324271) (lf 8781397854696597929998) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918820095354028164) (lf 3211649) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 1130531062973005892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798732086116386390070) (lf 7674584207470803320854) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 138550679928886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832803997) (lf 1130538762775740532) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186097745982) (lf 9445804912619148918820) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 221203) (lf 6641539518842936737816) (lf 221203) (lf 221203)) (node (lf 5973254153) (lf 1153059502443986952) (lf 5973254153) (lf 5973254153)) (node (lf 7047258149) (lf 8560226073697495678984) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 8560262135479863541828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 8265096193911231774748) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158293) (lf 1153011673151266852) (lf 64327135158293) (lf 64327135158293)) (node (lf 2105581) (lf 8781623034677966864398) (lf 2105581) (lf 2105581))) (node (node (lf 14026907785) (lf 963859940656201752) (lf 14026907785) (lf 14026907785)) (node (lf 93696104730989123407855638) (lf 112155286683692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 1044943975603830854) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577896681) (lf 8560262110191096102934) (lf 16577896681) (lf 16577896681))) (node (node (lf 118208171532423) (lf 13691805772) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228243487) (lf 123159664394326) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 7305577260705321746440) (lf 15101321431) (lf 15101321431)) (node (lf 17249067233) (lf 9445624769733565399078) (lf 17249067233) (lf 17249067233))) (node (node (lf 34636696838159) (lf 819738698689380376) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679437) (lf 936833944174329870) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 9445831918823750402056) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 9445777909713082318918) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 7717969971) (lf 8264952079822667284510) (lf 7717969971) (lf 7717969971)) (node (lf 134704738771093) (lf 1062940781927301158) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 9076536755975767752724) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1144031961552699436) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 1062963871671484496) (lf 1827037) (lf 1827037)) (node (lf 15638143161) (lf 8707691955289546227748) (lf 15638143161) (lf 15638143161))) (node (node (lf 31337759301641) (lf 17046683715) (lf 31337759301641) (lf 31337759301641)) (node (lf 5704884293) (lf 1130480481410842632) (lf 5704884293) (lf 5704884293)) (node (lf 9445746397716005191888) (lf 8781388844198808289288) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178761) (lf 9076861025044543668262) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 123155503644696) (lf 352291) (lf 352291)) (node (lf 130306155323589) (lf 936833944576983060) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 7969876222341210996748) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 9445831958406169002064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 963856087935975452) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322848423588385046542) (lf 1130522263792844822) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 68726792429613) (lf 7231862345302922264590) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 24740957888517) (lf 3441021) (lf 24740957888517) (lf 24740957888517)) (node (lf 93091568025198314593337380) (lf 98959536521256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215052822) (lf 891820483057057819) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443416757) (lf 9002902902068126203924) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822122132367603810436) (lf 117653515894819) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548443) (lf 116560312827956) (lf 1548443) (lf 1548443)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 114852565098911132447113276) (lf 9002947946860493013028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280490633) (lf 1135030262339436640) (lf 119307280490633) (lf 119307280490633)) (node (lf 7047012421) (lf 1130522262853320712) (lf 7047012421) (lf 7047012421)) (node (lf 1990887) (lf 7969876220142187741192) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 8781713129760258621496) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 112160655638556) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 1130512369127571492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718439) (lf 8707691943194918322190) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603750407) (lf 734172511369134104) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 14227767336) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1071964473856475204) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 9445561710542689075222) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301523) (lf 1008905283517022260) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 8265105215404137693238) (lf 8389107765) (lf 8389107765)) (node (lf 9298167940976408625308) (lf 1153059509825962102) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106302) (lf 8560118003799113007142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269907) (lf 7895918115857467949080) (lf 1269907) (lf 1269907)) (node (lf 7047094281) (lf 1130512367516958732) (lf 7047094281) (lf 7047094281)) (node (lf 7852564517) (lf 8707836055084459556872) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 8707908145663846449220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 86864505929758) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327135043605) (lf 882796790993436699) (lf 64327135043605) (lf 64327135043605)) (node (lf 1908945) (lf 9076861011850404134926) (lf 1908945) (lf 1908945))) (node (node (lf 1204243) (lf 10469269532) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 12214255660) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368537) (lf 1130533262130511942) (lf 14564368537) (lf 14564368537)) (node (lf 17249001689) (lf 7305658340891777351716) (lf 17249001689) (lf 17249001689))) (node (node (lf 7896026205551489900690) (lf 14362632278) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 8707529810309797806088) (lf 14967038111) (lf 14967038111)) (node (lf 17249050849) (lf 8781587019075087368230) (lf 17249050849) (lf 17249050849))) (node (node (lf 999903581552459926) (lf 10200924184) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535388872717) (lf 1130531059349127182) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535)) (node (lf 3440943) (lf 9445831952908610863174) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2751537157) (lf 3285391) (lf 2751537157) (lf 2751537157)) (node (lf 16308936883) (lf 9297978755151535980574) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406084) (lf 882806692436803640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 64329148440629) (lf 7969741118750436147220) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86321931657363) (lf 954849988058832926) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405154423445192728) (lf 12214255662) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810587) (lf 1153035862406725659) (lf 1810587) (lf 1810587)) (node (lf 1108019664322756792) (lf 7674728330355460833316) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 3825410069) (lf 963882476215304259) (lf 3825410069) (lf 3825410069)) (node (lf 117111747289221) (lf 1130484879457419272) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564909264) (lf 6789149491433807593480) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244301) (lf 7674728341350577111096) (lf 3244301) (lf 3244301))) (node (node (lf 1400995) (lf 7896125281440327368728) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 1130522263658627092) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 9445624755439914237964) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 9076861052532334362712) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p30721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220e0c18299227d01667838f1900b21bdc37986e51e2e3c8c79083ab073a123c6b78eff008202240cb83051d6e12dc2bf856f167e265c16890791dc101667838f1900b23c5c1d58d6f019e388c78386b78c92427a02ccef11e0e3c6437186eb00b235bc89c8e6f22823bfc3758f1f05323c1c3718f210bca41dc77082c90dc63c843758f1f0cce44f4441889511121adc88f51418082171485084df011144f62de845f0d11016678f8f211de23c6402c83a11dfe44dc7378183053244fc89e8ee0a27f08fc1649095216144f683b8f188f0722543c1513b8036032a89cc19f225144de2e2910ca26b1d642ac857ca21b11d488648039152200c18b51338bde0e42898c0e102de116c01c80fca22f445c8508efea25f0b1c885512d83fa4112895c6cb05d912260c88088890b121427c8488a25300f4044512782d239ba892c36d070d448e0bf8e6e8f1314dc0e54589912a1e222c1c5890b0644861638228a2370db4023911aa22f11d423b91171dfd1ade37886e30dd63c8c7908f1f0e62199c35b511f8c923c72858c1f5216112be16482c7095e3c82311c6070c4544762f7907c8b4316842d18024a2370ff41c2447986de17b423c51198126095288bc5bd1e3d445635d85aca227203c4485111912e21942c8488583fa08ca343c8850d0d443e0fa80572163179c858423585be08d2886c36d221912be2578eb6a21b012c1c3510b83ea17a411451098be24152883c361220b15840ef50f1a1e21f1a881c2c7053242548765101801200642e78473070d43fe28183fea1fb1694320509f88363c7225cc36f213d12de25b8501097143ee03c9058a1f3110425a50f78cde173c2d650f58b9e11cc850502586da4092879c2d121d943c640788770c011dee42b877a872f0664034808885df17e4036839685db0bb419182ee8277016c0ea813aa1df016c0458006a12f07cc84b50ed83ea43a2875c00902b943a62ef80610451439e1b78390a1cb07d4070816d058e08a409e90e38f86438643f878c857f01cc1ca42bb857e0c6c15d504580f2411286fc1490abe12d286ec10f0a6e120a86dc4a5072143662c886b510ca225c44550d7964a0d0c56e416389fa13dc1af874082bf058c00a815ea1ab1b1483d50d383f6011410750d181c60472056c01b015a40aa867c75f0af9433612e90cb91421f5644087d48fb320443ec50c98daa120a863c25304d1085e2e98216a18b038c0ae50c38c76108440d889d104d40861348707204108260f9803304ae0822860cb5f0c762c2a85bc26f21370c5c84d8898a06f06f481b85128b03041c85b457f8b0213dc2bf50bf9166203618b8811101942f616b90bb915a1fe644987f8a1730db42e783890a6e11f480950b78a6e404a0e7c1bb039d42d62218678a167225c44250b1859208a2857c0170b5942b61b6838500160f52443c87f110d42ae0fe85f70b5942a62fb806b0465429e1df83a51729302e64c82951815429623090a3913e20de4498836a1430db484fc041070d42762d687110cea144a84dc8a91005376e019803b1bb519c63888670a1331dfc3dc46718ce2144a84bc2950b6e00dc105509585fa424e3df88950ffd1a963528728a123038c08f508f879214641f350278ac20d843a146a186ba409a348c70f0aba1b443a044e98d421a442d643ef8686188438e41df837a077a1f4c3e909d20fba846c517099215ca845c70d0a6a1a5c39650898ede1e92395c5390e55049e38687290e5619bc2e485ac824304840068126a10f012c1c14767800e1d963b38764a10b18441ea439980ee0e62841c70f0d761d042808678a103229c42c479391261e4a1ccc36f095e17e41cc507f8b8a0e0283ec36f20c941ee1af873e88f312941cb446d88da11e428950798be208d283bc1fd0be208ca83ac283066d41ce2998404a0e3012c091506f8f6e20023a2c70f0e8941a61b7906897cb0db40fd804d00490fee2e583fb07012f8e5f28be30a2541b63db886ea0d7174c02683848f6f225c3db5069894e0e4a833c5ef20b941962538396a0c7039419b5061804a025e0e08096a0bf0dbc1c9505d86de0e5282cc36f20b1407e20f87710f4d20ae80f882aa0b7209444c42378e1e08dc2fb85fb0e8941662fe8394a0af17ec11a505583fa08da829c0e302b5414608c81070049044e08181130049073629b81cca09f0dbc1cc504d86de17f41cc504b8a76073a446c61704b51dfe446877ea0931f3c412c8a910491e1e43f878690fb223443e47f38a5a10023bac7750fe522e644688b8a08f1c3439550458bfa08d241fc8a9107d1dc63b8882a8fa322743e85043907e22a444c484790c6211a3b7c76f1085410642388630ff540fe0dd853d207d1cfe387873ea07f0d2c0e7503d8fda224c44f503b914e226281cc1ff04020cda814c70520511e5e44e8796a06f03ac0ef47eb913a1faa81ac37106e6144a819c43b093940c61b785f5205f01dc1ca502d868e0434809502b839e072c1a38122a05314a438d5027837a051c0ef50258b9e0e1a811c8950f7d1f963ba87e4a043406c39b501f910222ba80ec269203722bc3f0c8810fc11f6e45487daa033038c01241e1837a078280bc4410905226e44e889a8f4322a43d0501591621ea643187a8914f22a445347738ee61e720e6c1bb021e0732809c1bb03990cc630a83310a25) (ReplayFast.packedGroup 6 0x1c9e38687268e4b1c34392428784020a1a226c3730899083e0fd820e83bb06f40ee41e3837a078a0edc1bd03b51a46386872c8b0b0d14814438586da0e121c0c36d070112be0ff8882872701c483b439186be1a4217fc70f204d08ce1b6906a827b0fe41c240038722000c783813d00be388a031c13f0049000e1c8806300d241641b7839100c601a41c984a71e2e000c1198ef080070e44770800300ba388a001cee106de0e440318069072612bc001824109160e6479085df21621f1c40788770b0908ce1c88063032e01a43df413b818e0092031c39102763adc11980631e0e17f4035888484670e4409d81fd027a01ac119413b9d6e3b8417f87651e2e05d475b8ee102760bfa3c6c4f5062e3c8c429416f80c207d40b790e321d104ee3b28f17072231040ce8e6f1c460384030813d13520e44036813b0f1a21fc3e18eff00c204f41c8806d0006177c0fa822b04c63c6a77fc2d11e42378e2fc905c988301843b28f17027a0e4403687bf8006022402083b51dfd1d961c88061027a01b43b28391205e449a3b2c3910eca388a3c5c36f09160e4a3b2c39100c204f41558f2105a207d41c881a3027a01b4817808901aa39bc01380411bc6038477f81d506ca04e487787650f150bfe75b8ee100063bc412082c721da1efc44a87ff18823c5c0bd82fe93530dbc4d4839098833adc7708c411de13c6e1c38f1c98830b1c00182410bbe3c6c87890ec9353122c24982ef1e410e1e2fa905c85570dbc25282ee827b000c78389a9027a059c7838391000631041c3839f1dfe0db402090e50112035475b801502d239bc23a90710706047c155904a9e3f172c88d4387827a3c1c0018ef1073e3bfc891839100820db4778816708ea0e1c1c1859b0b96424478f5065808202223cec79d062e3c8e431880a9e3f05cc75b4f1b8722000c2d985b51e3e43d477f4f19901e1f1a09ec0031e0e04f44d4478f84823c62343c4f9096104f63c78f070722067c001839f1dfe0db423a90872142166c2e590911d6e3c6c87a8f1f20ca17748798ee122063bc437a86e71e463c8438b849705a2199c09e86b901be222c838889705121a1a881c0030bba0e7c77f836d08ea421c1c890a10b36172c8798ee1033e424475b9065048243c478c5091807a01a484850f38722415e0cf803d20ad42460719091004a02cc29d83d3080941961c880030b5e16d488b5045838a02923c7cf070f1e0ea4001478f87223c5c0018f07073e3bfc87a8f1f0f1e41947708e6f0bba439475b80e1208a04f6333849705a204f2711c0cf1c4543960208396a0cb000c78389a907221e3c0358f070006068c1cf808900823bfa3c7cf070f1e419286dc06b045f07f41175065800626a61d48f168f1f3bc473780031e0e17741c8839f1dfe43d478f89a903323adc070878f1e42419477090798482440a832cd6f07211e3e33382cb092e04f609e86b922261e3a4d4ce6f1de20e440018f07073e3bfc87a8f1f05320aec020836d188203546f181c513521e240e5853b0705415e0358088895713d4255849c9adf01ac421c5fb11090e460018d6f0722090c77081fd108601e4119c5fd0465210e0018f07075a35ba16fc1fd05bd02b629d80ac85bf0b7c2fd8230800b07f400243919ade000c1dc83ad07823bfc7838f1706da0e44028805700aa3b8475b85fd20c90e466b7800307723bfc1b683c11e2e0eb4783884308ea012c1c385af0b26173c78f8391091612942538f211d6e176c82b88738cce1ae4447887f10e61802421cd6f00060ee477f83c11e2e0eb47839079094e0db442150799ade39bc015800307823c5c1d68f071d6e03840b59079091612947909057027a1e3443f87c321da43ec7705079800635bc1e08f17075a3c1c1dc8eff21b63c8487280791dc241e487950e5800635bc1d68f0707723bfc1b68392a1b70db484fc5f921b541e63df88950eee020a2c2c8910d7216143004835913a20d282bc2c105a244b477050458dce3c82114c1f504513c660fa85df2241220e307911885cb01d40fe82e520ad08d60fe8234908701dc1c945e1893213d4255c8431126213a11ac2dd208905e6048851280b301cc82740058bf608d2001c0591e3217bc1b7888309563c643768f1f0dca3c8433385e10bce1bdc78b805900c2124c16886b91122203c3c7816f1cde000c6b7806d205d000e2558f190dca3c842f082d10bce01843768f1f0cce1bdc78b84930d722244407878f02f204f400286490ca63c7478d85b9000505be070816f027940be0ce912898871f1c2c8880f10d5222603b911c910740bc75b45e19e3201642f7836f0bc23b82432c06121c912b62f7839586de0e52255c0591e3217bc1b784ab072b01b41ca44ab90ca3b8477880591ade220c03b8eb7058e05dc2558f21047e015c85887bf112a1ffc17f44ab9106005c0048d6f1e3201642f7836f188631043718f17076e3bfc2e28387070a14cc44484ab095a1af428983d10b59222602c836f22663c62441c05920ce3c62432cf1900b21ade2f7836f0bc301e41ca40038bc2181c35c888b1122225c40788650f1e1644001813c80b301644418d6f1e0e019c71186b71e31220e02c8051001200647838f1907560e8478b8eff0dee1b8c37585c5226e0e1c7788f211e3e39bc15d84df09a2060c14c888313ca3b8424b80751d6d)) (q (ReplayFast.packedGroup 6 0x3f6283bc1f11ba241dc8048243075a3ddc87d8fd8a0ef07c46e888791f4208fc7bb907700f2421a43cc87920fd421e32f8fd9074e3fc243cc1f11ba20ef443c508580ea41da83fc6f71ffd41f603082c7045141c6232906b906e212a834c5d10429419627b84b4a0c3164c82e5045828603b2813c069032e0222808c5c704253c6e2e9821283e3036c0678e5f1fe207c478d4f1d807e083a0f8c1f1204d21e632f8ff0807300e41b280e110f244c20f8c1f11e3a3ffa0f8d0451d5a418480486f12022411475680cf1cbe035470885710dee3e840bf81f107ae0f7c4348fc2a0c30e941d88fd91f8601b402090f521ca02248078edb02ce068c83c8fa0a08b41847ec806d007a41147ff819f011141860678e5f01b610447f850459e3a409e06d8ff09e3b0eec80480cf1cbe10442568fd89e373ddc4d4841320153c5e3e18efd8f6e21bc30047878f0e1eea76fc10d068e14ec80944098bbe090c1134403880613ec204413b81c604ec862413981c205b409c4eb9866e023e307808e9d6f097c75ac7d50fcd39b607190709c5b0a0c441447d88fa0e2270fc613011f023c0ff4e178072022c1ef90449c2b14bc3924de1863a073a3c7c0610f1d27961b088958ac20782084c10901d9017e23a91248063017c6f08031000639b437b805f000600c46f088951c2e39b47848e1f226e385487a8e2d1c42387415d816d05320e344f24e6d9e363c5c036906480bf017c7368eb380d641da736c05f00d64134018800320ca3c1a43dc31905e121a602085c50709017e8138f0b000622540188de110d23c7402f8f07085a104406a887b00821bd426d90a10706172c29684051367140c2be487b9e0e138c23a878910f639b40b489ae90d33acc43482411d7121a602f82c700be05cc0ea89c910d226ca759cedf074a3b926f0cf0b1d6d00c606a803090d30d740ed47af84fa03b23c0c6ed090500c60b38895000600c4434819f0f023c5c7848e1e8f033c2c75984111dfa3784736803507be022c0ea80a50f021ebc21681ee9d673ad41cd8eb290d300c44348002a097120428484009e07140c2bc4869910201b44348f031e020ec4792502780063c2432490269dc307742808ee0a0570e141c185cf090540a62ad81dc9cdb37840e28e6ca04f104c2088f0e9e2311f48124f0b80da417a784c06d10d100c604280309dc3076c0ee8323064a140c0769060912715840f140318062450401888691d6d00c644a8003112601b403580311e35224e0b388950006224c7138f091e36385c0cf81a321ea413470a8e1d1c5a41e470d4893912a000c82f8031111e3ae41d288929d7310447854de587a6025a02fceb9074a3ad2018c86b03463c740cf81671dc20d9c1d2805f1d7237947728e73058e03840ea808b006207d409c90e1000d3b860b38eb510d63c2c78e8edf033e43d473690791e212256770800300d221a444a4e1f9c420e6c70f4ee19dc20104001806920be3c1e7838f0b07623bf2781c3bb075e3c0a791c4111ddd3c862fa904e9e3b3bd41d28eee9e37389c1d28e209e2f389c1d88e1e9e1338941dd8e268cdf1c0c33787009e0f0e941cd8f029dff172c1c24ef184aa16b2770c06920be0e5c75bc00310d6225632488949cdf02a40124e2b86ba388e2ad81e083e3022c0e28031014a07c43d78780915314c41a381ce913b14c40e54895912a225e208840f1c552256710889388263c3a435c86b1e120e94792488f8bee2212440c8811e120e6c7804881875e0e8c77e487f8b62180243dce73074a39b243cc787000d21ae1dd83a31e1521a62f7904e90cf02ec3b34863837640aa430c057227d08de0fe823686631c4c198413d86da04f22c1c0610b05215e1b690f690ab019489743ef8e0a0fba352c70d0d492046215908e8e3f1c1438f420b83e6082a0e3c1b3038d0dee1b2837a83b306d40ec422b83ea08aa112c1f50449089e0fa82268e731c1c39c47358e0e1cd2399c7070e651c6e382871a8e3b1c1438e47378e0e1cda3fec8110ff91eae40887aa8f3f20443cf480990c6202241dc86310c120b6431883a9043218c416480f90c620823b6c80f0ed91ece40787b2887f215c21f476b90ae1daa3d8c8570f61207e440881e902f220440b47cd91021f323f6c8930fd91f2e44987ca900f22744034769913a1da240dc89d1035202e454880a8feb22a43fa427990fe09e2429c87f111d1ebe43f87ae8efb225c3be4763912a1d8a304c87b0c11214643c86088b2321ac2c8484f90d21642426c8670b2113d642a84f49097213c27a483190a213d2405c84b09e9202642984f4900f213427a443f906210fa18bc80b062d201640383168fcf202418b4769900a0c5a13cc7e704f1001e3b480068ec71d8c003476b8ed6001a3b6c76d000d1e260dd87889bb717d48734c4180ca442a177c36f05dd0afe1b782be842f07ec10b49a983fa42a2441c711216908262dd820890ef00dc6ed47c786e24212395c70d0e551f0e12390968f7f0db4843476580ee41a21fdc36d07f51d0e1b6907e8cf301dc83e40ed837e03b212ac7110cf107fe0ff82548e7b1c3c39e47418e1e1d02396c70f0e8508c60fe823087ab0dc41ea41c9837607220e5c1bb039507460dd81d0842b07ec10a421183f60842109c1fb04250e0e1b6838287130db41c446158e261852394c70d0e51) (ReplayFast.packedGroup 6 0x1ca28ffc4d522d947f62ab84d50af147ee21d84c308c947e68e4871ea15b149485691a0a33f14f48cf51d78a7a475a8fbc10d057547d629e834b0eb61ca28f9cd751e56090c773503da07a0a928f8c53d06961d6c82351dd8a7a47728f7c6c30aba1d028f6c10f0f11470e1a391c287df14648a783eea3d7094c12e51e98c5a0ffa8f3c43b101547963548740a3c7043c24051e18a6240b28efc8ad0e69477608691d6a3b702cc81f51d98a5e15643a9857ca3af0d2c8094269818618ec13451d58166072a8e9c63b203a1ce28e8c7db04c9473e2fd8230a39b1f6c3e750158aaa0d6c3599014a39701c411751c9a312227a8e3c35b0aaa1cda8e2c7ed053d470e08681c8a383173410951bf84d243b421048a5868243dc341879f114a46828dec2530b1146ee33a844c9f8719dc7e15015826e1ce480a81d8a373200c3e7825aa33301d41174261867609bc17a8205053a466413051b78b9a08428dac6c50e8146ce129915b84361f9e1a981b5100a1f9c3fc87e122b546c63d487e2a35f086c13242918522071a8d6c4310a5a44d28d5c0ef097a06ba8d4c7d70ee6071a8d3c5d10b9a1a42395c62d0e5546968cc82a4905b0a843f487f1100620b42798464a34709bc102829ea3431884292871ea33f0d2c823519d8a4a0fba8cdc34b039946663f687d2a32f1a0c89d519581de118a8c9c3c907d54646270857ea31f1d74890518d8a62462e3ab8559086e15f28c4c83708c9461e3b5884ea30b136c8b65183886642d28c0c42b0ae545fe19f86830e3545f6871849ca2f7033c04b44918922107a8bcc4e122d945de2818404a2eb172c89248099012228a8b9d04105ad45c687083e4a2df0b5c85d8734a2db1d848aa516b87920f928b4c1150905459e3ac9154a2cb15643a9857aa2770cfc89d871aa2c7173c1c251618bee08c28afc44501d91dd641e8775054945763af9154a2b70b4c0ea8264a29b154c8a65159821a0ae28abc21b05a9455621b857ea2a70f242104f039e0610128a8c0ef0575453e451883b0ae5453606181d8a0a701dc829514ba196096a8a4c26f0436451e3f391458fc2099a85fc7070d6609bc85f51438bf2439a8a0c0c30aa61c1c31d8421104e20bc3b888070f5622bc0ec84950e7144fe2a883c9226544f631d8736a03f154c09b838d203e076289dd03d054144ce39b882b084144be08d9012a25318ec88b86b321c61ce2893c83f1031448e40788b0a2431a64394511f901222c288ec83708c143a605190e8a237155c26a857aa2331a5c39450bfa17e1ce288bc551071a1acc260843b0931444e3598734a217071c14d825ea1d30ddc87b90e907d1440e1c68e48a1ef0cec28f80a321e703ec0e350ef8be208c2876c7e5105d43a640f879aa1c7211c45850e1901e228a862c5d10421395672a81d51dad42d61ea8512a15b228440f83eaa153120c23f8df180963bfa6f3c049041d350e6a18de7048a37c284ac5c7042141de108820f0b260024442506f8a62073a80cc07720bd403e0c890c4a017171c804c03f04253ffe4e6829720dd3fc603790189fb317a41134fc381ca0a1a7d0c43b08c13dde037913b02c93cce3b487dd04d13b6e2ac87409d5b01cc1c34e5f8fca13d2708c4211ba31dc4418485590aa0b1c84a486780e2223a2c4c8030f9e09721f8c045042504e63bb858920461de40fa907d058e03842c6822510ce04e20f8ce111fe20fc40f88dd10c920efc8044e118c9e0fc21fac5d307e934be0248fa08ce719cc14347c78ef6020a159c0490ba20aca2f0c543087617823c3c8410931184e0238382894702443e344a183fe0cda238c3370813184c0ff43f5809a44921f8c7872012128c76d83f11e6616dc23843f183e237442518edb00aa42a4708878720120efc7f883ad1fb20f047ff83b91f8600a483b8d2f1a5a174c119804d07e20fd489284a108ea3ab40b5808320be1ddc811840889471e1c80481f11ba20eb47ec83c10eca3ffa238d0a91c2207c46e8802920ee01542388171010511c60f88dd10f0e40241dc8fc307823ffc1d68fd9077e3fc48548e11005241dc6978d2d0ef21ddc3db902304161024251847109420fc482e85930b3a42b2238c3f508e20e043df85cf1d5a0a6c80744098f0e402480581f11ba201e40398408894707c46e8878720120eb482f8fd888133ddc2048e5e8943128c2508512a1531e1c804907703e237441df83ad07820ee47f88fd91ffe3f0c02383f9212208cc1c185af0b26173c799844f08ea19e4807802d1d5a3b6c14d816b01c203f607e820a8813098c20442b38566085284bc5c521213c460258f10a123011c09e508f87d6421e40f88309f43171c1568214939b0a5c848487980ee419a3c3c1f11ba2197c7f88787077a3ffa3c3d077210e197c8478e1103e237444e68f3300521e1c89b8ead10f23e8414a818301061bac3bc900f0f6e42462df820aa11f3fc40f88dd107663f0a83fc3d10c2927362e3900b042600244e6907f1eed27362e38213009201344e688791f41273680585e31d5a3f0c8438e110f0e41dc0f88dd105e6060c8478777204641f476d865f1fe2100c20783df1fb2273444481aea11f07c46e880290105421e32f9086a0df41bc17e478783e2374402b80531eee0e4c72f40fd8f0e03f2843cff12016104c0668e5ea0ff0e4c72f841b20ce))) (q (q (ReplayFast.packedGroup 6 0x91c1258b84818b2e841228c48805f02940b580fd03fa01ac9238653005e17f4062402f814a00bc07e806b0ca604c40fe924702d641540e080c58cb20314123924d000503160628cf2838301ac193832d044a4132098c1fd00d6491c82c8ca081fb05ac052802f01fa194c098416b805e07043298c9100d607f49238c7f064e0cb40b583b5225a41346468225894e48c20e0c02f014a03f43298c9082d73244641839f18fd04e690188e48263312411c8c7081fb03f41238241185903f6619823d18b503165dc8cd6814b00fc8e0402f81aa2842014c13119ee00bc00481c11976029463b80c517c201cc033806f19ba2e9461183ad0756345c68490970b8a44dc8808bc9224a301c69482250052113c070816b189e08ec2df829b01f903160528c77038232ec0178051001204c467b80c5184601a403b8ba519ba0eb41d58d171a12425c89b9101179200a411286f70271089689b85c5063e0cb43c1413d8dee0ae2062c1c1197600bc004813119ee03141128ba5005a00a46278bc90ba604f2112c13101b633da062c13119ee031406d8ba4818b02940988cf7018a197c5e040c5814a31dc0178051026233dc06c8bc902e2022c0418777018a098c3278d26814b00bc0988cf700f201ac66e8ba5075a02920e0c1c1174a0ee41128d16838300bc0988cf700da33741cf80a58cbe345a017c3311792089468b813119ee06fc0e080db01a62e945f0802f0116014c1d683b90782337465d8d0917ca313c2db82490b42012c603817d038a020c3bc877d0f6e029410583d7053634a42e7923e866304c406c8cf6844b04c432f8cf68273313c11d8c07192a060c04187790eee1edc81189cd216234a436c8d2c8263319c5f08bd717ee04c45e48047027201b42d04139997e32545fb836d02622f240238331195e31dc5d28ca918ce2f840298511189e00b41df83bd044a345c6848c230b8a017c0bb8c070272020a65fcba5077e0ef468b86f71a1132be0df81c103fa01e40124bf7997604c45e480d517ed32a62888c4f0476092463b86b71a2d0cc666e833118cf04c40668bc88a2304c45e484270a211e0e37b82b9042914460228511037613fc0e080b71e360ffa198c41117c104c60988ba506620efc68b433198ce32ec2e2836d02622e94213851109fe02642028507065a14341d383bd0f060e143a18cdd1a120cc4004800f0bde11e42398ef098cf04c45fbc3b3174904c609880cf17c104c60988ba5082610446938cdd0bea0e525ebc41119b91e0e213851109fe10141d383bf07660ef466e8d17197634242e283850e8600242688f20844b0e9c1df83bd19ba345c4448d08826301ec05c8099084e0372062c1f50f06408c1138225018a163409887628b43168482e4bc198ee090c68b4bbd8012032a5c8cb9117412ed60f38a80975b07040de8bb4942307040de8a11175a2ed603880ca975b13fc28386590cae28442be8653019e2eb40dd8bb5178233cc6808bd7158615bc6768b91177a01cc633804b17ee07145094c6786da06fc0e080250b4245d491e924e977b0eb46664bb58a2206ec27f83bf178e348c6388571158608ec62485cd042601340248401196a30041ef81c5149d2eb627f85070afa06ec2868b9717422ed45c48b750ae2319c561823d170a17341578213177a2eb4026923316fa117c24381c514ad319e5d08b9707762e725f1c23d00052f5e679824318cd2f5629483450e39284632c8a10979f0ee41e08cae9423191c32980dd179e33cc5eb8cf91422319c0fe806b21f6491c666839f19512846131841b199a01b4917800320ba08f450885a0979f03743238653179e2f8c0368cd317ba0e945ea4be38082168482e8cd317c52f3e65f841317ba0ec45e74cbf9a360ec465f524f837606f4670c8e11196079447a4cd3882610446704be38a22141c27f850d17ae2f8c2078bd499433284927839f076a334a650cca1196a0ea4657524fa49e335a91cc5cb008248e2927c39d1a0949361d283b1194148be01f922ea4970c140a792498d960baa901c1e712d5297e07b9202942306ec0de808714be28440f289c4a48f06fc0e0836d00820092922c74f0e512ee61cd8cb4805f06fc0e08bb917ca00ba921c68b04a92ef60df81bb00920ab40d0811c805f00a40178bbca4832bac84cca1b03ce299a053d099014d2ee6016802917712e465c883b9077e32a25c8cb9707622e4291fc473070148f6269904e8b4b169431850d18096434291dc60b215548e61fb83848b4306fc0e085a0a46f1674318523585922aa2919d233009a01045c25233972200fc61c5231894a0baa917c1bf0382084c0fd859900491a9629a83490d49046e08d810f06110abe1578210a45b189c31585aca457172c2e4847ea4531d6c1a5853d2402411c34586a2a44f40fc02191d6a44b054c0ab8024a447151c38381b30a3a201a8c9c51923251a8e31486250b591a4e34986a30b5948861ae855f02b2077a90fc5430a8e2d6a90ed03f0a7a0d2c8098043071242e43148690a4370d740a381daa433157c0a481dca42f107c3b88844a42b157c0a481dea4270d6431d9020a4230d740aa81daa3c7134c8f1520f8a8e1524545520d9f6236dc1d08fc6a4170ecc1d88dcaa4133ed46d383bf1f81481e29b875d0d2e4802902d1891039480e29086830e3e428c8fd52018696) (ReplayFast.packedGroup 6 0x46728e0cb3513ee0be456151b58482362a8a8c67b22a146864808402952704bc0958a92a2630ad48988212a197432c12f51938d661ce20aac15502a200928bfc533202d45f629c901f86921a649224409a03e23a2049c0930811049e29e81bb233e049c30582fea2ef1a643a788e8a2d31124289516581de47ea66ec35d19b94566359877d098610ec097917ca27b44c41f882b4991b19ec646513386be46d2898c2b50ba20ae2897c07702c144561e491bea2270d0c12e90afa1961c7a84fc2b70b9a2f3a84bc55123a541e640783ea8443088c110918698cf319c12c505984a6096280bc4d1202d319e0778c66997732ec3694d858c6630e26bfc55f02b2078a5a1c35106b22d0a038c07105d52a6e1ab8359153535ae6bf8d6b048e361282ac63f0e7d328631e8ca0a09b158481a5033906a119280fc2b123ad403e2a89132824f1c3419682ff0ac217cc0934feb81ea47ea7ecc013045d3d8622386bd0d1e2f5a790c4d9096d3c6e1cf8da89de3077c03781e09a9322646a3c8a70ef933366668d8a9a8b35146a382471a9134b664e8d25048e3162038c5fb00e22212694c44d0a25349e3fa87949a4713646694d1b9e8e362c1228eea9a2f09ec36282e89a1301a40b04d058ff203f2680d161239e1cfa67cc6c5065933de30b840499e7130c8194ced8fb61fd4133873105a93376365815905d5335e004822e99a7473c896822f00ea12da666cd7d047a372a662c12f0d6603f211bc56106c208da643c86705d11d166438b408da31b443a24cbf8d3247d265dc4d90e0532d61a48699044a18a45e74caf869232a63ad872a9943189c83f4c978d3e325608a82ba99231d3c36281630e51064617f863d0321049e81a8126991b080c15b4c8795a2086c58a4c838c661aa45d44c7f8aa244f263bc19b03bd31c6450899a98db0e340714c6784060aea62dc2011791313e09482ea989313dc8bb4063828a018a44ac3610172225261dc69d057530e63aa90d4986704fc8af4c2d89a6110486e4c239ec63b541638f94983b080c15a4c158faa1e6a603ca2b04362852600c67b0e352fde04c840497cb01d44424be38ac21a82503c105022e009211bc23700e222524e0ca07026e27025f0c32b063a0ada59fc101004929f60ef903702c127b64f68b3f025a29f25eec5210e3d2f5e13f8254979f0adc15c804904252f3613f868f21052f2613e8024978f1a7437d4ba58d9e2e925e2c3d107a607fa5e1c04520212f067b08be31fd52ee602383889763006c0b046758cea16b25d6c09303fd2ea62b083610e892e9636685ac8f0b14dc3c24ba18cf612125cec0b903c12e5e31982fe97231eac186498b868e262a5c6c11509091b2635f86c90b592e261a39012970b0d4c80f40ad801602b2198c5430661014e2df805294bf0cfc52f4b818882478a5bec42b232521461a39158887f0dac21f46098e16214213cc70b0c1107e60fc827896f305b483c47838aaa1e0a3bec3550ef908961a4822480cb01947ec42af8ba20aba5bac52122fd2846034900e93370d0c8d0498b8a6e44ba48fc52f22c90a9e1b7909e81c30a9c07040c58b9e0312480c04d1e3523a629e9200912701e48264217809a085a3c2d013039e0234828478386b61cd23bec54d22251de635f86c924591dde2ac835f0e8119ce05991ec8b431b14175450d8eaa0bfa23ecbc51786144a22dc34703990cc625f9032865b15841b08740861b0f2428f84f485b71a7c8b442d9828e0d7417342258d321c9a0fbc6c30df9075e29d81ce83631b0488a419186c2158417f87410c7e44520b5c361112504c62e4923a81fb0b6c18682d881c7152c21d9217093503860728672818b012c23e405b80d2038c0c8816080a70a6c1054039803242ba017c1e7135500a61fb8232804f01148e040058052194c014832d005e05ac10191c1009a0014013923317420ed45ce4027804e2f3c1db8cb4804f34141218c6c800b00a40b585cd04220a2406282af065a47040268049090a00240228203005e141c193850d01fa2eb4002888f0e8a12d4013805300722f3c5ee4053982a0edc60e403980722f3c68240398072124c1db8cc4807306c40dd81bd007207dc0fc891f11d224044cd834103ae1c1c8dc403980722f3c600403980722f3c5e3403980a6022c01c8bcf1969009e283850d096a009c9198b9d16fa2dd45c08b7917620d94898845b01c2022c02d84930f0a262c3b140fd837e141c28681bd00ea0b9416e823509620592062c02f026203f4062833081fb2e3407e8ba0826300bc8e08659026200244478bad04490cb6017831f065a16843bb85cd2382012410882b90dd604c45d68778826304c45d08b8904822e323bcc6590eee470400485a1005e223c3298225844a1df43bc8c87049633ca3becc970496346a3bcc41317ba092c5e647778b4200bc3bb8b8d01fa194c5d047778b421ddc32983308eef00bc32980c48b4316848e080451421168637b816a8383032c06e416b8cb200bc0b58bad01ba00bc78f81c0844b2e5c5bc8413175105ae112816b174107060e08b908a231bbc37a87288383070412483b9187107061128cb521f60e8466b8249187504c609881c0866332441248c32818b092c0624225844a31c411d8c48844b090c1248c2c838332441218c5a82d72e2411e8b848263092c11f8c7081fb)) (q (ReplayFast.packedGroup 6 0x3f9a3ddc38b07464c32344c0b3080519962df86e30dba19947d68fd5075e197c98646658bda0e522dfc605224a0e142998f9901aa10d42df8653261d16fe36e86d71fbe18142f68385086a44941b68f8520164c242df82391ade3d5a2dfc2970b7e37fc0198533089e27343dd88870d1219944848c970112005c01c922d07a21012484c909153e48b412b8fdaa61312b478a4f998dc61b747cc865f1fce19242079002a0cf197c7f34f998746197c36e80cf0c92394c7c8c41b1fe93e1630286e50dc61b747cc8f8520ce0e149848d99095a3e441d184351f294c261de9308a0cf3e6400480411b320eac8338f90a61f18142f684052286419c1e886bd00714c2632f8f949f0b1b9436e8f850dc63e642f69308a61b3ed41ce8fcc8b171a242c5907ca6173f541cc912d1db20b1c7b55309873a0edc6cc83951f21360611c8d809af335f438b8d789dcf3b9c6ba8d970472361a773d309048a08fc77353099dee08ec7a0530780063fdc14b8f94a4df09bc93753058c5a48ba981c205000548be3ad9264a3932dd434191c89c7b0d6c0ec4d459a8a38f268bc3031a2d02b60dd80ac98ff0d4c9174c33820630ca225c35918fd014e01b8052850b0a142255301805a000a8a4c351229142fe1aa90bea2830d6c8a045e18a2e178209dc06f02754bfe1aa8afea5fb255c4b992bb12314bee2628ac0a5f307a447c52f7a5ae4af497acd9f076236f2979c2b71e220ad2978c3430e3504e62b28138a5df467450d52e186824b82976c4d9209d325e1838c968027004c00480b6a08b04048224139827223e254bc5470a92150c54b43898b9e0e22975c12901de0692974c077209d3e262fe85ac9773011c1c243fd87fa2ee26c7c2e5096136366c6839f1b1d3e067c083a11f114b6696b8d9f25b236f2973c593209d4b9608681aea5bf4b7c7f052e38a7a1a42970c34515d904262228108a5bf36d496ec3b91f5d4b5e96b8fb707423f3a96dd2d71b3e4b661cf8daaa5af0eb41dc8fa4a5ab146428b8b44a08b11248224a2da33a28b2969c23307021efc2e782baa5a3170c2e382b6a5934b241c152cf8a36145c5a952cda59a27cc2638b4ea59b132c25f89f496e34b3450284c716e14b3626584bf14114b2e28e85190a2e292a964c347022e011c0e452c78a720ffa2d2c5970b4909f61a38c5b05720adc0fd8a06816302c4012410984fa0422962c3571549411613e9044a46f164c91b52c396b246745744a518a36147428c8a50a5832ea41b0839903bd4afe47a81e711c13d967b28a60967f010c59f52bd9f8a3f841d68db4976b2ed451f4f6583ce284a772c02f137207ac506402f83d200ba6b9c5cb07012ee62e58bb89ad735cc79f8ee5047a09246b54f3f9ae6092c1208d6a9dcb35b41218edc9ae735cc7728239048a35aa772cf3f047636526b9cef51dca08fc6b94f259e4a3d9411e82491b053d966b882431dc53c967928dbd04763d9295dc42f07dd4ae628d851916954ade1a381bb179340e45e4833683af02cc0eb52b583d2232a959c6212225455e1a89156a563146c28c851716c94abe2a184989763004c5d850ad8c420d0c856522f8a9e04dc0ec468d8d1a48ba932c53524c94ab618c8740a5571f4412d52a984a6099a953c901236e4a968698402a54700c406e51cda39a096a950c53509d21ca294fc2d104cd4a063ca87972502200a94ec2df22c21cf294dc26f24fd4a661028b2293db434c6f381c8938327044f64b818a6e2e0294bcf1108012a4e171833693832a4c4e0447180360a042385233a4662b0a94ac5370901049e1b081bb0e1e0d2c81c8126a527042c0e4467786c233e48f7816085c70b8c33b524d832e077a33ad0350cea144a6a2cd450496493271ece1d1c7a09246a24e879cf63a1c11e8e6a9c6338c470e823d1c79464e34a87268cef03a433b8286a1770d5435991932176455a948c22d05d943ce19e90f2a51f081456150f38a4643ca946c22f21b601d40d24a0f836606d450752578172486a05ac53b021602d292ac13724a93ad60d992571d6a071a945c67b0e494a261aa9192a50f43148db8726a50b026481f40b5816a072a84ec5f921394a0e07b91faa4e3164c938528191561f7492cc7390d52496293fc25306761da293ec33f0e3d43f62cf90fca4f70bdc1505279a3ae489c0915277801a0e0a027c37f009d49b6361926ca4eb0bdc16b527384de0a7a225c44b04a942f61aa91930d6604bc85e513b8d06148407b913aa32715348c952718b2a190288cc53522314966188826d24b149be0979254a4db134487c526b8c5a1c928e2d1c5100918be29c862ea47f1a5c91f462f8c5e49a634a87248da30d7c36852678bde16b292dc69724b5499634b8724a4c70c640f04d7f86ba35fa75ac295051a3ad412c52578676495a930c7ed1009497e3aa8cf8a4bb09bc59a525b89be1c0a92bc7950f36200c3ea9256a4b30ba410c8266a4af0c441458258a4ab0d5435990bd0ef901c690d814700e20b62929c67b0df54946141868d1105053e365814f225643ec790524f8c2e100a926c2451c4d491e32482fea32f14a407d9196a48b110486f523f89be1bf291ec7990fda0a72919cb3505ea2c8a917c69b0b5944861a49120841716dc10552178572012415b52038f3e2122900d131007e0ad28f1c10d227a470a8e9c3e921c2) (ReplayFast.packedGroup 6 0x240c0618932882b0c640e4422b84562b1a1c7c41510150bf63278d3484572b0c3a48ac4827b193c66040d1847e443a014c0d1027a08cc014822b05fa0e9c1d08caa85fb2e641cd8b928457197c115402981a204f4119802904562e5465283b30cbe333a09ec22b05fa162c2f685f1042e0a241fa80d100521414194832f0a1604f46978115226e0ba4258838f0b6a2ecc1d58d0e8b6b16d45cf8b8f1716123c0c582c913d516d61d58c8f18de061c430438f972a339c66a8c65190a062443042fd84560bf428784fd0cb22f0c20342fd8a1e13f4200802707fd04f619084fd065e142c34f813d090508ae11580d10052240417e422b805203444808c23172a0e7c5c940d7a14e2e641d68cce81a30344033802901b608ac48080d70c920e3c1cd8bdb083633ea1c7cbd30836330206bc6b701ad08ae06d80292012171c2e986b719b5034601f8029011203441b68599042a036c190832f04561adc3c586eb05b7336c06bccb7073633d2068c03f01120ccc2878321065e0e3c06880d705b616d410b40d78a1e0ccc01f838f01a202240148321065e08ac89c81a301ae44f410740d78a1e0ccc8bd838e81a3035c0688096871f00fc197850b03f600942de838e85b700fc044802909fa142c115821705b60fd2252c3bb0746336a244ccd51a0e0e94244438f8052143c27e80a501b603542028233045708ac1c78cd5073633c21c7c3af073a333a115cca519560e8c65940298666143c27e832f0a1607ec1b7822b00520e3c01f806d094a029406d80d5019e101404b8233004a1ffc2dec397227203b22dad0f50f1512962f384a4805300a42f3822b094b240465b402984560efc1e08029094a090c48090fb18c112964808cb30b6a330c2de8c61225a01e444982c1070e122c2528cc1198e176443945bd8bbe015c300886d204608a416087651a36305c1688cc68b6b0dbc1c587130e2207ec2e886ef1b8616b46b18c8118c2175c4324029845616c40148cab0cb232f2014c21707ea1a7c014438f845624045c9422b86de1c4c2878711066a141419484fd0e1e0cbc0fd83650b7a16d41dc85cd1b8642742d685d70bea181c028807700e601b41c78b8305e22dec5c58bb317560b4413181f516022c0c11586350d56310a303c5bd077207ec2e68dc3076a0ec48048b8b03ea1c44389836f0b5a17d45d5850509fa143c19a909d17662e645cf85d70b6a0d94194832f0eca417c5c182f109160b444e48241171e1bbc5d786670d72222c88886070cb22e9a4e4c70f15761cc43308bb68f1744e40d182b88b9b16f41d883b507720dd4194832f0ba217345cc87ff19fa00fc0368089072e44e40d18c1b17f6375c6448b7918d117362e885cd0b2616d41b28329065e0afc830805100ee01e40368b8317162e7c5d38baf16f6177c3278bab0c0e098c3c58bb30dce0b9c68d478b83ea199c16885911e3208aa2dec5e70b7a2e8c03690610bce16f48048ba28bcf07ec2e38d688b7b0edc1d9836519ea341c3c586ef0dce347c69085bd0cce1d946108055139244b463981f505a2179c3278d1d156601cc82f848b0dde347c2de83650cce198432c8d251a321cc430390d895672f7c63981f50e1e3474131822b16061f0431a911093931b9c194832f21f60bc23c5c76519260ca41978c2102ee375c63982e7047e0b1c68d8d210bce1e2c11f870d1572272443084df05122acc83486831a3d346e388870f0bf2346a6ebd12d2462224a6e1c7130e220dbc7c44d8b96b618ec5844d7d8a3e10ec23283c90a9641aa695cb9907762e7a304c3b9195500a62d885b31a5600a467e43cb879641e43044d6f8cc233d26b4c7130e220dbc9334d638e26143c19a850509fa331c6528c0586de4272432d0f1221d1e2e0048049180a1e2c4324d1b894a1b4a611c3ad07723292609cd07075a2e7a4e3cccb07422eda488c2c905a2304a484c2c718491ffe3ff8cb3076233c2443cc8f07523212400c4b51e151ffe1da83bb19551eee77289f70dbb2a1c0f28a448d6f1adc1d283b119491ade667839f19551996332839f075232ca332ccd5076a32922f1d2391a55162e389871103f60db42e985ac8b07337c91c8cce8913342c91c8cf085fb336c65b83a1174506ae1a4852f231d060e034803d091105ee16382fd0ffe05ec811858282f720043ff90b32046162a030c25704c62442026c5ed00c2002444286dd0dc63e14030817b0096010436b86e5009a00242f685bf0cbe060c15d818507160e6482781ab0d96271c4e4930726160ef46eb82971af906160c285e31faa0e9c7f345e387560ef47e641859b8636ec1d18db28307060c6e181851ac5060e0c681831d5516fe68d823f047235f20bdc061001217b437186dd0cbe41743dd8fcd1f5a0ebc7ea40618dba1b8c2df80610cbe05ec6d38dc3075e36ea0bdc17b077a0edc7da417b9f7a0ecc7f340618dba1b8c36b8f850b7e19940308dc3200a3f5435b83991ed63b6411f8177058e2404794802d1ffd018636e86e31f0a16fc3328061077a06347c286e50dae1b7432f8fcd1fee0e6435b890118463d8c9808003047e3ffa030cf850dae1b746eb8db30d6e0e646c58d6902f6018416386491baa24042f18d7d052e08e417e90930451199633283a30756197c6dd46659b860e9c83345bf8dc61b742df86650cbe1eee3dd8fbd0736)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9a1b6c36d06de38041ee8df686df0f841f18fae86db3f8c70583df1f7107ce5a88b57098627da09ccbb5169100ee0f985c10076461a00fc38d193d00668ca91d6802300642f384d9003e13844b5899d09be25744bc8011085a423442c88a71261007e2f380190272007a008c0190bce004400fc4e112d500461b888e50bce00641b7801106da007c09c837309b2137c4ab891b123202dc0518cc11be50dc62cc895d0e8e179c25e847712d604e46b1851706e247c429e834b23ae40fc39489571236185c07780990cf610bc1f4846b10c720dc40e45a788ca19ec8fa4599984600621c7c54d0e0e10ec28b857310b2229c41f87350e661264187838e88ef138400c4373930a358a08fc8a70895008e30b91f08033166400c896b06e6047c23b813900460dc46d989790a8e169a23bc1390046358c6d988e4823f00644b581390bce218c3a38d6308ee047a431c01912d604e42f384d1133a1664431847706e2169a431c5e709a2166400c896b027226741b8875b0b4f179c25e92fc8b3300646cf896a86e700646ca896a823f04e43a383731ac5006600c88730ab606f42f384db0b4e1664011801106da233c4b9811f0a62218c81a89190166255c48d86310c4232f208fc5e709b625742ad81bd09aa0dbc08f88e501ea23e448d852d206a33045f948f986de0db46608e8a803324a446785e709aa258c47c812d004600640ae84db0b4e1664008836d0a62218c48c80b312ae246c75586311d9218844b94ecd8ab21cf2755c0231b6524c622589309cab185c5be4e4f8e924672723cccd047609247b9499d8a8e150c4ce4e43874a0efc6cd411fa2da008c00884e109b6047a71bd03b233938ce3b0857c9c2f148421d80f72391380e1ae81de9bff033c0184dfd9bda08f47014db3997e49e26d3cf931efe0e7c7c34d9f91ca36560f588ce99f7369c67d8db29ac725e43a4897299f70e7c6e5447791d211dc8eb4cc7a4164822660c38d12c532ae17f86df175132961d68d9c8de31bc4371832c86e7008c008836d06e614d434b8cc090bf207c42f4947840a00c22f0c38d083904e609c8cfb119e07ac47281bb0a6e331c97c41398bce04e44ae8cab0eaa10d421684bd09b2251c2f08ca5220917862a2842d027210d44a3836f06da358c4ab895d12c623e41e4837708760e340da8ca30bc2201c35488270e7e18cc20e494786c20d7c4ab896311f2251c4988d8d8792030c5c24cab8eaa15942f38cab09c534661b091ee827310b409c88f906c2179c3aa91ef12c634641c684df06c247bc4b18cf9128e0dbc0118019119e19dc0978eca9a3304e447c83610ac225740ef8ca58eaa0cb435482ff0c660d848f789630a8a10b40948331108a27943b8838d0172108a09cc5e703a610b41b7836d194a34644b1895d071a3e8c1bb895706e204e26b1c51b0a3225cc4c28956994b13646524d1983a60dbc011801909be1344467815d12c60e340968eca9a2f18b48cf4b8d8d3e137c5c64cfb89be179a663c70f2099308e08784df18453306352811d090d261621a8539130932ae8f7836119492eae5d58f811b2932961b7802300320dcc3aa83910aba1b0c0ad84ba98c3101c32c840086e30dc41b6853b086a02cc2004c43a4c20a72611c36d06e64a520e8c34b03a1305e1b0921497b714ec8ea4bd386920ae22d0c27b06be16825d5cd8d075a0ee47be4b7b9f6a0f8c7044b038a8a4aea494c92911f12c0632782fe957720943ca4ab991362dd2559c35f1a2d27ae8408572930b0dc41b691e89253233c0f288e490e714bc386837106e621ca440c8810836103c71948819ebe104471b4873837a24a22f6c6a70e05179e44085e706de17b44c2839d076a0ebc7e345ed8bce17b400c80110112059c8b68872930b0dbc1b689851f4e0eec7d1498587520e8c7d849298ab6144a48dc95706ee25722f3c0110b32084c2f6836f06da179c7d2891b1f9e197406d80d50ca63f548b68fc51bfa100c2b883df1309246e1b785e706da3e942f683b101b63f122f3c5ed06da179c06d8ab28bcf17b41b685e71102033c06a86490ca645b420189eb1252246c2178aba9103036c2f645e78bda036c2f6836d1102035432486531572095c2f34abb8836393255cce01073637da440c36f06da22040014ab395663ebc1cf8fe095670e941cd8fb693d73f941cd8fba93930e8474c4903a5ae0eac1e083b71f4d222e1ce83a91b4121ce1b6837312d6233c26284c90ade258c4ae804d21be2e0409c45ed86da21cc44583ab073a17b41d4865f1b41222e43985ed11160dbc1b683c1076e197c7d3488b86de0db443985ed1b360ed432f8dac90e721cc445836d06de197c96b488b86de0db496d8dbd0cbe21ce1b7836d10e6367c6d5839b1b6921ce1b7836d10e60e9c1d98fa490e70dbc1b68faf07423f12432c4d921bd1e2e36a84b08bdb17b41b7836d0f15204e1dc8f1a8f171dfc6cd83a31b391dfe1d7839d1b5117b61db85ec8ccf1d5433b46358f3220dc23146078f3e0c322f6c36f06da0ef41d58fa28bcf0dbc7f18ffd081e3f422efc6611e510dee22f8e1707be1dfc409837a806f00dc7ff45cd885e2ed22e3c5c70b9a177c1dd8ecf03aa391a2efcecd03aa39122e6c3a3074a39522e3c5c703aa393c72683a91c85171e7698ecb07523b422dec52b0af116d67b28ac28b17) (ReplayFast.packedGroup 6 0x1560148055186e314c14c8bea80ab302c14b829b17d9014e0148c4b00a2324c01c805317460914016805518e6015c0b781771a4242c43e087b7139a347c6b783bd0dd2341a0bbcc730052312c0168c93048a0e646108177058e1b547ff8d1e80ab2e8c105816f00aa32dc1d98d6e80ab07f46e18c93184205dc02a8029189600b412285cf1a3e27343e387bc841707f45d1816f0732224c6e184a71a0e0edc65b85cf0dfd05be330807880a700e4330864d019e014a028c0390cc200e4028820b0dea33d428784fd1a0e0ebc1de84a5196e05bc5d14227844e0efc1d88b92844f18245cc420b8072082c282850b0dc21bd406887ff19e201041d490271002333a105c0390a1e13f41d283bb0dea03443ff8cd502df0104036902f0cae017606a805c81a334ac1df83c119e1020e35b82da80f3035c67a8ba3074e336a02ec40500b901966398c65074a31a202ec4fd0a1640aa029cd1d19ea104c5ef40518de600e601c8ceb00a2332c029839d1a29014e02980831a4901460298d2500a21bdc68a80531a4a171402e8599007233ac02884fd0a160eac5db80410f02449202ec0531a4a00e467580510a0a142c37286f700ca12c468a807907560e745db805d199501e66148d3f06520cbc1ee8c7d05e20b4455a40658dca1bdc69f848f1a29014e01c8ceb00f200e467580cf01b611da01cc02918b200e40298d25047a0192029c0390b32303c028802918b20c8427e832f0a1617bc3768d3d057a0a6c0298ccb090e117c49c86051ad1014e0088c0f0052316469e829b065e0c8415e87130e2213f428585c50dee16b468a848308ba24e201cc0510072345402986f71a49014e02880391a2a05bc60780530f6e21bc0688d3f0bb600a462c85b70c0105be0148c590b6e05bc01c8d150a1e13f488684750b961efc69883d704162f2c202825704121ee443e862305f9082e0b780391a2a11d43df910d0b260fe468183bf041506362e78dc280a700a462c80530dde34f20b7cccb02de34941dc83b1176e036c681416f80723454041c6f700a100e606885050a1612f401c8ccb010612d41da83b71a4a3c245db40838072020c43c8d248073034402880390bfa17bc692816f078201745db416f9a7e349463e84bd1852124c168816f031a1be202ec041204d00e60688d3f007234942ed84bd00a2141428583c107762edc681806d070e48e415f904f1a6a34c45f484b510fe08d44368c7d2046098c02e822680731c4c38885c500724172068c05101a234943738d150bf2378c389871100da00e45db85c5076e332a068c5f901a2082e1ca8bb681a30144373820a80cb43ec63e405185562edc03280511a4a03441d68ceb1a36082e1e08d1481a3014469282ab176e034487d83ad19d503460288d3f0df6349464e802918b20aac5db8c7d01a21f041dc87b719961f0c0c6cf11181d0146028804d0dfa0aac5db80511a2a170c0c68d69075633aa0c6c04d1a7e0aac5db8c9d00a234540c6802918b207f463e8861052a0edc6078f11199501461c9806500a232740148c5905562edc122802d0dd634f44e687b5204603448848c7c80cb08b4032820b19d6224c2fe8329065e49241cc86790e0108b603281fd041633ac6e185fd00a20aac5db8329065e171466583b71a2a11e433c82ea8417004403281fd0e261c441058d250be2125c2d6420b855601e61d68bb680cb0b0464e802918b20aac5db8245005a0ca41978c7d05d20b9c1cc807880a332740148c5905562edc122802d06520cbc02882c1066a019463e82e700ee01e66758c410f821edc4e683ab1a7a345436b83ff04163492032c05105562edc389871100f208b4675803900ca125e15585c5138d0cd6194832f05d201d41754051993a00a462c82ab176e0914282850b00a201e403a8ceb18520cd469f84bb0596125c55a433580f233ac5db87130e2217ec01c860500cb0eb469240518022005c389850f066a141427e80511a7e01946758d1b213a345430287030b9e3494041c3b51995019663e85e900a234fc64e802918b20aac5db8245005a1c4438783ab1a2a1b6469e89cd0f6a408c032907d185201bc2548be90da6098c2f98d3480a331f40288c9d005231641558bb7048a00b485887c10f6e273469e808300ee17046754083993a00a462c82ab176e09140168c7d00a242c43e2877b185205dc04145c1976e0eac4e391011a290ffe0148c59052e1b6469e43dd802207f4389871107520e746928ccb0be217142d642ab81b60aaa1c9c6e31a7d0aae6818c9d00523164287832909fa0cbc1c98c7d047217042f38ccb075e0e6c68a8ceb11120aac3298c2905d634fc69883ff05960f7455845e79a06170428784fd10d2194c06a84048b8334941d283bb076233ac68a8ccb055643d437d43939a060ca419789a9072634941d283bb076233ac68a8ccb21ca375a1c9cd351a060e4c2098be88b3300a462c8599193a34b41228239176e3acc63e4599802200a462c87130e2216645db82490476349463e81fd0be216b42e2865f19960ecc6814599a05e01b406d806719d611de681841117d1039e07390370632404a195c32b063a0ad2058cf07000502ae00880ab01610f7e00880af1cdd0dce1b983df159a131c56543df8996130c5674373939e274c25f89d083e74b340f94371801a43aa1b7c6510cb6)) (q (ReplayFast.packedGroup 6 0x118a205c55b05290ffe28f837707d9017602e8b7487f3031c00843dd80360054116439d8e0e102c207880711561cca1c9c38d09350cd624190d108fd0cce2ae873c865f13c424d4321921a2484102893a811b1ca427b84ff0e8240e40b94043811a010c00842fd83c20b9e18c81ce814b2404052840285b714bc2ad834b202641bc9138e2303be023400842cb8d8a1dda163c60b0bea00d215ec671055f11b435342ad8806085c00142aba23248bc18d831921061cfc31f806a855310ec2a1849a852b14b4219857c84fb05040a580aa846b173c34840918c1a02441ea401180223fc2116c01104f9089e0088c5a842700445e4420b80224ada104c011254106c60088b3e83230044503418d80221a320aac01102a9018e0088062830700440c8417b80222e920bbc0110f0905ce00881b0827700443bc4131802248ea089c0110261035e00886c881a3004491240a78022044a045c011245101ae00886a280cb0044916405780221a4a029c01120a10146008813a807f00447704039802213a201ac0110b5900960088024806741742ce83d4805b00b406d865f0cc2196406c8dc11ff63ff4706803307723eec4808f2704ae2a82019cffb0492090c1258f271ed23e5c16f82af0df100b67f2802d1ffa194c32b8ffb006601940354033a0063f942bf8571158500b67f2803f017200d40198ffb0072370402b8f27005a014c70683e101160142029c0331ff63f9401f80b90072370402980350cba0ecc7dd85c50bde400c023857f224a0e1498290e70456020e2ae86c30e79015e48083b31f7500ce01f80351fca015c1f0808b07623eec4808f270066014612b80a7041100fe7f28e57019e370401f83bf1ff500fe0678dc11fca014c2f782be806b185c7f280b9006a3fec32e90030072370402990fb1ed208ec11f8f271f2e24045e19095055e34bc1548fbb06da100c8008ea9090a1c9c38b845f16c900e67f284ad007100d67f280650b623c9c4808fbb00a2370406a803f1c1a084c1078411006a17447e9900121f60dec7b48ea904820ab47cb405184863da487d805080d73c9c48083b11f7501967f2823d04923da46e090fb019e00e202bce0d01aa0efc6e04053874e3f4a01cc0391cae01462088fd28073103c2098e44806f00e402b805100a601ac330803680ab11d40ca8e6c806f00dc3b286e9006e0ca419782e71a3605dc0328c5d18f231a460883bf05962e2c036805480cb00dc194832f05ce346c0bb8065044e01b402a89111212326a02ac029065e0c8415b832905ce2aa489c805480cb00a41978321056e0ca41738d1b00ca020c4888aa900aa11d43df81d70241020e014832f06420adc64d8c2501060b1c0b989e080cb01940d2910d0b26136487340838052326c62a82971a6d019603684df25da164c25c403782ee17fc0148329065e019406b8083008243d436f82e9072e03440b3819f045a0e946428ce717e6339461f8911006d034636f80d70bfe020c87a8029065e0c8415b80d70bfe020c02084fd0112035400a81cf023a08b402a83a515522444673406b80720144029805721f617fc035866101ad01ae194832f00d6034487280db010505be21d813d8a42472208fc5472575034642182eb045d017608f889880af015c029817b00720144029805701a2017401485b3027a311c12390fb0bfe33542ee8c1309123bf466a85ff182600a4623850f0a0a13f4285820901aa11f209ec0d100520f041d483bb21f630fc5ca8ccf048e48e466f864b19c6176443f886f0f6e082406a8bbe81a343ec443405d83fa0174647888719320ed46e185cf19010176068805d03fa05bc1d483bb076a04f40c1818d0416370c2c186648417173c2e48cbc831b33f42f18cc2827b0ed41dd83a903fa06346e1813d0b9e33f43278d32827b04f43ff418d80221c4c388866519ca338c2e790aa830705bc1d480290bb243ec3328ce5187e3c441238bf310fe41b43e1416f9a1a05bc0bdd0fb0cc905be0088029188e091c2db81fd0e261c442e78f110b5a2ffc2eb8f1681a307f41e083ad0772343466a818d196501760fe8b9f175e0ea41da8b95031a2e4a02bc05300a200e40148321065e05dc02e80d102de05ec02b820b170e2e7c5d783b51726173c788865521220ad45bf8ba703062dda105c0290a1e0c8428284fd065e142c1e083b9188e343465985cf1e22195484882b517fe342c23e8183852a095c54f417b991e0f045c7416f97160f04637405780520cbc190867b056e05dc1948057170e2e7c14b83a902de2e541cc82e717060b1c554405780520cbc190867b056e05dc1e083ad188e3354016820b139a015c3da839920461e3c60f405d8072198432b805100ba014a0bbc02902ee05ec61b41778052091c1208c2e80bb0044199850f09fa1ffc020805d03063c440bb8089019e035404b840507060e142cd811282ef00a4282850b00da019c259817700610176020850f09fa0172116ccfd1912306c5bc8bfa82f7091c11e8c5c82ef141428584b306520cbc173802906420adc443824702ee05ec6378cd5183e05cc42a417b8752062c6728c65183205ec16384c1163105de10583a902ed014e01c865d00a5082e64782971a1905de67282971909015e197832905d2323c63780571a1d05be5d98029170e2e3c194832f17160ba402bc2392469) (ReplayFast.packedGroup 6 0x3fb2443ce5b047a38e2441cfd7047a3d5a3e1c7c301b6033c7fa8e630822210c7ee406183fa220c06d80cf01aa221c4448e531c1201847b14889819e104c20788431c95221e0fd8003082638ba441c1fb03fa1ed42df865f0b46005c82e86f7030921fe1a381d690fb3fcc80684131cc1098e0fe81fb000621f412b8dd91c0a098c6f6487d9fde3d741318e5090e70d2c305486f818624b2436c307196921a619385070e5921869048cc71fda0ee46dd485591ea4ad44b348438b460e522dfc5bf1e8e3bec11d8d98902707f40fd8f791e6a08ec6e9480184723dca3ffcf9d1e8e08f477d47c7922a238405189528bcf259c4a985e706d91f1604c875b125a24544b7895304a60d0c31090cd23391f0e0fe81fb1ef63cdc11d8dd48f830d0c8ce862122951ef60018de907c23cd23dcc1fd03f6195c32987b59c8e333477582431e5d199e3da89668043005c01086668f6f146c8a78b748863156c2188e328f6b25d43a4896e890b240402484848f3b14dc02990168f1f44b46c74785a2c2473c39e47818eba38523bfc64503e11dee29180fb08c91de629a86970eb648bc31486250e521be418d8603110600d227ac525079213d23bbc62123a51cce1a592e285cf07740ed84f705cd1bfe006800902c11bce3a489f88dbf272c53081e514251b2631f90d488fb1d5426f8c39060a1b1431e863f031a1bf2155c74f08fa1a5c15546b7886a1a22154c4bf05511a8e1d888128d270bdc93744898bb221fa23cc75108f10b6e24482da87bb00341ee45a1860616821f9c5551c790b2e3ab82ca81230fcc048402980523142110c3411d6907d60fa82208d230d54676468d9de229f2238c1bf08e119e62a690be8ce306d48a0466586b2425a32dc561258119564c592c88ca30bcc79f41838eaa060a325c34b2231188e14182548c171d3c88c46098d2e47d22ffc7510e550fe688283f913c917d664b8901171917be8bc8ce08bd333848bc850a824b003c01081248303176c2854125824a06022f3c4c912b1178e329865d233d13a627489348bb706ac03d414f860a053a2ebc7490ef917463aa832c85b307f4100830505b1170e3ac832c8b83485436945b78e02192439e45b3913630022d8c26f2275160e0de85828b5b151c39b45998ea623a22c1c70f06c240e20e8c53d03a115d631d80c3202913f6129909a892f49fc14bc8ab0895061e3ce90f6830307f40fd8187052e06040d786eb0b59060603d84fd117e125c375818089fb13f40fe81fb1ad61bac0c088ca852f061c49a807b0dde1bb414b850f88b2232a27ec90f03d6230214bc1fd03f60a5c46d8f2511da160c95f429781f613f20c3c07b030e166449a8297119613f627e850ba57e259a27ec4fd1216142c25e84bf034e05244af450b83fa07ec2858d4f1aa2356c11e850e8a1707f40fd85751cd239c4121850a8aeb08ec124857489fb168c2cd800f002e449427e81a70292413c4cb84c11d1e27246ad44fd8b52168c00b86e70dea4bb426c832d132e190449984fd13450a5e4b388cb035e069426c81fd03f64afc4af814712860a5c2d6cd6b12150a5e0fd86e30de225d43598e771d120a5c7574599926a03ec4704583897a12fc0d3814911d511664b381eb11c1061e2d6807b03fa07ec49a818705f6116473d8e691aa209240c485759d021bdc73f44598b36003c0fd85751a9e354c11e8d5d0dee44946ad8d5508b235822bac1890476090c7358e710a171bdc7394187921e07ac46d4181830e06040c4818b1aa5061e0c38d9302fe356a0c3c18702fa3a120bac1750a1605c40be8e668a1705d46ad81691acd05d60c0818902ea353208ec62114bd01ee03d896f126a0474298850b22f2168c2cd800f002e00842d5876122da446c26d904f12be1a9c0918959071a03dc3418e9e823b142c8bc807b0b46166c0078017004216ac08e893512de45b421b84db09aa1a9c892904f0b0603cc2ba89588b07166c007912511ce03dc2bac6831d3e3a541cd8ea68a1745e446545058a5a3c0a226c6b308fd01ee2d1859b001e005c01085ab0eba45b427084db09aa1134892904f0a0a01ec46b88c7001e0084091852f0e1a49e445f80fb071a2fbc745857506ee15f446885030c5a4b1a03dd16d09c2136c26a8505002e168c827859b001e44942d58021089a048c297870d0b3201ec93c85ad0a16160c5f785748b33166c00791250042048c93c85990b5b03d407b88dc8b33005c2d1904f001e16640448d568aeb16a400e85748b33005c0078599011235522ccc0170b46413c00783770b3210cc044850a8b330e344be45758aea460a2c1c3ad07423a440c386f71d05143e37b8d5c8a17142c2878e9707663a2a287c3a1074e3a32285cd571aaa0e6c6ac4505a2da136c2d5802109aa1134270875d0a5e1c3428288fd037a156c28985a9003a102c1ea4505931a24e446a80170b46413c00780210246074c096815d24f2239c079838d1cc913fe0da8553095913f61c6863b1d3913a617a8942895b0f2484744a5896212cc354812922dd125e0fe81fb1ad6236a247c55d24d912260dd870d069640e223fc26f24e911f636086bb00d648ba23cc62508f21cb427b8503208e0c7430a447986320c9482384fb0c2905ee0bd907a88ef240c97b877f1116366a119cb8d0466325a236c7050a42201a22fc3e709e2))) (q (q (ReplayFast.packedGroup 6 0x10e007804282f7003c0bd427d801e09f2131c00f058d082600783de8157003c0554011801e0042100c00f0ce907f600782088363003c0d84191801e06420c6c00f031907ee0078c0482ab003c0aa4063801e018a0c1c00f030505de007817682e7003c0b9413b801e04ea06bc00f01ad034600780d0814f003c053408b801e022a035c00f00d50196007806480af003c02b4053801e014a028c00f00a100fe007803e8303003c42b4039801e00e201ac00f006900960078024824b0d7c118407b840a10b4001405f8392072c18c84f703bd015629c926a80430d64810401d8ab6005e2978437219d003e48589150b4607f4007801703f6017c01086570cb2194c32382ff00aa0074067807b0cce417404492190062221c44184111f2101ee00e80d5207e033c02f802100aa196432b820103f6143c90c886d0062081449a401d80be008402a86570c8e0bfc32985a303fa16ac0fd87b91ad60074333903f0a1e0b64183812522321a5c26f83190b821be202ac6590cae16a42cd840b0ab615f42978630803b008432c865700be003c00e80550816156c2be8531016d01560fd80210ca607f46b587b900be195c32382ff0cb2168c0078017003a199c31680b723ea0d2c85c80548043017c010807b13ca033c19080cb8cba491a03dc18100f600842d485a303fa19040658f748303008406d865f0641032e03d80210b4607f400b8f5d081e41747a9407b80be00842d485a3002e032c05c850501b62794320807b1fde106c82e8fc880f7008406580b90a0a036c2d485a300be279432080d509d2104c11c823d1c1e3e7c803865d10fa15c403d919f0bb6098c47680a31301032e02f80210b52168c0fd80cb0302036c06780d51ca238a44f2903f040a08e411e86411c7e396432e887d0bb615c422c84dd11b1060601083210cba197c8cf88130bb6135c287857112660b6410d894c819700840fe81fb01963b9c190865d0cbe192440982ff00f5032e01085a90b4607ec06d80cf1c52279411c823d0c8238fc72c865d10fa01ee33386f70afd017e01085a3002e07ec00e80cb00be060403d80db0a16160c7288e29047a396432e864910fa39742db840f209e39222c1c86f11e9142e0c088f5002e0074065802103fa21bc71a407b83020084190865f00f5141601083210c92197c26b84e90476352c2098dcc89d307ec71484131e610c860fe81fb06f501ee0c088f5002e0074065802103f601ec4378e2880f700840c084d700f621540fd81fd1dce0814190865d102615c426ec307127d135e0fe81fb1eba000c11d8db880f7005c00e80cb01ba17bc05984d70e8e01ec2bf44d780421f14409418180be005c00e80cb0b52166c32c86310302037405985e8830323d402f85e90b3616a431881d7068e196432b8017003a032c0fd892d126a030c1028e2f000600c42b884d712cd017e02f818086f747cc190c3211eda08ec6e24321849208f46c342638ca6197429c86ed0e49017e1a591f50b4607f4007801703f640fc8ed80d501b2178c85c8d6b00ab1bbc02f402180421d6c0108617233e01549178225024b04944ac40558042176c01080d5207e033c06d861703fa07ec496891512ce015419089530f8e10ac00182630c9237f2190d03f0a723124823831903c2142a02ac967122a24b406a80cf01b6193421682628043185c010864d0cc224b448a858300aa033c06a8263064210b44b343218806166c00780170a0a428426e808880ab245449682530cba19843a38017003a0c84624840301ba02e406580550eb225d41ac844b0c76407202ac1fb03fa35ac48a896706f6075c5ed8319068e077c49a8055040a3c942b6800286f724544b783430e0a24b412988e10a1e06cc350894306a2086c13287dd0ed209bc1838934864324b4330864d0b4607f400b80cd01661d84287850b2432486c4f2904f128625d410d863b11023d52030c21b23a1017e82e847680430c84030861700420dec33384e900be160e48a896f0c42254a02fc59b001e10d4344805f17b513a60fe81fb0a16143c1b085610de231dc6b5437b8c2e01ec48a896f0c42254c20585ee80f710dc2d485a30a6244d43208663001e005c00e807b0dd61bdc1164021a2aa0c8403081fd03f60084274865f086a3c942b7837a80430184333832103fa07ec17f8583220e19240108d6b1e4a0c1c0c9856f069a2f6c1bd44e980c20c8400b801d019623d406e850b01660dec2b8856f10de39321bdc99f0f862492190c00f002e02248bc8017001e02242d180610b6e413c2c585bb01aa033c06d859b03fa16ac0fd866713ca179c26f81a32272449443b850b2386072c0e483210d4e13dc18c838d22661cb427486491d0e38c47be8f8f1bde0dec7c345e780c2033c33389e5002e003c04480d501b6185c2cd850b23da449420185e68f8718844c045b78b52168c0078017108619042ae86c320ba022426c8f21204e16da2c5c0cf01b601842d485a3002e07ec01887c3108619044f284d720ba07ec06d8003019e38842b8858a89af003c00b857f09ae0222421c00f002e020c04491790ccd1f0e06d80cf03f6000c44b80cf0c92036c0fd800308220e94713406183fa07ec03087c30c9e19243da80cf1086000c717888908223c52444c5a3002e4172421c1fb03fa1ed406788431106221c2088f63047a) (ReplayFast.packedGroup 6 0x20444a4459b86ca20444c444eba3ae03fc077922705b60d941b5836713222414231804310ae20cc4d2894f107e1534359849889cb0b6c32589910a3e260a036c2db00da145427284eb256240b42cd89a080db0b6c1b2836b06ce21dc077810b01fe01b448389a113261f1c42b846313ca254441989a7107e1acc957406d90ee03fc08580ef06ca0dac382806d08c620cc41c883f103e179c2f7c0990bdd179e16d896901fe042c1b382a9025223dc173c7c705cd01b616d899111fe1f1c42b89e51296179c4ca86b300d921de4ad82db10ee25a243ec4612146266a43bc9710a860dac1b3886f238621dc420849b0252017c47b487786ca0dac41a84610d0624da437c099015e02a447b8063220e2554436c91706ca0da431083ed103e2284727897689d31f14033886f09d2192e28b851912f513a603387c50c96059c274883312e20d941b591d701de118c2dd44e990de192c2a781b506d60d9c1b4883f1016126c43684e912a921b681f897089d313a48eb897089d3026407784d710da487421584e9132521b61b2836710d921be325854f036a0b6c1b2836b06ce0da44d08991130640fc8eb921d0a3e135c0778463106620fc405849b10db328c0ea807317a1192e2a781b506d60da4382864b205a470c28a809910bb202c40c85ef86ca0da448b85ef12a9192e2a7864a8b370b6c4c8859b12811f1603382db0a7619cc059902d207e2f6c05a80ff0b321f1448289a10a9626444a081b50b351f163e288f68b33073c18c87c703b60bf40a2859900c51f1e06487c690af486c0b887c7818e00923e2c54312e2192e0da895b0b3624da259c5210965166e382836506d60da429086830b35019e03388cc8b4705c41ae853703b607840a88503041213742d5417181924842033c06711c501b62a1836b06ce4abc3c3876f061e477a033c17d0a86168c036812d025e04a44ad88f7128a441c1ae897703b6192c03389710192031c285891700a6255443683ee80cf0d2c8eb817700e6019c0b8464b8c961d244b8417182e20d941b38d9b08ea36aa2f3c9930e9226522d1c5e702fa238c0f4836706d6150c24d88450ee2210440d85a28c971d1c32545a38e8e15ac2b888f70b4625c43a48977172e21f22d1c36506d240fc3e385a28bcf01b40be88e303d20d9c1b5854309361dbc42e88411136206c1b283690bce40fc04c85a30a32215c1f645e78bce23da2f7c62107d9179e2a1895b12e2262c28d89370ae6245c19f8427233a1c744aa861703ae02cc2858319189207822d5c0530f11166628184dc8a1703243e244b984a6142a036c06d02fb0b6c4b4406d8b56113c24582db06ca12e403684e3195901b62d584b9089e122c16d836709c633440368b9b0a2e0d941b5836702e205f42f382a88973145c2a6870706ca0dac2cc406d80da4b9c25c45998b3217bc41988768a1f0c0c28748578c2e47c448b862112e116ae2d588f710de215c4bb487d93ca02e41b383690a861092437c2db10de1d544d2486f90de25da43bc16908c521be28b85430e8e0d941b58367220e04a415488410ede20d442e84630ae603bc471886d88562f6c4aa485785fe18cc19686a906d60d9c1b4854b093221143b88855912a10923a9c21b01f9010e883903f23ae010c4f245ab85b607a44b444e986ca0dac1b4885488fb094c8df42db90ae47fc4b082db11c606cc437852301ea0d94260836b08c620cc1b4847d12e21c142a5880a88fb47fc4b082db11c606cc437852301ea0d94260836b08c620cc2cc897702ce113c8ec891f0ea60b2c0d584e90866251449b812108fa0bdc741459986d60da4383854d10150b6e43791ff12c213041b2836b038616ac16d8841106a118c28f852109cf168c4b842dba3fe258416d89770a9a21bc260836b06ce139c24d88f7025204bc2ad886c85b716ac43791ff12c213041b2836b06ce166447b8361220e0b6c09489710a42118c419883f0a96126a2d5c53110de03bc07b8b89126d166643791ff12c213042a785ab09ce25c442088350b311e1e1b583670f0d21be8c2895a90db380c4a24857a2f2233242ac51f10870f9c431846287a30f4401a481386ca0da4292917123391f1e04c83e68bdf0dac1b385ee8cb72794756865a8f8b031c0298bda8f871dbc24c45bd89b616f23dcc0472049199e383836b06d2199a259c36506d62dd434190a4857f437c25986c7057d1e7635484988f0f14143c3477986321cb2378c7610b811a9e3b084370b8119d613d8cdc8ccf112c2a8911e8bdf1414420849a8bd320cc23045e79082176e41a8462886314b421845c18ab614c42be45bb919a256c8cd88e28b6f421c1f345ab8a9e06d41b58369098611b442084e68b5303d4231459986ca0dac0e185990cf6118428f85a392aa476c471459ba23a212a273c36b06ce04b424d446788ce139c235458b86921a6464845839f3a372c11f8f728743160c7e083a11fad160e1dc83ad1f59143e13d8bd28a170d448d7450586d20dac40344e98ea614bc37786e70e520c6476d44dd8412378404b44d781fe082223ec52f07ee49a41c043f787ee35ca073c1bb01ce144a22ccf6b05a23b6220dc41b1b2608ec779441b847208fc6b8440b9dc6091479e43f98eae3b321efc5c90c1a00d2007c00f0f390c8600787788557003c15542d9801e11f2163c00f07f1)) (q (ReplayFast.packedGroup 6 0x17be30987bf113911fe1a8847e8bcf18cc286458d8e922d6a2c3d0e116f9141605c921289cf18ec215913e890b494c38f44258c2e0adc101825e86d7083c862848486d3082494943678a6602ac1bf904a86cb17e42f3420d841a30ea046c74f011905f610d8f5082a7180c0354001800205f40a9851d03660d944bb8667125d0d96000817d03ce23dc0be85450002079c0a9851d03660dac1b3836913ca02e43aa82ff065a18cc36084250ee220c42c385e719d100e629a80390e49054e3a3800102fa14740d9836506d60da42b785710ad214144bb87070e92202c40c883312e2054c18c91190e56256c4aa84e7038a0f9a0a9c00102fa07ac46681e70a0a25dc47b836b06d2488c41387070ad215c42b7851d036648544b087870e62054a282c00102fa079c47b874719f205f42b485048b0f346447b45058e5e1d1c000817d0a3a06cc1b383691a320cb417f81830d8218cc11b86050bce161c282882710a9161e1b2858d0b0e0d9c382874d117221c46518cd90ba61804631823d1879179e827839900e605aa2ddc6fb0c0a188c01a458f831a1bec30292510069159e36291330a02159c0b190d50c7e18f403592690069159e141924289d313647b082250d320c1c03586c70df90236386901f044a0d2434c84f909ee18a4312808d02e60c8c12a873d0c7e01aa272c3210c52189423cc6c70d7a00d2194c63d08f10b6e18281e384f60d1c8f1400185b600044b4417982aa076a08fc55f01a2078a00cc9011ad50006471801912e205e4000811f02ce000426485ba82f3006430489708033000400c8178823f047c46640198652146c382800106d60da42b3801909ca226440581b50b1e13a426485ee8b1f146c1b4836b0e0a00042b3832909ca226440581b50032113c2f344e58ade146c27281cd06721c6c33d8c2d0b1d179e33985e689cb006427245ef89d623fa274c98911f625ec60b84bf12fd00662b6856f0ace146c382836506d60da400c864b09d2202c40c83e70132470c2f78b75122513a62b7856d003206d4274891d125623bc25f8c1712450b1e1b082c68c97146c00c870506ca0dac1b488991142202c40f83e7013224ac32587551991192e8e181b50bde23bc25f8361242a24f43aa81830d06173c69c45efa3da2472272c4e512ee305c2f7854911ed17be60b855d0a361c141b2836b06d2256c4aa88f70a763b7c0da8917126e202c36183430d0620cc44c84690e3603bc3a392ad20250ca600083290b1d13a60e691ed09d223ba2f3c97b11f616660e691ed09d30c6c18c80af015213a22c7c4c512c113ae5ed80b30a7602d407f859889cb258425f895a86530ca43a485470a361c141b5836909ca07346168319067219ec90a871b1132202c0da88f689cb0004264895a8967043482291c30412053404281a6865300040bcc4cf1199047e265895a80cf157c2208537037607740f082fd01a20ca40bc405f84a6008200cc6211025000603388e3000205f400c89610b1e12cc02f88c309662f6c02f88d30e92047a02fcbdb0a361d242a3870706d60da402f88f7036a202c44c84e506721c7448b862112a9139602f88f70a360da41b585470e0e06d4405881917b617bc0e4405f8292485490c805f06460c642f344b38e92151c38380ef0dd2012c3d7895b096613942758833061e06d445387370f8a043407f864b11e11f1631d88c48f5f043c46646e981de1ba44ad8b8111990b262af87c703ba0b2417e46e98a36139441a885b0d6b10b42b9464b8f8e48622c7c74903d22584397864b096623dc49b855f068e044c0eb89550d6a073c0e484fb022e163a35ac51b013221b2325c95b0e0e146c0f4816712c2151c1b58369131623dc49b9221067e2514497891706aa0bdc13782530f1a13441848c8a8bff217c2b94019803225c2273c36506d6145c231401982fa238c273895508560064304895a89cf0f5c273459b8292485490c83230632166c02f85e7a02602bc27c80ed0f8d166e08580ff0f8d163e3e382e703c20344192809689d70dac1b4852120d613961b2836b0a42118a1f6d19f0dd21cca164c0a901a10006471806705b600044bb897112d2258428d870506d60d9c1b486c30eaa020c196892f0c6623dc2a280c3036a374421242638eaa47ba114c6c30ba1054e1b383690a8a1072089c44902a604143d740018eb60fb48cf80010c5a2622000c3ed0002345c4bf400186964464474919f0a7a00042ff921c803314641b2836900324a141f3401986ca0dac40e88370031000634585c90b1e0d94000858d06ce1b0c04182630226190c7d58fa51e923e9c35a851111223df478c82c9048208a21f6c3d705b60d941b5836923e218248fa808b0eb6185c272867b07da118441c881f07ca10ac4cc814b13490fb64c78995029718fc041406d8a8a107a033c8e30f8a019c16d806d233607348f6831b063202bc05484e902960fb44c3851913410fb616d851b0a4a260a0a5c09905b60d941b58369029626844c18905124e1c140da854f0c42202c40c83ec829702641b583690a8613ac0da89710e0a21720a0c14102960822275c86f120d13a661987c700c6076a036c0670f8a13a403684e509d6256c8eb903f01de02641b2836b06ce118c4198839107e207c957859b102223ea2cdd1d701fe40fc04c922706ca010c42b859b0d66) (q (ReplayFast.packedGroup 6 0x40738d1901be4ae402492211a32044c436854702ae2c3408c8ad483172c1c0c48afa82af0f242af863b201e055c05c80af0152062a0c4c4cb0f6d055e2a3855f079218ec807844b017222c40f081dd012e20ec18c80d10ae6072401e818901ba193c6ea404980024ae407380df022648843a48b0d0c7621b42a3855f009202bc05480d115da077405c822280931d249108b0d0c7621b42a380490172088c576404981fa48842af81e103ba025c18c815701a20724024803d01ba197c562830904f308bc6b5422384a64452089cb0f16c215140898aef0233133c1f7411381fa488459c835116c2157c2b788c1067e044c05780a901a22bbc0ee81df04a6032418c813102ee2d52089c11316aa14dc3c482fd0232041c3e34113867e0d44098825315dd03f62af811301fa02bc05487c7031703440ee41318e0a1a0c17b826f01ee20b207ec55f0226045c17380d10f8e025a06fd22113e2277c4f389f913f60d442a287490c76037c39b40e78aca1eec11485650f7648842af80012572122c07381eb149228fc51188df1466291c1e485450e0e0d6431d87490e6e403c45588ad115e22c405c889b0ff21dc441d81dd083a15cc094838b097a062c2658a41088212c425286a906160c4c13b827501fa1c74403843f0446186430e86e881cf27c44ef89f913f61d2422580df915602f644d808fa33a2762000c60b01ce1d6c77291d701de40fc04c834b0a7a483c386919f11d2448488c8617011e19ec93c92d511a2037c1a7813103d229cc5408a8b14ce29d454183c916fa18ec129833b0996206440e88230796229c41288370fb21ce4466841d08ca11ac12f866b0bca02f406080008263483c4f889df137227ec5be83c90186430a073c70d0abe04c429e903f244e237405482c901a2039c224809107da1ccc36a84b4826348842af81bd0c161c3422881eb149228fc51183c90a8a21b431d851902621d1c22584e7115e22c405c87711076078420e857306320e2c25e84cb1482110429a908b0962144c915860d08f104c651f82791482132c09842798abe0cd2098c5191446292431d922110da1c1c5198a410c2228bc09082f701ee286c13785190a8a0f242af8253067620b433d86850cfe204430b862904f219140988bf5013220344118b7c84f33024752878d07ee115474941318c2e094c87e864502622fd46ee8e7d101a1e34050809d04f210f40fa481188fa1c9c05c92628c23089430b8a1b04a6284c10d837708af099c8b5880f0fc51146910855f0c1627c44ef89e713f626ac28c83510792151422b844b09ce22ac45880b91036488c41d81e10ae60c643ad89f1135644644f984511022028c4ec44578c761c1c4d5855f0e8e115c19ad119088214d4352869709a20c6419a81de88af27c491089e713e6115c04c89d906a2094c1a0818713c6089430b8b7d10461f648f54187868206cc137818688af27644f981b30a8a27c41e483510a32094c1a080a30c220ddc40888191046202c401879f04de071c4f18457044a1a643228e128c2327cc4f88377102237d440c8d731006089413789e28c171c343a7855d01063464772853d207e475c91384a30c22182a472c9eb0895238e4f889df137223863e289fa822f0d1c08b81c891bb157c386919f0a7a40fc913809101ce0b2210ac1e91501025e0f08325012e0bf20e8cf610d3a00d2022c215009201140e848db918e435a08fd1cb023d23660a78d22896f15741c8878485bb43ec16f82dd096d047e6bf8fd9023d235e31e803491ab14d428948cd8a8a454a400c4f721fd1b462ae86d0823f35fc66b811e8fff473c11791010df5106e001841b1b2208ec79d441b848a3602205c8cd0836102a3b3c7ff100209041238eea8b07160c3b38d9904863d1a469c0030473234c12382391eb5234e7c9823d1e7520064008f2e90f321e425848d1837e418a467c51b0a3228022f6c66f0bd9233620d8d82919713e443b90530961231e19f833d148d231613780f324f5230e5a58749169923065938749164922fe1e083b51b3922e60a583290069225e5988377165d225634e86050e05224e22084b100ee43e2448c545079210ac20f488b8a361474523433389a211042ae86c3091e1d5419990310961222628e85171481221e25a84b1029a0e1a441c66116010afe0a4855f057d220635490de8c2306fc8b440418082012c0d340958c2202541ea4675860619d2438c871170121de27c90648c2b185401a4871a2c630b23b3c7670b051b8636a86e105710ac637c82b10e0121be90686a3194a3e8a436c35925fd0e861d08cfa812f13ec04b485f888e095200dc01b089242d2091c00b02460742426c14d1099215628b885490bb2d2c5a28b751639215628c8b6685a7086c169485395161d24544484f885e4232426c1430049204e26589ea8f8b0d5c06184e68f5f0d6427345b185ee16c22ffc5ff16f9128600a80090245039600d80e509411e1e42d881b0047008c5be460b869645dc30581228bf717ec369476d9a0a22b21f3c37707cd1dae088832a8ecf092c8da47118e2241d235cc6b910a6199a01dc44b14b50006000803a83eb00040fa40078002001a3b1c0010ed91bf600087628dd3000442746c7800244422c8c0010b21199e000884c8c9700043b5462380021d9a300c5210d0649f22fcc3c70809) (ReplayFast.packedGroup 6 0x5c41e4842b02aa2d8404b867b133642b444f8099106e45940e44097868e485c1ee822d04121f1c0e784f7012d137609786b319e5047608e818b0376008c28c800109ba1c341a5808b23e247d430491d7207e0c2c2ce86170cf64b34077809901ca0d3c36a85a316b623745aa46d58a322c8458f84b123f5168e38385190b462df440c881d0fea20dc19a88d08b472ba45998b4f16120cec17b88cc89bb230490f861d0446137459c812f16c218842b28b0f045613ce129826f0676081416992ab0fed13762638749166e04bc19a86b30fee1fec423849d09e6123c586411d8316238c08e8177811616741a5870d06ba06ec8eb80e50615047601188c10046062c471861d00021b54029811902ee04745b041778316238c011842b0792187400086d5098e487c0aac5650e922c34029817106ba0d64129863b237e02e40ed81e102a213dc281820909ba00940e5803d01ba193c271802c80a705c42d180c702ee16ac029831b015e08240aa915e8dab0d740dd86d50445238e0c5802311c632fc0f4885291c7062c0118519000207a44298a8514ea47c48fa8609207e185c33d8a830132237694184b1896220e2468d28316612336137882d84a620b20c5c0230e8e000490f88c5119a234435285e703d629245208a3314461acc0978cf30ede22b40c548d1919a131c00080231dca231490f81eb1492286c51788d114661acc09783350fee1fec423849d09e6123c51148d182e207ac5178a1b1492131c509820511a2048452080f711b9237e938866291bb159482f84e3071a3a62468c5710e8e49943148625236e417c06b8003071a3c4c32287311e1d233600081eb148523160f585f68bff081417d8e6a8bcf0d2434c8225060609ec84f458d8d064a0a111c58d16b1062e31d928882d7033481f4049945a285a011c0230a3200040f580490446062c0218a430a86131c0b585728447008c02489e50002088c2ff84c70a8602e428c85e68bff15841b08ef113ca14642b28ae916b2031c310919d11420f242158b03103e0fac0f980990b55088e0f58a431436291c2638b0280930124772903f013200040f48a85098e150c0118751233e185c11185190bfd012600081e9150a131c2a18223009105ae42c8825107e150c3a88329065a0bfc35485f30c6610f405c816b025233cc52086470071224e9778a468bcf10ac2b98859104a179c21e42d386a20b4a42ac7552265143e34c850e85a70be416948139a8e2162011c00110aa224c40984c7243e1464215857310b6206c462903f0132008a462cb6116062bba409c00110aa224c46284c7243e234446691f5197e47c4304903f23ae0acc25083090cb20354117842b1026106c55248d183760d7436a88cd90262c345818ad4918b00040f488551126487c54581e9098e204c53948b98c8e19348cf4893a43e2d6c58485651026112c0f988ab0c12226c96148558002487c0f58a491486131c51188138a32204621588e48f1710ac35983828e671df42258a208dab1c341a5808b0616475c2ce80e48d0b48bc190867f8c52189406b466b8e020bac84282e88c3b2bbc3a48aec8c331bcc4fd4611888e490a306c80f0fe1182e1bb916a8bef291c3a48a488bcb28648ce8a3a80930124544458781ee081473c45818c42161a226c44d1131159e1a8821b255113d6061802089d3448c5be44e781721eba272c4c90f6d132e31d91be80c3018444c44bba33a188405185868963207c5be44a7894e44aa252c2f90ea5123e1ac87072535115655d842088a321543048b6e83eb07d4133444d904a10f2224c5f717c90da60068368887f1c1427a42dd85ba334a21ec42b11990fde3a888b887db0cf446243cb8eb613a21cec4c31c2d0cd61aa833482971d540a5438f8ea2159a15ec5cf05790e1e2a8839c870712fc1c74335825e1132185c6091b65000621680008593099c20982648447055c0f4842b1501015e1a480570e51062e0ab804303d6056e2158a3e82af10ac4f8411996aa1d245a9411382521682073cb37233a2b7a06fc755072103463ea91ea817b146428b89fc806f2c343a48b0e80671344272922e801f03440ef40018002003c01981e914e62a045448545006e2a2c1ac863b0e921cdc455889b1c9e299a01bc00f0002039c01981e915124ae401b87550aba1b0c0f4839123de0c6405e8a83091e1344449858102b502f60f48a810a8a132c024c3ef14cd00de0f48a730e8e15bc1c891ef14f20d3c1998a83006e29d419f813104a6299a01bc7470296020c31e833315060e4453c855d0d862a045398f6103a200d430286fb0caa4a74530837704363d2c7a786450e2e3d32019d2b913be27e44dc803313f61bcc471403381860d5c4f880330eaa030c0418633119a02f441340338aba1b0c0da870513e20f242a28747010618cc4668333104e20bc4f988070f5610e40ec812909760e1c756837700120e0c3278e40801f039c00092b9244201243a380fd01be08a4007811902ae044a007c7470abe06ec220853709a200dc2898067018e0324019878b001d019e29b855f00ce02bc17e41578a8e03f40ab818b0a8e112c45588b1113620ec727857309962b9a0abc547161a2d4c409844a82332cbc5a58b1d0b622d1206fc22901bd012600092b91a32037c0248b05169a230c2258545116220ec26785728093)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e4316862f0e4a084447f490395d62c8c5618205161627dc17d8253067647c48fa86090c2e19ec5a8825b01ee469247fce6b0dde39c247ed0490b4523ee0618aa691f30e3457a48f781560dfa293ca450daa149c0e341238ea2048a134c35904d123d60618d4491e3094c5318aad11de06d4061833b1e6523be556826f156d23b624788aa91d7101c95148e795d6291436a81b30b1105e61ae817891c745144574407842e46dc20348dd84da02e4799437f880610141bf83d30049218e63f91b1218d01161a5853d234e0112415d2891056168a15fc2bf2431167687b80fb2479109613683110692109439341418a7a0d2c809903f0116050426b85930b3a218a46ac56720364a22402c26f0e0e452440287310ff2455a33cc63b0cf1179e3ad85e691a31d6c33f48cd86ba01c2431c08b060a218a33fc305245e19fc91f43e180060f8477b486381ae4a42423c81f07cd20c61028a62903b0814594450f81de03ec2878b228ff71c1c21d911f25111fde350921b0a8214120d4c4df23da043c0a081a88fa703640014711810a0092370c09923850406080811100491b5657580a3148919f618d82f08ce3152c708447f8ede127a233c86308cd0fe64fb91ff13ee27c41fc89ab0ce227e43828527036627d433e89df08fe27ec2a6916d09b627cc21d83c90c7611b441385a28b870f2436a447f8b86462c8b391070d5214ac25e81290792152c23f89f28cfb27c41fc89ab0ce219f44dc46d59062207c1ff467d93ea45b426d89f3087627e438289f107f226ac29389d90146188421484fe879b229431080a30876153c1a287050a4e06cc889825d0b1219f43e787d30f42202c41b8c7f03b20f342318133026a03e40fc80068ce310dc00b915d23b227642a0855713f627d438381ab09b6278c27989f28c8b3c7c239872487f310dc1fc86f113710fe68c689fb13e219144fc852507f2277a322d18d13f61c1c00e875f002e481c8ae91d711d226e42ab89f3097a03bc33d81b51afa27d223ec63b018611f227ac55509e918366a4919c8c0f152c8f343e78a3e0f2421483e68bc3155412984f58c7613d22d9c2cd07e5168e2a583c9085217822d0c6450e59003e2af800e89e706cc87b843b0c0d12c631d826f217512ae10280b088ff10ec25544718f5610fa082c34717120414228c209039d0fe63b08531223627d41e484290ce10fae2148b8485cf3ec47f083b71b6d08564d589f301f6278a105c6c307f1048e8cf86290a7a0ca41a581bb0e1e0d7c173812282ef1f7c3fc84a4826304c40bb8097004600040fe821503230d1c38783610ac2441c77889e517621bfc113820b0322024c17f86e1175104c604b802307d60b4c021813087d705dc04b870f0046000416983610ac207f488389e51de21bfc0b082c701d60fac29b868d012a0bfc5d48cab21911126097812d14f50fae5a38b4b163a0e745a243dda20e05c44f281510412045e08b87c682ef05dc16942e78ea20ca402b85930c7e05ea0bbd25f012d04763aa811c812f008c0bb81fd012e146c2284177812e07f40bb856b05cd05de04b851b03fa008c0008b6b256207a42b5898b151e2cac02986931679025e0118b4d012e1d1c0fe80230002230c29e834b0e522d1c33d82d32242182458e8b4502ee4a0c59783350ffa20f204bc023169a025c0fe82e7997e00040118b4705a605dc597869316390a860118a80812f008c5a681fd004600042a382e703d2262c5a38b4b15022d145728343012e4564597409784f60c0c1508171115616cc04b42e7804600045a382d3163a1a4c5978b4b073a014c5a242d380460852150c44b160907f6011813183d628fa074c43b0962119202dd0d5156611242d0402380461d1c000805b0e1e07f40de856105fe0cb431986a901d2010c0f585690ade27948838a4301720254094843d10521dbc198849d148210e446a40e980b607f40118747065a1aa417f86330ac20d840de870f0a3200040f5856f13ca441c77880b9012a04a467c86770d1a2ec437f80e9054214dc049820b066e0ce4098843d10521fe43b78331160e2cc423f8b1e8543288c519843d10521fe42528a1282632c245748b5916422ccc5a7835104a604c20fec0010046016c77281fd0316131c3a3856503d2262c541811d02be0554116c98b0caa138c1bb8ec483fb016c77280230e8e1464000818b03fa05540f4857114ea29e417b826f054208b453942a1a33e23a48eb903f14ce185c33d80ef01320cec1e482a10c1a0faa116c1e9151207a4533862109e629820fec18b03d229d41af81bb0e1e1d1c0fe81e914e60f242b88543151230e419f863314ce18841298a61040a096c3e788250bc107f6194834b233e18a4091c17b0c7e11c40fe806b0e22387c09181fe831707a45424155825e04b453c411d84f60d7c3628c39060618f431f858f09c619aa02dc0010046062c08e8cbf02aa08b458780010046062c471811d197e088c0aa822d167218745b086210e0a262c08c84c7243e159402d809905a5016e4c58347022e072408282e70f8e016c89780dd0cbe195427192d885a710ac1e4812f087614642b28b7d211e206418987f505a608aa116c223131604643a48b37025e1acc198876f115a4a2431d8b0c82ab008c0c588e3023a32fc4c581190002088c263861d068e487c28c827b0606) (ReplayFast.packedGroup 6 0x193c06980db02ca085c108820f0b26002482e8c3924662eaa0e0c3ad1ddd059661c808324661cec6b590fb239e2eac3ff8700818b059402c8125018a033c11087550cc618cc31f89a903822b445518aad1592298c5538705067e18840da92c511f6094c7998e3f051638a20e0cb23038248cc1c8894715d507064698e3108f608141ca8f22818b016409287550cc60374433890680b30164062864f1871065e5858b5d04a61f020b2c20f1e3a058e00580090381031602c835f060a1d543628c3907f20e440b180c513521b740e581cf142219f2062c0dd10ce1b740e581cf06360bc41b8805080b30c240b286490c7e193c02c80851e3a033c0d1819720ba19bc2e38a6f106229da02cc22101ba0164107809580162ef202cc0950c7e1d54387805909b247bc361855d06660c6419386f9018a3ab423b40c5857a03140e4853e80b33ddc02c841508df2ca4214868a882b2d242378415158511be5378ae315ea23e409b84291d951056102842900050596092875506120bcc1108083033a109c32f80d301b61a2c2378203041e379c006800902ca069c26f86e7082a1cfc46d8a0f248204e41a78779105a43a45a8477994ba1c145158a3914ae094c1378683238911be041873b08de43ec118822f0f0a34042c9800909ee0c641c281cf248204e41028779105b18845ae47799e0a3cac1cf8f0c8e772b445518ac914c62adc56786150c4223ec09b90191c311a2e5948afd14ee2c6c6c68b2c8c2b2b445518ac914c62b3c31088fb220511be2379241027208145ae862123e511be04191ed082a3c94237820523e618543108b6309822da230aca99162a1d140618e1a88df2bd42608af2833b1d5433186ed0dca180c302873f0e7a0c8c19285010a06095430a4125844211bc91b86470cae04940ce816718720c22092c12505be1cfa0cec3f90cae194c32c8647236e11bc345819d0e76072c0e484f70ef11a2e11086470cae0fe4041846f060a194c32c923701ba20b434584158dce068420a873e905b46dc39dc5b5248204e421480031bfa08140518a308d173ddc3078df1034d19be43580028c1f439c23b45ed85f62c8a237c221246e191c3298657236e11bc61c8083238208c40af89c11d763ac475e823d158511ee53780c315b111be11091b70ca6196491b846f05b208c48f6847b0b6911be23782210c8e48dc61c82310c1e0c6411081c90a7e17b2307c221246e191c61c82310cae11bc39684f70bdb08848db86530cb2072c345847b91a610a409c446f8442195c32388690ca648dc38785ed021e0d3416c84df0e021c0c3378fc308f6063423783df0c1e144c39d83368bdb46dc1109237105a1cfc48485c90db217b2484cc390e0608c40cf89079ad62b0a416d1b7246e0d3c1af8125246620b438185c90bd920b607784bd033e35ac5688aa3155a2b245538acd11de1c1434183430a4a20b2345cad115462ab45648a15114a2b322d9d1cb21b6037222bc4b121c64a220eec0cd13c906c690c90450f8d03b603184f909ee077c0ee832301921f1c0d880ec84430884657845689bb0d6c38382530c76030c3b485b304d5115e5758b490d161d6c11083492232115c5a880a306821d6c11091210a2a089430b80f5038e1e6c3ea91eb161512c62a684dc88af12c448483550eb608848908515044a185c1a49119197e295c5158253180e0ddc483863b08ad242611085e716691a2e258875b04420d2488c85e707f20f2c59a83550aa21a2c5b18b6922522c42345cb57161619e631d882a896308840468b5e81c3038475c422195d608845914335a036159a110c75b066a0cec110919b00660aac33f8b5f1616094c5228b57166a06cc33c43ed8676094c33c42218eb60cd411083ed0e5605cc18d8319242a143c9198b3516162d7c56184b116ad143e182807084430cec3ad868b0e0e0fb429c91db0c5a283c392867b044221b49198b3516162b0c1378253040a4712110c3ed0a721d6c31687250cf61cac18c831b23b6283c21a868b0e0e0cec19a924b16a22a1c5228b0b15862d5c287852306b615541298205087624241108099080a0f1c72f826892130a9448187e887db0cec4858b5116922cd41378909148a2b0c91983ec9213242459a490b86760cd40a08b511692291436a90f70f361f54561820520b22c2a345c90b16be05ce29c875b0c5a1c94345872b063218bc194817320aa00d2485c75b066a2d7c1c78b51150e2d245858b3506ae154c0618909148a43dc3ca87a118fe07645ab812909b21b0c8f7814b10ee0c8c18c8479208d24268f891d7207e185c077809904c22b0a482c2172549040e140810322bd240e3ed826891ff3c746ff43ed840a16720c0cc49080606043a0433595d62c8c48188ff067624244fb8b35148a03cc1f68b5100660aac9828b5716be2d2419a8d270a4d0fb63ad81b304de0bdc19d890b16be1c1c1aa8b0b04a6200c0c387e9169224141f6490b8eb608a4196910716162d5c354812906a2152c8b98cf280731d44194832d05fe17cc01c490992061eea23cc6250c5201ac23c8610920f10a452749058a7218b494548ff95d62c8c4fb8b0b15860cec12982051206291407987bb24420e3c5af870711fe48bc98286171692096c60a852691ff1d6c5ab854b13ee2c8c52280f315d62b0c10282fb02422d440f984f31692)) (q (ReplayFast.packedGroup 6 0x36920b2cb1506b22d043a2880517760f8c62f40c596462bac19d80c516162d7c59a8b4304a6086c63a8804818b0c141fc905d010236bc6e2839f1b4502c61108b4915d620b40b28aeb040a02c406280db033503160b28aeb040a03140678031a44200c2058c205189a0cec5858b5f166a2d0c058419b9aea3cac1bd83ad21f63c32062c20504421d1c0018663018a0dec87d88671e1a1044714416584422bac19d82050c2e48dc0b2830507f22d245858b5d04a6096c3eb87d50ee622844cd868316a2014c52280f30a4d059619d820504622c2c5af8b351686094c10d8c2b10090016561819b212a194c32f8005002608845918aeb040a08ec001816501aa377c1f08b4882cb35b40b2808107660ef487d83f91dda102c26f8742833707040cd423fa09e2eaa0e0c005002608843a3822b16462bac10280790476070478e80cf01b600c40018e1d0d963c8c38090fb094d08ee102833b16922c2c5af8b5d150e2a6c12987070c4206d48dc825b051e1f5463841c18442004c591822b15d608140028125042e08441078593001241745d541259ad63bd46b690fb038101e69198078800b0884092800501b63c741108013164608ac0e5caeb040a000c2148b48800b004c11080050ca6072c092cb23024a2b0a0e5d09505e608841158b2300f20c141fc8aeb16922d741028621010235d2002c00503372b0c0cbc221164604965758205032d00160928219000a0884009822b03962c8c3a386630c662bac5a48b0b16ba0cec1028a9b04a64aa431091cc832f2bac0cb8b488327068419341258336001409282170422083c2c980090326198482e83a08327434c10b88610dea06841b68b48824b2b0c00282211646064c09241cb884e2bac5a48b0b16be2a1c54d8551079211f20cdc2f3000a004c1108079060a0fe4591822b0336080c8628de715d62d245858b5f16ba2a1c19d8a9b04a61c1c31081b5010246e46e782931abd066e110822b06f6064e57580c5905a2d2203ccb2300f208aa058c253100901e6575833b0189001600982210cae196491b800521f6221400480791dfe218203cd1b7044208ac0c98b22800b001411091b70cae191c00980b104560c141fc8b2300f21b2c5758b5f040a02046bb87311af501e611080130cae46dc0588b23000a0c1411592370cb201e41b892e903273bfc2558aea80f308840098657236e02c45918005060a0fe41158aeb150e2d5c1028081025a3592020c31b10f5001611085a5236e48dc32c86570c2e004c1b18309046202c411580050082064c0cd8f2500f2050c14381a11e3e172c1c080dd0f1218c4257834d0e260cda03cc22100f1010611080130cae46dc91b8231016208ac18486590396136479281a100823bfa0e5c2210026195c8db9237046202c4184865900f103165758b0b16be2c8c5438b351536094c0da880481631ed456140798ac6169491b86d3236e185c115800521ce01e426f8d7310de02c494c81ca80f301e437c84770b920f7c1574013802607bc0624059830a01645f28593042107fe0498a9283df033c4f240c58026032c0a285d11106077488380c505ca08840f7823b05c60b942b08361037a1c3c11080191ad608441078de70b2a002c0ff8337069a1e241cc8477175612a491986a109c507be0c28ac2828b191c32b82fe818b004c88385d105c60b94441836103a606f4387872f04420b8437383090eaa08a428686e50d821b6c0b38145209e18f432389e5175a0cdc1a681c3018a11dc10b81ef04772b445518621159107be3da81ef0f6222ec3a587170cde08ec11e82491b1108ee7b7823b1b91031611f80c5159108fe1bd82bd042e06820c2c3eb030a09041258d86830b3db411f8dc480b301640c28245048e37120c2cd9704923e6a02ccef71e56092c6ba40138026016486980d501b203341108755030a194c32486031872020c91982310e76106c87382f1085220740b241858eaa004c02c90d301aa0364066809904420614331863d0c7e0e1436283910b1e1bec48390fb111e00241c486151a8a11ec94c80b0870b18cc8b08d6b15a22a8c5318aa7258a1c1447841858c2e191c91b8c39046235ac5688aa3155a298c55392c511de1c1419f81b5237904968f9820515d5004e02c90d301aa03641108013061230e4324864716ba2d240928003030a188457541859e560efc6ba40138eaa016406a80d9019a0884009819d0c9218fc5a48185070a10a443790e709b2068496f4185875e0c148b090d30d861b6c37390e70e76061433784290d162f04102871715f10ebe1d78385018a1364873846e870b011c1c286130b9e137c37c43af8dce031621480c48027088402c80d901aa1d543238653246e004c5a441a1834222fc17341a1875e0eec1de8da08027020c20a873d0e7e13dc18c8013039a404c1fe81a10c1d004e009904f1e3e11be214886e882b1b9c78f860e87d73e6c6cb82431e810ea66db92bd075236a2193d2f51b690af66df8ff904863d9a145c5ed15850496591928f15d503166dc8fe907823f8a02cc0c50c92425432e865f00b204943018c39010648cc11890e7057a0a2c067803105e2081423742f188f6072c71d42bd9592298c55b8acf11f60f241f5428b88363b9c0b281cb04ae37ac11d8d40839710a457841659ada0e9c77740c580b2049411080c50cc2) (ReplayFast.packedGroup 6 0x14740f589fb0c76112c45588af11621dc441d81f5000227c44fa842b079215cc139d223091a10720fac1eb13f227ec4ec83450a3a112c455889b0e361c74458883b115e1f843cb88b30c760d6438285450366094c406842d0cd2186c12985b90c2e0d1428e85650ae609cc4f981f308ba19d40e389e7013e026c13a81f484e710d44e585330ace279c084817111ed0606114818084e32f6c163804b028a1ada12cc4eb0eaa05cc127c34d0335092e26283ee841b03240638c33014e0d9c3e34181886a0d8428681830eaa497c106863f0c7a181431581dd061206042718702841b10d40c186050d3618ac1be89050ba9018e1b0856100c506461ae827b060201c2080c3dd0321018e4f291071de2031c080806303060c1c106410982a20422124c4bf048b151c121c44b047f22c441d86b4807700ec71b8a4c8477131435a421f8a8e26c407e83471316075c9588b71102228020d3c4d9034d03b681691c3015e02a407641a7836204440d3421d886a46820d3c1b10292021c0d3420f8d661df4871833083ff12fc58141cb9c9e40ec2eb41c18d7e49420d1c69f22fd067629c9120833706f4387836105fe0cb44f281ff220d02c629487050676028c058919d1132228c40187730521065e0328058830b0d5c8a6417b82761bea0b2c26f06a2310a092c27d020602aa058c6210146432c8ce4079886a4a9a018d0af04b500a6869840680272dd434180fb2079004600191b7055900165918013000a10d4110807915d62c2c5af8b5d1586081401480b100620d7406289f7002213dc29981df16a205641ce8b568023001421a807915d62c2c0098b5f04422d745618205005202c401880c513ee004452280f30a520d74129833b089618ec2a888ab00421e5c05c81c71afe078404c850311d500c6014822116ba01e40029233166a09bc0188b510b62465c4fb84eb148900c65858ac3166a086c9198005086a2bac102801316be00a40588905000601e401889f706121a4c76e8b57239e157c22084d10f1e12d2018c21b040a13ac52281b3091e1f2412783bf049900a65758ac3040a004c5af87071616094c1ac833b04422d744b28079037a001421a8165120a000c092835d018a27dc00885ed069a29140d9852901e600a438b861b0c3e0a948e287e90fde09cc13887db0f9a1f5401890590dd2027c04d864b043a0b22014c1b30052096c8dc8e750fae09b40908773066e14cc0e38bc517ed04961ac8ac324662cd4092826f100a1fa414f8717189905960098aeb158608145af8b0b04a60cec03c86170c8e46dc12d87cf024a2d7c910817116ae417c31d838d1e1d04965619233166a086c09240678a16019a008c35d002104961378690802302cc029868917b63124056804b03be00440f040c58d42486c0668c4880f3004c5758b0b16be2a1c129807909e902c63238657236e18ec79b4079950e06d40098b5f0e0e2bac585825306b22b0c102822116ba001421a874700f202c4179828b13ee053c5ab88ff018a241400181250e321c5c17981b50e0e094c1ac833b018618ec13486651e661f743f1828d0fa220d43d4825907e6026409484950926100c0d281ad08ca11d45a841259dce35d487d83a71e190316179833b0c2e194c09d825b23721c043ea828f09be22845ee8b50816308840098a8716be2bac5858ac3040a2d7400280c50e2e094c19d82690fba1f443f580b104b10316129833b150e096c48187ce8063087c13385d9049d004e5918ac30026001411080c515d62c2c5ae8a87040a094c38281b506ae04943aa8005086a24140628a87161600c41af839111fe030c71780cd18921cb432488670f6900c69198030824b0cec30b86470cae18ac31391b902f64972062c435220e07bc2e8814501960b9448287550f690166201907306fa0f42018c005086a241477d8309033a192431f91610f6a0e540d1866e80272b0c3a38005086a004c30b890500620bcc919839115d62c2c92f8855187208145438c490c9223fc06688f48063001421a80130c2e24143a3822115d62d74102871700620d8488381dd03de174406582ff05ca17cc31e818100b235e2018c22116ba1c145858aeb04a60cec1028005150e06d41ab91c504de00c459a40b1854a03bc0e28bdb1489016679682431dd100c61af870f086a088461c88550a0e31240598e1f069a283c19b826d2389004e1108b5d000a00c43a384350e0a0cfc5758b0b150e081412981b506ae096c8dc87cf04de1f6c59a835f0186431c319907b0e5a1b3c36684f70a0601942028905002500c621a910703de17440a280cb00b20b7c482837a8027033471440059586001484a865f03962c8a002c197000a004c1108b2315d60cec5a4803105e648cc145835d07f22c2c5af8b5d24361a8403882530e0e0d6431080cd09ee09b418d81cf11cd00c6110801316922c8c575833b0e8e02c40188217236e434c10890c5041e3c7483b85930df600240c2862116e62c5412981650d9608fa018c0b10442004c5a48b2315d60cec1028005186203143108b73162a0d6412988051682049406780db00610316058801315d62c8c1028ef70c8e430477c40b18442004c5a48b2315d60cec00280b1042e46dc8698211041e3c7483b85930b2a0024062862116e62c541298165060a0fe4320863b20ba02046d88dc7073e))) (q (q (ReplayFast.packedGroup 6 0x8ce00084d903a209ac119828f03ce0a463e28a48851f09040004233800213640e8920f07962a2454582410466283454181b30a3210ac1e4844b11ca22ac44d846d08a61612068c345014618848ce80d1114109ae000824117690996132826b03ce21fc521426b84ca003c2b2826b0e8e06740f3887f00b207dc2fb428d84a646ba145d1b10acd09ae13281e3001e159465781e710fe0164523814f09b228cc0e88a4921320d0c0da844b115622bc45887e10f521372132c00f04ca2a143a3819d10a615940fb805884cb003c542800f03c6159443f805909b2053c0e890990aca2a2c53c844b0c7622bc3f085670b6907467b087550d86052c041863d03a200d430286f8847f04c44fa41e383022bea015c3790056118a0c0c181001e0c1c132823f14e6079c5878a231dbe09040f18ad5160a2c240e58afe84cb0994382851b14e6079c511845b23863b7c1208b0701322b545828b09097e10ec3108b030ae213fa132ca7303ce2c348bb8a2283ef0c1c0a581f70106090e31e81d083ef13640fb424189b212ca11fca7303ce2c348ee8a228303277c007816183d229ca08ec7550722047202cc87f0f75003e007805915f6069c0768a23161206cc28e854300c62c3c38381610e8e1d242fa8b0d160e32bc112843b160a2b5430b828a82c3064457f81a7161203b4511851d00c62c3c0b08543047e1df20b0c1a7098a2c22080c77d0d6622b43b7828c80b304040078afb00b2277a080c00f15f6277c04b887f004307ac511400f8202003c0108259220e279409480b9182e1d54286832d0c662c8458e86a90a8610f441484c5071a11fa080c0210202003c2b281808203278c0118b1c801f008456e8021001e2c9c08087471182090c58e81611642151c21583c90c76094c1ac91bf155602e490d824082c3008490c80b90c7610f4876816084871cac31d831b06324854555850f1642090646a8b168203003c0108b2702022b72083c4e7243104060108101145e0d040d9825306b2151c383863b0e6e22ac3b4826d020e2c5c0fac35d0a1d041e1ac85470c761cdc45787e1020d05869108b17020f159c55541018a8e166c2758b21163a1464215844b11ca22ac25f889b163e393c8cd8b24801f00844f18097001e0404460400f8042278c04b800f164d0146029850b020e076c68480dc801f10d44f1844b001e22ac44d81eb145e075c8ed8bdb016614ec18c8339164a146c38e861718921adc17e81df00960142007c9e3089622ac44d800f0203476c056400f93c6435c592851b0e3a185c00780ad83d628ba007c1d717b61adc03380ad0632012c00740eb871a3f12010c02100c60084883812913ca02e41b085611de201644ec82290306497c286875513ea1a744f386ff02c218cc19682c701d61aa44e585670fbe1f8c3b78821066210f44f989f10a660df42434059845204040fe85650306497c21a85970b261814315823703ba07bc20180590ba607cc2718f2503d6284a010c02103e9018621d85430fb620fc4058265082e0aa2010c191051e008459c80610e8e1d6c5b0842d034e2d6c2fa8b55097e2bbc129870506a214740d9921f0ae621643ed8607158e086c2b3841904c9018601081a7051e06445778b5b0bea2d5425f843b0a3a06cc90f830700c22d841a48699195e08948908b4d0c2e0fec21680a307920e341bb8241211e0dbc6588ca3054e1bea030c34116b617d45aa843b0a3a06cc90f870500c2109c21a8b4d01460f24310908e80c317d45aa8307085a090433d870504a62d6c25f843b16720d4490f8291071a09ac0308ac70ace1f7c3e187dd0fbe1da43b7824280c30d4431984190cc6185c38f8061158d09065ad838d05221bec8a18f871f8e2b1c8e782411ea10a465ad838d1672180c873823102fa2b1a135c4bf0876212c3c6876f255e090e167849a80430a3c0d3921f0322090c01085f50e8e1c1c28e81b30c7609ac65782250c2e0a445988adf165e10ec05185c285230a444158b4485234a24456876f222d09ae31d874906b21c1c28e81b30232187459b92e1087612fc3fd82530d664a2445588ad115e1da43b787e106621264166841704d50086121828f034e487c2fa851d032218ec22588ab116220ec1488b3115be10ec25f8253244615cc20680208523112c45787e1115a1dbc31d86b3051a2b9c2b38abe851b14740d9843b097e0a341c1424386b21c1c14781b3034e0c1c14887470e9217d45ac8b4f0d3232bc1128b4715d2185c05183c90682094c12183fe8523112c45787e10c76069c0c88b3315d2159c560428f832203b451980ed034e290c524863b251222bc3f080ed051d0a361c384988487206441188030fb2109210fc4c50ae5039e42c885b114e226c3be80e7165d07d60fa8243135627ec14682431356262c43f89f10aca03f40f989fb13b22c0c65f821e8487025c43f8243195e17da121c097195e025c43f8a470a36025c43f8a490a8e0a4452184c704850a4604b887f149221fc33a8a330c76112c45787e1051f286c2b38a12851b32fc37941f5836614740fa8747050e1a9489082250a72185c000809713e2487c4fa89fb13e610ec38389d90517028c21584ac850f07ac30c41f58a3a15942a281f5050e27ec22588b1107632bc3ad800113e21a9421581f30ae509ce1e48272850f32bc09841f58a8a) (ReplayFast.packedGroup 6 0x2c22083c00f0366056c0b28ae9020e2b520b2c86d0a8e06cc87b87950f3e229c39a85ad0d52151c3838d8b061a10e4432415b965e2b940e58b04829304040268b4d16b62bbc59392212432485487b8b3901720d3c58787950fb60a3456341018292003c38384bf0a86056c08088e506ba0d6400787070366112c21588ab15ca49fc136850e820312fc2a188e50a8610ac0808b2e82b72c142798ad48293150c0268b4d15de2c9c87b879710b6213a024c0132596012490d92210172052452d8a4d0f5e28a20a4d21b01721a842a084bf02b605240fa8165085628920fac4bf0ae621644728825144a0e34448415b94a610ac1e4857310b220941c6806c8093004c96581f5149213242a28049146a204451040498a8a01220a4ca1d1022285a024c15b10da15cc42c885b114e226c39a8a3f11ca1aa40248a2902923c8426c875b225a11620fac4bf0a86292439988b11076056c2b941cb891e0a5a055c34d0eaa066a02ec147035a01c4043828110ad004e02682590156003c463821d002601740e58ae702ca2d520e5d22101f6084c5b08b5b02df12fc0b7405d8366003c02e8b5503960a5a02ec00f118e06cc0fa805d0366003c22588ab1136123c5ba8b3683eb2d8459c8aef0e0a2dd41a8826f09f9004e0078b0d160e2dd444f87ed01f61a0c56a8aa5040a004c15182f504da07d457f421d8156003c0268a41148e288c5ba889904b2229c2258a488427059402ec05d15d9059612987f6818b10b43db40ab815605cc21a862d018a18b421a8545001e14e410e8165042608b456f8ae902022b9a116c1b3089622ac3cb848f1666072c879843b013217e4911416596aa2ce40b2821316b5059602684bf15de094c07d833d036601e456382f5040a059461a8c570dea311210ec545161e2bfc58381011612084e90a83191951072e573848f166102ae0b981cb0d4205c421a862d189202ac14081f48397286c5198a49144618ec1478a12809b013408ac289045901362fa804d0a2a40b4444404d851201341164113899e13144fa404d809a039e144800e80c32bbc0738ae8809b01841a3902d23863b7c27b80af0152045408983070eaa090432a91e30646089c3a08085009a450c1d04115821a0d1c25e830705ca4b92089c11300c20b6c76f91dd0396090454b82f10d69044e03082db1dbe262c0e58a7114ca29ac5348547048229b4409884e80c3072c1448565248208cc2a1821304be01842c58a8906862c0c5da842d071a15cc42c885b107e226c38e92f10c2e19ec08a8a8302260aa208ac301022a325410e827d05260492030c25f03960a2411982130a861594920818104a629e41a8824922fa10d4544870506860c1c2fa875515063d94216821b0ae633fc7ca885910060b0c030424984be072c14482330426150c2b2924104920234544425f83960a241198213030209145454213897e17d454141ff8eda1df20fbc85910b6229c44d877d0425072e0f381e905fa072c4ec89ab13f221fc4c5800103fe27c20e5c30706921c140fb91c30132043443f8347039606d4144833705b602bc054875503024a341ab91e304be089c1508abc866f0c1c0fb91c3021a0d1c0e582db015e02a43aa928d15420cdc8f1434983ee470c086834703960bf416d80af01520c1c3aa9131251a2b1419bc2270543021415041f783960bf40f3854903a60a242b29241148e17d4520875503ee290c25f81811eca016c519821b026e092421a842d1ec6466476a4249976a17341f741cb85fa07a4124887f1316072c4ec89f113f200040ffd2cd1605072e124898b10fe0bf40ff82db04820cdc5738b4516a62cc40e58b4e866f092417e81ff04820b6c8e1809910fe15241a48367066e039c25f820f0ae610ac5974337866e2d1a1b3cadf041e2ba21a4cb37041e2d6219bc5811c9d07fe4c5887f16c22bbc5a68b55048207fc5ad424983ce074c14485650f7629242fa8a41030209241194327914620ec42742fd811a0a2417e91dd04590bf60f381d30aca1eec52485f514820bf410785e71465083e09b820e85fb079c2b281d30f760f2c52142f190b2216c453889b05e2467453d8a8d0efa2a42178ca7f153a1df454a42e5810a089c90040578a7a467c312805685c72b9c25f8ae882a70d243ad86990e5213e439386fb17ae054a170cb47097e2d1215ec47305790b7e2f28a34811f023c4f842cd937a12fc4df426b8c0a09aa109c9e913ae46744f740938126084a164c65302f50b1e28e851913590af6480847505750abe1d38fce854f035405242a5a5a22f3a150c583202216fa116c23303c6003c15085430aca3b9402c898b054a0a9c0da89f113e627e421d822d0de627ec08e89e7026e0ab62388184845b0a842b28059054e27c44708ee5131627cc245856503e601644f8811d02be279c09b822c854f0a844dc42a5997e3b92150c1e90aca0164150425f84a646741a1862104bd0a7e822810d238602a40578209109a0a4e04281a4851f0d6419a85ac84d7180c324865320fe00d2132c60300c908ce0f1800f04ca08cc5428b4704d606d41ab830703ce290c1a38cbf021a470c5ac8ae901321c1412983430c42097c4cd867b23ee2144101826d1d6d097e44c88a110061f541368c1d04bd09ae01189f4846709940f1800f000213640e883cb0466214c12081e70bed)) (q (ReplayFast.packedGroup 6 0x483c0168a0d151629cc0d9835904a602c4544835909be0c843ad86a90cfe1cd44768a78827f10b409f40eb885a03aa036c549104a20fc0cd806c805b072c0f38a410992072c0f38a23002629040168bb51112079c2a481af102207d452441cb802600b402680ab0aca490454184c9039500b602680130156159492081d5027e15b4016420d8ec618e431b8590805b01e47b282051e5238943268413005907560ca92cb097a004c0268565248202ac5da81cb0a92079c5208a2303aa29240d781f586ae1594920825303ce15240da804d01560cec42c885b104a226c449875108560f240618be70842200c303863304de029c3688a3283ab288c0098bb5097a20420e5cbb52596283454190f70f2e216c0d7c5452301066e0ea849a832b10b4009804d027d05965738abf02b708140084149943610d403c9303142504fe21a80c6820728348798a82818f02ac2b29241254e4c0c7b240ab94ea079c51740a7950a079c521403b9bba0a6c703402989be043c29b90dd09021a6c5dc40138052004c2cc804d055602aa014c1030076029c0148013018e166426f804916762b8425d8a368207040c053803b0052004c26f8049165e12ec56f4103814e00ec01480130e2a166426f8049147a0b7c44c88a70e6500ee00980c70052029c081800f0b3200ec09f8ae906aa06cc0078b470162094c584413f83662bdc5b68165162500ee50f803b145104961e490ac8207003c05381030efa22ac44d826f06aa05248ce80130b3200a409f88af0ee2146c56a8543024905260538705001e004c2cc8029113604fc0d9814795ca49fc582413f8e2a224c51f4103801e029c01480130b3229240d98aef169a059458740c789a604fa053c01309be029c02480c7166e00cc59940c78026137c02480a715be00a405380c70206150c00984df00922cbc0518aff06b22cdc190922f0d52185c27487348207004c26f85990092288451a8519020d031e053801309be012459c40a78026137c05380c7027e2ba2063c0a7018e151c00783550026137c08181b3028e123c45587350d52491426f832116b1051e26f813f1611040e053801309be166409f8a42818f004c0538b5b00662d82053c029002616642a180a7018e1df445588af0ee2040c50d851d15ca04960a4863b0856150c1394103818e1df4455870700261664053800f04de0d4426f927f0366291c3ad84c51a21031e57780130b32029c007826f06a200a419d8253018e06cc28e8b4d16c2028c34b875b245e185c5be88191046200c3cf87d9221634ea063c5991491029e56a8b0f00521df4455881b0026288c5828b0d0146013e72a922e80930c140244029809a004c01484df009e04fc59980a709d60134009800f0052056c382804f09be04fc5ad8ae904de0d6452181b3092d029e00984df027e2c24027c04d002600a40ad851b009e041c0278013009a00a40ad8aff0a361df4458883b0a8608ea027c013009a00a40ad800f161e013c59c81b30a86146c382826f06a22bbc93f885b0475013e2758a48805314cc350921b02e2051c28180c7024a040c0148025014e021c027415b89d6004c26f800f02b62c3421a819516c22d64038c071166d065690a921906460832038caed00e2291a0add305002504fe22082be820f1314122407183660fb2009c10700e2305c5a784c5027e004c0388043020e2d4c5818ae6827f004c2758b45020f004c0388043182e2f8c007810706c215847789107027e27943e383690672042c043854516b22dd4341889f0fda056c0d784bd0189056e1798ae91666468c5604107897e150c0098071220e2794007851709d604a405c8043020210b43db8b4a80e301c4573801300e22c1c02e8b55166218ec1478abe80e3004c02e859b0a8a13ac0838ae90a2e12fc038814995de204457241078026041c0a4805d0b362d6c5998d8b051e2b020a4c59b1611041e28b801300ba1514275804d097e041c0a48b3910222cba0a4c4bf0a2e1514275814902b61df445588b1113620ec2b9842b10b9056e5a68b0316c1052621d84bf0a2e151427591d7207e03bc04c81490efa22ac41a85a682932d3421587870ae5041e009805d15fe004c2758b0f0f162c12038cadb15ae1e2c569405d8d4205c41ae830509ee01c418d828108a101261ae805c8027004c965804913ca305c063810702922d14883813f17c6056a0b2c25306a202c20adc00f067a06cc883812913ca02e42b0870f037a01345738b071662028c129826f06a202c45a987510652066c17f832d07aa18cc35491bb087a144c41388290e461e5c93f87f9038e34ec14c82d682932904083c04913ca02e460b80132596041c0a48b47001e2ba487b88a50f2a2d64412843d0ea22e5a0a4d10713ca04a405c854302022f8c883800f01f612fc21d813d036604a45978ae5160a2d2c13783510e9e0cb43548331108249fc60681951a25041e0248c1700264b2c5218545220e04a44f280b9147e040625f842b079215cc42c8825107e108464183308093004c024810116aa2d145a7921901721ebc5834101820201240098b55168a06cc0268b1f15ce2c1c3d783ed0172486c59841018092004c5258a59020e040452a4107a43202e43d78a268203004c52592cb085613142a388e5144d012600992cb009204040a481072436488405c8b470f5e) (ReplayFast.packedGroup 6 0x8ec01c8001016202f402289bb059a26d44e18a971021011600980c50002159402289df13e227d40f985430026031405e823f1022282a022c013018a02f402680010aca178c81f91d7244e01140b580a901aa12840bc822f061235ac2a2821f06e6271447289d48163004c06280391372004c029860903ea150c089856d0161044e00980c500a618240fa89f113f210ac2a180c5021e15cc1f781f713b900e600980c5000200e496689f11dca27644e5823b13be094c10287c113f2044c3a8814503ba220c0ab8ff30f7a24045bd41138026031412489de8073004c06289f11dca08ec4ef89d904a6272c10287c113f2044c0a280388227004c062815702250926062800113ea150c0c0815711ca27ea120c013137104060808a04847f10ac3db83ef13b5087e06281568193004c0628001137214dc387910700a627942b083611762032434685ab09461432058c0c5043e280c4ee80b11415087e062810f03ee087a11dc115001e26da089c0130302000406289fb243e277c08988e4846721b458783511671041e5398a8b020e2a12116c0c3161d087659883e7165d084e5a28b31169e0f245c241ff8d861364443808281d7131407541fd8d6607fa015c51f005507d6000823e83ab14cc1bf41bf8a6a191208ec2cb023906be2918fea834312f40d041958a42163205ec0bd07f1060603082c682631af4308410f919e0fe2081c289046503961448180812f059c04b40c582ce04c2011c3d7004501860b381fc808f13dc465401b837e006a016c1bf01c9004e00980c514ce15240268add02062b94016819515da01840238ae7064e2dd2030c0c515d20654576801314ce15240818ae50a32013456e802d085e1314272857315ce216408781a9039a1e2441f8adf00c20c6401481370eaa10e428091e509390656062810315ca00b48cd91d7207e084c57340c5818a07540168103032a011c0d78b53233a228440f889f0f96004c54185490c42013421783ef085e2c7c28c8abf040a053c8b58b31076e0ed417a8250835f03140fa81d5032a1364062804d085e0ddc2648b25158a08140d785df000506be10b8fbd0cc23eba0cac02d018a004c02681af043a08ec8ce889f0fda10bc11683ef097a13145a7810f03521e24599809925f61ddc0ca8375174108ee2a18549150908b62178a7516421524125421d818a06bc0fad19d114620ec450881f0c4207d2107ca75150a1a0c25f8fa0835f00b40ea8013009a2a245928b590676083c5a9810f03521e2459b8ac521a609bc17a9255040a2d843aa8c57161a094c0d7420f8026075454480c50a9210bc846885900db10bc21d84bf07920e3403641d5805a475c81f809901de466c062820f02820754598420f805a475c81f809901de466c02680c523e2185c0ea8b1f04c22afa062c04d0206004c540802d041e031410e814f165d087602381b506a62c741378b4b0e0a0cec42e88991006094c5824195867608140ca40c58206083c5a5802d00262a042a4804d163a087459781a9168a0b84062421d8206083c5a58705009a2c7419d8013150209bc55e82f523662c12107c02d23ae40fc26b8085015203bc081919b168a487496a9227009a011458e833b00262a042a48141165e09bc10784d9109a06b455e82f3040a0a7426487f11e0235c441d83b30ae5083e0818b4525aa2d1c170843b0026040c540802d026e083c5a6874f160a23a40c2867b20661e8a109c0ef013207520fac42f0a320ddc42784ef07c9075628c842f06ee13240ea885b0ae613bc276884283ab206c41a845e808f043c5c08789008e21c20d4c305035102468eb80ff207e14f438681bb23e2022c2b180910b3e34a20cac2f524e5040e01691db0ce64b3c0eb831917b603bc026810315ba2bb45738b751132229c56a844b15de084c1ba821d04c60b8a081c103005a476c33981d7063a0c645ed80ff016a02cc026843501a202e40ca81d5085a07d210ec68316ea428c2354213816602d45ed80ff086a14ec35b840107a6009404286530cae21820fac705036a00b42a281d706720c6418d80b30ce601340b287b700222dd425f820511322a949628ac104a6492c401826f155d07569678545163e078c555835704a613d459381d5085a15cc25f82631641075642c87db051a431c6c28b16832b0134016843523b602cc592813f1589040e01691db0ce6004c2a280b3009a29d45338a8315122dd4451883b0206298409fc205085a0042081c427211903466f2871101b900b60ca813f002601342b292410156079c5da80a3020600b454580d114e500b6009802d017204fc0f38195176a1ebc53941039506040c0e5c8470f35066e1ad8357161d04fe09f819b147e004c5068549036a286c01680b90eaa072c523889311322094382851907922c0c448843d101618cc2468083014d072e09f87550026283450d804d145e00b41c78a231466094c19d8f652396086c63d81ae827f04fc52441af84de0bd48ad419b885a01340a48a2e827f286c5118253002613d450640b1898a2c0a016c013009a00b4058819b03ce288c09f8bb50aca49041298357036a02ac19d80c305560b643aa889314662f9c85b419b8aca004c92080b1005a28345398195176a034615580d1151102c60ca8013176a02c40f38291144502c62b28013248201340558195176a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c4528a6680db003c144824e8057466c0484011802200ac3a38d17012e01b48eb80ef207e02648cf861711d219ec245856513e2146430489f303e603a2036c011233600ac2458565012200443a38d1723364b548eb80ef207e02648cf861711d219ec0368b05160e2df425f843b240901b600891d701fe489c42b800f0e8e345c8cd903f01de0264474802b233e185c33d84c5085a01b459788971662119c1f4406d80da19e45778261158d01b65728261157900ae008860900221d1c0938d170056048c03682d3091615944ef81f313ce15c4060406d80221d1c68b812700560b4c4dc402b80221d1c68b88e90cf640fc04c80b5071e10b401584c525aa2c140368b068183030c06040b580221d1c8cf81270c2e475c077903f013247741c78a7514ce29e41308a6080bb1c1434190708023017400880b501cb0454071c8c10c3a10d42b28079045608142b8800281a303445b08b0d091e2cda068c7050e922c3c94d8b38816b017400880970c310176008856500ba10d476f80790456230403d861c80bb004402e8289131603b408c8853036a046a02ec011118610bc2b288c100ba137c8f6861d04560dac10287d280bb004408c88c100ba214c0da81070c39017626292b9118601742cc81190c3a10ec1bb80b516c22c3433c8b36816b1a0c43e402593be278c94d89d88023009421a80b30e8e00440eb831b06320c7403f8ca1031a420c0cb40118916159400884e3004a045421a874703ae2f6c18c84a100fe413c0754011804a09c421a80b3016a3b7c0eb8bdb06360c6418e80ff01a202e4071801080ff1b0482a4011898a004403f40e3860a30e43628c86802310b400880c115be2abc1028b168183150c09b8c7f0f4a1dbc1c6832f170901fe53a8a61027e299a012c02500fe0b4c4fc89df021e26e43a389f1085e1c140da85430916030c1e4838d170a107c4f38827105e30e436286c9100e1eac8738185092a27647e586210efd01fe3a3807e815f10ec1c685430b4620a4417876f0fca0aa494f8498804b1d1c012807f8a1a441c19689e50c6604a435480b9085a00a62a18029108a1dc41c68422805313142a1838d093d009695c80251512070c0b381ed0f6221d43d685710ade1c145398a810a861d1c1e4807f039a137c8f6802914ce0c6404c84390c42423c0d48a6114e629e4680821b18d501fe3828a8111e6122c3a38a8308760ddc03f820f08c240b41a3810d060e4b4c33d871709ee0ae40aa8323194e168465c407f86ee10ec1c683c90a8620cc41c88251016205c40f85a3112206dc0dc83c3078a45ac060862300fe1222012c571004a470c4c582db01ca0264015c48b071a030c10980e31032087409b8c7f21120aa2012c5710ade1c3c0dd8747005614dc0e684df035247b40148319015202bc86985010a12111439687411a02009431f863d040202143028f25157a2a946c68aae805715c42b792b90e5e1d1c0158135060a0d7c61c88550d8a1b24319863d0a0216ec33d8147168a2b9c2d1905b1335051e382838d036a150c0368ae5160a094c1a183570186108c41388290ed21dbc1368c4f055101b621d806d06ee17a209ac48b026a2c1c0618212826b1c141c681b501c620cc09a8b1d15ba18840aa413588761c140da868308c2225c1bb835304de04dc0a388410551038e1c6883f00da0aa409b8b2e80570e342b8856f161a2d2c4b6874d16a62bb406183c900da0ddc45a843b01c6205440c8833078a04cc09a83e70056027437e415789e210720aac3c90c0e20643054029805247b208dc8c307924ae4216854308760ddc02c8b61164e1c148e180990b6d041e46183c92572150c21d805916c21c1431088090c01016621d83c90a861c1c4038827108210ec25f85a3071a1cc495740438086014c02c8101807207a4058887f14e902c60098ee480b3003c029c0b10072040413880b30086014c1ce84350916004c0f48bdb15061d5402c815f02aa29e417b811b1d7d0406058805300261c541448755011d02c6029833f00860e7428d848b03d202c4083803903ae0c64059851b086a004c0288ae716aa2c1c1ac844b0c7622ac457889b0fc21c7430b90c718922e72028c1d706322f6c05980508163010c0f580530a36131c52482451445014e021803900a602c40808271022707a454441018202010a029c043098e00e421a81e90202476c5ed81d716c22a24077833915da2c343498253166e014c22592cf16a622ac21d87d1106a118c1ba8ac50d120814446410183d600e400980c98512291c982875b1436048452080790b0e284a05ed1db007102c60b9803880b31d5461c88550d8a1b2431e8c49031a38b40324043808600e40098565001e01644f1408f849e3b92021c013051200e421a89d900f201ec4e54039802600e40fa80c513e2277c4ec804313f2023c44c87a1104a152421580c307922c0c24881848087004c01c80c513be010c0e985650f7607d408a89e313b2094c19d835713e206d4000903f069614f409187510132411c0af89e70c2e04dc1378b7d184e011640783168087004c06289fb002600e406289f10f8a277a01cc0390026031411d8045019209040098001018a279488380430ba202e409486a9259a02c44ff89fd14020cc48218b74816303142a2823f000203142a280bd02022822022c013018a) (ReplayFast.packedGroup 6 0x1594011802b014d008e008801b168e025c4fa80110036088c3a3842b15d22c245ad83590e0e040c590921f1b160f24011814111a2486c5218b4f0172115487b402382062c84574833b1612094c599826f0046290c0d980a3030e200c5a78819009d008e590919f23ae40fc30b80de803700443a3801b00da05cc04889f500462d1a036c01b0e8e159403680011a3247bc18c80af83ae1eea036c01b00221d1c030c9f50046040c5a3808f04e2062a00dc0110206006c055801b0022040c3a3806101222c82030c01b03c6004408180e90a9206d400887470ad62c94590870509b21574361808323de18cc18c80c303ae02bc58e84b50792030200dc0110e8e01b400d8061014e02460a591ef06460c64098847923260fda030c01b00da00440818061011710d42b880c680c30044036801b0e8e029c0418633066602442b281e700b204e484c8a41148e1a0c030401b80221d1c00d919f071e022c81f91d70c2e052c06fc09901de2ba459982611581006e03680110e8e006c06f86c91872215436283050c6618f428084f70a0616ec33d80e7150a2c245ac8ae9168e0186061806081cf02cc21a929717b50186226899a803701b400887470036075c18c91ef00c22cca00dc5710ad215ac2b7806d0022040c3a3801b16662bfc59b8a79165e13642ae86c3010602bc38281b50c6612d41e480c3018310f421c8dd080371c3c3a3806109b21574361814b010647bc31e831913da02bc43b84b5096e006c0e78447013200d41048605010a1be4792867b158a2a840928abc815f47bc18c855d0286053410481cf09f207fa030ca8516122d645748ac1036a0cfc030406d8022040c3a38d1904b2497c17f89e50c6602e459985710ad22c245a38ae904a60d4488a4061840a094c382835104de0bd48dc87172389016651181e714e5012654581e7149100ee1ab8862805310ec2d183770bb6209a00fc26f05ea1672008c03b0e8e01240ce86a5002200a400f80590e0e06cc1128617259615942b881e701ce04e40aa8a8280b3067403086a516aa2d344fd8aef097e028c18381530d5201b200fc04900761d1c3528011033a4b2c030848b015e28fc4d58a41060e054c96983772286007c02c40af802200a4524403b809203049178659015e004402480c1260a018401489fb0e0e48bc30b801100c226ac4f889d9014606cc4f1874722320ce40c086970a6a150c2b883c916fa423c41184390f3e071c0778483090e06fc10b803b000503062458565015e138c0f98011024222240148571015a2ff4750843500c227c44fd805913e502b610a802f015901ce82f901900e6076a057c0af09be1d1c0248535091600a44688321260a48bc34b90a9088617ec1b586250a0218a43869119063e1424100860324b607ec00883190aca15bc2b886591f8a3d647f08003047a0eb42da924d1b6902be3a38049015e14e43168725086a00443178211018222242a184c501d610ec0d9867b0ae202ac07d877b106620f43cf90f30132100c2028f11078e2fe440540eb963e2b9c03d8abe818328bc2168148815f02bc0d98011111200a408780f3002200a405784c503ce043c21d81b311120d0406080eb15022c743838b0504a60d641f6863b165e0c1490d88dd1199043e5aa8b1f15ce2d1455f833d01460814583863b11fa4162055c00f015503ce572805915dd03ae0d9805881832c9c5a680fb06ee18d487b40af8ae213140088889005228fc5208a4900b206d4506830f062a288c1e485430c7602bc8df92571465012601480110bee0124143408d84060fd4927825a809300a400885f7009201c60f38852809300a402480e701c50126073802911862304046802909be012446080110bee187405188c7036601145b080711619011611987050e92188459c8b0f16fa09bc1298044811b00a446180110bee150c08c843b0c3a06cc45290f716c21e7c383830c805f03cc07b8a40805300a4008802f0052004406080eb0e2a1cbc2a1848b0e8e02340b982ab0e9a01844f88121116e23244dc89f30476276405a818301f613cc2d786050e121c2c6018bf10bba1b1a075c02900221d1c08a808e81d3003c53a40c18e8e26ac506806102e60454127406d88760e341f39127255d00a6036838f005200442b880c0816b0d9419640298e5e01b438a874d117a1ecc1558173011a059c00887470ae207b42b280290272299c53a8a830146072c87b4029865a0bfc4f291070d5218cc05c8129005101b605a8747002201b407480110e8e15c407580c081d31d1c00880b500da2a24445801109161d1c2b880eb071a03a2075c43500b6031a074ca7314ce094c5068345086a2984063830701d21b04301863f0e7a1c0433186fb09ee140c30b867b222600c404c82390ffe1002074d0e714f229cc530823102f903062b781e71446030451940b5802202d407580e8820f081455740ff943628bc1028a1281d717d416c81b503a642640f380ab1446291c519826f06ae1c1409b927f0f460612074c0b503a6004484c8011016a079c52081d3176a291c31087050ae206d45288154816b1d1c008806d01d229d405a82d9012103a63a3801100da17d45288a0d15022a245418a6703661c14310842f02a902d646d8a75141a2a045448a7314f2299c0d980a30e0a09bc1a88621237902465068a811512)) (q (ReplayFast.packedGroup 6 0x5dc25c41138ace1cc425240858c1a00e202cc08500b100ce2ab84d50065043e08583a51b79042e081810707760e8c6d64107877e0ef4157410387524af41e083ab1f8d038e0718a8082031d941cb80e081ff27e44f1868313e503ee43389a901b903ce26d90a102c64492070c0e110de1a8c72140eb9da63b3c1cd8ec681d311240958a8c81cf022c01c845700f503965a28b2f169a115c5a340e383ca28fa070c86f01c20ecc1cd8dac81c336841d38fa681bf066c0ec40d389f626ca068c757232103261458184818f4784042c87f015500fe04280870332067c06a80cf007d03161a091a904b903067698f9302da3a8a05ec6b30c76199418890bc816300f410d808a815b1aec3478bcd04fe1bec18c82a48003000411040ab80020fe2053c0010da9025e00086dc812300044e0408f80024702045c001166901ee0008b5080f300045ab407180022a1a036c00113ed019e000896480c300045a44059800226ba02ac00115d5014e0008aa680a30004561404d80022912021c001159900f60008b0a807300045af402f9d1a00a6751839f1d2d002e0008b5d007a010c000805116962d740268a89007a10dc01c89f909b62d4c0058833107e00bc0148129220e2d82028c00116ba01342188a88801700f425e8b53001610ec1bb851f0b52291a026c00116ba10dc01e84e109b627e400581e5148d012663381c6808b152c39c88ad115e1dbc3b88157093100f6000916d16b9002e01e800116ba02cc0058531008a45d46248e32808b00045ae8531016610042818e32807b00045ae853116962d4c8c58b61005247f45ac400b80020124544804516b20024006800b16ba14c410485ab113a2d4c01e810b01ba27e405c812d226a2d841f987a50ede00ba022c00116ba14c42ab80450af1012600086f116b9011600084d516b9010e26a8b58805300041eb8b5d086e010c5448039161a0fe431d80010986147c5ae87610b82291c07a80288087000428f843b07920f5c2a6870716ba06d4403884122f20fe4096802e807300048bc8b5c806f118c8a88460806714bc3ae8576805f152c21d84c1072500962988b88800b000400240238c5a015440087b9189100860c981a100420b9c1d98fb680430efc96e401f8e8e04f2009c75f1a2d003e12986648003003c01781eb038604540008ee5008606cc01189df13f627d41ac87072442112c4f380251155003e0078a230026003c0178001004629244d5851b099e0912007c02f022a007c0078021085a00bc0008039086a01242a28013006610d40598164804300840008039003e003c0178013008601144ef4021800200e400f800f005e004c01189fb006e2d6c033922116aa16c4028401f805e0454000801f0202278a00fc42d005e00840008039022a10d400f402182c2277a00fc02f003e000401c80b30046483c0098021099e27640ad89ca8043000428d88e4803f008c54581e913f5004e029801f0002004c01c89ab009a0324517401f803e151c00080130072010c0eb802116b20c64576855f161a094c28281e080a7008c5b08023003e2922026c001009901460118b38809f1444176404980ce0142022c9f50896019c4558ab913e500de000804280470004026802280571d5402d40238046003c0008013004629d40f489e28047000414480230056059c062875502e6023a019c001031100ae000802b005e010c11489f4805f0004009402b804600040584023804608a401180010072004c2b280af0632098a011c001007209c401188730002004c029875500c1008e00080390026007c5ed80ef0042008c0f48a8502de2a0a011c00113e605bc4fa4021822627e200fc0010179006e0da82ac8023030c25c4003907e1e72000c02300221d1c00180010aca007c00d872b00aa1eec18d86cb02b2337402086ef05b9006e00f801b0bee000c00d82868023008c001800100361d1c008803713be345c01040118006159400f87bb003e006c3a380110206008c0018001001e00ac019872b00aa048418c90c5023e0c2402289e715be2abc01785fe808b048421a8571015a052473e81eb0436272a015c8c50c31007e00d8023000600043a38d1701c9000e3a3801b0046053c01580450022040c001872b0632485404540038e8e006c011814f0056011400881030156000c3a38023029e006c015804500b2000c3a38023029e006c015804521321d1c00d8023029e00ac02284d90466334c00f8a7903ce28ca00fc33b04a615bc0248f6504360bd4635880480071d1c00d8023029e00ac0228033046613640088103001e485418c8cd3250e000c56a8b0514462a9457f8b070676081400f4003a43202e40018a1b15de2b7c5728aa10c7609bc1e4821b05ea10f4413882924461fe421c888105a9000e129833b000628fc5a68b2f157a06cc383863b2291000e2b7857101a6000c083825319de3d64001821b01fe061c55f40458e1a06ec2cd834b11d2467c81f91d706c60382015c01b0022040c071801b0c3a008c0a788c3005617dc0d980a300e208cc0088103118203443ee833b006e159490c80b9008a08ac25c8b368057006c461861d0036008c2cd8853029e00dc0618357036a004408188c101a21f74413843d0c762ce425c8ac6804700440818023086a01e40088b2115d201ec56040238036004404b89f50446) (ReplayFast.packedGroup 6 0x94c39886b304ce01e43ee829f0fa2024c12e403380aa01843108521010a08ac12980a70116019c01c8705011e01b4093807900b60d1c02c807102561f9c019827704ea00dc3c887cf04ba0264050809d039e072404a80ef0d52020c02340958256155408a8739017e0832041c4bd0102063a02dc055009a024c020c0f50189001e000822b000604940428747000a02c401c8055011600f403d8253131617d4026808f00da14a4003806101261884062825d02d21f3c01bc7db0fea159c3988752800f025c085863b01fa1aa435980790abe068c26880c10561000e002800305b603ac1a380af000a000c075898b0e8e04941a3805b04f60c0c01c8055007a01c403d806104a61484310810f0fba09a2001c0050e8e016c08c82c1024a02143828289009a06cc294810100aa019c01e807104a6000c030809301d21eec31085f5029e1624062807b00f213041bb866901e203e41e681f9017e02ec0034003800a1d1c02d8039020201c42aa803d00aa094c0928001009a14a41158303010a10d43dd85f5029e01ec03c843b0006010401b81c5012a020c20140958c2e194c09d86fb0e0219ec25e91f8810710d404180dd01f6181404a912481f7006407d8662810710d40414037860601042fa84350a521d1c02d811308060dd401b8083810e020c46f9124806f14a406e80b9020a350c38b8037235611a2089c6170ca604ec9299112820b20cc41e87a10f3e0fcc97581c6808314a404c80d504fa06940d680ef097a071c06287990e2e4622001c43b086a094c181820312021304082809901aa0fc45e1905900822f1c3e7838b0005041604684030faa185c329813b11421212080c00504f60c0c66e8079020a10ec227835d000a0644181827b19ba04943a3805b009a14a40d98119010a1c1401c8055007a01b408581f304a603d431d81010f2a20cc0e381af08c60264049867b06ea10d41648402820b0014092808506061d1c02d8119009a064403d869f021200f402a8253021601b401c835d0a5206cc382863b071a04043ca8105038205fc0b881c70132024c21a81d504ca05ea082c125000a0c0c3a3805b06ba00e401e863b00f61a7c13d8cdd00e63e347c786470e2e3e2a080c8a70fb6496440140eb86ba05c408284f703be07840a880cd022d03a602a806101264aca064c43503de07740658145046e006420140118fb60042034c55300d102b63aa80ac8037154c00d407f8eaa01fa044c00906d1005e00b800081071714850406986b211f2018c343006100a6014820b09aa1d5c361911b00d240c443b4029800a00a4044830706061d5411480830c6601b4045805100e200f402a812b019102263aa8088818343e42208878811347bc18c832301063d8436180890df6052c12140898bd64b4446b40698aae030200ac0691a1238ac0ae400d801a0054044407580ea292206bc5fd0be2038203ac0f516a901ae192872c809f0b44167914680932404979404192022f0c0704033915a22bc3fc87e1022500be3e88797009100b621d8670805313540e84023a2f202aa00ec715024a45e438a81250eb610dc2bf8715005e04940d583090e2a00bc09284db086e00cc00e81ab0a5e008c3ad8041208e32a4394811b01561bac36c8ecd06c646dc016804f02be00a487d8f0b1ad500b63ad8715024a14bc823862503561c34090802d0615013e38a8125003a475c36f40418e2a00bc09284db086e00cc00e81ab00461d6c1a580410cc618b46b9872101561bec8e791b7009e35ac36f404f8242057c177802880831c54092831b0c061bac371878100d609542808016805f1d6c07586290c4a035c000852f024645e409f802f0c061bac37b806b0e520a0c18c82e905d601d408f402f81d6000409a862d027e35cc21b91790066048c0808001086e03ac09a862d027e35cc29786290c4a035c02090fb005e415c070402f81d6000421b86290c4a035c297813f008243ec09a862d1ae645e4055802981d205a4014802e80830104027413fa2ba0002091c01d000103ae011875b0002048c21b8781208e198c37686eb0dae0c6c18c866a80470004327875b0afe008c32186eb0f01008e01186470f0100a60148e9b07363a42014c3a5005103a607580e8827b2a140f28a4281d33b4c761839f1d9500a61d88e8a80471d6c32781ab0066136c34a852f0c8e411c45c8ddb003a00a406a857d01c2008c1c0402989c2136c0908ddb0dde1b6407980e10202100c4d48041015603a4014410186e2040209ac4db0d0904c631d80fd86b2238c39c40a7840e1a0430f80308127029c0304059868e03f40de80590e1e441c4f2836100de143437f8bb1012501660458085011e0162042c34300a9016643f806101fa262c0e1805900f20d1c04287470a4a04bc03d805503e600e4085843b0c420d5425886b3108221243e888350ffa0b5c188831304ba11b404c83db232a0722042c08500a901be883806f13c9049e258904119890496000800a821f226c3e883430e3e323412d410b8a96154403c8d190071041e3be80388207040c0858107021e36aa014c0291b4d03a6075842901d103ae07583b1074a3b02074c0e908922cea091c52f0001047e42f828502b9046e1c08d7304690306343857a805303040148e8d02da3b0a014c39f076200a40b68eca823300f41ac8038822b))) (q (q (ReplayFast.packedGroup 6 0x2a0c0f28a40800f14b42be80d30afe31243f9804b000d00864fd8001235a02aa00cc0a30081004629684330fe610142e580f280130d0c10282fb01ee1a0c3ba8194800f136c8ba4005871a37ea001c253030a46c41344001800a0044004800700060004005806100aa014401e87050a420214310919d04a6226444f88a10f82029c45388370faa080c013834705b603ac0558071036a0d5c401806704f60b04181811d056e0ad401c867b01de471c3c186370c7247ec33686b880230024001800500220494042806100aa01c4310919d114200f43ea825304ba024c07680588023015401e800900060494030808b00a24674008889880130494004803d00aa014401087e5006601340d987bb003201e4910808b0ace12e431d80b913ca00e200cc7e500aa094c0368051010a001c2908705089e000c002843b0986152c00c811900722034225863b04da22ac02f92a901ce201c10c830306ba0ba420b840d0d520112010c00510fe000c459800900a2001401e87bb0032112c01c4019823a0062004c03d000a0024088800300aa094c0108079036201c427a8029007100860108005060e001c21d80510162022c02a82530a421c140158039019201c409b80308057152c31d86b301f9008602a8253000a000c0c880208013001400180550012022c0c88253004300ac03884f50071002602a825300a2001476f804d0582021421a80070a42113c0018307005e22ac0048901006a00dc1538020806f194c5e18402804300842c184d90eaa041c03c4035a1f643bc01b4009800a0c1c21a8007089e0cac15d868f04d60024812803521f600de86d80e0806b10d40018d6b0ece195c01a40098012021c13c402f8fa2226c2c2867b057600bc04c808c806b001c227800501aa02940438403204a0aea019c87f0009009e01e809323d5001e003802900060014013807b008e19d40288055007a00e4045844b0c760cd2013c5f500f5001e0018005000e009c0198001060600ac0058055007a01ec0268039010a14a4129869f021205c422588ab113600bc5ea80990126185c21a81d4806700ac02a803d00e2178401c4027804e0012003c005000e009e4c5807a800f00140038003000a0144045807b00f202c42fa808f00da04bc0fe803900331d544418036800f01ec2fa87ba8007001401d85f500f600143a380070076010c031812500aa006401381390c420ddc00180d90cb2024c6fc4003800600040138747000e00a400c803b000a04940318055008604e43108377006600d491b82310852013c7a540358cc63ecc7df8ddb074a3ea2019c65f0ca610a47d940278032001c002803b060e02b43a38026803300640028003000e00ec031874700860c1c05685f5120200cc21a805300b6328401a85930d3a225411882bb033e19442da4033800a00ec2fa830725a50066002803b0bea0c1c01992d3120200143a380070076010c18380ad00c617d4001843500a6016c65080350b261a7444a82310576067c00c85b4806b0c1c056803500fe0c8c18c804880b70c945f0807f0d3a019401a863d0cc5014e183860504d61dac8924033800e001401d8307015a1d1c0198027886a009c324826504d620040354027800e10d40148747004e198c2018ddb01aa0382013c435000a0494003803b00aa148418380ad0e8e185c32380650d821cf437d84f70a0619ec200809901aa009c88980d71ad6094c0294033807600140928003000e018c02a874700860c1c00081390c4200cc027c0b10b69010e18383471dbe40b408691c30caa022427b913101b203540548323044e0694972874100ee1b8c070403b808600ec02a4043800e00a40018747000a013c0f788830196174405a80370206038402186e70579013e03d8047800a262c3dd403b800e00a4001844f0076220c06d84350cbe138c048815f015605d426687bf1dae3b141dc8d66806f00a401b403b824a000c003852100521c143a38051011600f403c806d087604bc0188071006f07bc06585d1046e02d408180e10dce0062018c54b036a06140618031007500ce227837725a63ce47c19237046100c63d187a7100e1f8420c84b8800f0494000822b0232000c0428705000a02c401c8055011600f41298031000e0c1c76f804d036600cc01b80790a9a04c201bc005007a015412981a700e215540984033807a1d1c35487310d66099c03c87dd09b223643b48701058a19247a14007806204940038521010a00041158055007a094c05380030116019c01c80b102321c14002808f00da00dc39886ad0d6200cc133861b0fba1f7c37487970f9621fc02681b301ea1da40e38275013e026c12b864b00fa093201bc005000208ac00180b1007200c401e805504a61d1c43f87bb021604c2019c005000208ac00180b10072001c045808f00da049c03c8f61006210d401e805504a604942908119010a1c143a386a90e62099c3ee87df0fa2226c3c9825d0e3e026433d887f0b6601340d980f5009e020c37c864904ca3dd2018c03d0006000411580b1024a001c08c80050066015409280610c4200f41298003011600e4000822b0162001c290844f023202143a38005060e00dc01880470cf60ddc96991cf1e9a194c91b85a51975011e02a80610c4203a43709112806307c432992370df608c433d8f451ee2091c018403780aa) (ReplayFast.packedGroup 5 0x440118a0c802300145398001001a1d8414a852d086e034c2bf843b0986299c12983410a4603d4014837508c620f43cf81c701320042014c80118c2185c04c80c48047004c43f801480431e543cc880b106e0f642314019800a299c5398253000210dc3ac918d141a00042ac800514ce00348ec857d052a002c28a852b15022a0c3108018803f000429888a901b244d200bca1b0006288a00ac00d000a299c53a800900150036000801509c20032007c5e11611003600e80170512002c00a800109b627cc00689ab0a4627641a084d513ea10ec00289b900420d6c2aa8707036a23244e589df018615d4129863b0006003c7998269014e04cc35786ab03f21f7433383cf100d005e00689ab0002005426a89f509b627cc21d802113b200144dc84bd13c603fc3bd88330fb6277c1298268801b000400a84d513ea136c4f9843b097a00340638bdb23b6001c4f180ef003e002a003c43317b602cc0034015a2da0002006c02300010016018802b0002156c21b80170ec245e48ff85bd0afa00a428a80050132003405c801500662af200ac1b3014600b2006d02901ba003400a4033800200c48bc80ab0102156c00b843723fe16f4014800b15ca2d345828b47168a18ec1c6800901ca2c741ae83031c4601cc96980cf01c219246d84005800a000421b855b0ec215f428a91ff006245e405580290056005c97085bd03662b945a68b05157a002c5a38b450e0e0d642a682530c76002407a80e5163a071c1ae83032501001600084370ab61d842be851523fe45b425e803122f202ac01485bd002e00ac0d9803506ba388c03980b9019a00b40058621006610a4002402d95da2b545778ae915ce1c141e484290c7600b201ad2e1046600d456f92e115de00dc57440358466002c3108035038600cc01b8075161e094c0624033961200cc5a740378d6600dc58384290c760e34022403781ea12c490181c6806b1c140d98b391666225c59883c90852154421d85b68067094c020403188620002015c00100561a9c50d402b800210c40008761000210dc0159191015500ae000855b005603340f0835d205210dc2e08167005e2ec437f80b6805f47fc000402b805e000421b857f097a156c2be852b0b8200ac06e80b9006248841ae81df025200cc5118a3f1486094c1ac83c908521534265403394b2294c52d83c9085231b2018c001005e10dc06e80b90b8200ac8bc91ff015600c45118a49148602f4519403194260be4519402f800210dc2bf855b019e00fc81481e1001a0d748ff8d08805700a4000888301a100a6000865b220e07bc441806f235a462c3ac80cb0a5619dc93b80e0804f)) (q (ReplayFast.packedGroup 4 0xf2421483e5103e22843008b21003e2d6c0348b08801300140178003027a0032001c0110002005c00c854f036a006c383800315aa2c1c552843b00122bec43f80251152009c58280990016147c1e486210852423a004caa500322c1c0048ad48007006c00080170a6200640068011025a153c0da84370042130c21d80230006004c059887f00160054290805d14be0f1c67b4003801a0044096801b0032008421d854f0005009e00088a901aa10dc3af91f50bc6487420480570566035c6b54009801a002400ec01d0015008e07780f717120052001c707036a000c0c28b9115c900860018ae6803700440008017231a066c00c800d025a153c0da8437045a00845778b0f16aa037c5a684c308761e9c3d287ab061a10fc3f0876f0016431c24d816b081e2f6200bc00d0022079400c812d000210dc0028027144610ec00b8a4923b246b4005801b01c5008600c800d00024634009887f15de2b1c5aa800b00122c9a00ac01515b900668c28000802b000c57d4011800a00040089185150500460028019151615343838a6714e6094c00684c308760044540851f002a28340d9834101ea028c0628021038d005600e800500222a040008a6100322a2c1e4851f086e10ec227854d0e0e005445480990bde0ddc2148ca70b6d00460028a610002) (q (ReplayFast.packedGroup 1 0x4003800516b6007c1658b210b622cca002c007000600bc5748005001e2a12003c001000600bc5a7852115d2001454280090e8e001c5a383770c42) (ReplayFast.packedGroup 0 0x48c2801d000600bc5a78009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30721 : (runProg 6 (evenMask 217) (s30721,get4 s30721 0) p30721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [12] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h36 h39 h72 h80 h88 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u72 Z1237 72) 88) 120)
  have u86 := (R u120 (R u88 (R u72 Z1243 72) 88) 120)
  have u84 := (R u120 (R u88 (R u72 Z1246 72) 88) 120)
  have u96 := (R u120 (R u88 (R u72 Z1247 72) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u100 := (R u36 Z1818 36)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30721 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3582,Z7827,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5027,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R (R Z2650 u56 56) u60 60),Z7009,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u36 Z161 36),Z3830,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u93 Z1292 93),(R (R Z5259 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2184,Z6496,Z2184,Z2184⟩,⟨Z2963,Z7221,Z2963,Z2963⟩⟩,⟨⟨Z488,Z4229,Z488,Z488⟩,⟨Z1442,(R Z5526 u87 87),Z1442,Z1442⟩,⟨(R u109 Z2318 109),Z6626,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3103 124),Z7524,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4602,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1759 u100 100),Z5966,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2487 u80 80),Z6810,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3376,Z7691,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,(R Z5103 u87 87),Z953,Z953⟩,⟨(R u39 Z2001 39),Z6272,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2754,Z7086,Z2754,Z2754⟩⟩,⟨⟨Z266,Z3877,Z266,Z266⟩,⟨Z1330,(R (R (R (R Z5316 u32 32) u84 84) u86 86) u96 96),Z1330,Z1330⟩,⟨Z2217,Z6534,Z2217,Z2217⟩,⟨Z2989,Z7265,Z2989,Z2989⟩⟩,⟨⟨Z508,(R Z4346 u86 86),Z508,Z508⟩,⟨(R u93 Z1488 93),(R (R Z5602 u32 32) u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2335 45),Z6668,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3202,Z7544,Z3202,Z3202⟩⟩,⟨⟨Z607,Z4703,Z607,Z607⟩,⟨(R u36 Z1822 36),Z6006,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,Z7725,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3718,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z5141 u32 32) u96 96),Z998,Z998⟩,⟨(R u109 Z2110 109),Z6370,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2839 u87 87) u103 103),Z7129,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u39 Z319 39),(R Z4058 u84 84),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1360,(R (R (R Z5367 u32 32) u84 84) u96 96),Z1360,Z1360⟩,⟨(R u36 Z2244 36),Z6556,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u124 Z3030 124),Z7353,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,Z4451,Z541,Z541⟩,⟨(R u29 Z1508 29),Z5700,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6720,Z2382,Z2382⟩,⟨Z3260,Z7583,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4932,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u36 Z1838 36),Z6070,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2532 49),Z6865,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,Z7758,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3762,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1121 u24 24),(R (R (R Z5197 u32 32) u84 84) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2157,Z6412,Z2157,Z2157⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7166,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4146 u32 32) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R Z5448 u86 86),Z1396,Z1396⟩,⟨(R u124 Z2287 124),Z6586,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3085 124),Z7493,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z562,(R (R Z4531 u32 32) u96 96),Z562,Z562⟩,⟨(R u93 Z1595 93),(R (R Z5752 u32 32) u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z6761,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z7609,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4979,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1940,Z6150,Z1940,Z1940⟩,⟨(R u49 Z2586 49),Z6950,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3540,Z7797,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,Z7835,(R u65 Z19 65)⟩,⟨Z906,Z5045,Z906,Z906⟩,⟨Z1976,Z6217,Z1976,Z1976⟩,⟨Z2705,Z7015,Z2705,Z2705⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3850,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1307,(R (R Z5266 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2188,Z6504,Z2188,Z2188⟩,⟨(R Z2970 u60 60),Z7246,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z495,(R Z4262 u84 84),Z495,Z495⟩,⟨(R (R Z1460 u84 84) u96 96),(R (R (R Z5536 u32 32) u87 87) u96 96),(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u109 Z2322 109),Z6634,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7532,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z583 16),Z4619,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R u49 Z2494 49),Z6815,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3422,Z7699,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R Z5109 u87 87),Z960,Z960⟩,⟨(R u39 (R u36 Z2031 36) 39),Z6292,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,⟨(R u120 Z2771 120),Z7090,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u72 Z275 72),Z3881,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1344,(R Z5340 u84 84),Z1344,Z1344⟩,⟨Z2225,Z6538,Z2225,Z2225⟩,⟨Z2999,Z7274,Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4352 u86 86),Z512,Z512⟩,⟨(R u93 Z1492 93),Z5620,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2339 45),Z6678,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3207,Z7551,Z3207,Z3207⟩⟩,⟨⟨(R Z614 u80 80),Z4908,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u36 Z1826 36),Z6014,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2517 113),Z6848,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,Z7736,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R (R Z5147 u32 32) u96 96),Z1005,Z1005⟩,⟨(R u109 Z2122 109),Z6378,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7140,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4077 u32 32) u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1369,(R Z5385 u84 84),Z1369,Z1369⟩,⟨(R u36 Z2253 36),Z6565,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z3034 124),Z7357,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z545,Z4479,Z545,Z545⟩,⟨(R u93 Z1533 93),(R (R Z5720 u32 32) u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6742,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3267,Z7588,Z3267,Z3267⟩⟩,⟨⟨(R Z718 u80 80),(R Z4940 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6082,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2553 113),Z6871,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3509,Z7771,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u24 24),(R Z5213 u86 86),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2161,Z6420,Z2161,Z2161⟩,⟨(R u49 Z2902 49),Z7202,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4165,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R (R (R Z5458 u32 32) u86 86) u96 96),Z1408,Z1408⟩,⟨(R u45 Z2299 45),Z6599,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3090 124),Z7498,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4535 u32 32) u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5802,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u16 Z2445 16),Z6778,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3323,Z7614,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z784 16),Z4993,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1947,Z6168,Z1947,Z1947⟩,⟨(R u49 Z2591 49),Z6958,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3563,Z7803,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7848,(R u65 Z23 65)⟩,⟨(R (R Z931 u84 84) u86 86),(R (R Z5074 u84 84) u87 87),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u39 Z1984 39),Z6244,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2719 113),Z7029,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1315,Z5284,Z1315,Z1315⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨Z2978,Z7251,Z2978,Z2978⟩⟩,⟨⟨Z499,(R (R Z4314 u86 86) u87 87),Z499,Z499⟩,⟨(R u29 Z1477 29),(R Z5554 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6649,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7536,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4655,Z593,Z593⟩,⟨(R (R Z1812 u100 100) u103 103),Z5990,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2505 49),Z6831,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3432,Z7704,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z5122,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u120 Z2070 120),Z6357,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2785 u86 86),Z7096,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z286 72),Z3885,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1349,(R Z5354 u84 84),Z1349,Z1349⟩,⟨Z2236,Z6543,Z2236,Z2236⟩,⟨Z3017,Z7309,Z3017,Z3017⟩⟩,⟨⟨Z524,(R (R (R Z4380 u32 32) u87 87) u96 96),Z524,Z524⟩,⟨(R u93 Z1496 93),(R (R Z5656 u32 32) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6688,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,Z7557,Z3216,Z3216⟩⟩,⟨⟨Z618,Z4919,Z618,Z618⟩,⟨(R u36 Z1830 36),Z6022,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2523 49),Z6852,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3473,Z7742,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z88,Z88⟩,⟨(R Z1015 u24 24),Z5163,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2138,Z6384,Z2138,Z2138⟩,⟨(R u120 Z2878 120),Z7147,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u72 Z386 72),Z4086,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1380,(R Z5410 u84 84),Z1380,Z1380⟩,⟨(R u124 Z2271 124),Z6573,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3044,Z7370,Z3044,Z3044⟩⟩,⟨⟨Z550,Z4507,Z550,Z550⟩,⟨(R u29 Z1564 29),(R (R Z5733 u32 32) u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6751,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u120 Z3292 120),Z7597,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z722,(R Z4946 u84 84),Z722,Z722⟩,⟨(R u109 Z1905 109),Z6131,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2557 113),Z6876,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3528,Z7777,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1260 29),(R Z5221 u86 86),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2173,Z6426,Z2173,Z2173⟩,⟨(R u113 Z2927 113),Z7208,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z466,Z4203,Z466,Z466⟩,⟨Z1412,(R Z5476 u86 86),Z1412,Z1412⟩,⟨(R u45 Z2306 45),Z6604,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3095 124),Z7514,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4547 u32 32) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5841,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u16 Z2455 16),Z6799,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3335,Z7621,Z3335,Z3335⟩⟩,⟨⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R Z5003 u32 32) u96 96),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨Z1951,Z6199,Z1951,Z1951⟩,⟨(R u113 Z2605 113),Z6987,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3569,Z7810,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z5090 u86 86),Z936,Z936⟩,⟨(R u39 Z1993 39),Z6260,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2742,Z7063,Z2742,Z2742⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1323,Z5305,Z1323,Z1323⟩,⟨Z2210,Z6524,Z2210,Z2210⟩,⟨(R u124 Z2985 124),Z7258,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z503,(R (R (R Z4328 u32 32) u86 86) u96 96),Z503,Z503⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z6656,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3172,Z7540,Z3172,Z3172⟩⟩,⟨⟨Z600,Z4675,Z600,Z600⟩,⟨(R Z1817 u103 103),Z6000,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2509 113),Z6838,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7717,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,Z5133,Z991,Z991⟩,⟨Z2083,Z6362,Z2083,Z2083⟩,⟨Z2805,Z7106,Z2805,Z2805⟩⟩,⟨⟨Z300,Z3889,Z300,Z300⟩,⟨Z1356,(R Z5361 u84 84),Z1356,Z1356⟩,⟨Z2240,Z6549,Z2240,Z2240⟩,⟨(R Z3023 u60 60),Z7314,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z533,Z4442,Z533,Z533⟩,⟨Z1500,(R (R Z5662 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6705,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z7578,Z3237,Z3237⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4926 u32 32) u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u36 Z1834 36),Z6046,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,Z7749,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u24 24),Z5177,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2150,Z6400,Z2150,Z2150⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7158,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4102,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1384,(R (R Z5426 u86 86) u87 87),Z1384,Z1384⟩,⟨(R u124 Z2278 124),Z6579,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3081 124),Z7382,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z557,(R (R Z4526 u32 32) u96 96),Z557,Z557⟩,⟨(R u29 Z1568 29),(R (R Z5741 u32 32) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),Z6756,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u120 Z3298 120),Z7605,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z750,(R (R (R Z4955 u32 32) u86 86) u96 96),Z750,Z750⟩,⟨Z1930,Z6139,Z1930,Z1930⟩,⟨(R u49 Z2576 49),Z6893,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3534,Z7789,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3808,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R (R Z5247 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2179,Z6444,Z2179,Z2179⟩,⟨Z2942,Z7214,Z2942,Z2942⟩⟩,⟨⟨Z477,(R (R Z4212 u32 32) u96 96),Z477,Z477⟩,⟨Z1421,(R Z5501 u86 86),Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z6614,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3099 124),Z7518,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z574,(R (R Z4552 u32 32) u96 96),Z574,Z574⟩,⟨Z1730,Z5958,Z1730,Z1730⟩,⟨(R Z2483 u80 80),Z6803,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3352,Z7626,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5010 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1963,Z6203,Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6996,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,Z7818,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,Z7829,(R u1 Z15 1)⟩,⟨Z883,Z5028,Z883,Z883⟩,⟨Z1973,Z6211,Z1973,Z1973⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7010,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z162 u8 8),Z3842,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1293 93),(R (R Z5261 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,Z6498,Z2185,Z2185⟩,⟨Z2965,Z7238,Z2965,Z2965⟩⟩,⟨⟨Z489,Z4234,Z489,Z489⟩,⟨(R u124 Z1443 124),(R Z5531 u87 87),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),Z6628,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3104 124),Z7525,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z579,Z4603,Z579,Z579⟩,⟨(R Z1760 u100 100),Z5968,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2490 49),Z6811,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3382,Z7692,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,(R (R (R Z5104 u32 32) u87 87) u96 96),Z954,Z954⟩,⟨(R u39 Z2002 39),Z6274,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2757 u56 56),Z7087,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z267,Z3878,Z267,Z267⟩,⟨Z1332,(R (R Z5322 u84 84) u86 86),Z1332,Z1332⟩,⟨Z2220,Z6535,Z2220,Z2220⟩,⟨Z2990,Z7266,Z2990,Z2990⟩⟩,⟨⟨Z509,(R Z4347 u86 86),Z509,Z509⟩,⟨(R u93 Z1489 93),(R (R Z5603 u32 32) u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6670,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3203,Z7545,Z3203,Z3203⟩⟩,⟨⟨Z611,Z4706,Z611,Z611⟩,⟨(R u36 Z1823 36),Z6008,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3462,Z7733,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R (R Z5142 u32 32) u96 96),Z999,Z999⟩,⟨(R u109 Z2115 109),Z6372,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2867 120),Z7137,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4063 u86 86),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1363,(R (R (R Z5368 u32 32) u84 84) u96 96),Z1363,Z1363⟩,⟨Z2246,Z6560,Z2246,Z2246⟩,⟨(R u124 Z3031 124),Z7354,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,(R (R Z4470 u32 32) u96 96),Z542,Z542⟩,⟨(R u29 Z1509 29),Z5701,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6726,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3261,Z7584,Z3261,Z3261⟩⟩,⟨⟨Z671,Z4936,Z671,Z671⟩,⟨(R u36 Z1839 36),Z6074,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2550 113),Z6868,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7761,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3763,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R Z5203 u84 84),Z1167,Z1167⟩,⟨Z2158,Z6415,Z2158,Z2158⟩,⟨(R u120 Z2887 120),Z7169,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4147 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z5449 u86 86),Z1402,Z1402⟩,⟨(R Z2290 u100 100),Z6588,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3086 124),Z7494,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z563,(R (R Z4532 u32 32) u96 96),Z563,Z563⟩,⟨(R (R Z1604 u87 87) u96 96),Z5797,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R Z2433 u103 103),Z6763,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3317,Z7611,Z3317,Z3317⟩⟩,⟨⟨Z776,(R (R Z4980 u32 32) u96 96),Z776,Z776⟩,⟨Z1943,Z6154,Z1943,Z1943⟩,⟨(R u49 Z2588 49),Z6951,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3542,Z7798,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7844,(R u65 Z20 65)⟩,⟨Z907,Z5056,Z907,Z907⟩,⟨(R u39 Z1978 39),Z6224,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2708 113),Z7017,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R (R Z5267 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2189,Z6505,Z2189,Z2189⟩,⟨(R u124 Z2973 124),Z7248,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z496,(R (R (R Z4270 u32 32) u84 84) u96 96),Z496,Z496⟩,⟨(R u29 Z1469 29),(R (R (R Z5537 u32 32) u87 87) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6636,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7533,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 Z584 16),Z4649,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u49 Z2496 49),Z6817,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3424,Z7700,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z962,(R Z5110 u87 87),Z962,Z962⟩,⟨(R u39 Z2032 39),Z6349,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2772 120),Z7091,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u72 Z277 72),Z3882,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1345,(R (R (R Z5341 u32 32) u84 84) u96 96),Z1345,Z1345⟩,⟨Z2229,Z6540,Z2229,Z2229⟩,⟨Z3011,Z7277,Z3011,Z3011⟩⟩,⟨⟨Z518,(R Z4367 u86 86),Z518,Z518⟩,⟨(R u93 Z1493 93),Z5623,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3208,Z7552,Z3208,Z3208⟩⟩,⟨⟨Z615,(R (R Z4910 u32 32) u96 96),Z615,Z615⟩,⟨(R u36 Z1827 36),Z6016,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2519 113),Z6849,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,Z7739,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5158,Z1009,Z1009⟩,⟨(R u109 Z2128 109),Z6380,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2874 120),Z7144,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4078 u32 32) u96 96),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1370,(R Z5397 u84 84),Z1370,Z1370⟩,⟨Z2255,Z6568,Z2255,Z2255⟩,⟨(R u124 Z3035 124),Z7362,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z546,Z4487,Z546,Z546⟩,⟨(R u93 Z1536 93),(R (R Z5723 u32 32) u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6743,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R (R Z3285 u56 56) u60 60),Z7589,(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4941 u32 32) u84 84) u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u45 Z1879 45),Z6100,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2554 113),Z6873,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3510,Z7774,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z5215 u86 86),Z1174,Z1174⟩,⟨Z2162,Z6421,Z2162,Z2162⟩,⟨(R u49 Z2907 49),Z7204,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4166,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R (R (R Z5459 u32 32) u86 86) u96 96),Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6600,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3092 124),Z7500,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z567,(R (R Z4536 u32 32) u96 96),Z567,Z567⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5805,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u16 Z2451 16),Z6793,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3325,Z7617,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z790 16),Z4996,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1948,Z6180,Z1948,Z1948⟩,⟨(R u113 Z2602 113),Z6960,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3564,Z7805,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R Z5077 u32 32) u84 84) u96 96),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u39 Z1987 39),Z6252,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2720 113),Z7031,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5298,Z1317,Z1317⟩,⟨Z2199,Z6512,Z2199,Z2199⟩,⟨Z2979,Z7253,Z2979,Z2979⟩⟩,⟨⟨Z500,(R Z4319 u86 86),Z500,Z500⟩,⟨(R u29 Z1478 29),(R Z5576 u87 87),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2328 109),Z6651,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7537,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4667,Z594,Z594⟩,⟨(R (R Z1813 u100 100) u103 103),Z5992,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2506 113),Z6832,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,Z7706,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z5127 u32 32) u96 96),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u72 Z2071 72),Z6358,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2787,Z7099,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z288 72),Z3886,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1353,(R Z5356 u84 84),Z1353,Z1353⟩,⟨Z2237,Z6544,Z2237,Z2237⟩,⟨Z3018,Z7310,Z3018,Z3018⟩⟩,⟨⟨Z525,(R Z4402 u87 87),Z525,Z525⟩,⟨(R u93 Z1497 93),(R (R Z5657 u32 32) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6692,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3232,Z7559,Z3232,Z3232⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4921 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u36 Z1831 36),Z6024,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u49 Z2524 49),Z6855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3475,Z7743,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5164,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2139,Z6392,Z2139,Z2139⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7151,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4087,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1381,(R (R Z5419 u86 86) u87 87),Z1381,Z1381⟩,⟨Z2272,Z6574,Z2272,Z2272⟩,⟨Z3051,Z7371,Z3051,Z3051⟩⟩,⟨⟨Z551,(R (R Z4518 u32 32) u96 96),Z551,Z551⟩,⟨(R u29 Z1565 29),(R (R Z5736 u32 32) u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6753,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3293,Z7600,Z3293,Z3293⟩⟩,⟨⟨Z724,(R Z4947 u84 84),Z724,Z724⟩,⟨(R u109 Z1906 109),Z6132,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2558 113),Z6877,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3530,Z7778,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),(R (R (R Z5224 u32 32) u87 87) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2176,Z6428,Z2176,Z2176⟩,⟨(R u113 Z2928 113),Z7209,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z471,(R (R Z4209 u32 32) u96 96),Z471,Z471⟩,⟨Z1413,(R Z5489 u86 86),Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z6606,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3096 124),Z7515,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4548 u32 32) u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2456,Z6800,Z2456,Z2456⟩,⟨Z3337,Z7622,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5005 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1960,Z6200,Z1960,Z1960⟩,⟨(R u113 Z2612 113),Z6992,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3570,Z7811,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,(R (R (R Z5091 u32 32) u86 86) u96 96),Z941,Z941⟩,⟨(R u39 Z1996 39),Z6264,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2743,Z7082,Z2743,Z2743⟩⟩,⟨⟨Z255,Z3874,Z255,Z255⟩,⟨Z1327,Z5306,Z1327,Z1327⟩,⟨Z2211,Z6528,Z2211,Z2211⟩,⟨(R u124 Z2986 124),Z7259,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z504,(R Z4336 u86 86),Z504,Z504⟩,⟨(R u93 Z1485 93),Z5593,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z6658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3181,Z7541,Z3181,Z3181⟩⟩,⟨⟨Z601,Z4689,Z601,Z601⟩,⟨(R u36 Z1819 36),Z6001,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2510 113),Z6839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,Z7718,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z5136,Z992,Z992⟩,⟨(R u45 Z2084 45),Z6366,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2807 39),Z7120,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z314,Z3891,Z314,Z314⟩,⟨Z1357,(R Z5362 u84 84),Z1357,Z1357⟩,⟨Z2241,Z6550,Z2241,Z2241⟩,⟨(R u124 Z3026 124),Z7321,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z534,Z4446,Z534,Z534⟩,⟨(R u29 Z1505 29),Z5674,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6707,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3256,Z7580,Z3256,Z3256⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4928,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u36 Z1835 36),Z6049,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2529 49),Z6862,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3493,Z7750,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1117 u24 24),Z5182,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2151,Z6406,Z2151,Z2151⟩,⟨(R u120 Z2883 120),Z7162,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4126 u84 84),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1385,(R (R Z5430 u86 86) u87 87),Z1385,Z1385⟩,⟨(R u124 Z2280 124),Z6580,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3082 124),Z7390,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z559,(R (R Z4527 u32 32) u96 96),Z559,Z559⟩,⟨(R u29 Z1569 29),(R (R Z5742 u32 32) u96 96),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6757,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u124 (R u120 Z3301 120) 124),Z7606,(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4959 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1931,Z6140,Z1931,Z1931⟩,⟨(R u49 Z2577 49),Z6907,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3536,Z7790,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5249,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2181,Z6447,Z2181,Z2181⟩,⟨Z2946,Z7216,Z2946,Z2946⟩⟩,⟨⟨Z478,Z4219,Z478,Z478⟩,⟨Z1427,(R (R (R Z5510 u32 32) u87 87) u96 96),Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6616,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3100 124),Z7521,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z575,Z4595,Z575,Z575⟩,⟨Z1737,Z5960,Z1737,Z1737⟩,⟨(R Z2484 u80 80),Z6804,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3357,Z7629,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5011 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1967,Z6204,Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z7001,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3578,Z7819,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3591,Z7831,(R u1 Z16 1)⟩,⟨Z894,Z5040,Z894,Z894⟩,⟨Z1974,Z6212,Z1974,Z1974⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7012,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u72 Z172 72),Z3843,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u93 Z1299 93),(R (R Z5262 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2186,Z6500,Z2186,Z2186⟩,⟨Z2966,Z7241,Z2966,Z2966⟩⟩,⟨⟨Z491,Z4235,Z491,Z491⟩,⟨(R u124 Z1449 124),(R (R (R Z5533 u32 32) u87 87) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),Z6630,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7526,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z581,Z4604,Z581,Z581⟩,⟨(R Z1761 u100 100),Z5974,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2492 49),Z6812,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3412,Z7696,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z957,(R Z5106 u87 87),Z957,Z957⟩,⟨(R u39 Z2003 39),Z6288,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 Z2762 120),Z7088,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z269 u8 8),Z3879,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1333,(R (R (R (R Z5329 u32 32) u84 84) u87 87) u96 96),Z1333,Z1333⟩,⟨Z2223,Z6536,Z2223,Z2223⟩,⟨Z2991,Z7268,Z2991,Z2991⟩⟩,⟨⟨Z510,(R Z4350 u86 86),Z510,Z510⟩,⟨(R u93 Z1490 93),(R (R Z5606 u32 32) u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6672,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3205,Z7546,Z3205,Z3205⟩⟩,⟨⟨(R Z612 u80 80),Z4707,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u36 Z1824 36),Z6010,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2515 113),Z6844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3463,Z7734,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3721,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R (R Z5143 u32 32) u96 96),Z1003,Z1003⟩,⟨(R u109 Z2116 109),Z6375,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2869 120),Z7138,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4067 u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1364,(R (R (R Z5371 u32 32) u84 84) u96 96),Z1364,Z1364⟩,⟨(R u36 Z2247 36),Z6562,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u124 Z3032 124),Z7355,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z543,(R (R Z4471 u32 32) u96 96),Z543,Z543⟩,⟨(R u29 Z1510 29),(R (R Z5718 u32 32) u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6734,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3263,Z7586,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4938 u84 84) u87 87),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u36 Z1840 36),Z6076,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,Z7769,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),(R Z5210 u86 86),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2159,Z6416,Z2159,Z2159⟩,⟨Z2893,Z7179,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4148 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R (R Z5455 u32 32) u86 86) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z6592,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3087 124),Z7495,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z564,(R (R Z4533 u32 32) u96 96),Z564,Z564⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5800,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2435,Z6765,Z2435,Z2435⟩,⟨Z3319,Z7612,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z778 16),Z4985,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1945,Z6156,Z1945,Z1945⟩,⟨(R u49 Z2589 49),Z6953,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3543,Z7799,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7845,(R u65 Z21 65)⟩,⟨Z929,(R (R Z5062 u32 32) u96 96),Z929,Z929⟩,⟨(R u39 Z1981 39),Z6231,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u113 Z2713 113),Z7018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1310,Z5279,Z1310,Z1310⟩,⟨Z2191,Z6506,Z2191,Z2191⟩,⟨(R u124 Z2975 124),Z7249,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z497,(R Z4290 u84 84),Z497,Z497⟩,⟨(R u29 Z1473 29),(R (R (R Z5540 u32 32) u87 87) u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6644,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7534,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z585,Z4650,Z585,Z585⟩,⟨(R u39 (R u36 Z1770 36) 39),Z5986,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u49 Z2497 49),Z6829,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3427,Z7701,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R Z5113 u87 87),Z982,Z982⟩,⟨(R u39 (R u36 Z2035 36) 39),Z6350,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨(R u120 Z2774 120),Z7092,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z282,Z3883,Z282,Z282⟩,⟨Z1347,(R Z5347 u84 84),Z1347,Z1347⟩,⟨Z2232,Z6541,Z2232,Z2232⟩,⟨Z3012,Z7285,Z3012,Z3012⟩⟩,⟨⟨Z519,(R (R (R Z4378 u32 32) u87 87) u96 96),Z519,Z519⟩,⟨(R u93 Z1494 93),Z5638,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z7554,Z3209,Z3209⟩⟩,⟨⟨(R Z616 u80 80),Z4912,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u36 Z1828 36),Z6018,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2521 113),Z6850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3470,Z7740,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u24 24),Z5159,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z2133,Z6381,Z2133,Z2133⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7145,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4079 u32 32) u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1374,(R Z5398 u84 84),Z1374,Z1374⟩,⟨(R u36 Z2257 36),Z6570,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3038,Z7363,Z3038,Z3038⟩⟩,⟨⟨Z547,Z4494,Z547,Z547⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5724 u32 32) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u45 Z2394 45),Z6748,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R (R Z3286 u32 32) u56 56) u60 60),Z7592,(R (R (R Z3286 u32 32) u56 56) u60 60),(R (R (R Z3286 u32 32) u56 56) u60 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4943 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u45 Z1880 45),Z6126,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,Z7775,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z5216 u86 86),Z1254,Z1254⟩,⟨Z2170,Z6422,Z2170,Z2170⟩,⟨(R u49 Z2908 49),Z7206,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z455,Z4170,Z455,Z455⟩,⟨Z1410,(R (R (R Z5462 u32 32) u86 86) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6602,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3093 124),Z7512,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z568,(R (R Z4545 u32 32) u96 96),Z568,Z568⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5806,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u16 Z2453 16),Z6795,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),Z4997,(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨Z1949,Z6192,Z1949,Z1949⟩,⟨(R u113 Z2603 113),Z6963,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,Z7807,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3652,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),(R Z5083 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1989 39),Z6254,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2731,Z7039,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,Z5301,Z1321,Z1321⟩,⟨Z2205,Z6514,Z2205,Z2205⟩,⟨(R u124 Z2983 124),Z7254,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z501,(R (R (R Z4326 u32 32) u86 86) u96 96),Z501,Z501⟩,⟨(R u29 Z1480 29),(R Z5579 u87 87),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2329,Z6652,Z2329,Z2329⟩,⟨Z3158,Z7538,Z3158,Z3158⟩⟩,⟨⟨Z595,Z4671,Z595,Z595⟩,⟨(R (R Z1814 u100 100) u103 103),Z5996,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2507 113),Z6833,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,Z7711,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),Z5129,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6359,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u39 Z2801 39),Z7102,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z291,Z3887,Z291,Z291⟩,⟨Z1354,(R Z5357 u84 84),Z1354,Z1354⟩,⟨Z2238,Z6546,Z2238,Z2238⟩,⟨(R Z3020 u60 60),Z7311,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z530,(R (R Z4426 u32 32) u96 96),Z530,Z530⟩,⟨(R u93 Z1498 93),(R (R Z5658 u32 32) u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2361 109),Z6700,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3234,Z7560,Z3234,Z3234⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4923 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u36 Z1832 36),Z6026,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2525 49),Z6856,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,Z7747,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3741,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z5172,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2144,Z6396,Z2144,Z2144⟩,⟨(R u120 Z2880 120),Z7152,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4094,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1382,(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96),Z1382,Z1382⟩,⟨(R u124 Z2274 124),Z6576,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3079 124),Z7376,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z555,(R (R Z4519 u32 32) u96 96),Z555,Z555⟩,⟨(R u29 Z1566 29),(R (R Z5737 u32 32) u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),Z6754,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z7601,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4951 u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1920 u103 103),Z6134,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2574,Z6880,Z2574,Z2574⟩,⟨Z3531,Z7781,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1266 29),(R (R Z5236 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2177,Z6429,Z2177,Z2177⟩,⟨(R u113 Z2933 113),Z7210,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z472,(R (R Z4210 u32 32) u96 96),Z472,Z472⟩,⟨Z1415,(R Z5494 u86 86),Z1415,Z1415⟩,⟨(R u45 Z2312 45),Z6608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3097 124),Z7516,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4550 u32 32) u96 96),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1712,Z5954,Z1712,Z1712⟩,⟨Z2466,Z6801,Z2466,Z2466⟩,⟨Z3339,Z7623,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5006 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1961,Z6201,Z1961,Z1961⟩,⟨(R u113 Z2613 113),Z6993,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,Z7814,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R Z5093 u86 86),Z942,Z942⟩,⟨(R u39 Z1998 39),Z6266,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2751,Z7084,Z2751,Z2751⟩⟩,⟨⟨Z257,Z3875,Z257,Z257⟩,⟨Z1328,Z5312,Z1328,Z1328⟩,⟨Z2212,Z6532,Z2212,Z2212⟩,⟨(R u124 Z2987 124),Z7261,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z506,(R Z4343 u86 86),Z506,Z506⟩,⟨(R u93 Z1486 93),(R (R Z5599 u32 32) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z6660,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3182,Z7542,Z3182,Z3182⟩⟩,⟨⟨Z605,Z4692,Z605,Z605⟩,⟨(R u36 Z1820 36),Z6002,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2511 113),Z6840,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3456,Z7722,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,Z5137,Z993,Z993⟩,⟨(R u45 Z2090 45),Z6367,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u120 Z2815 120),Z7122,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u39 Z316 39),Z3892,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1358,(R (R (R Z5364 u32 32) u84 84) u96 96),Z1358,Z1358⟩,⟨Z2242,Z6552,Z2242,Z2242⟩,⟨(R u124 Z3028 124),Z7347,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,Z4447,Z536,Z536⟩,⟨(R u29 Z1506 29),Z5678,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2365 109),Z6708,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,Z7581,Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4930,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u36 Z1836 36),Z6062,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2530 49),Z6863,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,Z7753,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1119 u24 24),Z5185,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2152,Z6408,Z2152,Z2152⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7163,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4138,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1394,(R (R (R Z5432 u32 32) u86 86) u96 96),Z1394,Z1394⟩,⟨Z2281,Z6582,Z2281,Z2281⟩,⟨(R u124 Z3083 124),Z7490,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z560,(R (R Z4528 u32 32) u96 96),Z560,Z560⟩,⟨(R u93 Z1591 93),(R (R Z5745 u32 32) u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),Z6758,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3302 124),Z7607,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4965 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1936,Z6146,Z1936,Z1936⟩,⟨(R u49 Z2578 49),Z6909,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3538,Z7793,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z149,Z3813,Z149,Z149⟩,⟨(R u93 Z1286 93),Z5253,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6448,Z2182,Z2182⟩,⟨Z2952,Z7219,Z2952,Z2952⟩⟩,⟨⟨Z483,Z4226,Z483,Z483⟩,⟨(R Z1437 u60 60),(R Z5516 u87 87),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2316 109),Z6620,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3101 124),Z7522,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4598,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R Z2485 u80 80),Z6805,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3373,Z7688,Z3373,Z3373⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5022,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1969,Z6205,Z1969,Z1969⟩,⟨(R u113 Z2617 113),Z7002,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3579,Z7823,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7833,(R u1 Z18 1)⟩,⟨Z896,Z5042,Z896,Z896⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z7013,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3847,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1304,(R (R Z5263 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2187,Z6502,Z2187,Z2187⟩,⟨(R Z2968 u60 60),Z7242,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z492,Z4247,Z492,Z492⟩,⟨(R u124 Z1455 124),(R (R (R Z5535 u32 32) u87 87) u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2321 109),Z6632,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7531,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z582 16),Z4615,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1762 u100 100),Z5976,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2493 49),Z6813,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3417,Z7697,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨Z959,(R Z5108 u87 87),Z959,Z959⟩,⟨Z2030,Z6291,Z2030,Z2030⟩,⟨(R u120 Z2763 120),Z7089,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z270 u8 8),Z3880,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1343,(R (R Z5335 u84 84) u87 87),Z1343,Z1343⟩,⟨Z2224,Z6537,Z2224,Z2224⟩,⟨Z2997,Z7269,Z2997,Z2997⟩⟩,⟨⟨Z511,(R Z4351 u86 86),Z511,Z511⟩,⟨(R u93 Z1491 93),(R (R Z5607 u32 32) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6674,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3206,Z7548,Z3206,Z3206⟩⟩,⟨⟨(R Z613 u80 80),Z4731,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u36 Z1825 36),Z6012,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2516 113),Z6847,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,Z7735,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z5146 u32 32) u96 96),Z1004,Z1004⟩,⟨(R u109 Z2121 109),Z6376,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7139,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u72 Z328 72),Z4070,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1368,(R (R (R Z5372 u32 32) u84 84) u96 96),Z1368,Z1368⟩,⟨Z2249,Z6564,Z2249,Z2249⟩,⟨(R u124 Z3033 124),Z7356,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z544,(R (R Z4472 u32 32) u96 96),Z544,Z544⟩,⟨(R u93 Z1532 93),(R (R Z5719 u32 32) u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6737,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3264,Z7587,Z3264,Z3264⟩⟩,⟨⟨Z696,(R Z4939 u84 84),Z696,Z696⟩,⟨Z1871,Z6078,Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z6870,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z7770,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5211 u32 32) u86 86) u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2160,Z6418,Z2160,Z2160⟩,⟨(R u49 Z2895 49),Z7181,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z441 65),Z4162,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R (R (R Z5457 u32 32) u86 86) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3088 124),Z7496,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z565,(R (R Z4534 u32 32) u96 96),Z565,Z565⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5801,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2442 16),Z6772,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3320,Z7613,Z3320,Z3320⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4991 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1946,Z6167,Z1946,Z1946⟩,⟨(R u49 Z2590 49),Z6954,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3559,Z7802,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7846,(R u65 Z22 65)⟩,⟨(R (R Z930 u84 84) u86 86),Z5068,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u39 Z1983 39),Z6232,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2714 113),Z7027,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1311,Z5283,Z1311,Z1311⟩,⟨Z2197,Z6508,Z2197,Z2197⟩,⟨(R u124 Z2976 124),Z7250,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,(R Z4294 u84 84),Z498,Z498⟩,⟨(R u29 Z1475 29),(R (R (R Z5541 u32 32) u87 87) u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z6648,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7535,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z589,Z4651,Z589,Z589⟩,⟨Z1811,Z5988,Z1811,Z1811⟩,⟨(R u49 Z2502 49),Z6830,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3430,Z7702,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5116 u32 32) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u36 Z2041 36),Z6352,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2777,Z7094,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z284 72),Z3884,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1348,(R (R (R Z5352 u32 32) u84 84) u96 96),Z1348,Z1348⟩,⟨Z2235,Z6542,Z2235,Z2235⟩,⟨Z3016,Z7290,Z3016,Z3016⟩⟩,⟨⟨Z522,(R (R (R Z4379 u32 32) u87 87) u96 96),Z522,Z522⟩,⟨(R u93 Z1495 93),(R (R Z5654 u32 32) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2358 109),Z6684,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z7556,Z3211,Z3211⟩⟩,⟨⟨(R Z617 u80 80),Z4916,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u36 Z1829 36),Z6020,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2522,Z6851,Z2522,Z2522⟩,⟨Z3472,Z7741,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨(R Z1011 u24 24),Z5160,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2136,Z6382,Z2136,Z2136⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7146,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z4080 u32 32) u96 96),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1376,(R Z5403 u84 84),Z1376,Z1376⟩,⟨(R u36 Z2260 36),Z6572,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3043,Z7364,Z3043,Z3043⟩⟩,⟨⟨Z548,Z4495,Z548,Z548⟩,⟨Z1553,(R (R Z5732 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6750,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3291 124),Z7594,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4945 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6130,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2556 113),Z6875,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3527,Z7776,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R Z5217 u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2172,Z6424,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z7207,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R Z4195 u86 86),Z459,Z459⟩,⟨Z1411,(R (R (R Z5463 u32 32) u86 86) u96 96),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6603,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3094 124),Z7513,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z569,(R (R Z4546 u32 32) u96 96),Z569,Z569⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5816,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u16 Z2454 16),Z6798,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3333,Z7620,Z3333,Z3333⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5000,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1950,Z6198,Z1950,Z1950⟩,⟨(R u113 Z2604 113),Z6983,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3568,Z7808,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z934 u86 86),(R (R Z5088 u86 86) u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1990 39),Z6256,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2734,Z7054,Z2734,Z2734⟩⟩,⟨⟨Z244,Z3868,Z244,Z244⟩,⟨Z1322,Z5302,Z1322,Z1322⟩,⟨Z2209,Z6518,Z2209,Z2209⟩,⟨(R u124 Z2984 124),Z7257,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z502,(R (R (R Z4327 u32 32) u86 86) u96 96),Z502,Z502⟩,⟨(R u29 Z1483 29),(R (R Z5587 u32 32) u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z6654,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,Z7539,Z3169,Z3169⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R Z1815 u100 100),Z5998,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2508 113),Z6834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,Z7714,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z988 u87 87),Z5132,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6360,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z2802,Z7103,Z2802,Z2802⟩⟩,⟨⟨(R Z298 u86 86),Z3888,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨Z2239,Z6548,Z2239,Z2239⟩,⟨(R Z3021 u60 60),Z7312,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z531,(R (R Z4427 u32 32) u96 96),Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R Z5661 u32 32) u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2362 109),Z6704,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3235,Z7563,Z3235,Z3235⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4924,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u36 Z1833 36),Z6028,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2526 49),Z6857,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z7748,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z5173,Z1114,Z1114⟩,⟨Z2146,Z6399,Z2146,Z2146⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7154,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R u72 Z392 72),Z4098,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1383,(R (R Z5422 u86 86) u87 87),Z1383,Z1383⟩,⟨Z2275,Z6578,Z2275,Z2275⟩,⟨(R u124 Z3080 124),Z7377,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z556,(R (R Z4520 u32 32) u96 96),Z556,Z556⟩,⟨(R u29 Z1567 29),(R (R Z5738 u32 32) u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),Z6755,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3296 124),Z7604,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z741,(R Z4954 u86 86),Z741,Z741⟩,⟨Z1924,Z6138,Z1924,Z1924⟩,⟨Z2575,Z6882,Z2575,Z2575⟩,⟨Z3533,Z7786,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1267 29),Z5242,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2178,Z6430,Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z7213,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,(R (R Z4211 u32 32) u96 96),Z475,Z475⟩,⟨Z1416,(R Z5498 u86 86),Z1416,Z1416⟩,⟨(R u109 Z2313 109),Z6610,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3098 124),Z7517,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z573,(R (R Z4551 u32 32) u96 96),Z573,Z573⟩,⟨(R u36 Z1723 36),Z5956,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2482,Z6802,Z2482,Z2482⟩,⟨Z3351,Z7625,Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5007 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1962,Z6202,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6994,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3574,Z7816,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5096 u86 86),Z943,Z943⟩,⟨(R u39 Z1999 39),Z6268,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2752,Z7085,Z2752,Z2752⟩⟩,⟨⟨Z264,Z3876,Z264,Z264⟩,⟨Z1329,(R (R Z5314 u84 84) u86 86),Z1329,Z1329⟩,⟨Z2214,Z6533,Z2214,Z2214⟩,⟨(R u124 Z2988 124),Z7262,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z507,(R Z4345 u86 86),Z507,Z507⟩,⟨(R u93 Z1487 93),(R (R Z5601 u32 32) u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3183,Z7543,Z3183,Z3183⟩⟩,⟨⟨Z606,Z4702,Z606,Z606⟩,⟨(R u36 Z1821 36),Z6004,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2512 113),Z6841,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3458,Z7723,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R (R Z5139 u32 32) u96 96),Z997,Z997⟩,⟨Z2107,Z6368,Z2107,Z2107⟩,⟨(R u120 Z2818 120),Z7123,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z317,Z4050,Z317,Z317⟩,⟨Z1359,(R (R (R Z5366 u32 32) u84 84) u96 96),Z1359,Z1359⟩,⟨Z2243,Z6554,Z2243,Z2243⟩,⟨(R u124 Z3029 124),Z7352,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z539,Z4450,Z539,Z539⟩,⟨(R u29 Z1507 29),Z5693,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2381,Z6712,Z2381,Z2381⟩,⟨Z3259,Z7582,Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4931,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u36 Z1837 36),Z6068,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2531 49),Z6864,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,Z7754,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1120,(R (R Z5194 u84 84) u87 87),Z1120,Z1120⟩,⟨Z2156,Z6409,Z2156,Z2156⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7165,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z406,(R (R Z4145 u32 32) u96 96),Z406,Z406⟩,⟨Z1395,(R (R (R Z5443 u32 32) u86 86) u96 96),Z1395,Z1395⟩,⟨(R u124 Z2284 124),Z6584,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3084 124),Z7492,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z561,(R (R Z4530 u32 32) u96 96),Z561,Z561⟩,⟨(R u93 Z1592 93),(R (R Z5746 u32 32) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),Z6759,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u120 Z3304 120),Z7608,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4968 u32 32) u87 87) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1937,Z6148,Z1937,Z1937⟩,⟨(R u49 Z2579 49),Z6948,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3539,Z7795,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3823,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u93 Z1287 93),Z5256,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2183,Z6494,Z2183,Z2183⟩,⟨Z2956,Z7220,Z2956,Z2956⟩⟩,⟨⟨Z486,Z4227,Z486,Z486⟩,⟨(R (R Z1438 u32 32) u60 60),(R (R (R Z5521 u32 32) u87 87) u96 96),(R (R Z1438 u32 32) u60 60),(R (R Z1438 u32 32) u60 60)⟩,⟨(R u109 Z2317 109),Z6625,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3102 124),Z7523,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4599,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1756,Z5964,Z1756,Z1756⟩,⟨(R Z2486 u80 80),Z6807,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3375,Z7689,Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5023,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1971,Z6208,Z1971,Z1971⟩,⟨Z2628,Z7008,Z2628,Z2628⟩,⟨Z3581,Z7825,Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30721 ok30721)
