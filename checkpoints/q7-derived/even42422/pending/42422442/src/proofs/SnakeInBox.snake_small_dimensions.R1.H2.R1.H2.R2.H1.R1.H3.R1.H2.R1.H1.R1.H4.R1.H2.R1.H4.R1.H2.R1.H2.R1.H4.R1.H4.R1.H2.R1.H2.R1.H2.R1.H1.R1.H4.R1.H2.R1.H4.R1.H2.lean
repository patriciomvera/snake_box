import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s31470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 9445840959008353992772) (lf 57349)) (node (lf 11611234443) (lf 8855220867485170778140) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 9372026976508780085344) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 9445471633052583362572) (lf 16040960235) (lf 16040960235))) (node (node (lf 900803497552822404) (lf 1143997876692082712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460911) (lf 8264961094718503436332) (lf 12953460911) (lf 12953460911)) (node (lf 8929188018558074372242) (lf 1153059503383511062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177905) (lf 7231952417295469838350) (lf 16175177905) (lf 16175177905))) (node (node (lf 810733705035399300) (lf 1080969474624847936) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 119311441666201) (lf 1130531064315183192) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513900345131228) (lf 8781442902787499622436) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092317) (lf 7084324427007554584600) (lf 6510092317) (lf 6510092317)) (node (lf 8657575985) (lf 112163071557696) (lf 8657575985) (lf 8657575985)) (node (lf 1892515) (lf 7969741112153366380552) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 9002893910262034235440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3244397) (lf 9445831952908610863174) (lf 1335443)) (node (lf 97318390243469) (lf 7527136358968959959068) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679563) (lf 1130512367248523272) (lf 1679563) (lf 1679563)) (node (lf 139104396091621) (lf 8707691942095406694412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093893) (lf 1080949679992627228) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 8265096202707324796972) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832804037) (lf 1130511269750145062) (lf 14832804037) (lf 14832804037)) (node (lf 64329148440629) (lf 9445624756539425865742) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14429659287) (lf 1135017068199903304) (lf 14429659287) (lf 14429659287)) (node (lf 1564843) (lf 8855301945472603127860) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1153059509154873452) (lf 1810643) (lf 1810643)) (node (lf 1148555360443678910) (lf 8560262117887677497380) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12148121765) (lf 6715425574329711493144) (lf 12148121765) (lf 12148121765)) (node (lf 680003) (lf 138551351017536) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7969822176946659196936) (lf 6778560549) (lf 6778560549)) (node (lf 3178801) (lf 9445804919216218685488) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 9445831971600308535400) (lf 13221601413)) (node (lf 25841409253391) (lf 112160655638556) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738445) (lf 1130531059214909452) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538450182190) (lf 8781695091172493295628) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3288457229) (lf 13087637548) (lf 3288457229) (lf 3288457229)) (node (lf 65424633258023) (lf 8264952088618760306734) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1130537658700693552) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975260727) (lf 7305658333195195957270) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 48932092846103) (lf 14227767363) (lf 48932092846103) (lf 48932092846103)) (node (lf 8389107741) (lf 9298167918430513791028) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 6124958618387998687240) (lf 6241755165) (lf 6241755165)) (node (lf 141304358904001) (lf 7305793449980110340134) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12282290311) (lf 9298059816646293913624) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 8781541966586139164680) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 8707836081472738623544) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3178881) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715651726) (lf 139648446742556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1974477) (lf 1130533258372415502) (lf 1974477) (lf 1974477)) (node (lf 70926084186161) (lf 6493992582353198022670) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10537345171) (lf 900819991971561526) (lf 10537345171) (lf 10537345171)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1130522266879852612) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 8560262110191096102934) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 1135039058432458864) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9298077847537477845046) (lf 8523341879) (lf 8523341879)) (node (lf 12987084341976450695256) (lf 7969669054559328321544) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3514795) (lf 9445795906519405789222) (lf 3514795) (lf 3514795))) (node (node (lf 15637815461) (lf 139648178307096) (lf 15637815461) (lf 15637815461)) (node (lf 48933166964805) (lf 8855446078252865290324) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 9445804897225986129928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440973) (lf 9076689904751377694788) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 9002983994349209714758) (lf 1106053)) (node (lf 1417261) (lf 7527082315773431414812) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 9445480640251838119948) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 864780749122306076) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 8855301941074556616748) (lf 16174686381) (lf 16174686381)) (node (lf 12544200349672429731908) (lf 1130511269615927332) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17248952497) (lf 8781478919489890746382) (lf 17248952497) (lf 17248952497))) (node (node (lf 954862087519223940) (lf 13087801408) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 864792845495992472) (lf 9298239972726016966702) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638600) (lf 1130537661385048152) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9335178535360133824700) (lf 7231952429390097743908) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794689) (lf 94568200896536) (lf 794689) (lf 794689)) (node (lf 141300197728433) (lf 116561118134336) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990851) (lf 6789194527430081380360) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 8560181059691454447664) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3285391) (lf 9003056061838852423768) (lf 872488965)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124504285601153092) (lf 1130534357481406472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590573) (lf 8707745985290935238668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 1134996726765027356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170917) (lf 8265105209906579554348) (lf 12148170917) (lf 12148170917)) (node (lf 65426915254343) (lf 1130533259983028262) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101521842143284) (lf 9445705821332718682126) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14429642899) (lf 1008918477656555596) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 8265042163909842763828) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1130538762775740532) (lf 2056403) (lf 2056403)) (node (lf 70927023841345) (lf 9445705833427346587684) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15369412773) (lf 7896026202248525037592) (lf 15369412773) (lf 15369412773)) (node (lf 1728707) (lf 112163608428616) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 9445561702846107680776) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 7305793459875714990136) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3416479) (lf 9076897092324469669996) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 116558702215196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663175) (lf 1130537656284774412) (lf 1663175) (lf 1663175)) (node (lf 140203907735727) (lf 9445795892225754628108) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 106505) (lf 1080971124630487086) (lf 106505) (lf 106505)) (node (lf 101717107957911) (lf 7379517380278345973806) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1130511270958104632) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 7969786155846221561878) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48932092846089) (lf 14362001475) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980123837) (lf 138550545711156) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 7305550239107557474312) (lf 16980386013) (lf 16980386013)) (node (lf 141304224555201) (lf 9002893904764476096550) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11879637157) (lf 9298077831044803428376) (lf 11879637157) (lf 11879637157)) (node (lf 12027664485213765386246) (lf 117661435084876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631)) (node (lf 3260741) (lf 9445705844422462865464) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 864774695835664408) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 8264925065921484406828) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101173961) (lf 1130493676490096662) (lf 15101173961) (lf 15101173961)) (node (lf 13577380161132188991536) (lf 9445471634152094990350) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14295474323) (lf 1080963973643788342) (lf 14295474323) (lf 14295474323)) (node (lf 31339772813337) (lf 7822338317239982850094) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332377) (lf 1098986069003108379) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056435) (lf 9445804904922567524374) (lf 2056435) (lf 2056435))) (node (node (lf 14832345229) (lf 17046986878) (lf 14832345229) (lf 14832345229)) (node (lf 1581247) (lf 123157516910646) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 6789140484234552836104) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260681) (lf 7231952435987167510576) (lf 3260681) (lf 3260681))) (node (node (lf 12416589961) (lf 7527046286976412385308) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 9298239993616737894484) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 7231763265011608305676) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391829) (lf 8781623064364780814404) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 9003056051943247773766) (lf 1597573)) (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 1130480481410842632) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930637) (lf 8707655913298387664908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 900827138327379996) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 8265042159511796252716) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 1062939679260966939) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 8560172033800502018062) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 918844288233209928) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 7084369478396991160372) (lf 516139) (lf 516139)) (node (lf 1008925627771322520) (lf 1130534363923857512) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 115457138711704186634616894) (lf 9445561718239270469668) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 9371909865326282195008) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 8560081958509419560968) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 8560262124484747264048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 9003074076237361938520) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 7822320292945868685340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601103884) (lf 1153059502443986952) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8855504637150434525356) (lf 7969885229540465754124) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215997189164187654) (lf 878307491996762156) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16443187381) (lf 9298167914032467279916) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 1153059504457252902) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 9445804900524521013262) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 13690830915) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 112162266251316) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 6051162634893771505672) (lf 6510321749) (lf 6510321749)) (node (lf 70926889525345) (lf 6789194543922755797030) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1368103) (lf 7896071238244798824472) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 123158724870216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 8707745983091911983112) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 8781532985775163473976) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 9445840982098098176110) (lf 4764803079)) (node (lf 97318524510351) (lf 117658213859356) (lf 97318524510351) (lf 97318524510351)) (node (lf 1630351) (lf 1130493675953225742) (lf 1630351) (lf 1630351)) (node (lf 62129856946281) (lf 9076897039547911536652) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225005487863463944) (lf 900818892459933748) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 135801968418983) (lf 8855256906177794457646) (lf 135801968418983) (lf 135801968418983)) (node (lf 972895731106496662) (lf 1130533261190987832) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204310323383) (lf 9076626829067826954262) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101715094462601) (lf 15033720928) (lf 101715094462601) (lf 101715094462601)) (node (lf 12684992669) (lf 105565330604086) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9002650693891923230728) (lf 14832803997) (lf 14832803997)) (node (lf 1157564759124213952) (lf 9445624769733565399078) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12416589991) (lf 9298122867041077215256) (lf 12416589991) (lf 12416589991)) (node (lf 14430052551) (lf 9371954907919625748556) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 9076770936559321677832) (lf 15638257863) (lf 15638257863)) (node (lf 3211591) (lf 9445804923614265196600) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122313) (lf 954846689523949592) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 7379508371979579588652) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429390024) (lf 1130511268676403222) (lf 131956429390024) (lf 131956429390024)) (node (lf 16175194345) (lf 6789194530728616263694) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474329) (lf 900825483422752832) (lf 14295474329) (lf 14295474329)) (node (lf 1405154423445291032) (lf 8265096203806836424750) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210438565912) (lf 1130522267014070342) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 114852675792889672658419772) (lf 7969741127546529169444) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1228942) (lf 6420169582758764707864) (lf 1228942) (lf 1228942)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 8707601867903835865096) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 9002839867066505691184) (lf 3375377) (lf 3375377))) (node (node (lf 828759099600830600) (lf 8855211860285916020764) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729259970569) (lf 123159664394326) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 7305586270103599759372) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408215) (lf 8707908145663846449220) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 9076861042636729712710) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 100066027552796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270217) (lf 1130494775062216712) (lf 14564270217) (lf 14564270217)) (node (lf 110016824881924623630630956) (lf 9445525676248111906828) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 95118293049483) (lf 963856087936163868) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 7896125292435443646508) (lf 12282388627) (lf 12282388627)) (node (lf 14832836821) (lf 1130538757407031332) (lf 14832836821) (lf 14832836821)) (node (lf 16577880243) (lf 7969885230639977381902) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615582834835) (lf 1080973874818842696) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 7527136372163099492404) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 1130534364192292972) (lf 778315) (lf 778315)) (node (lf 141304358953151) (lf 7969885242734605287460) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10773348927599370608674) (lf 8855220865286147522584) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1597507) (lf 9371954901322555981888) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 9076590792574226530312) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 9445705840024416354352) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 9445804941206451241048) (lf 11074084997)) (node (lf 1433647) (lf 7822338307344378200092) (lf 1433647) (lf 1433647)) (node (lf 14832738501) (lf 1130504670935449612) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 8560262104693537964044) (lf 1957999) (lf 1957999))) (node (node (lf 1171591) (lf 1008913530458210348) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 9372026947921477763116) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 1130522265537675312) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298262528114529304756) (lf 7305649325995941199894) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825410071) (lf 1144026463994478659) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 8265105214304626065460) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 7969624018563054534664) (lf 6241820749) (lf 6241820749)) (node (lf 116061638510497148122693696) (lf 9445525690541763067942) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 10847144912192639614982) (lf 9298023787849274884120) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 9372026963314640552008) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 9445615746041636225032) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 8707755016679445807160) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1130511268139532302) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 7305586271203111387150) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1728659) (lf 13087703092) (lf 1728659) (lf 1728659)) (node (lf 7010591510958326464662) (lf 7822284274044454305838) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1153059505665212472) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 9076680872263355498518) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14563877001) (lf 1144037459110920259) (lf 14563877001) (lf 14563877001)) (node (lf 4362592311) (lf 8855337975369133785142) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 6493929528659879837704) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9002983976757023670310) (lf 3187075) (lf 3187075))) (node (node (lf 15637880999) (lf 131951596797976) (lf 15637880999) (lf 15637880999)) (node (lf 14430036103) (lf 139651667968076) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015)) (node (lf 3408201) (lf 8560181070686570725444) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834161) (lf 98967589650476) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 1130533258909286422) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 8707655914397899292686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147990661) (lf 954870336271843392) (lf 12147990661) (lf 12147990661)) (node (lf 12416639157) (lf 9371900848231422787630) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 1098987168514752539) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304224719085) (lf 7305703376888051138596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 237593) (lf 85772107743256) (lf 237593) (lf 237593)) (node (lf 1581121) (lf 109964048269376) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 6494001586253917896712) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 7969876242132420296752) (lf 3391773) (lf 3391773))) (node (node (lf 1044936280432230536) (lf 7379481341585722294300) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119310502125765) (lf 138552827412566) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241481) (lf 6789140486433576091660) (lf 15638241481) (lf 15638241481)) (node (lf 3359067) (lf 9076861041537218084932) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 8560262136579375169606) (lf 155653)) (node (lf 15772000427) (lf 95667980976156) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 138553498501216) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 7231871351402665394188) (lf 15906726091) (lf 15906726091))) (node (node (lf 1006739467) (lf 774708756574732316) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 100067101294636) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1130494776941264932) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 7305739393590442262542) (lf 17248952553) (lf 17248952553))) (node (node (lf 954848893111255172) (lf 1080971125838446656) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106115288703129) (lf 9298167915131978907694) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493385) (lf 1130533263338471512) (lf 123709622493385) (lf 123709622493385)) (node (lf 9445872513900345131196) (lf 9002803831672416895012) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 532505) (lf 7379472332187444281368) (lf 532505) (lf 532505)) (node (lf 96718788228421268288241712) (lf 9298077853035035983936) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990891) (lf 8707610875103090622472) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 9076680886557006659632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3309933) (lf 9445840960107865620550) (lf 1597587)) (node (lf 130304007577765) (lf 7822284264148849655836) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663115) (lf 1130522262853320712) (lf 1663115) (lf 1663115)) (node (lf 139104396091597) (lf 7305793435686459179020) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552966797) (lf 10940022812) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 8855392013067104190508) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443416773) (lf 1130512369261789222) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 8560262105793049591822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879239) (lf 1135017070347386952) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 105565196386356) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 1130537662861443182) (lf 1810635) (lf 1810635)) (node (lf 2105473) (lf 8707836070477622345764) (lf 2105473) (lf 2105473))) (node (node (lf 11611185285) (lf 8264952076524132401176) (lf 11611185285) (lf 11611185285)) (node (lf 1614019) (lf 139650862661696) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 8707691939896383438856) (lf 15906709733) (lf 15906709733)) (node (lf 3211569) (lf 9076897059339120836656) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3219847) (lf 9003083094431732973676) (lf 1351813)) (node (lf 61026049810471) (lf 9298077833243826683932) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480269) (lf 1130533258238197772) (lf 15906480269) (lf 15906480269)) (node (lf 16175194347) (lf 8781713105571002810380) (lf 16175194347) (lf 16175194347))) (node (node (lf 122889) (lf 819750800632234030) (lf 122889) (lf 122889)) (node (lf 65424633159703) (lf 8855247898978539700270) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441649815) (lf 1107982273275625499) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975162423) (lf 6789194535126662774806) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 3825410057) (lf 14228676692) (lf 3825410057) (lf 3825410057)) (node (lf 12953559221) (lf 9371954894725486215220) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 6493893499862860808200) (lf 8389369885) (lf 8389369885)) (node (lf 141304358772929) (lf 7969876236634862157862) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503646887) (lf 7822338305145354944536) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 116561923440716) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 9002902895471056437256) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 8781623057767711047736) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 702645109250031640) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715618958) (lf 9372080982320913285148) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1843401) (lf 1130537656418992142) (lf 1843401) (lf 1843401)) (node (lf 70926084153393) (lf 6789140487533087719438) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12147957907) (lf 900819985864613942) (lf 12147957907) (lf 12147957907)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 1130531062973005892) (lf 53332287348761) (lf 53332287348761)) (node (lf 1040507) (lf 9002983967960930648086) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 16912769148) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8855401025763917086774) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 8781325793804024987656) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 9445804913718660546598) (lf 3547567) (lf 3547567))) (node (node (lf 12416491657) (lf 9372080980121890029592) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 9076897037348888281096) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 9445624786226239815748) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 9076770970644182138950) (lf 1138821)) (node (lf 59926403964965) (lf 7822230220953321111580) (lf 59926403964965) (lf 59926403964965)) (node (lf 14564270277) (lf 139654083887216) (lf 14564270277) (lf 14564270277)) (node (lf 68726792478797) (lf 6789194529629104635916) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476787339) (lf 864776894858919964) (lf 11476787339) (lf 11476787339)) (node (lf 132504104607917) (lf 105564659515436) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262711230546) (lf 1130512369127571492) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9445818464107210014896) (lf 9445561706144642564110) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 954862087519273092) (lf 1135012667535679552) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 516157) (lf 9372026949020989390894) (lf 516157) (lf 516157)) (node (lf 1008925627905638552) (lf 1130538760896692312) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2089087) (lf 7305739405685070168100) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 9297933715856727310360) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 8265105220901695832128) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990819) (lf 7231916385199915925512) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8707755012281399296048) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3342703) (lf 9076843038133824847960) (lf 2483101701)) (node (lf 130303739076749) (lf 9298023790048298139676) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 1098953083653939208) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127393965) (lf 8781532961585907662860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707914) (lf 1134992876326379548) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16443154611) (lf 117659287601196) (lf 16443154611) (lf 16443154611)) (node (lf 48934106488855) (lf 1130534359494672422) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 9003074035555431710734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159239) (lf 1008918473160097859) (lf 12282159239) (lf 12282159239)) (node (lf 1126004373065187498) (lf 109963242962996) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056395) (lf 1153059509691744372) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 9076861023945032040484) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 15369281669) (lf 100065759117336) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 7305793433487435923464) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 7969876246530466807864) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 9445831973799331790956) (lf 1006706695)) (node (lf 91277957880799342247591950) (lf 9298113862040845713436) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1958091) (lf 1107962482066153484) (lf 1958091) (lf 1958091)) (node (lf 17114718383) (lf 9003083041655174840332) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288440841) (lf 11677491246) (lf 3288440841) (lf 3288440841)) (node (lf 101717107859607) (lf 7822239238048180518958) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130512370469748792) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421719) (lf 9076590800270807924758) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 7969633025762309292040) (lf 15101304989) (lf 15101304989)) (node (lf 141303419248833) (lf 9445615762534310641702) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 12027736542807803314182) (lf 8855446073854818779212) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 8707836055084459556872) (lf 6912794663) (lf 6912794663)) (node (lf 3293509) (lf 9003074058645175894072) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 900803493190197272) (lf 11208417415) (lf 11208417415)) (node (lf 3288719405) (lf 8855220876281263800364) (lf 3288719405) (lf 3288719405)) (node (lf 16174915785) (lf 1130494776001740822) (lf 16174915785) (lf 16174915785)) (node (lf 132507192107241) (lf 6789149494732342476814) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295670931) (lf 1080971125167358006) (lf 14295670931) (lf 14295670931)) (node (lf 35737953558553) (lf 7896125293534955274286) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 1130537660042870852) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056427) (lf 9076897045045469675542) (lf 2056427) (lf 2056427))) (node (node (lf 120958896808076) (lf 17046683715) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114341567) (lf 9298167919530025418806) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 7231862342004387381256) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 7305739412282139934768) (lf 3293449) (lf 3293449))) (node (node (lf 15637881009) (lf 7822194192156302082076) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 138552693194836) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 7969633027961332547596) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3424597) (lf 9002983993249698086980) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 9076843028238220197958) (lf 1138823)) (node (lf 59927477723173) (lf 7527091322972686172188) (lf 59927477723173) (lf 59927477723173)) (node (lf 119310502109321) (lf 1130481580922486792) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 8781442889593360089100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3020136461) (lf 918823944650850332) (lf 3020136461) (lf 3020136461)) (node (lf 12282405043) (lf 8855337969871575646252) (lf 12282405043) (lf 12282405043)) (node (lf 16443416787) (lf 1130533259848810532) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 8707745986390446866446) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632912558071889926) (lf 963880284506996808) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 417835) (lf 7379517383576880857140) (lf 417835) (lf 417835)) (node (lf 778333) (lf 1130537662458789992) (lf 778333) (lf 778333)) (node (lf 115457138711704186097745982) (lf 7969876235535350530084) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1400995) (lf 7379481339386699038744) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 8855446067257749012544) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852597349) (lf 8707655911099364409352) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8707836077074692112432) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 9076861052532334362712) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 109961632350236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980293) (lf 1130493675819008012) (lf 13758980293) (lf 13758980293)) (node (lf 9298240007368015970476) (lf 8560181039900245147660) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171595) (lf 918828892922937388) (lf 1171595) (lf 1171595)) (node (lf 16443154597) (lf 9371954890327439704108) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215151174) (lf 1130504673351368752) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 9445831922122285285390) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 13691805772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575901) (lf 9298077846437966217268) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 6493884492663606050824) (lf 6510321741) (lf 6510321741)) (node (lf 70926889525313) (lf 7231916401692590342182) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 10846928735012479320070) (lf 8265006119719660945432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926681115941660810297348) (lf 9298167929425630068808) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 8781532959386884407304) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 9445615772429915291704) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 9445840985396633059444) (lf 2617368583)) (node (lf 131403519221927) (lf 9298122869240100470812) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958031) (lf 1130494775464869902) (lf 1958031) (lf 1958031)) (node (lf 70926084202605) (lf 9445831921022773657612) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1204243) (lf 1008905279020490804) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 100067235512366) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 1130534360702631992) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310192311) (lf 7305793441184017317910) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280507017) (lf 15033172035) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091053) (lf 9298023804341949300790) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 9076437670186895654920) (lf 16980353229) (lf 16980353229)) (node (lf 9482770506746634698944) (lf 8560262118987189125158) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11879637129) (lf 8855446045267516456984) (lf 11879637129) (lf 11879637129)) (node (lf 127008023060679) (lf 131955086458956) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 9445705818034183798792) (lf 15638257831) (lf 15638257831)) (node (lf 3260743) (lf 9445831945212029468728) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899151881) (lf 1008889885857701912) (lf 4899151881) (lf 4899151881)) (node (lf 7583703087) (lf 7527082324569524437036) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 17248952559) (lf 7231916388498450808846) (lf 17248952559) (lf 17248952559))) (node (node (lf 12147957893) (lf 918839888039215168) (lf 12147957893) (lf 12147957893)) (node (lf 1405158271937331224) (lf 8855392014166615818286) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691792317210438467608) (lf 1130531063107223622) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658288700) (lf 9445480653445977653284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1556630) (lf 7379400274593406222360) (lf 1556630) (lf 1556630)) (node (lf 1564847) (lf 138550679928886) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 8781388844198808289288) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 9076626843361478115376) (lf 3408145) (lf 3408145))) (node (node (lf 1044936280432230564) (lf 94568469331996) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745161) (lf 9298167937122211463254) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 7969669056758351577100) (lf 16175145191) (lf 16175145191)) (node (lf 3424599) (lf 9076843027138708570180) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 9445795924111591833670) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 9297978754052024352796) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012041) (lf 1130500272620437512) (lf 15638012041) (lf 15638012041)) (node (lf 110016382146554406048989228) (lf 7231952416195958210572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112710479093899) (lf 1008895937198424092) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 8265060173910305767468) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 1153059504323035172) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 8560181040999756775438) (lf 16309182643) (lf 16309182643))) (node (node (lf 118207768879251) (lf 13423108168) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 7822284277342989189172) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 1099008059235991579) (lf 778267) (lf 778267)) (node (lf 1153061709118619886) (lf 8560181053094384680996) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10773348923200854310916) (lf 95667712540696) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 9445525674049088651272) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 9003074054247129382960) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13221568645) (lf 3277175) (lf 9076897081329353392216) (lf 13221568645)) (node (lf 26941189316623) (lf 7896125283639350624284) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480325) (lf 1130511268005314572) (lf 15906480325) (lf 15906480325)) (node (lf 69826572574767) (lf 8707836057283482812428) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433743) (lf 1080971124496269356) (lf 1433743) (lf 1433743)) (node (lf 31339772698647) (lf 138550008840236) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1130531061630828592) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041811574325428) (lf 7969732112650693017622) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5972893719) (lf 1008922875703066708) (lf 5972893719) (lf 5972893719)) (node (lf 8389107765) (lf 117659824472116) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 8707493781512778776584) (lf 8389369941) (lf 8389369941)) (node (lf 141304359002353) (lf 7969822193439333613606) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88859811120685952352403462) (lf 9371810764144247308312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 138551887888456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 7969885227341442498568) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 9076689898154307928120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 131951865233436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855441318030) (lf 1130512367651176462) (lf 130855441318030) (lf 130855441318030)) (node (lf 70926084202545) (lf 7969669057857863204878) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 12013723795) (lf 1144013269854871604) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 8265006131814288850990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1130512371275055172) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 7969885235038023893014) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14564139161) (lf 16107462768) (lf 14564139161) (lf 14564139161)) (node (lf 4362592303) (lf 109963377180726) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 6789077433839769534472) (lf 8523620447) (lf 8523620447)) (node (lf 3293443) (lf 9445705834526858215462) (lf 3293443) (lf 3293443))) (node (node (lf 15637733513) (lf 9298239960631389061144) (lf 15637733513) (lf 15637733513)) (node (lf 15503777927) (lf 9372081008709192351820) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 9076861008551869251592) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 8707755023276515573828) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (node (lf 11216124835161333678124) (lf 9297969755648862617644) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16309215443) (lf 1130534358420930582) (lf 16309215443) (lf 16309215443)) (node (lf 16175177961) (lf 9002803819577788989454) (lf 16175177961) (lf 16175177961))) (node (node (lf 14295474309) (lf 1008911880586788928) (lf 14295474309) (lf 14295474309)) (node (lf 12953526455) (lf 8265105211006091182126) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764505) (lf 1130537660177088582) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224653501) (lf 7969786163542802956324) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509797401) (lf 9297861658262689251352) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 9371846814931498893376) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8560172052492199690288) (lf 3473693) (lf 3473693))) (node (node (lf 1044936280432214152) (lf 7527055294175667142684) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147973) (lf 139652339056726) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145161) (lf 7305649320498383061004) (lf 16175145161) (lf 16175145161)) (node (lf 3391835) (lf 9445795923012080205892) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 548871) (lf 3408225) (lf 8707836089169320017990) (lf 548871)) (node (lf 11745452171) (lf 9297942725255005323292) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 139653010145376) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726059) (lf 7969741114352389636108) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 774704902311346204) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 9297978762848117375020) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327403610181) (lf 1130500274499485732) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314353) (lf 7969822180245194080270) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 954862087519273106) (lf 12886237248) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 12416622745) (lf 9371954891426951331886) (lf 12416622745) (lf 12416622745)) (node (lf 123709622493337) (lf 1130534362850115672) (lf 123709622493337) (lf 123709622493337)) (node (lf 9445872513900345000124) (lf 9076590807967389319204) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 794649) (lf 8264916047727113371672) (lf 794649) (lf 794649)) (node (lf 141300197744817) (lf 9371864829330008408128) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925315) (lf 9002758780282980319240) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 9445615768031868780592) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 8707908156658962727000) (lf 7158066364012550996100)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 1130531058946473992) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 7969876222341210996748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 116559775957036) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 1130522264866586662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781667380) (lf 9002983963562884136974) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 118209782161559) (lf 1144024269602144328) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 9298023803242437673012) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 1130538762373087342) (lf 2056413) (lf 2056413)) (node (lf 70927023841393) (lf 8781623046772594769956) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15369347237) (lf 98966247473176) (lf 15369347237) (lf 15369347237)) (node (lf 1630403) (lf 9372081002112122585152) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 8781478916191355863048) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 9445831940813982957616) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1613957) (lf 3375485) (lf 9076870070726705397868) (lf 1613957)) (node (lf 61027123585063) (lf 7896161312436369653788) (lf 61027123585063) (lf 61027123585063)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 9003074034455920082956) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288457225) (lf 864786796906020910) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 98967723868206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 1130538758212337712) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 7231916392896497319958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5972893705) (lf 1135023662652096579) (lf 5972893705) (lf 5972893705)) (node (lf 12953559213) (lf 131953475846196) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 6789041405042750504968) (lf 15101305045) (lf 15101305045)) (node (lf 141304224686305) (lf 8707745999584586399782) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503515783) (lf 8265060162915189489688) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 9298113888429124780108) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927719) (lf 9076689871766028861448) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 9002983986652628320312) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134610055) (lf 878287699444989976) (lf 10134610055) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 7084333445201925619756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974473) (lf 1130538755930636302) (lf 1974473) (lf 1974473)) (node (lf 13577380161132323242032) (lf 7231862345302922264590) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14295441555) (lf 900827140072210486) (lf 14295441555) (lf 14295441555)) (node (lf 1515577) (lf 7822320302841473335342) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 1130533261996294212) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072827) (lf 9076843001849941131286) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606860) (lf 16912449603) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 9371909859828724056118) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 6125057697579801018376) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 9445831935316424818726) (lf 3178761) (lf 3178761))) (node (node (lf 15637880997) (lf 6420241642551826022428) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 9371954912317672259668) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 9445831918823750402056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490125) (lf 8560262135479863541828) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 9445705852119044259910) (lf 1204357)) (node (lf 26941055082509) (lf 8264952078723155656732) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9372081028500401651824) (lf 15638012101) (lf 15638012101)) (node (lf 68726792478765) (lf 7305703363693911605260) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624270987) (lf 878307490923020316) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 9371810775139363586092) (lf 16174817457) (lf 16174817457)) (node (lf 134704738771155) (lf 1130522264732368932) (lf 134704738771155) (lf 134704738771155)) (node (lf 1990771) (lf 7305793436785970806798) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 499755) (lf 138550143057966) (lf 499755) (lf 499755)) (node (lf 977398781112287384) (lf 1153059507812696152) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 70927023792239) (lf 7969822192339821985828) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 319523) (lf 9371720692151699734552) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 8855401031261475225664) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 7305703361494888349704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 9076689893756261417008) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 9445777919608686968920) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 9371810766343270563868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124496039062568972) (lf 1130537656016338952) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9298240007368016167116) (lf 9002893890470824935436) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828892453707908) (lf 1144003926019784732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416622757) (lf 8855446056262632734764) (lf 12416622757) (lf 12416622757)) (node (lf 65426915254295) (lf 1130537658029604902) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 9076861011850404134926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429642887) (lf 1080976071694614604) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8265060178308352278580) (lf 1548349) (lf 1548349)) (node (lf 137453719142602) (lf 1153056753127964699) (lf 137453719142602) (lf 137453719142602)) (node (lf 70927023743041) (lf 9445795905419894161444) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229502117) (lf 7379562404179991855128) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 8855401035659521736776) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 7969876220142187741192) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 8560172056890246201400) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 9445840980998586548332) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 9371900838335818137628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663119) (lf 1130538755796418572) (lf 1663119) (lf 1663119)) (node (lf 9372026984762366017710) (lf 9076870017950147264524) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 401421) (lf 13087653934) (lf 401421) (lf 401421)) (node (lf 135802102669479) (lf 7896026214343152943150) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1130522266074546232) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 7305739397988488773654) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12416393367) (lf 1080987066810892384) (lf 12416393367) (lf 12416393367)) (node (lf 12685058205) (lf 8265006136212335362102) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 8707502788712033533960) (lf 14832804045) (lf 14832804045)) (node (lf 1157564759124345056) (lf 7969885243834116915238) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 11208532105) (lf 9298113859841822457880) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 123158993305676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 8781623031379431981064) (lf 16040927463) (lf 16040927463)) (node (lf 3342661) (lf 9076861034940148318264) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 900827138058944536) (lf 13355901063) (lf 13355901063)) (node (lf 62125695688749) (lf 95669054717996) (lf 62125695688749) (lf 62125695688749)) (node (lf 16175079629) (lf 1130500273559961622) (lf 16175079629) (lf 16175079629)) (node (lf 16175194349) (lf 7231871352502177021966) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537345157) (lf 12214362166) (lf 10537345157) (lf 10537345157)) (node (lf 35737953542169) (lf 8265060175009817395246) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287234073) (lf 1130538759554515012) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 6494001601647080685604) (lf 2072701) (lf 2072701))) (node (node (lf 12819030159) (lf 17047249022) (lf 12819030159) (lf 12819030159)) (node (lf 12819292335) (lf 9371954895824997842998) (lf 12819292335) (lf 12819292335)) (node (lf 942181) (lf 7305649318299359805448) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 7969822198936891752496) (lf 3326217) (lf 3326217))) (node (node (lf 15637815433) (lf 7895981168451274506268) (lf 15637815433) (lf 15637815433)) (node (lf 57730333745221) (lf 139652204838996) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621357445551800392) (lf 8559928838321111941132) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3473749) (lf 9076770969544670511172) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 9445777909713082318918) (lf 1204359)) (node (lf 59926403915789) (lf 7822239228152575868956) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1130485978969063432) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 9002803818478277361676) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5167620109) (lf 918820090991370268) (lf 5167620109) (lf 5167620109)) (node (lf 12148170899) (lf 109962706092076) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 1130534359360454692) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443662515) (lf 9002893891570336563214) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 1080973869248479267) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 8264961099116549947444) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1130538761970434152) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 8560172045895129923620) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1466531) (lf 7822203197156533583896) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 123158187999296) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 8781442887394336833544) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 9002983982254581809200) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9445795934007196483672) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 9298059818845317169180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 1130494775330652172) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 9076689873965052117004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11745222795) (lf 918841537910636588) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 131952938975276) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103366625961301253300994070) (lf 1130511270421233712) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513849524) (lf 9445840929321540042766) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 1135019267223158860) (lf 1253401) (lf 1253401)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 6789032397843495747592) (lf 8389402717) (lf 8389402717)) (node (lf 70926889394241) (lf 7969786164642314584102) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10847144912193109418018) (lf 8855301930079440338968) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115943859833552900) (lf 131954818023496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 9002893888271801679880) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 7969885253729721565240) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 8855446047466539712540) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 1130500273023090702) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946225) (lf 9445840928222028414988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237139) (lf 1080971125033140276) (lf 1237139) (lf 1237139)) (node (lf 135802505322663) (lf 7379562416274619760686) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270018969750) (lf 1130537659237564472) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1144050111280365782) (lf 7969876227838769135638) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 119309428007063) (lf 15033983072) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091037) (lf 7896107283534492270646) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9445372551661757775880) (lf 14832738461) (lf 14832738461)) (node (lf 1157564758318907584) (lf 8707836071577133973542) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 15637815463) (lf 123155503644696) (lf 15637815463) (lf 15637815463)) (node (lf 118210990497927) (lf 9372026965513663807564) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 9076842994153359736840) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 9445840952411284226104) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143286557491204) (lf 1008913529116033048) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477613) (lf 8264952087519248678956) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 1130522263792844822) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 7305703364793423233038) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295441541) (lf 918841539252813888) (lf 14295441541) (lf 14295441541)) (node (lf 1405158271937314840) (lf 116559910174766) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210304249880) (lf 1130533262130511942) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 114852675792889672121417788) (lf 6789194542823244169252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1556622) (lf 8264843990133075312664) (lf 1556622) (lf 1556622)) (node (lf 17114325167) (lf 139650191573046) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 9002749773083725561864) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 9445561724836340236336) (lf 3277079) (lf 3277079))) (node (node (lf 1044931881714614408) (lf 6715398554930970476572) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101460469257547055112) (lf 131955757547606) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257865) (lf 9076473701182937939980) (lf 15638257865) (lf 15638257865)) (node (lf 3178841) (lf 9445777908613570691140) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335435) (lf 3342697) (lf 9445804931310846591046) (lf 1335435)) (node (lf 97318390292621) (lf 9371765730346996776988) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906121) (lf 1130504670667014152) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639757) (lf 7305739392490930634764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112711552835723) (lf 1008913529384468508) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 112161729380396) (lf 1482805) (lf 1482805)) (node (lf 14564368581) (lf 1130500274633703462) (lf 14564368581) (lf 14564368581)) (node (lf 2007157) (lf 8707754993589701623822) (lf 2007157) (lf 2007157))) (node (node (lf 10268893319) (lf 13422362691) (lf 10268893319) (lf 10268893319)) (node (lf 2056381) (lf 7896071253637961613364) (lf 2056381) (lf 2056381)) (node (lf 679963) (lf 1130537662727225452) (lf 679963) (lf 679963)) (node (lf 1153061709118619838) (lf 9076689887159191650340) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10773348927598900822020) (lf 9297942723055982067736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 9076861030542101807152) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1155205) (lf 3342711) (lf 9445831962804215513176) (lf 1155205)) (node (lf 61026184060967) (lf 8265060165114212745244) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758931085) (lf 1130512367516958732) (lf 13758931085) (lf 13758931085)) (node (lf 69826438324271) (lf 8781623033578455236620) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1006739465) (lf 11544059948) (lf 1006739465) (lf 1006739465)) (node (lf 65424767508519) (lf 139649520484396) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415315) (lf 1130533260654116912) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 9076536757075279380502) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1008922871206674499) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094009373) (lf 8855446060660679245876) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 5534662808028219293704) (lf 6241820701) (lf 6241820701)) (node (lf 141304359002337) (lf 8707691956389057855526) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12282355879) (lf 7527172385566955733016) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 139651399532616) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 8560181037701221892104) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 9445624779629170049080) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651750) (lf 9298239962830412316700) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679561) (lf 1130522263255973902) (lf 1679561) (lf 1679561)) (node (lf 70926084186217) (lf 9076473702282449567758) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8855301942174068244526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 972885277557686299) (lf 48934106603593) (lf 48934106603593)) (node (lf 1144050110474928310) (lf 8560181045397803286550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 119309428007049) (lf 16107044931) (lf 119309428007049) (lf 119309428007049)) (node (lf 8523358271) (lf 8265060179407863906358) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 7231799291609604079624) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 9003074048749571244070) (lf 3449251) (lf 3449251))) (node (node (lf 12416589989) (lf 9372026936926361485336) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 117661971955796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 9445795890026731372552) (lf 16577781927) (lf 16577781927)) (node (lf 3375437) (lf 8781541999571487998020) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110511187370117) (lf 13087473688) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702701) (lf 7084369473998944649260) (lf 11879702701) (lf 11879702701)) (node (lf 14430134419) (lf 1130537656955863062) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 9076590795872761413646) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295670941) (lf 1008911876090257472) (lf 14295670941) (lf 14295670941)) (node (lf 106115288719513) (lf 117659421818926) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509769) (lf 1130538759688732742) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224522429) (lf 8560081973902582349860) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 532509) (lf 9371648634557661675544) (lf 532509) (lf 532509)) (node (lf 70922862534705) (lf 7822338327135587500096) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 7231871349203642138632) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8707746005082144538672) (lf 3490077) (lf 3490077))) (node (node (lf 3154485291) (lf 7822203199355556839452) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 131956428636256) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 7969732107153134878732) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3440987) (lf 9445804930211334963268) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8781623065464292442182) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 7084360458003596869660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 9372081019704308629600) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943787) (lf 8560036924712169029644) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 12953460909) (lf 8265006130714777223212) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 1130504672546062372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145137) (lf 8707691943194918322190) (lf 16175145137) (lf 16175145137))) (node (node (lf 954862087250788484) (lf 12885450816) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12953526425) (lf 131953073193006) (lf 12953526425) (lf 12953526425)) (node (lf 123709622395033) (lf 1098997064119549979) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445872513899808129212) (lf 9445525689442251440164) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092313) (lf 8855211858086892765208) (lf 6510092313) (lf 6510092313)) (node (lf 141300197728441) (lf 8855392024062220468288) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 9445480638052814864392) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 7969885249331675054128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3244399) (lf 8781695132953935151192) (lf 1089541)) (node (lf 130304812916909) (lf 8855301932278463594524) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 8560172032700990390284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918820095354028164) (lf 13087506460) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11363716799950966136882) (lf 9371900847131911159852) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 1130531060959739942) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 9076770939857856561166) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 954875276826345539) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 9371810779537410097204) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1153059509289091182) (lf 1728715) (lf 1728715)) (node (lf 70927023841377) (lf 9076770951952484466724) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12148056197) (lf 7084369463003828371480) (lf 12148056197) (lf 12148056197)) (node (lf 1663171) (lf 7896125307828606435400) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 9002839845076273135624) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 9445840948013237714992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 9445804952201567518828) (lf 13221798021)) (node (lf 61026049777679) (lf 8855392004271011168284) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 1098955282677194764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 9076861010750892507148) (lf 17114734831) (lf 17114734831))) (node (node (lf 401423) (lf 1008901984982138926) (lf 401423) (lf 401423)) (node (lf 93696104730988573316399126) (lf 7084369475098456277038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 1153059505128341552) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390070) (lf 7305703369191469744150) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5973155865) (lf 1008923970718318659) (lf 5973155865) (lf 5973155865)) (node (lf 12953559197) (lf 9298239976024551850036) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 7231763262812585050120) (lf 15101305037) (lf 15101305037)) (node (lf 141304224686273) (lf 8781532975879558823974) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 8486322024707295297670) (lf 112160387203096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504451858498) (lf 9371900864724097204300) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986798663) (lf 9445624753240890982408) (lf 7986798663) (lf 7986798663)) (node (lf 3195205) (lf 9076770962947600744504) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208351879) (lf 810731500307120152) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7822203208151649861676) (lf 1450033) (lf 1450033)) (node (lf 1974497) (lf 1153059502846640142) (lf 1974497) (lf 1974497)) (node (lf 13577380161132323209264) (lf 7969732108252646506510) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12147990675) (lf 963877534855512118) (lf 12147990675) (lf 12147990675)) (node (lf 35737953558581) (lf 109962840309806) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1130534361507938372) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 9076861016248450646038) (lf 2089211) (lf 2089211))) (node (node (lf 12684861581) (lf 16913031292) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 8855446061760190873654) (lf 12953575599) (lf 12953575599)) (node (lf 17248821465) (lf 6493992579054663139336) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 9445840942515679576102) (lf 3211529) (lf 3211529))) (node (node (lf 15637717129) (lf 6715389547731715719196) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 131955623329876) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621357445551800420) (lf 9445840926023005159432) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375445) (lf 8707836088069808390212) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 8707908146763358076998) (lf 1335429)) (node (lf 59926672416805) (lf 98966515908636) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 139654889193596) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 7969786150348663422988) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 909820592747806859) (lf 900805692213452828) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1080969475564880044) (lf 7896107278036934131756) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564368595) (lf 1130531060825522212) (lf 14564368595) (lf 14564368595)) (node (lf 7986913395) (lf 7969876223440722624526) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830433718291) (lf 1144019866924638272) (lf 47830433718291) (lf 47830433718291)) (node (lf 516147) (lf 139649654702126) (lf 516147) (lf 516147)) (node (lf 1008925627905540248) (lf 1130533264412213352) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 115457138711704186634747966) (lf 8707691955289546227748) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545776) (lf 117660629778496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 7969786148149640167432) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9445624775231123537968) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3408241) (lf 8781713147352444665944) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 7527172387765978988572) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12249124504285601153036) (lf 1130538755527983112) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167084) (lf 9076680866765797359628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1171471) (lf 1144000075715338268) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 123156845821996) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 1130538757541249062) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 9445795893325266255886) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 13691543628) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 8855355988668131672116) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 1153059509825962102) (lf 1810525) (lf 1810525)) (node (lf 70927023611969) (lf 9445804912619148918820) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113556504708) (lf 7527136356769936703512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943860034904130) (lf 117661166649416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 8560172030501967134728) (lf 15906676901) (lf 15906676901)) (node (lf 3211577) (lf 8707746009480191049784) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 9445831974898843418734) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 8855401011470265925660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1958087) (lf 1153059502712422412) (lf 1958087) (lf 1958087)) (node (lf 1974385) (lf 9445804899425009385484) (lf 1974385) (lf 1974385))) (node (node (lf 401417) (lf 864790088998453300) (lf 401417) (lf 401417)) (node (lf 135802102669463) (lf 8264961095818015064110) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068102) (lf 1130531062167699512) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204310323415) (lf 7969822184643240591382) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14563877015) (lf 1080987068958376032) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 8855301946572114755638) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 8781289765007005958152) (lf 16980353237) (lf 16980353237)) (node (lf 1157564759124345024) (lf 8560181054193896308774) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 15637733541) (lf 117657945423896) (lf 15637733541) (lf 15637733541)) (node (lf 12027736550504384708614) (lf 9298167931624653324364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 9002983960264349253640) (lf 16577798375) (lf 16577798375)) (node (lf 3162439) (lf 9445795916415010439224) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 918817891968114712) (lf 13356032135) (lf 13356032135)) (node (lf 4362477615) (lf 7084360466799689891884) (lf 4362477615) (lf 4362477615)) (node (lf 16175079625) (lf 1130504671606538262) (lf 16175079625) (lf 16175079625)) (node (lf 141303419363561) (lf 9445480641351349747726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147990681) (lf 13087719478) (lf 12147990681) (lf 12147990681)) (node (lf 1405158271937331252) (lf 112161863598126) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103971162662587912732344344) (lf 1153059506470518852) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 70926889558125) (lf 7231871364596804927524) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12751913102) (lf 6346382606463792283672) (lf 12751913102) (lf 12751913102)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 7969732104954111623176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244303) (lf 8707691961886615994416) (lf 3244303) (lf 3244303))) (node (node (lf 15637880969) (lf 8264916049926136627228) (lf 15637880969) (lf 15637880969)) (node (lf 48933166948361) (lf 9372081013107238862932) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621357445551784008) (lf 8707502790911056789516) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3359063) (lf 9445705851019532632132) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 9003074066341757288518) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 8264961085922410414108) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143177) (lf 1130493675550572552) (lf 15638143177) (lf 15638143177)) (node (lf 68726792233005) (lf 9076590794773249785868) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 954848888547205148) (lf 5167751181) (lf 5167751181)) (node (lf 16308936883) (lf 7822338316140471222316) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1130537657895387172) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880275) (lf 9445615749340171108366) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893331) (lf 1080973872671359048) (lf 10268893331) (lf 10268893331)) (node (lf 1564861) (lf 100067638165556) (lf 1564861) (lf 1564861)) (node (lf 761883) (lf 1153059508886437992) (lf 761883) (lf 761883)) (node (lf 141304358953199) (lf 9445615761434799013924) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351717) (lf 8264925054926368129048) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 9298167925027583557696) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258149) (lf 9002803816279254106120) (lf 7047258149) (lf 7047258149)) (node (lf 3440941) (lf 9076770958549554233392) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122437) (lf 3162487) (lf 9076870059731589120088) (lf 1122437)) (node (lf 8707709976289488437388) (lf 9371846795140289593372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 1130500272888872972) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 9445624755439914237964) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11745222791) (lf 954870334929666092) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 9298239971626505338924) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1130512369932877872) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 6493992586751244533782) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1677910025) (lf 1135019264605519939) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 116560312827956) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 7231754255613330292744) (lf 6510321693) (lf 6510321693)) (node (lf 70926084087873) (lf 9076590809066900946982) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10847144907794593103878) (lf 105563317338136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 9298239987019668127816) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003074085041038983332) (lf 9076680864566774104072) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473723) (lf 8560181064089500958776) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (node (lf 131403384971407) (lf 123155772080156) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 1130504671069667342) (lf 16040681615) (lf 16040681615)) (node (lf 70926084202601) (lf 7231799294908138962958) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1466515) (lf 12080930868) (lf 1466515) (lf 1466515)) (node (lf 135801968320663) (lf 7527136368864564609070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1130538758749208632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1144050111280365750) (lf 8560172038198548529174) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 12416393353) (lf 1135030259721961539) (lf 12416393353) (lf 12416393353)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 6124994647185017716744) (lf 16980353181) (lf 16980353181)) (node (lf 1157563658807279808) (lf 8781623047872106397734) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 12416508041) (lf 9298167903037351002136) (lf 12416508041) (lf 12416508041)) (node (lf 15503909063) (lf 138552156323916) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 9445777875628221857800) (lf 16040911047) (lf 16040911047)) (node (lf 3342663) (lf 7969885260326791331908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778631) (lf 1080947480969371672) (lf 10268778631) (lf 10268778631)) (node (lf 7583703085) (lf 8855247897879028072492) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 1130531059885998102) (lf 16309199059) (lf 16309199059)) (node (lf 16175194289) (lf 7969786151448175050766) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670937) (lf 954868679756505152) (lf 14295670937) (lf 14295670937)) (node (lf 106115288719541) (lf 9298113871936450363438) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 1130534361642156102) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852565098911132447113276) (lf 7231916400593078714404) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12751913102) (lf 8855139800492854706200) (lf 12751913102) (lf 12751913102)) (node (lf 2089151) (lf 8265042170506912530496) (lf 2089151) (lf 2089151)) (node (lf 1876163) (lf 9445471630853560107016) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7305793455477668479024) (lf 3375389) (lf 3375389))) (node (node (lf 1044936279761125512) (lf 7084333436405832597532) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512069) (lf 9372026971011221946454) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 6493992581253686394892) (lf 16175145189) (lf 16175145189)) (node (lf 3277145) (lf 9003074065242245660740) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 9076897071433748742214) (lf 1597579)) (node (lf 130304007577771) (lf 7379562406379015110684) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1130511267736879112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 7969822179145682452492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049477) (lf 1080953531236483100) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638579237) (lf 9371864818334892130348) (lf 31339638579237) (lf 31339638579237)) (node (lf 16443449557) (lf 1130504672680280102) (lf 16443449557) (lf 16443449557)) (node (lf 68727329415253) (lf 9076689875064563744782) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12282175639) (lf 13423370312) (lf 12282175639) (lf 12282175639)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 1130538762238869612) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153061709118554302) (lf 9445624768634053771300) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 88255274414894044026257412) (lf 9371729699350954491928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 614467) (lf 9372026958916594040896) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 9445795912016963928112) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 9076861061328427384936) (lf 11074117765)) (node (lf 61026184060943) (lf 8855355975473992138780) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611405) (lf 1130522263121756172) (lf 15906611405) (lf 15906611405)) (node (lf 13503521126143666995246) (lf 9076770938758344933388) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 122893) (lf 11543273516) (lf 122893) (lf 122893)) (node (lf 65424767508503) (lf 9372080991117006307372) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 1130534360165761072) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260759) (lf 6494001593950499291158) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48929945346057) (lf 14228414548) (lf 48929945346057) (lf 48929945346057)) (node (lf 8389107757) (lf 123157382692916) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 6051171642093026263048) (lf 8389369933) (lf 8389369933)) (node (lf 141304359002305) (lf 9445561719338782097446) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15503581351) (lf 109961363914776) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 8265096220299510841420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 8707754990291166740488) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 8560262128882793775160) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 8781442908838841073806) (lf 138548935098396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1843405) (lf 1130531059349127182) (lf 1843405) (lf 1843405)) (node (lf 62129722695729) (lf 9445408583757311688718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 878307492667850806) (lf 14161436819) (lf 14161436819)) (node (lf 9076626847213796245654) (lf 105564793733166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 972885279906660420) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372058511608756486326) (lf 9002902903167637831702) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 972878684850667656) (lf 16107724912) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 112162400469046) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3482023) (lf 9076861025044543668262) (lf 3482023) (lf 3482023))) (node (node (lf 11879620745) (lf 138548666662936) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 9298122900026426048596) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 9076870015751124008968) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 9002902928456405270596) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13490135177) (lf 1134990677303123992) (lf 13490135177) (lf 13490135177)) (node (lf 106114751783085) (lf 7896026213243641315372) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 1130538756467507222) (lf 16309182611) (lf 16309182611)) (node (lf 141303419347121) (lf 9445525677347623534606) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295670917) (lf 1008913531800387648) (lf 14295670917) (lf 14295670917)) (node (lf 12416639129) (lf 8855446057362144362542) (lf 12416639129) (lf 12416639129)) (node (lf 123709622509721) (lf 1153059506604736582) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664527037) (lf 8707655926492527198244) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 794653) (lf 6420241640352802766872) (lf 794653) (lf 794653)) (node (lf 8657575993) (lf 8265060184905422045248) (lf 8657575993) (lf 8657575993)) (node (lf 1892547) (lf 7305658325498614562824) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 8781532981377116962864) (lf 3178789) (lf 3178789))) (node (node (lf 11745468587) (lf 8264925057125391384604) (lf 11745468587) (lf 11745468587)) (node (lf 14564270279) (lf 9298240000213807661152) (lf 14564270279) (lf 14564270279)) (node (lf 7449976939) (lf 8707601870102859120652) (lf 7449976939) (lf 7449976939)) (node (lf 3490139) (lf 9445831951809099235396) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p31470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x473e0c685cb0371104620883bea39b08ec0db51cb856e472625386daa38f1f548dd81b6a38b1db48e1c7bb0fae44e28e0c39d0b8e12a41e651bf86ee05ca40ec81d0f2546f600480190b62126c1df51aba3561e4a8c9c49f0562041a089c18d02720aec0899193037146ee4008790a373160c32651b78b2217aa25fc4bf0a5946d62f591b3a23220528d8c23d036d46be2c186b0a35b0e6c2ce8485076546ae3dd87d7079544861d283fd2241448e2d8849b224541c61d19070a353013408a800300e9469e1619194903b1eec40e85e6a34b171c25883cca347461c02891a19036467e03a876b90021daa170c5db00c60f7216fc2df063e0b828cec03522d146560c69194a33704cc0068080a333063415e81b9225617b23b7c8390edd465e26183dca32b170402b81b8a3271e3c3bac8290ee946461e884cea16f0dd485b518f881a169c2fe518d866a0cbc1988a7a8d77035408046b58d7615d435a46378036026c83b46338c6e15cc319518b8dc214fc04b85150c2e08648c4c84d0f3320cc3cc51878b7e17aa8c2c1fd0499460e2da81aea3030b5c16781f289231244296517f8c0219328bec085014945ee18b8174a2f302cc01241c786de0dcc0e35177874616d40d780e701fa009404d83c0a2eb0db416c51738ae215cc326506b849a1b8c83550e3a1c60bd28b1c7bb10391e568b18794a2e3170402d916f8bd61d663ac88148337062c0178215033545b63489156a2d703540835169810a02a28b3c18922cb06144db46dd8dce1b943a846d98db215f436e51639092215a840d0810a5945860c8915f8bba071a8add15b22bb06140c18b94a2b726dc0c489d4a2b30c6c19087c3850e0e4a3dcc85f062a1f0c3dc42c5858a1eae42c883f0f55455e2ea87170dad45560c2915382fe25e285cc3732171454636b86d505ae13428a7c2cf09a145368a4914b82f2060c514514992f205f44db497592ea451e0c4817f1451451652b817913a9450e04280a6a283064c1008024a27f417c1838100a27b0af40dc47598eb21f3c1e5513b802e163289cc5cb07970e741e55137873a016c1e651358f0a20d64148834a26706442ec858ca26341b43b247818f0244be4218766a25b17a40db912ba0da2052894c8410f41449e3e788410ec94496243884b0fd720fc3f550658dc24192891c3a30826448601d83bea23f163437486970a5944761ad838287630e6c1d8511b873a0f1a88cc8410f9d445e0c5819a8de31b84378511580be0202889c6e106761bc2888c6e90d2614b2887c59507da17aa886c2f122171e2442087ac8207035408140ad86ee1c7a055c0ab001602b2839c36f20e51c1e37386d30e39145619f86170de910c6373836b0e861c742ea83490a921c1c300810a885b10b428a8430a21314fc3089064a20f1b9c3a1910586d61c7a600cbfd0e4a30124d9c9b317322e4c3928b96936726cc600872917fd26ce3968733180d25d6882897502fa26ca882c179030628921cbc5530e0d042e37287050e0e1a442d5858c820b0414006810a872b0e5c18b8394a20701141dd510188fa11442684435811210d405450ffa0c2200a848c27f212143f61ba8720a1f7169c1dc50f98cb216ec2f650f78b2e066a868c3a521a143d609289bea1e713041ee50cd8d220b3c36d4005800a000486650f185260b6a877c045020d43b686a87aea1d70d3c1a981aea1d3210440a50e7a0b2290404b89f2a1cb035409947218dce1c82871c8190f6320a43d850e18746063c0238024a1bf153429648259082209286ec44921b7132429650d9a1aa205a86bc5b5008e0ef23e5c8010f9543564218780a1a71a4436d50d189860ffc1ee50cf81aa010c1598106a19b16542f590a10765432e04a809713e1432640c87f790521fda130c451089e0982863c6e7038e17642ee8720a18b06440e350c38a961df2860c0fb217f03a401250bd81ca03d401250bb83fe098285cc0bb02e942de373864b0e3d42d60c885df038d42ce1a48392904320e441050b18d221ac2857c6e50e0d42b642187c68fdf21543f747f390921e523aec75d0fe542ae2aa90a9868e05aa853c7cb10021e1a852c553088d028e2aa80a2a13f155c84f50a3800a00042ca83b10bd642863e38843102d427e1aa816aa13b1804317509b8502423a418c8310cc942663d3883f1095425e0ff825ca12b173c2fe50938b4a1acc2be85fca0f715c436b47618ec2213a429c5d50dad20c6429885510591d7e3af8830867b0cf483d5091868a0e32847c30707194176181905ca11b02840b5508b83260654195508986360972843c6e506a618ac384507586b241d23bcc8490ef1421683c8382a10706841a5822ca10303740b947a590921e9283fc3a7075214b2831c291054d11ce23984b68cd3418c334507d8c26086283dc5430c261bd283cc8470f7d25ce0c1817d12e541de0b5834d020d41d614882c4a0e7047c0b950718b620efa837c77f20db21043c447c190be0e0c3b1c7630f81203e3ac880f0add41ae389885b0f3f20cc3cf5069849a20b43cec8550f39419e06a8024a0cb199437a9063905e211e4248846a0c32154429505f860241761a1838ca0b715bc40a8841101d028e051877d86a205aa3b0c7610ef9416604980951539415e2c1857306aa155c078870901de1ada82ac5830af605cc090811f0db5) (ReplayFast.packedGroup 6 0x1740408451203247d41f383e320663fe42b3843d08e147d68fa814b1dcd49ee0ef8f2b0b2e17aa93cc459208949de01983b3033a120c9194ebd8b96016c11e91dc84b309642ec90c49d773aec2558ebca4eb05041795273893247fa90ac05924290c5617e838c810f1814043421b84361e6418a5271847e18fa937c4a307813ae62bd862c810f021c10345ed8bda3ae2936c369072549ae2528106a4d30da40ba526786e20caa923d1c10952491a932c5490e010b261648132a4c7015c8f45251a4a23c02930d25f0ad53c9e2df8f26a4bf205492ed119227146d62df83cb0b2a46d292dc5950bd5496689c859524af446492ac815230d494e2ca81b8a4a31a4490c524fa43646ec1e6524d893a0efa925c03b0b4e0ef2924c36902dd3c9e1e591b30ad53af62588f269d773aec2548ebca48f1f4c3fb84f2a3eb0aec8e14f1d8cde17f22f7c5cf23e917b625584ad1e3915ae2f7856b0bd9179640a85e4a0e3128c838524580c6466a921cc8b0a59490602f91a4a423014c908523f8b8206da91ec5950bd148ee2eb83dca47346ec8e7520380aa480a8eed1dd227148de2c985eea45b16b41de522181aa4692901d1390b9608ec8ee51f38e960e528eec7d70f2606da8e3c37702e94696099836f02e9468e2ef83dca33717441ee5199a0fe48828a8c5dd22a1044e2e08112a32701948cd518b8b8246628bbc3eb234544b60c79176a2131b8488450f78b8244b2863c591240542362e0922ca0fb170c8e34839809e20e283ac33f2315415e0c890c690ab1bac82b4849867e41f241fc3a3246d20ee0ad919290670f9c905461b8caa186a414c04f2399204e02d91dc901b0e748d2480b80b647ca400c18b21ed14563708514886310c488347ff8aaa423237bc6e10ded06660c58198833f062c0cf419d831606720b2c16102c90ebe1cd83ae876b0e6c1da47fd85ce41d20ddc18d037506ce0c681b2879b0e741e641b7831a06da0dac18d03691c3e371870e8e2b1b8c38a47118dc61c4219ec6e106791bce37086f2879f0e741e746f58dc21bd2389c6e30e251ede40687b68fcb203440547bb901a1f923b6c7bb0ed9001e40080068fab20043ea47e390661f8a3edc8330fb51e9e41f87a68f6b21243da475b90921d6a3efc8490fbd1fe642a87f88f5321543d447fb905220ea2b7c8130add147e3fe851e8ff31fe428f47b78ffe147a3dac7fb0a3d0c563db83148eb71ed418a40078eb6001a420c0551081473e02d91ce85ab0fa416a5183831e460a0cdc59b033544e602d9138872f1b941cb51038746440a848c367212144163739104a1d7063c87550fb874643ea868c06d21a1081e0c982068e371b9c38d471d8dce1c7238fc6e70e3d06be0c781ae87770e8c1dd43c187460f02382c6e50e091c0e37287028e031b9438043dd874a0f7214dc195053512061d484808e131b9438443bd87460ef21dcc3a3077147f62ed91fc84a3064c128470786e21c1a056c6e7015942d603790b4a1af0e8c86b50878aa6421a91bc43d07790f1e2df839d236a0f1a91ac475099d48ae08b8024846f154408341b98b82063491581b8846308c418d8236a1d319642f342e1880e0e9426082e08f1316fc3c490e9230d476e2d691daa4670a7408347938f761e4a3e7c521099d1e260c6839d0f121f3c0dc83cd24630adc2538132a433175490c512d831a08f432c912ca25744ac2f451ab8b7e46aa917c5bf0eb1438e87185e6a45b44f4915d12b0bd548a68d985e8838f06440e181c68c6f155431b5227900a1fa642487e8a44b12a45d75215873a4852911c5dd059a434a910d1110a5a037424041c7838e05ca250c0d90a5912462508490a43f063412381b687670e6c1d9521d8b2617aa90dc18d037147a60c685c123d109463028250a38f06344208247238d486638b86d4a2bf01ac0c882d722bd485e2df83ca816b02d4012521589560f328d8c18d2361484e24e815b0a1948462e091cca41f0224296520d8b2a16ec32c85e8a417164c8c346038c0614b2904c70d1815481e3778c08a40b16ac30086f90c59458e8b1876ca1fb192c87e52038cbe17a2897d12f00e948063c9856f0f76204a8cbc06d232d47fe247852ca3fb0e9403684cd07b9442e88582f2a3f7139c4e5510d884214b241cc2bd221a44f2413c839104d186e1088599084e186a8fcc5cb00b6063411e85ff036e47de31f87930f7620aa208c5a70821474e09c91d28823127420847b390aa1ecc18a51d78ba2475a8e6c18d239947d634886d48cd7168c300866b0c610f261ce83c8a3e70aec8e751f182b247be01b8080a387016c8e191cea3cb016c8f251c3a3861e4a8f6c34504590efe1d183bea25344a43c451eb8636096a8f4c2bb0371479e29384cea3b70e8c02091daa3cb47048dd913ca38b471403a513d831a44f230dc5ff0c35478e34c832aa3c3129c36c51978ba20e942029196a3bf11e429651dd873a0b0c8d291cf237746ec3ea51db888a0ef28ebc5a723ad43ce263852c90870e942e7840521e521062e183ca8f8f210c3e391ac84a3094410f808b040d0b5602891c085a30b4416a832a9023210c408856e906f210441b51d9831a013c89ec5c92279475e1fd85fca3ab0e6c01683b2a1cb053487251d386f60bca208c3a3082146be8d7862ca25f44bc3e351d1805a46b2208c0450821)) (q (ReplayFast.packedGroup 6 0x169c08a445588aa14b28d8c5c5236142fe15190bea4fb16942fe40d38182376c06980c91c8d43b62d083b0a17f167c0ce5019a1da0bc27afc0d502e5034e0f58fcd217e41140ea8f5f0b8a03046ed804f03c23cac015927d036e091c75684512032034c8e2527d8182376c01587910ed601d4069927d2031034e0608ddb01a60f940208ff8a4fb03046ed845124a7030c75650bf8182050c6ed4d1f818203246ed411587f60ef2069c0c11bb60f7c1f281148183034c68f90bf2032018c01a80c11f9a05742038080a17f03047e690bf0b7e494a85fc0c11f9a42fc929c1ef207d42fe68f803501a6106485f83e31ff247a621e849d077542fe06990bf1f3a49f48f480611ebe0174756921120da205420c87910faa01240608fcd02ba0f342f484a70cc6494c28751e99a3e00d406980c11f9a05748f480809a3f03047e681d71ebe42fc7ce927f1dce015c0f7903f0b82078c7958e47005e0834400877f20da473475681b7047a347a93fce4701823f3485f8f9d03c607bc0eb8f2b207e3d7c2cb85c124f61dfc83692111d5a034c20c927f250149660a99114a45348a41e55257876242842f440c1a4ae3d7c06085cb0b8a496480c40c181824a2293dc02f041a445a060c0d301823cac2cf85a124f5030606081e7207d4a2692b82e525123b9c16f92571ebe0aec0698159027226aa944c0c1207e42fc7ce92571ebe034c0a991972032016c9448ead239a1e2c86a928b1ff2079c7958033033a00dc06a829d0546041c24f9048a517030481f841101a54a26060903f01a6465c80c841d24ae3d7c93fc05b00be034c0a990bf1f3a02040138039006a3cac723820d222e1dfc8369119239e0adc8c99279894e0f3a78ec0570576486a060d0bf1f3a495c7af80d30b82030480c84071e3a49f42f3881520da484493c8ead00ae1164773904502a6130c11e81b5056e464a93ec0d30b2a164c93dcff92246412293cc5c1242206dc756823d24f1030692b8f5f0b8242fc7ce80d300b649ec7fc9123082641242c991f124fa01748368ead102a179c3278663209a159c238843d0182391a93dd2571ebe45be02d85c10b2a0f8c8b7525781a61064069806123e1438601983e321c20672918d27b102d47a620c80d2a3bf435440b85e8a1c3435440b9186935311d429640d3806e40cc06989a92032477c8f4903f217e3e7491883df07c243847fc5231a066034c4d4901923be47a481f8f2b246216842cf8ff9209210548385231a3d240fc795925701aa48c292bd1e9207e3cac14e814b24ad49d602d85cb2361495e02f808103b610547af8ff90066067492ad25d0efd48c602f92550f161f440a581db1ebe016c2e591cf24620f32870c5a721c1495602f90ad24ae49547fc525780660ecc241814b020d495620a91f5829602028f4cf2b0b7e0f9c2cb803723d23f342f58817102a42b486a91190296035493b8ff923ea0a741518107094641228fac19d00020f2a8f4c1510b2e075c7af805b07ce017c06a8788a3bf26a480c80d32066079c81f91df039a3d7a8efc03907ce017c02d814b01aa02043c4840f0b2a3fe2870c83f019a391a4d4c9a908a23ab278ec65924b1034e0698ead135342fc0638f9c822b3fe42d3883e81a74a247238ee72066034c795811507be26a47af81db207e165c201901900b212ac2df9257079926a603f83df24aa015c0d880d31e5642fc7ce89a903de40fc2cb90f71a3f114c8224115a0664a24723805d006a020408a81571f99071e2e68f1c822b017401a80811dce034c79590bf1f3a04543d687b120da206487081c7207e076c7af80570366473c11e92792031071e1728f2b00ba42fc7ce85e30b2e07cc0e382591a3e4112870c05d217e3e7415b82bb1ebe076c12c903f208a165c68fc6590b76179a08ac115056e347c15d903f03b63d7a68fc2e5026a3cac02e8035217e3e742f181f304b2411432c85bb06f60bd4151904920e23fe48fa927e822b42fc93a8f9c81a7021402e8d1f03c607340f38fcd1ebe40fc0a080570b8247a415d878f20da1dd440a910f1ff216d487080d3022a12ac80c83fd2242115486b854d23bd49d61bd9274a51342fc0668f9ca50f0d141c69285864208ca941c7b90e1d49f68f891e900be3b9a92cc44f208942fe01b90bf1d5a4964773805f0296035493e901900aa02041ef81ed03a6077c81f8f5f1e56165c3c4527d80be497a93dd0d50339497e20180809353136408683c309aa12ac7af8fcd05be050415d89a8a4b3043485f8170a3eb0f8494050bf83da40fc85f8ff9250642fc7fc803723e942fe0f6903f24b2074c7af90bf07be0ff480c925f24f542fe01d81df1e5607b481f90bf1c8e00bc2cb81e91f9a074c7af805d010241c40a590491dce0a8c02b819d20de47a28fad1f503da40fa92cc5c124f949562019018a3eb074c0f48f5f1f9a01748fa840324b240628fad1f50101494e2b3904ca3eb052c77380570576494a85fc08500ba114c82285bb006a49540ef91f51e564a147fc83a3107e10f42bc9143217e0eea942d27f25070f8c940c451203149fe01985970bd2205c85690d50762445c2128209233949561ef8403081e40647fc925524ba49f60e98f5ea4ab165492a51f583a63d7c2e081e91f9a47d41ef8403081e40647fc925d102a496a8fac453208a195c826864f006a) (ReplayFast.packedGroup 6 0x4e0206bc2ab01ad49be2d8926ea5e70d24979530b8aae4c2a925c4152495468e03791a2a307011c8c146278dca0d5438486270c3a14b423d858ca72302b49c390730baa1b6a9c7c36926254e362828568a71705ac98f80a8a71305ac04290c0a2eb06f48ba52a58aba4a92389c373017605da387c7412209146e61f852c85834184389870f0a360b043d95089850a42241c752938e8e42ca239c4db08e50db61b69292a70f0ddc38e53858c8e02b218cc3250632068411752b186964ac415a4e5b8952396a315c62b072d4e0e1b58b78a70300fc11581aea6ff00b42ca91770b7e16548c3802d102e205485691190766137c9a146958056165c8bb40d781ae1a5291fc04f247d477e85690d523bd49be022926ea6fb153421089a8a6f7017c06a814b02654de690a91bb1e394dde26086d8a35f16ac8d753758df24dce2b3874ca25744ac0db5371890a2eaa9b7c2bb03714db621d862ca6d702040ae81f2a6d30b7485a51dd80b6477283ec05b20f94d9e01985a1222d44ee00c913aa67f103499f519fa33e1e1a8eec5cb23b94cce2e89332a6cb16541d8536387ee4cfa9b0c3f726bf10ec86b535d8df24d6e1c5874ea6b320d43535357828a01d29aac3e507954d4e2c885e8a6a3150c1a086f4a69f04fc2559126a67316b401d840f26714d362428942a697168c318857b0bf91abe02186aea69319349a3c45304b54d1602d90f6a68701441e65341831e06440f9533f8b5a4ce299ec5bd0bd54cee2d6840b267310ec1de533780a24cd60a48074a667168c998c67b0bf94cbe2bd8634a25b168c33d912ca65b1ca45a5532b8952449a994c6510bcd4c9e2e6918e9047208c3e583b08f4743543d15325a3ee06da991d0d5102e179a990c5ad0b561292046c551011a0214296831d02d54c7e01e909ea63b04a409680248d5f0acc98346ad8d5a1abc2c6412f86de04bc0b9531b8ab2156c5c853198afa15c435b531786de047c0b75315824205c2989c12102e54c4629384d2a61f0da41bb8754a61b05fc444530b86aa1c12984c4bd0a594b6e2ab92daa6030cc41349300a60f16cc0d7530585fe07040f8530387b2116a131c64b04bf098c190825e8a2b14cc95b8514a60307f410c4bad88ce1d3a324c64917594bfe35a8fa4a5fb048c0af4bad86ea1c7a5d3ca8f175a18545d352fb86aa427c2218396a5f30dac3a18302a5e71524979507583fa09ac83a509b86ce426a97bc349215d0c0e1a183030721122e245884aa5eb0dac39f8390a49b16ac9268630a5e71d2485751b98afa46e2978c53f0de94bbe06c92ed8d2e1202975c26d25793ab634c8eaca5d30d0c1c852e79b52030c74552a18a8a4a82972c34707214b8e3a3828d07294b862d985af0e114b7e1b3828507254b760fe826d04314b6e1aa90aea5b314fc28a46218c4210d495a430f86624b643df838306220c3c10c82a70f4e1e5a96cc7f30f4a086418982a689171fac24552d786ba1c4218ac3650629146619d86a30de510be41886650a3210bc41752d585f60e32969c63b22114ae61a992b8a5a3174c2fe52cf8c761c4a966c5ad077d421684286f2a53b4a7421447ab8f561c42965c54b0ad14b2639e8568a58f430c01e809901c2009284cc33b21321bca95cc5490e8a4ae2962d09f0aae08a485752c383420ad2960c47509a14afe27f8568a57b18ec41852bb80ee07ea94bc575252d4ae631290aea56f213c3f28560906320c4389442f8fbe10ba3dcc6e30d8a0a443dc52b5a2221ada959c6c517e9426684c82a6a5630c9411752af871a4ab6190822ea5570dac3a18392a553185c52e47b78f6e2172953c7eb090d1ee63dc8714891b123429652a58d8a1c42951c2910f654a8627b8568a53f1f8c3bd529d8f76213a94dc22d040618b294cc4a5245b011491652978b0618b294ac49f0d694a4e0de825aa523152c85452458a9605aa760c36505fa0e426abcec1248a016c02c8d56a48b3b046bf80571abd3b06026804f00a23b02893c04f07d2172c03a9127079910262049244a03342fc15190189fef16942d38ff6a51f00cc85f90a72359419e0329066a51b172c0db4ead81ae0a6a12cc06704b1030606084531d594a2e0168149225f44bc8d6524f894e0adc92752898b6a102c41f52818ed6206c93bc5c10bd5494e2e0910ea49b160c35b51e993b2277c39289e09f9b10f48814ead9f9a3ab23ebc5b50fad463e338918ea3bf168493b512d882e17f234ac69505350fe61fc924ca09b165c93d5049840e0caa822c607040d40fe0168074a067193c2b54ff981b21202723c5830ae61ada6edc5970b7619648ef927a9a3f035415681068faf011c1df40c18182347c72344bb8892034e25d852c8183034c81f80c11bb61f5c1ef83f307e240cc7fc804123d11f5e7e68ead0fae4a027e6c0c10186376a7cec247247d3cae89680a49dcf0fdc41f47d7807a03046ed9253208a03046ed805101a640fc2dd87d7079523fe24e91028faf02140608ddb00a24114069903f0b761f5c3ea876d10363cac03a80cf028604dc0c18185028a3e747e68ee72066019406a883b2092164c2f48657209a159c1c588fb11fe0092795c0d3207e03046ed802b005a3cac7fc85b5087a20fc1e0840b094640cc419904881a703046ed80d3019e3e7293fc5a7081a20fa838c04520e120fe020883e822b))) (q (q (ReplayFast.packedGroup 6 0x58410b8164a9130da40b9471586c21c52a43c2471e710a9e19782a6a90b028c5e640b5a63e02d2900c18d240206d2a41c229051d511656082e7159d463619782e716d644245ae4aa9a88a2cf2378c379136618ec7d09061198e463484e8f9f29061bc43098aa914e9520e3718b6b156207f41604aa98c2614645548aa0a9030cd437a547f8aa226a2a3ed43327d151ee05b811d0049447e2ed911ea5c70c1c971547983fa0cdc3ad5477868e49b2a3ac33b0ded51ce0fe8aaea89b002c00d8106a7674c7c0834087a5b64c2c1aa86e506d2500484f839305f6035c1408287010d427684e860128992e665438b97172626cc5cc8adb051e50625e7c6f1179e2ac430a8bfe8de31bc430893b28de31bc45565471a11615543ff842121024f42315c3530c5551be1a9832aa8db114c38f546b88a6471aa34c4532735519e23b86daa5470d7c9515465807a0402a31c69b08fa0a6aa23cb95288e2da2152c2910549518698986d8a8bf110483f545d80360034053545b8d4614ec84c4c019802300a96ac36525a91c562ae8714a8b3114c345545786764bc2a2ac1a300f607eaa29c45302dd51469dd82731725513e01a80a6a89b15c4326508f86d2423aa25c111058951261a28392a88f0b9c59f544585ce2d9a3ddc3710f75510e1f885eaa81b17442c64217866e085a582c35b06c62e623bdd40d159e0d84582436d8ef60db28bad41117291ee60558e0a8ef70c948ba429995020b9c5434257853245d2045c25701150c4e85c8b02853f0d7c31d855d0f71085e3bb877b0f661e64189829f042d0b161b086c5058a4a92188cb3d0e4a2d0a127c7250c763f42125c24f0622092aa20c5a9046150fe08b829aa87b1694359543b803a003c0535045869e41141c846a996d230143628bf0850b0d9c14292928d4b1aa42b686a4a7bb50cc9ee80a8a873165c0ce543788b60f44238543580860ad2a19c013001202a2a18c01f0022029212ad1c706e60e4c12a80ac8d831b044ea53bda77a2e525e5c8250c7d1bc630b8bca8417082c378542f888618ca9cfd39f150e09dc5c9542d8b0615ec36d475393661d4c7ba542b8b5618baa14cf6f1dea085470554278b5e18ba0dfc1bf04bd1c563628714a84b04ac0938024852f1ba414b539da73a2e52a11c42327594116158930a8117022c8225421a842300a9e5c55725b64f2c30080aca84330143948b94a83f1a4483d86b0a83b11f429653d1a0fe4f429d8c0970c2a18de29c842e869b03f41a680ef0ffe18dc9d854198c7650648b98fa0a833184c31d8f9f213a3e829d7d3af28322b6aa0dc1f303f601848624087810e0caaa0bc553282d5066137826b150d505e3118708a82b150404a842ea8271c8c9c242c186c61e74160541186d61d02554c6c326fa2aa2a04d409172909361b1863b0499503e2ed86d6a81b0d7c1b18b6ca78f0dac9e3540b8bba1b5a82ec36920b91d063a093c6a8134f3c60253eb8b9a4faaa03c1ff04fa08ba217c27306c618ec217411d823a05c2a02c557213e08a438453cb8dca4e1c05685d52795500e956838ea8030da41c853ff8bb219329feca550c7627fa9fdc099011d4fe605b8170a7ef07cc33c8394a7eb365c6cd86ef1b254fce0b9806502e94fc642293efa0c24a920d6c34b03594fb635882b4a7d7173c3904241857209029f4c035010106b60d685a505694f9e2e786d6a7cb120429653d38c7618448848665061a20b40ba879d27a54a0e6a886ef1a9909061af82bd04824a0a9e6c173279a05d29f1c05f02654f8601a822ca7bf0dac1c852b1835a4ac29eec00d02654f6e2e6864ca7b30a1c82f53d7850e0e529eac3df0bd5203e0fd81f300c24582361c55d259d1b065d884eb17c5179636086c3101e17929ced39d1805415e1bb9056a7a702bc12647bb8da61c823cdc7bb0f350a5618f829527a302dc0ba53cf8e5a2ff29e6c117016d4f2e83f810aa7930c8411a53c78c8e1c7a1cbc623072d4f160aa8172a457048438947bb875a1eec21642c1858209228bcc11d245502de05c9178816b02dc05a53c38aa241fa9e0c4df17c54efe07380f900494ef65b482eb13a9415e82b806702e94eee137827915fd4ee6192831b05694ede0b9908102654ed64a6894f0b194ece3098a9a8da3102c22346cd8da21b329d8c0e700494eb69d6816aa75f09bc13a8a68a75b00f405453ab82d64ea601e9168a17706840fa437586ea42ea14bc297065520862ba85710db51e0e4108782a74f01041e053a5803604ca9d1c81721aa066234bc6970b194e860458206a73f09e413a8aaca73b1ccc5fe539b86ee1c829ccc53b0c261bd2366c6cd0b194e262a89388a72f11dc25253958c2e4e52334c6110cd24bc630892f085530aa411a5395812e0862321c6430c8a16329c9c1a103f54bae1b192ea9e57011c7955391a71e4e42844c36721114dfe1f1937ea6f3172c9bc535d8cfe4d729a9c5c126a54cd60279334a66f0fa499b50e18b4243828dac3e32369044e02b81128c6f002c31b52cf86c64b3a239c55908e54e062c9933ca6ab01449aa530580ee4c12962c35325894b0e1a592c29f3b013c7ce42c981b60b228e6c05323994a961b092a4a1db00cc876528d80b64a327fbc5a31fed146629d8518a5eb0d2497a51d187de4742964c54925910fe602283f8901b016440642ab8b5e) (ReplayFast.packedGroup 6 0x4dd28afc02b266d046617f8118a28b0d1ca00509d8a8a4e323c4c05b0f11189e2ab8626a0f3169495850658986418e03683dca0b3004c00480a49d5b177c2c64c018aae0acc5e24a17888a285a5ffcf7b07ca3e225f9cb7d16ff36b45bf8dc897c336446c583e31b192f7e2b883dc978b0d3c384431f863e0c5c15a4bbf803600340544b93831e2e4a5ccc5570e112e5e25483c68f070ea42c4857f0dae133a30cc7830c312df65be8fe507ca400a5c9c193045d2e2e5be8dad16ff0f8c6dd4b7d87d60fc47eb4b6b8a6614c45be4b678aae427c042938a969b16942d482b4967b169c1df47ab8d8a2e3a163c7ab058d2c5682c8a6093a327444e684e317bd274627484db13a12c1629b85330a6228e2554d15f099d226e1bb889b02e529560c78a5491370ddc9cd931320e62aa444d4aff8af2161c31a44978ae24cba246c49709192bb6528817d171d2b6e9cd837723fa05ca554c58b0b021b6a52cc5350a6e14c45254a55832207c2512c5ad0771285e2d693a694231b9c149926693ff05fc50849ef829605ca4ebc0f301c602da4e9c929139e136c4e5494d929a2e3a4e2c3dd0afa12024d9c4e909da2eaa4cbc57d0ae21ac24c2c18f032a162c2bc93ec929f14d429985311789253626d8b889277149c22d492989c613a45ee44b38ab212ca47dc4e3171d231e00993a4913704849e685890afe1b6a428c991137241d44d7482d802a002408447af8b1215dc35b4795a5ba1e54967460f8c1e51da3d3c29128f11e5e756832a8ef703c435b475386d61c72378c5b30d651a6617d830105351a5e2c68011035d18de06d832a8c570ddc373835521164f2a169c2cf0611036e16980da8c1f4e1c1a3940106ee05cc16791c7015a1b9c06d832b050e022a196c89b02fa23ea189c15102e50c3e1b59448853341fc34b852c816b02d4125d1c7042f114c056420583e607c403f85fc81b7036c06b416f860a069c03d81f081af1a6414d40b5980a085c37283130c1e1bc42ab92db263e427c078860901c2024405a862b0132035c39690b920fe51ec46389290c6e24ea06bd09f0132038498f894d129e51ea05ac2170de2427c30792db0c124c2c2d5869d01de0c4c125939f016a42e4147872d0122182483980d71f4218ec5348ac1288a0c3a06bc601053102d684f809101c21a74077931f06aa1b944a6894f155a1d4c57f832d06e602d406b816f065608148bc4753967a0cbc98087970f4e41cc5b38aa920c51bc6189817d14ad183e125915a85eb0ce417a432d81c202d498b431384962e5217ac53d02c90b1618393d68533110c318424b842e0d24125825786d2093e18383908497085c0439144842f300c85c82171366092c5fe82e5049e05f41ae833504f20e0c3df884725e2295c12b948513660a3c83982e506ba0cd41c187bf108e1ef418286f11601095e10b898501462712125d0b90496085c5cb817d14b2274c13c832d13662c0c31d8299172e41cc0be8a59014609e4162918d04ad0b167e8847108a601fc9734299972e0a3c3a9907316d60b9c12bc0ef1681093e10b8b94849742e44e9824b04f20cd40be82570ef60cb410b89b3049e0c4c14c82c522124bc431d88510ec60e0c0779444858b03c45768bbf167203bc5964299947a4ff4884424f849605f414c80a314ad092e19689d3042e26cc56d94510c76092c5bf86112212505419d8a2501de2c7a125c2170532028c51289d315b651444d9824b0a860d0431d90648497274c10b8adb28a2095c5a6829904120cb44d9860f058a068414e85430682058431d81350dc6093c17a87af21aa06643e093151cd22e2c120824b25491f062298f2e849f093c0b88e8b0186052c6d442c593a6085c12b832d169a2c7c1488adb13661f0498a817117160434a2382c48f83511c127c453049d095e839832c8233046412b4299a1720a62188c7c125490a6610b939f065a274c4d98b99051e05f419a875320e620b414c8f9f213a03bc7d0863b28890a663098299062120b64f78a17105a27fa196c217065a2e5c0c189d6865b085c4e98a55065a09cc85c8996865b085c4ba8985014627144d990b90c2214fc4cb877b0c760cb252ac9d3042e25d44c280a3138a26cc1b790b9132e514452a499795b6060c4cb4a55960a4f4a4e2cb7f030627124c2d0b9042e4e7c4d98b99051e060c4c29419132d274e10b8b9302fa060c52a89d3162a2d9c85c80f117c22ffc5c989b327762bfc59c80ef16792ce619a82e70a3241e488e4b15842e2e4c0c1907313a50cb621791090cca02fc1869068842f085c1a283690f85092e42b885b0ef21e7c0b280bf04950c4e3928acf25a62d72188c0ef14e9085e188830718020c441b48303271e2ff41c8832d068e085c5588b4114b22dac5f98161062628360fe829e842f0da41c8834718020c44181938f17fa1c9410b8b15167229d4a458a0c842f2ff41ca826706d20e441a3832d18020c449c78281155e1c9410b882d13fe2beca45d3f10679085e309877b0dc6285c56780930a8607f410b948a980341cc188c36917fa30049748a7516820c44a46833f04ee0d1ca3b940105020bec560882d16294ba618092e8a91b268c0bc8a0c98032ff48a2834728ee5004133828105f630046018b0106762da4557882d8c761b8c30981fd058220b4332548b8e4a093c84e8fce842f)) (q (ReplayFast.packedGroup 6 0x13141f08d00a3a7079c0e68ca7159233cc0ef81e3199e31dc40582bb0f1e1ec465d91d3199d2b260ef81e71976073465381e3246e2b246538ccf18ee0aec193832305b20ca4935845904ba496a935cca7199e31dc15d832706460b641949346a46f079c0e68ca703c6333c1fe83df03be0ca4191832723fa345416d82bd246e49ac9a3c25b24b732ec667831d0646496a935d23703ce073465381e3199e0ff41ef91fd1a2a0af4193832305b6077c65d8329063a116412e925b871a0dec563523783be079c65d81cd194e2b2611e923687fb079c1fe8ac924b633ca564c3fd03ce2b240e6925d194d496e1fe81e7159241b40f18ccf039a329c0ef8cbb24b631dc37486e708a2317c11d8053239a06cc89e85b9056e4d8c68a525b80ae202c15d91b119e606cc91bd25b1a210ff61fe90cf864605ca209c6d7195d0ff60e683fd0b72433ca4943fd839a077c0f18ac907fa41b437486e7082648dc908921b056e49ac9a3948f8bb64d8e26686dea68f446483691b124360adc90886e90dce4d1c36f85d5227233da9a3c4a7079a525462d526b959241b48d881e324d6315c669845924ba332a935cac920da46c488c913d18ca349422c913919f948de20981cd1592446491b83cb194548de0e681e300720c8c193934705b6433c02f937b02960f4c04050cf864e0c8c0e681e3268e0b6c1d280390dd61ba42928529031e480c2c685b303524dec0a580d5098649aa209d237268e48dc00081cd03be078c56483fd0826205c856906d26c6016ca4790cf292208f4a4ac45319ed524602d9193063a0c8c0da82b7071a0deca48814719e213149bd50cf86521ba419186e7047209740da85d5056e480c36f8cdb098a16541d98cf1090646b467d814b219d4d8e0e692371592446401c818f26c6328c02a8c530dd21b9c0978127016e15fc36a549195aa01fc4c85237839a077c0f18ac907fa44642039236a91f484402d8c5aa46f464c193832305b60c741c6837b246e4d8e651937b094e446a91bc05b19fa0af45a851939996016c64f440788a20c8c0ba43fda0da0c8c1938c9d196617049318c6d246e205c856936305b6331415e913d239e014c65b8c5507fa101c261815323250ff665c948f196a0ff45ad548f800200e400291ad09063304159814b22d54d8e8368cb324c631b488c9139196e4d1e20191fc9593077c0e681e7102a2b2465d8c9d246f17042f591b70b2a32f499c8cb4959320543e281e303be07340f38323064e104c6678ca7159233cc02d92370d7a204c89e82db18ee1e443ea9137094e4dea91bc1e7039a077c0f1881508261f145648cf3246e4774653523783ce34545648cf3039a329c37486e7047a34448e182b710a5480e37586e9031e0e8c2da858c9593079c0e68ca703c6077c37583290a560c8c2928529031e0e949018ce31592345488f82e10b1e16cc0d28d01094a344c24291ad075e00c42128c41233a100c12d8c5f04762b92564c1e7039a077c0f1920319c60e6c1d28ca7199e1bac3748323064e063c35e85c9057a0b6c564858d0b1e16bc2d98d0f1a261a3c9008d11246e496e11d845918bd48de65382bd0b92018c1948323036a1e3c3fd86c9094e48ec9bd845900fe101c63b825b131e05046805201847a17fc9004ac9994e0af419483230bae0974688823d15920f4c2038acd1a0212b49bd8c76a4070e946538ccf0dd60ca429586e906461494193818f0b6a0ff488f858d1a2a0b6c2eb82bd04ba344411e8ac8882700e437586e9031e104c1d292030b6a16342dc85d7218e43e49b18d18a4070e9437586e9031e480c2c685b90bae496c87c8ce6a40716bc2d992030b8232a4656865f246d480e863921d1a39104e1948323291e104c9a394932922332c64f84532406315aa49c5bf0b82328aa48c6eb0dce52442ea90330c99524690e90c70dce5244a498ced018234a491e92530cc6342c8c68d2ea9270af493b85952386336aa48cca3280a3282209c0390dd61ba40c783a30b6a16342dc85d50826431c99c8ca88827104ca4890c72926479499c8cf4a9274ce4060549199ae4cf42c8948a8827431c90e94850826448c1de843b1a39523ea4790f919ed523e2df90f9218e3464a02948da672339aa45d33919a1521699c8d02a8f333cc67183e5184951462ca859319d5512e2e591cd289341bc9b3532186924c823d1c7a304f551161079116a83350641f183e71c49506671183ed1c6150562b180d2a80b16541f191868d4f12142ce86a6a807016425883cea257170489553fda34611244d453d3868a0a2c1c950df8842437a9e7d3cf27a6371a9f6c45320714f5e7cc8f8f07c23e129e9cfe307de40329e7d3cf1ba60f947f753cf87c20fa46dc512980b608f48d8912904f54f2e02e8080a26f172c89b4823884e00c4411861aa7773ef41f08fb2a74f00cc85f46a58066121415186a5217d44d689a819ca74b44641e747798066067a0b2c77902c94e7e8fe815e9aeb35dc3778d749783149c29184a495472a8c30b8bc0a71b0d14a0150a7806642fc85383b4a6eb0d0c18f83908d4b44d4352470386921c0a990c7490e09180e990862d0dd6180a99bc29128954cbe1a4874907254b9e143834506294b761a48747072d4b4e173838289171464351848a97ff2ffc1f883eb1eed4ac61a99404a4cf1cbc9e7518d8cfa) (ReplayFast.packedGroup 6 0x44f48368815265231ec63c91b707d6113c63951a98dd61b948d45329809e44f483688150f221dac2de813d10720a74994908d00ea03248db858f004e06bc111822118854ca609e804f227a1e443b5903f07be0fcc1f58c7f2956113c1fc8ce698ff33c46708d050bae480a61fc1e10072309460c8c1518fe4ca491b8c290bae30844098c3f07ce308a994d1a720da20543c787fb00ae0af42e080392316179c1ef856d0b2a164c3648c1f185a12b43eb849b184548de37586e50c9e194461391a98446509a63fd1a720da20542e080390dd61ba40c79203183e1654a0285e718420e942c685af184e19443bac44f1851104e1fe81e1064e0c8c16c80390dd21b9c2098775281e30ba3bac3a50dd614ac37485250dce063c3ba8ca718d632bc026813d0bb6447c90186df0b6632842608cad207e32948d487668eeb013c3ba85b90bb6345463f9263027a1e44836876b102a40fc676932907be0fcc3eb849d1a1540fe1f8903e8eeb013c1d286eb0dd21b9c0c792030b1a163c2d98775246e4dbc36f84c1295d4dbe9b78c7ea95f1ba437385290dae134a91bc7750dd21b9c63b8d1519c6344c09e86df005a01d426087671a0246a685691d08eeb1ba437387751a2a338c36f83ef098234023bac6e90dce0fcc1f88ced19c2130436f441387fa0784193832305b200e491b9203082651e4a4c87751aaf0fac1f88cda8eeb00e461f8c208827355c37486e708261b5c6174413a3521dd420951a98dd21b9c36b8c7e8eeb0aec09e87751016498c67947758dd21b9c3c787910eea1dac8d48075094e00b436f8cec88271ba43738412a46f00e46ab83fd03c20c9c19182d90dce16e491b8ca7183231ac6518caf07d652bc3b2911923c20f32a57c13d07d6032403a8c35005a088465086af195a487440a91192512485465252378b7200e41fe81e1246e175468a8c2f18fe33f41f5926320da2054994c0c9243a313469482210d5d48de01c8d5707fa0784193832305b21b9c2f092370576305463b93290db152b60a4849d18e94ca663983eb0ae216e437486e50a52129c26883cd0fa21f54856881b243a31f4358849b090631c42ca91d4a46f16e40f080390a52486c3c787910eea1dac3ea9237094e13449948cf318e6308409e91a907be0fc4a55ca7d19b54ca601c83cd07be30fc1f58a7d28f130fe1ef8039184a0f8c53e8c1e96cb164499448e79a020fac61143fd864e0c8c16c8039065214a40fc949511ce16e42f985cd0ba2097426b83fd19ae32bc6628c7f1a4a0aec61f43fd9aae0c8c19382d907fa2d94a54c3290646097465b8ca324b633da5b2c3290646097437394a918d632ac15f84b115a62d9431d8b62a95344f415e87910faa500c63d8ad3047a31b21fec3290646097419382d91966327c6378ccb19a60b0c25883fca94f0af448954a399de0f9461849138dca1b9c5a88b730e522dd2473c18f064e0c8c16c803903f216a4a4a86eb0dd2480c2c681f911ce0e94193832305b2105c48994a1294652966178cfd07ca33b2a51c8ef057a0b0c63754a19832328c1f28ca0a93f0af4477549d863a0c8c37286e7071a1d3a9a7cc9f18de332c4098cd691cf0e94193832305b2239c60e8c9f18de3334665934f1991239e29483a509ae52746358ca3194a32bc25482bf11cd52761d29499293a31fc63a91e518e5527615d88eea69f00b49a749138a520e9426b832706460b6437388e5122624943628cd7195e0aec63f5499a92e308c67883e519c1525ea4b8c1f07d2336aa4bc3e107de3082a4ac6e90dce4f9a935cccd07ce332a564c49f0d6129f624e87d6807300e486743fd847a2b321fcc5b507f100e61fe83df007249641fe83df14fa47f456481e303be0734a4a94990c9e49ac65285c1089e525a935c32706460b6c18e83ed19da32846648cb5057a49aaa4cd49d07da113ca4c549d864e0c8c16d8ca51972333468582bd16de1964a4dc44f1a095266194832304ba0c9c16d8ced1942332465a8ce7057a196411e8ad0a92f329465c8ccd1a16341467082bd047a165440e81b4a92b0ca40ef81cd064629f490185d704ba0ff41ef80390b6a0ef40f18ac903ce0c742289339107e0e34119936323a630dc05f8c54a3a71b94373874f23a6524655a8b0704d22e6a9b1c46d0dba1a2a92dc2bd187f08f45694a7d83be073401c81e307fa2b2453e83df00be04840404a7d87be00e461f9259064e0c8c16d949307be0ca418e93470b6a496c6658cb7194633f415e9339107e0e3467a8233187a0dec1088a7ca4b70f9c6528cb9199a342ca42805b227a164432f881c987f496c9a39203187e32dc1f38cb8a68f4d1c1f183e719c14d1e67883ed19b530fe01c8329064615c42ea825d268e0ca4191825d07be0c741f183e7194a33346828ce1047a4ce441f9485071a08cc61f837b042229929a3c3df194633c467b83ed0cb208f466d8afd160e0ef4270846d1601496e1ef803924b148de37386d8a3a7198c32c8d2695930ff40f181df039a079c3738ccf194e32ec5648cf300b6172c8e9925b056e0af468a92370baa34448d887910faa49e436c52378dd21b9c90192370dbd496e65d8ccf063a0c8c92d926b871a0dec5a8525b994e33cc1948323064e0b6c92d85d504ba344465d823d199e0c74191838d06f62b7a92dc6e90dce480c36a923799c6)))) (q (q (q (ReplayFast.packedGroup 6 0x165437486e5194649dc40b90ad23aa120c35844458dd614ac2928ced19b60fe61d2911e8447104c01c85e303f20fe431e86bf092e044406a83eb0446111401486af0b22164c6848d1d16c64cd2357c02907d645dc09a81490f1202f40328c5c892f128c47444458072178c0fc86af24061b942c88593189234741108445092d1abe20980390bc607e41fc863d0d7e088c1f5917084470fac9018ca5044600a461a82210d5e32b4419881522320b5465785d519562104629843d2751088e65281490eb245dc11185930d5e32b25b1c76b2352206c81948e98b6a1ba437286b08eb3329465481490b2245da363c759243918f61fc80390bc607e42098c190c7a1afe2058a7c8d2f1754614463d8072480c61183e723ca30bc2ea8c29246e49821fcd2030b7216d41d180390bc607e420986eb0a560c8c29286e7064e063c1fc8c191842063488f85d705b630bc61482bd246e18f434b91a916e223a461385910bfe2d9440b88110d7e0f5c5b1469785121aba31ecc2f0dce30b42c9868f16de23b45ba85e70506205c569863d10210fe601c85e303f21a5c1fc8cf50cb71a048d443f98d2e104c01c85e303f2196c2da83a30dd614ac292818f223e0fe49b08ca90182340c02783f323151a5e20980390bc607e432d81110d8e0fe490185d70b6a063c1d185250dd614ac88f806d0b2216e461f869701923b9c61a4c3f8b2232bc6928d0b009e0fcc895824718ca032461f8c4c8d8f164420980390bc607e432d92030b720444651869719fa175467b86c7102a41b47ce8c5b00ca032461e8c3f8442021479546c7a40616e42c8869719fa17545b28cf68d2f20748ec465ba4060eac32791a90cb6328c67a804f0b22194467b85d519fa42341ef83f30fae127463f465ba40616d41d186eb0a5614940c7911f0bae196c69286510181196e90185d70756196c68c8cab0b22013c84683f307f231fa32dc5b50756194434b91d91dce1e44621876b0052196c1fc8d028cb70fcc99a44138072307464f84131992196c66592030bae334c2e88ccf0d8e480c2eb8cd30ba2333c2dc936116ca334232dc4131992480c3738c3f199e07842f985cf0b9a32cc66b8cd3293a336432d9208987f104c66492030072307464f804f0bc60fac0fc8f270b72193c8d48cd1245e46da209cc9f0072104c6658c3f03f2333c2ca8039183a0f942e5804f245200e460e937f199a1b94373864f2352334432e937319b130fe01c8c1d0826332c1f28c9f031e07842d48cb3187e17346354c3f9966327c37586e90b1a30fc635cebd19a530fe33a89138bf6247a33ac6eb0dce193411c91dc88271bac374818f074a104c66785a92819104e64f8111007230742098cd70b920e942f183f103f219d42eb8cd30d8e48f4327865123523342363c81520da3e742288c568ceb16542e48039183a0e6c027818d0dd61ba4373818f0b1a16bc2d981a919a2335433a868f102e2054408906d0bfe06dc66982390adb19dc32644138dd21b9c1fec4cd05e3176c36a411180721ba419186e7064e0b641fe81e105e2307464f8ccf18de013c2e0856d19ae1b1c4898cc90826206c088876b199640fc2ed813f0dbe130466644138dd21b9c91e864f2352214c2098cd0822317040278815103641b488c876b239e0f34088903e922700e460e81e1199e1b1c02786eb0a5614940c783a30b6a447c665922f24061754669818f07461494375852b0b6a447c6658047007230740f08ccf0d8e1ba4372891319aa1abc0d086f0922717042c988330bd23334328933b19a11b1e1f883eb1992332c2ed92028adb00e41788c1d193e31bc1fe81e1199e469c83688150ada1b1c1f983f107d6333466483f919951b1e9c086af19a919d637486e507e24e043788cd48adb0ff40f082f1199e327c63791a720da20542e08039183a088c668856d07d6332c2278b6519a515b62c88c9f18de469c83688150d7a17049a785e9089e104e3288cd285e30ff40f080390dd61ba40c784130d7a30fc1788ca718ee013c8ec813d0f161e443b5867519c60e6c016807528f20e9441c829d0d8e244c0d2856d0b19244e2e4818d260e06bc689858f0b5e1a3c68788110bfe113c68846c7807e310405e845118bd19d60f08ca7027a1af4901856d23060a7441c449b89361ac22b6c1e10442310405e8c5f08a2114c2f042f187fa104c193832305b219d417891a90ada31ac65482bf0ca22dba2b6c2f1235216f461f804f23b21e44836876b102a2d9463c813d10720a742b6903f19c915b68d491830442032462142f18b7a30fc327828905e215ac2f383df07e20fac2b685910d2e0af48ec878f0ff61b1c38689130d1233ba489c7d723060a7441c813d29591a5e6508ca326c232a2178c8151032206c83687b10ed64764635804d057e04f4178903f053a460c650467588260ff461f832706460b649948289051a1a5c6358cab057e19d44898cb08d2f4ca463985bd009e47648c5906d07be0fcc1f883eb102a31fc2f3858f0d2e0a7441c813d0cee31ea34bc6eb0dd2063ca5591830d2e175c673532998e646a49b7859118f24ca4654536f8b7a179c40a906d26de4764a578caaa6df4dbc027908ca6df31ac15f8b6e98e716f432791a918e632a46358cab0b2252bc2f58815223220349b754af87d64dbe2278ca298e7193c8d485bd009e) (ReplayFast.packedGroup 6 0x8f424b8c208447088c15b82cf232a3052111c6e90dce4ddc4298c2124ea30a20d3c6eb0dca193c32f936d184d032e02380390196307c2da82210b821bac37281a7236e15ac613864f26d9069e02380390196307c01f81dd183608842e083df034e179c2c982af1859069e32f935f184d032e01c803f03ba011c60d82210b821654a0285e7184219643ba40478442032c02383eb009e46aa023c0cb20da20543c590ad044200fc0ee8047034e0abc1118cb5197247446604223a8a2170493b85e707e60fc432c8c7e83cb16541f891d4834f1ba437281a707fa104a0d3c5c103ca04440d383f7196d07969ea935e834f04441ef83f7099a33d2088c5b506520c7441f82330445011e065906d102a08842e0803f03ca07740c782af034e0e8c02385b508260444205933b0602435c2f982ad0cbe179a156c329064633d4227825d1a324d8c32c823d160d069e01f82af019641b440a82210b820774a28944328a232d466d844f21d2339a065c04f044200fc0f281dd01960f7c1f983f107d60ab415785db034e06a40d083010c7a32d466d91b1094518f620990d7074648fc11c818f267617cc908866d089e18f2336d36323a517ce2e0818d0dd614ac2928cb7198232f488f844f198a32fc9b1868f0ca22d942ff895d20b5176e2ed81111969176e8d8811119b6128e2278ce68223460c0238329063a0442209c5910b2634749b08cfa855b32e48d88c7e819700fc0ee82210196033c2e0804f196a16542f58595102e206c856876b23aa40fc241813500860ab408380d5026e31b2157c6e90dca0ff2065c221007e0774375852b0dd21494372818f074616d40658413055e447c662938107fa3302157c413196e482c66085b50dd21b9415784a30d71104e40a8413019230da209c5b51dce497465b40cb809e46c411092112406104c40a80cb0bb6175c2f9863d88a6316a2f9c221009e48bc20945db8b6a3114773925d19ed104e02791b1240616d402383a3044200fc0f281dd00721bac29586e90a4a1b940c784cd0826175488f8d1919ee4cec21d8d050c6a20cc85d86f11a45104e266804f2362484490185b50dd61b942ed85d708260304336936c8bb7480c2f093611a31133632f935288274e0490186e90dca17842298c6307fb0abc3784223855a460a110c03f03ca00e461281dd034b033c65d4111a5124cec119403f87fa18f4111841302221bac37486e7031e00fc9018ce3073608841d2858d0b1e16bc2d981a51a1e344c2ed84cd0da9176e653818d06461b9419382db1a2a172415e91d90d1e1e4c5b98a830c1a15ba110c3fd044600fc9018ca7007233cca3c865b0be500fe31e822307fa329c01c81f9022215fc2b885f30bb6175401f80c9188100fe6888cf3007200fc11081af0cea317c83e83df107e51e233ac221007e063c0328085277e45f22f9c22307fa329c01c81f908260c8c19382db1a2a0af42f9828d294e1a2468b45f3a352343c37286e716de2dd45b986130e4a2a0c68b82870e9d0ff631e8413022200e418e8323064e14a40c781e10b520bc41fe85f30b9e17d42e682db0cea2394267949d071e053c4df8b5b05d62de2472d49d0dca1b9c5ad8bbb177a2ed45d787250d8a34ba33ac32706460b6c0c785a905e219d447294a919f92396193832305b60c741f4949d071e23942088d0b294e3292472c4111a1919d6193832305b60c74a5094a5293a0e3ca5394a319fd0ff60c785a905e2078431e8413022200e437586e906460c9c901858d07fa336c651802d0cea526447282db293e33f2472c6e90dce1aba33ac6e90dce19d436a86d7098a04944748cf08ceb328c191832705b633f48ec82bd0f2223943b59335082e33c21fec3fd07ca2d8c33a832706460b6ca4f89130dce25b4372896712be1c94a4e8cb08ceb3314657891f0bf619d475e8d2496c70ff41f286e90dce1b5436b84a7098a049415b8759194a23a60a4887c8eb348e489b43fd8dd21b9c65085cb07fa33b436a86d7094e131415b9499239e46ec9a143fd87fa328231ec2230826044401c818f184a07842d48759240618f23accc1918360ca419183270b9e173416d8c2f04ba496c614463d85e2308460c86eb0dd21b9c2c6863d185e196ca4c86af898a1b5232dc5cb00b61ba437386d5249e1b5a31ecc1907fb0c8c19386bd057a0b6c47742f18dd61ba41d2940c8447104c08880390bc607e411183fd1832307c8b78c2105e2014c2288c12892f116461442f1807245bc61085c10dd21b9c178881520da44f490d8c2f056e523a178c03922de308403685950b82494c61184c305e230bc84685e707be48dc91d8c2885e31ba437382f087fb088c01c85e303f20ff402891b507d616fc22284970ad511161f58051245d0ff611180390bc607e42098111031e0ff46508cdb009e170422291d920da20542278ce716ca196c6724497a36e193c8d48ce4888b336c37486e719da111426685db23fa163c36f83df056e06e21fec1110826125c31e83f10b2a1abc3b5881b24ee0ff2357c1110826125c31e83fd009e050c81f43fd8dd21b9c65183fd195d18f61f8859506460c9c35e85bd05b617ac40b8815215a41b48ec8ca3195a01b48e88ca5098603540a78132892f16cc1f885950dd61ba4372818f092e0e942c685b90bd6205c85691d509060acc35c449787e2)) (q (ReplayFast.packedGroup 6 0x260e008801f0ad2152c0534915930627041f083e907460f9c48a8dae96a736ac573c3ed1b792706233898307460e941ef857f0aee27046d58a8387da17f46de4a7d8b0a15dc53e49c193060e8c1d283df0afe15dc1f983ef0bfa3f624dec443045202a24c1c3a3074a52644c189bd138129f62b485490c592706474845f074a004400f85690a96029c0648e30937b0e8c008801f07ca41fc2a3854b014e03247124983874a0e8c5c589151b9124ce2298dcc922b0f7c2bf857708ce17f2489c611126523a61d383a90aca14b23bac3a30ee9239683790be90831a0c2fe483380b608f48fb91b090470f7c2bf85770bf91f1e2a1929d26a11dd6670907e8de31b9c83f46c79f2e12c476446bf8ae215ec3184675857a08f40da466d8b3e00cc89a86a68c7b013431e45e98b2e17a231ec02b027a01d2305d06d24e917ce2f980cf018e352a2f9ce770186363a2f2cbff17c1176e19f86130a6a1bd22ecc3472711175e83994608b6b110c80743b380660eca2d9c549264116be2558c808adf1974903456ba42a31ba266c529099e30646178c2118460af42548b54898333dc69284a91a0912be65b8cc5095232e2245c1491071104e37286e707fb1a249ad43af8c22184c54e42ef8b9e196a159d11905650ab633b82ac859b1a240ee42b38b7e4d52157c6e90dce177416686d6855b1bac373825327fd0aae016814322ed077637286e726e507262948525094a0f0c2678d1d19ca340c0e480c0839744649aa41c9890a12a45ee41bb8dd61b9433d862c834f159c0d341ab8d061d3a0d3c6e50dce1a0c3a641a59aae30841f18c1e80b31b94373874c807f1a3c9ac4039831a1a3c161856f0f2606ea002c32906460c9c01c803f039e07240e5805907be00142ef91a32406069c0d58c2507de069468041ab87be468c2ef832906460c9c1f883ed034a308a0d3c3df2346177c1948323064e307c67183f319c20696130906509824da2002c059000a00fc0e78039184233cc1f983f119e21afc66d4059834a001401f81c9196e033c02c41a5834e016401f81cb0392073c0c785df019616bc2d981dd034a06ac0678cb318da013409e856b22c640fa0eec1a503ba06ae15581ab19790aae062865f08a231820eec02d019e3304868856b19721f1c40b41ab8ca2113c65f41a9889e34620d3c1a700b200fc0e480cf1969069e02c8005007e07240c785b50196033c65b4111938226f430b898281971bac37483a51d590166002803f0392073c01c86eb0dd2063c6128c1b18420e942ef858d0b5e309c32f856b102a20943ba8c1b184a309c32f85bb0bfe11449388c12800b00fc0e481cf007207746128c1b0b7e0aac0028c2300b2205488c80cb183e480c2ee8c2f0952446a065c03f007207740028c230556073c1e185250a520eac20f80cb0b6630b42529370819700e40ee803f039e30942df80051846072c02183c30756107c2ca80cb0556072460d8059102a446490a8c1500d6205c856839d0dd61ba4373818f034e044461381a912322ee448a91330b1a30a40e185dd0bfe2d642f28c2e8353308c61285bf1836016440a9119242a305406a83c30756107c2ca8673185221044118c131822021448f8024822319f408841a7983a306c18e8323071e30c41be8b7882231bac37294270c5a08ac2128c1100624d92065c03903ba00fc0e78c250392306c1558059102a44642df86eb0dca193c32f8c270b5e18b40d38425183e428c90b4059a30e50142b5858f034e307a002c2ab007e073c01c81dd184a16fc0e48c1b0dce1afc60f8595000a1f5440d90c7243a17a46138c2d0cc646346184005807e072c0e4831d06460e340c786e90dd6032c01c803f0392072c0ee81cf184a0aac26c86bf00b230540888c2f000a163460d8c1d06f62422002cc1f280a20643d885bf1836307418e83230dca1b9c0e185d9185219641c6837b242e446c00290a3095e14e40d4870d0d8a2d4c24582ee83532dec2328b9e80b30aac01f81cf007207746128059242d032e01f81cf0072077461286bf183e0aac2b881ab0352032c2df8059000a3054241814f22d50aae01f81cf0072077461283df07c60f9c60f8a7d184507760ee803f0392073c0d24223871a1b720eec03f03921bac37485bf07d607741d185b52266111437586e5236e15ac327822321f24db468c42238dd61b949b68cbc83bb01448da81dc8223131408841dd83ba33ac01f81c9196a0fac2df805107961f5440d80c9218e30ec67282b30555088637486e70bba0b5c36f41dd87d616fc02886c682231ba437385dd0da9011e0218d1e807f011c01f81dd193a00e40678c18819700e490191b5183d011e01c82210b82011c01f81dd1836032c40a906d2422304c15682b72232205c1578c2d0b26088c611841318420ebc1ef83ed183e4d7c08843af985a0adc24b8c2f0d1e0e9461190ad031a1bac37485250dca14a40c783fd2406163460f84a50b5e0e6c2428c2710222fac30583ae87fb0adc24b8c2f18360ca419185d704ba30a41fe823d07a62b9a24bc6e90dce503a209c6e700b60f9c8e0913723c230ba111c2210072011c01f85c103ba306c065881520da484460982ad2232088c61791a7182a104c610805b24f2019415b90e48827130c22c83fd98360ca419186e704ba30a411e8b0f0d8a2bf2156c1b5239e) (ReplayFast.packedGroup 6 0x44648e7913d056e3e5c79a85cb00b615fc2c492790db5182e1d181cf037607b47bc81e71df600cc0b48f930b3207bc7b6843f07be15dc00c80110b124d9c0cd90bf033a08247078f95053a0204a1892db01e21ae221fc1bb06270f7c15cc57f0aee2102122c20f26cd084e107944a837706ec00883df0032073c04081bd829605c20ddc1bd0376114c81341bb837a05a481281bb039e1e8c13d83df0afe16242e182130caa194c7c8902d03d2077c0e988e91f7e3c847a9847100b641fc2208e3903361dfc8369119239e44f41e782b7239240aa109c1bb12bd06f60dd801107be00640e78081015e0e8c0b4827b00e216fc1f18cdf19ba3f9c0de84531fd2194446483131e8608f412182451ef207a40ef8fab1e26084c147890304120ae483988ea8573164417393a316c9084e839828711d622ec15c821504261ecc3b880d0862715fc00c9073218906f613d83e3074606f4144c4531fd106f611c8169074609ec1f18fe70b7e06ec0e786510bfe06f47a1805b264906f61d18fe703ae074c0e681bd1f563de478988eb041e22eca0383450696240c17388d483771184327801107be00640e7808102d209ec2bf81bb0ce61a2414483e31f22409c81285c30bfe0c4c7a981d7039a3c8440f93670efe209431f8239087d0c4e2e1883285130e8c00883df0032073c040827b1fca3de47f48fe70b7e17fc14481cd10663d0a144c3a31fca15fc00f8289233a513c1a8822f280e0c84189843fa0e6506a144c3a31fce3c4c2c886631c4906ee327816904f6073c1d18289037610fc0ef860b1fca38947898fe70b7e165c331d3230335182e13d83e31c723c8481282150c1510fe0b49458837705a40dd4289839e46740ddc28928b105a61ef843f088606ec3d181cf003e513c1d383a902d110fe3ba843f0d0219ec4e0443f874e198c21f83a9039e1dd44c1852c94fb12c46f949838b0a15dc372831d06520014680862f03da08b23bac663087e09ec1f187748cc70f7c0dd86630d02260c4e0cf91019a38e24c1c27b074a0e8c1f19419019a3de248ac39512111e8e1d283a3268e3402331c5850aee18b43728914837715dc33d81bb122909ee0e783a504f63d340e98f87039a3c640ed90030f4633c41ef86631382401410788bb046229f423888e9130529f61d28cf128bd27061ef83a5039e09ec7a681d31f0e1e8c678891508860334718491588e223a453e47a3874a0e8c7eb81cf04f63d340ed9003039a3c642d0803303a63e1c008801f0f46413440094451c6208245ac47a380220f7c00c81cf074a09ec7a681d71f6a074c7c381cd1e32076c80183a31fae193c04081350b421e1486a87b1102e0dec2f382f30b760adc803825913811e862dd8b6484f70e940e783df0032004413d8f190f421e8c7da8081074a07a47c383a31fae05441838edb00ae2454806838112112456339867d200e245480247a38f42193c1d283a31fae09ec78c85a1039e0f7c00c801101021e8c7c381ed200617045a947a385ca0e9478c81b107463f5c13381f306f6193c2d080330ce219ec8039005047a083c3d194448f430e941d18fd704f63c642d081cf07be006400887a11506114c04090070b8a2d8c7da8b751f0e07b48018b538bce20548368b5296eb06c42bf857704ce08125b1c3a519e216142bf85770b1207a41838f8712060e040c4900d11d24ed2541c3a507463f5c13d8f190066073c008801f1d322a0c7da81e903de3e1c80192110f16435482688011c6208241078b598152110c8024a838f42073c1ef8019002202040a583a51db60aec98b88ea9383031c74c47a1874a1e8441190028f430e9467883df1382114c80386510cae1e824e0c01107be00640e783a513823e1c04081e91f6a0e8c7eb827b1e3200cc67883a707522a0c5ac878b21aa2004104943102d305a42964b59874a073c5a9d26302963b6a541c3a51d3202fc71849c187be198a13dc27b074a073c0f3900303be3e1c0f18fb519e20f7c1bd8663120603341ca8e3111d2517c2384663874a33c4331865f0f43403480288e908e210fc83f427b839e079c0ef81e307be00640088081026a193c1d290030b820e8c7eb85951f0e3ed42bb801106f609ec0d7829d21c509ee1d2864f1f6a3e1c80180c71d320dec2e0820913824034339867d200e401411e85ff04f62f2c3d049c1874a3e1c39180cd1c6208aca2c481f9e42083c812460b884e22d20e7c3a3074a073c30c881f0d0e033c3054915841e51248d8481f87460e940e788230c31182e30581cf074a0e8c7bc83e51f0d186e2e394028c170e8c1d281cf0c320f7c2bf85770bfa182c1d183a5039e186434193cf122a2d644aa460b874a0e8c48a94990c1518665be83e907e60fbc7ec41cf9382073c3418b531505073e48a83a3074a52645b181cf0c170e9c1d4895509ce250c2a7852c839f2d8c37683a50746270432785770022007c6d68dbb150619ec343867125b6372c6c78dcd0bfe18646b781cf21d636041cb860b103e186c0538d388c331664019820f0c3251125a9c3a507462d4c5b8c3e107ce36ba5b1c91512aa0e941d193cf13822d664b387350e4e24249e3896c95070e941d18b7e938315dc2bf83df13820e8c1d28b8b0bfa37224e0c5770afe0f7c1d289c107c22a0a4e0c3a3074a0f7c2bf85771b5636b41f385fd1b5d))) (q (q (ReplayFast.packedGroup 6 0x2d227cc33521090ea62588ee287331b942ab907e86330c64961419f8732067c432439982fe05e443a419f830a227201fd07f064e0c7400283a9007e067c0028c9b02b6336415188d8833f056c15a403f800a0c741938023002200fc2418107056a067c37385890afe1b54697896d12961b1417c88ee833f129c18e8005064e00fc241802300220e8c6778107056a1bc41d4859d074a33fc372877507be13f44aa896710fa1a7c27c8d2f0b8e067c3e89137268632c40eb8c30833f0e8c6778005193600cc0c586e50b0a15dc1cc90ad21aa2044876819f0c1a109410486351a4113e6373857f0b121b5c17b8187121100fe1d48943074633bc0028c9b0b3a0c7437383270afe16243d1829d056a1eb41ef84f907661b543e4803f1a5d1eb648f83a519fe0e8c67783e3294607bc68b47a391b2001464d83a319de16741d28cff0dce15fc01180190b120a8c66c877507be13e41d986d50f8a34bc88c880d190204cc165913919611dd648f83a519fe0e8c00c80110102528a378c023002248ca1d4c3a319de0ea4252934d1a190e9e1d383a91a5614b2363d0ff0ac1198e0be88a683c7244448c85850aee0e9c1d489230c5a1844378852d03c62492305c5490b6b1b9483f4441888203240678e108883364c0668d3a887f02fc0618d3a85e735340648dee8573152c378427b814618ba0f1c7251a41073e392896c8377244c4af419788c6029a0b4c6c71f0d029e48f801900220f7c0e780810376065c0e783df0afe15dc05381ed087e0ae2053c197271e05a405383e107460f9c0e7894b0956052c76b41bb82d22554270894b02d206ec4aa84ed10f906ee9c78196814f0f7c2bf8577014e4cc40dd80a7087e073c0f68169074a0e9c1d182f303ce09ec0cb85b5196e3e2c706844103c516d60cb82f3014e073c21f81db10461a0c3389089119a09ac46044419f163be410a8e0c84f7029c21f81cf03da09ec008801f015202942208909068e0e34191907e85e7029c21f81cf03da0bcc0cb8313868a4aba179c0a703ce073a0f1c427062622d445c844709ce153445b41bb814e10fc1d283a31f52073c0f68f7704f60f7c00c80110102076c09a81bb02963b4a0ddc3a507463d0415d805705e61eb483691b103663f7411d84531d19029e13d8169039e0f7c1d2801900220e8c0538fd9010204d40f181e903a606ec7a0814b1da6498c15d910a83c709ec48480a703c600441ef8019039e020418381f30eea0e8c1d28f770022007c0668e23014a0d1c84741e3814e004400c83df039e05a404081e3032e0e941d18cdb06262554273817f128603c4453431391d20e520cbc27b1211029e0e783df0032004404083a502d20fb40538f1b02d20fb413d81cf0aee0e9400881cd03be065c0d7905d116203bca18888d012638ca0cbc3a502d20fb47a78197068a423a0cbc27b074a05a41f683131f6e073c1d2814b1dba0aec83988de814f0e940b483ed06263edc679827b039e004400f81971e9e16d43058e3328be23d405383ad01e223e22dac3a502d20fb40e783131f6e065c7a7801103a63e2400f86630f46082410785b501511e8e00881d3006616841d283ed19e6007c9b387870f960e544748775117202a42738785884a0ed23bac57f0032424437fd2e72189198e1d281cf1c66182e1d281d3019a3e22189c27b060e24220cbc16904f6073c1d281970f0a1ec409a83ed05e60aec0a58edc832f0b940d880330b420e940b483ed04f6073c2c29367217e06741049011053a052c76e82bb032e3e241898e330336403c340942b0df21bfc4848ec111dd0c4e008801f0625065e0cb826703e50c4e05280f10f5d0ae68f985fc84f705a433183e7062609ec1d182b90eea06ec30586890f45182e13d83a305720c4c0b4866307ce338c30542b987be0ae413d47a386f63dea331c3a306260e943318fa90eeb073c1ef801900221dc60ab80808cc70e8c18983a504f6198c344837b1eed198e18983a3074a336c13d860b86f20f7c3054313862605a41f683e104f60de40e783df074a07b467986890c1723a423883a707521d5c2a9852c8627182c00883df0032073c040816904f60c4c0ab81ba8c1709ec0b483e107da0f7c2bf8577074a0dec4208f88887f07bc0e7427b82d2073c1d2827b03d207bc21f860b07c20fb41c08f888c170e941d1860b07ce0e047bb460b87023dea21fc3a30c1509ee0b481cf074a0e8c13d843f06f64f5c0f6860b8c160f841f38ff48c170e941d18fe307da405221fc3a507464eea13dc169039e0e941bf81bb03da09ec1c08f6a84f706ec0f683a307c20e047b441bb874606ec1f083e71f5906ee1d283a31f6e0fb47d4416984f6073c1d181690376079c0ed81ef0c1610fc7d58f3b1f823c34122821300b61dfc742906d2362198a21fc60b087e073c0dd81ef03ce07b40b4827b0ee21dd47918f290cc20df43d1867123f23c923d1c39512051dd613d877100b6182c21f816907461dd47f79035048a084c3bf8ea920da46c49f647758c1610fc0e781bb03de079c0f6816906fa1dd41078909271a23023bac60b06fa1dc421f81cf037607bc0ed816907be15fc2bb85fd121219c4844902f047a23323b8c60b087e073c0dd81db1eb60df40f781ed1229198e2298fc28c17073c0dd81ef03b607b413d8f6d1e6a016c305877f20da) (ReplayFast.packedGroup 6 0x7160028c9b071e30c466c81c182861a520bbc2b719b2001464d838f186200ac19186e7064e32c416d82d923fa33fc8e7878b0f2243543b590bf22be34ac6868589098a06742f785971a2d04c666c800519360e3c618802b06461b9c1938177056e07140e08cb105b204c40368cff239e1e2c3c890d50ed642fc8af8d2b1a1a17bc2c494391a2d07060e08176838b0c8c19382db00d60b720bbccd9071e30c437586e90a5205dc037806b19fe32040f28d2f09ae0afc2588b55038a528c1f5913b0b4e345a0f2c6e90dce502a0bbc1771a5e07941d3c49719fd07960bb8d2f196233641c78c310dd61b9c2e581e50f224a3478e8239190201946338829048e331c69385d50ad9079665885cb02ee34bc66c800519360e3c618802b0dd21b9c3b587cb22be34340f28d2b217e1dfc836928d1e3a320403284c518ce1b7c12385d51a4d079637286e7283e46f4a4a848319de079468b41779962012466c800519360e3c618802b057a44f43c5879121aa1f5485f8d2b02ee01b467f83a7238505de66c800519360e3c618802b1962012489e878b21aa42fc69587910faa1dac640863d074e05dc67f43a798620b54a5191bd1a1905de191806902ed0e3e66c832906460c9c29483a7198e0e3c02e806100c6017c633825b196233fc64082d904760aec3058d2f09ae12c456646af8dd20c8c373832705b60b642e786ae8cc71ba437286628ceb001464d86e90dca0a74151943d1a55198e2d28ac88bb70af458b4589800a326c372829d05464a54695457f8bbe41921c7d1f10afe32c40ed857f1962176c2c48d0d063a0c8c1d3838f198e00141948d1707da33bc22782612672349c3458d21045e1954a4845db99b20e9c663831d06460e3c1bd8b788b131ba437385290b12454426745899a1a33fc2c490cf0442489469745898022064437586e907ce0f8468b8cef0ba6169c2c6457f9a1a33641d3857f1902162467f880b26f21e2c86a86628b130c8c19381b105b2125c0d880050a52134c8cd81f28aff06c40028cd9074e331c18e8323071e0c9c2bf878f0ff616248fe8d2f05b6172415e81f300221bac374919b0ba2129c364868f1a5616942c6837b11b9162666c83a7198e34342bf878b21aa06c418e8323071e0ca467f85db0b12349c12e823d0cc60dec56a4663800a326c1f383e11a2e33bc93f9339189e066c690460b800a1ba437393e7101d176e0d88323064e14a416d84cf26f516262ea865b0baa0f9c1f08d17231e33ba2bfc57f19fe172c02d91cd2362319c2298d268aff47f469785c90cea4734693845918cd0e9e66c83a703a632c40f68d170b8215fc2c48d0d07ce0fb467f8cef089e00ec99c8d27010234845b2881520da498c0a58c808b1347c42bfc1ed1a2e0e9c002831d064e0054004807700c633fc1f183e719de34348de82b5093a041a1d3c3a703a632c21d3c3a703da345a1d3ccd9000a326c2cb85c10bd62054836926319020e8e01b805f23e90c562b886d4858f175432d42b988ea13dc252419786d61c82008c0110afe16242ed83a3058e065c27f82b90a9603bc3d786d520e6182c1d3907f062a34a2163c95503120b1a2edc663058d0e963f587e0874703c4008c0111212060c43e42c7802224220ddc3710e3d00fe9e294008023004401f881f12a9061e139802386c64af2008c03f12aa20cc2ed801080330a441634011830e004400c83a5007e255405180f100460d144af896d119a0e8c2ad836304e618ec41886090376155c07787748b6b0bdc87845858ab64b3a00cc011068a426c008857f00321bfa2bbce7f290e3e821d2c36704fe425a011c011068a0a2c8478022814f0da49e94023804600fc09784650a1e029a011c03f12aa1bc4008828b068a0e94011801910660da4a3b8173026619f42328783039e4f0c28842c98e7e441213dc72725b1004601f89550022207a00fc2c9065500462ed85b5003e1614183803f0afe15dc00880ef035e09ec3a6914484f70c1c146827b072a1a0ca0d401f81e20d1c008801f213e155c07780a908861dd63d787088bb7061c008889a8b6b00fc3e2458585020d9c183803f12aa1c3c41943a392be1cac4b64399a56e176a18ac96711b21a8c4a1427b868e0c520f1c61525d500fe0cb8567007d073e19487ac807f065c2b185b508ce09ec0f18187220e065c2bf8577003200442c481cf007e1ac4281927d01020e64448817910d90e661d283a30f4641fa13dc187220e065c2bb85890a0a1ac401f81cf92be073c4b341e38b0a15dc23381e3073209ec31641e3a5e6119c0cb83a500320e8c22f846320fe078c8f8914528ee07ac3d143a791de25b4362894a807f00fc1d34187830e2554233877485fb0c741c9419f85fa42420c3c89d033e24240c3887c833f22742af819f0eea19dc339926c833f0d1c0cf489d8eea19dc339889d060e0e5244ec189121121966dc88651b8d22362ca803324ad21d639f90b290cb0f8c6eb483382fe229a411d25d0efe091240fc18510f9203624f930a8f630a1c3d847c5914e05fc4aa47b1868a4aaa3d6c005045d06ee0dd89668f470694a3c47758afe1614a3590b90c991c3e1a3838c8de30624323870f1211188e31192da8d3f4e1405a467fa61619fc38446258aae0d5496d83970c4a4e2a306c3772625171e9788611109a1f8c216459d8eaa)) (q (ReplayFast.packedGroup 6 0x16f40028c170b2e062c0d283e71846077424d86730cfa30b46148c270d1e2d942ff905a8aff0abc19483230a52468c13090b505960bec26985670db915b606781b68827133c5d741b7822204c420981b7193a15b40eb8c1a8adb0abc66285bd0afe15b419483230b3607742b3864f0dba16bc1f58cb704c20bec85a45af864605cc2f48155102a143c88c84a709864d0c65b459b998a0ca4191852919720fcc99e881522320b5465b91a309a6098416590b4836f00140d881b703e9162637286e7175a1b720dbc56d0afe17040db85890bd6205488c832302ea44e42288cb6836f15fc2e0856d03ba057432786730cfa179c65f8cbd102e205486a906d033630dc9f4804900ba06dc1238c548b13170465c83e707da32dc65a8063089e4ce465f8cbd16ca205c86a819b050630da209c413026115fe00286e50dce0ff4642456d800a1b9c2cb8591095e32149ae8c9289371ba437285b1093512be00285970b26325a1d3c005182e083c61341c5800a0e9c0e28c92874f083c1068c4285c70014194831d045a476c0e742c789061e12141c0350ee107266148005182e165437586e50b7648344468817084a43549b382090c6a16ac0e48c2c83cb120c35a41c9858e2eea088c1d9022107161088c3282230c8c0f28131034e04c4375832906461b9c0f581110cde17349a44111800a0ca409881c505c607ac18e86e70dca1bac141822f03de14a426786e9074e1a0c3a6874f08be0c04183943d098252640e481110ada2e9c75e84ae8adb32940a28c188983169c208c04507790e9e0028329063a08bc29484cf197e30a468284c1074e0fa454743a7800a32541078d1885c707146518cfd0b92001464586eb06520c7437286e703de07ac6108cb70056013c1418cf50b36083c88b877f20da06dc8d8823919ee19bc9ed42838b4619e4317862d088608b20e2c529292a0b8c16781a709a104c61418d17080e04c429483a7292a0b8c16781c509a10e9e2038529074e133c0e2c40719fe07141418d17026207bc20894a2888b4e943bf43a7838a0a0c68b840719fe04c40f78c3129460fa49098d0c85c71ba437385cf0da907161418d17026207140ec8cb0838b0044098840719fe0a0c68b86eb0dd20b8c69385cd03d6331c0e280051936169c2d18cef10463482171c2831a2e101c67f813103d63af466342c7806642b486a83b30d460672141c40719fe001464d8597050634341f382c7172e34ba163c40719fe0a0c68683e702621b9c1578cb10cb615c416386d9056e0b3c2d78758858f101c67f82c71a4e0a0c68683e7000a326c2cb9345198e16fc09884a7226e07a4171802b18610b1e2038cff0506343437486e70a520b1c6589151080e33fc1418d0d07ce14a469784cf24490b1e1f380051936165c02d82c71a5e4cf48d991c0858f0f9c1634283880e33fc2df80051936165c2f181310dd21b9c14182af19620e9c618844507c633bc0f49339198e348432f856d10a60adc40e91ce8adb001464d8cc71a42083c194831d045e32c41918d2704ba1a2c11e8a6a888b0e9c618813105060abc65880051936165c2038cff0cb61754693934503d2331a1d3c13105060abc658840719fe16fc0028c9b06461b9c01583eb0cb615c42ea8d2705c64d0c25386d9071f0b3c0b942e3800a326c37586e50fa21f5486a881b100217a4104864f0ca218bc6904283880e33fc1418c3107d6001464d8597088a461a141c1310506075c2038cff196204c4171805f02ba001464d859701aa1e22171c40719fe0f8c67782dd80764962141cd2f080e33fc098800519360ca418e8323064e14a464084d709620a0c65882e310260b0c1f18cef03d24ce4663822f1a42083c53f428383ae04c2129c5b1019507962288174838b246c2c641c1807605440404177a3fa433a098ccd9071e30c409881771a2e07141d380050382326a0e2cd2f02ee345c098838f186233640028c9b038a0b7467f856d0322079406590b51a1a16ac0fd825305060fcc6908d270ca22ed22b6c00503ed0b762cb802b07d61a548c38b5b05d248c20f2c191038a05dc68b8131071e30c466c85df019641942d88c8119de0afc1f88b5a838b05dc68b813119b2001464d838f18620c741938d2b056a0a8c5958b1707d60fcc15f81f719fe34342bf8c8082ef33640028c9b071e30c418e832702ee34340a481c51a5e079469582b505461a3c59588d7107219b41f48cb119de33fc2d380ca83cb00440e28d2f071e30c466c81771a1a05240028c9b00561bac37485a503ca163417885d319fe4cac65841e5838a34bc1c78c3119b205dc6868131032232c415e88e107de41c467741c5826252520bbc13102ee525469741778022336433a8131071e001437586e9063a0c9c33182b516562c5c46b82bd057e32c464085d320ca163467f85a7294504c61c78c310262345c0bb8191038a33fc06580051936336401582b703ca406469585b119de0fc48d1832321ea05ca0f2c177038a33fc2ef838f1862336409e814919024194686413182ee06440e28cff0196177c0988cd9000a326c1c78c3100560c8c19385a50b4e34ac67790bf0f0e1f2c8e88d0d1086419416e41c5802205dc0c8838f19b2001464d86eb06521ba418e8327038a345c2e9858d0b4a169c2d18b4d03aa34aca518d21198e08bc151820f14e1) (q (ReplayFast.packedGroup 6 0x308c61683e707da30841298c1e835703ac2f1805f000a06ac0fb4265999a0fcc60e41ab8746433a088c25907ce0772075c111035607b40754259999a0a8c68441dd99f60a8c66541a7834e0774539861114ed077630b8613165d069e5998a7b0c2a2d1a075c111026206ac02f80eb034e308c60e868506460c9c0ea81dd185a49f42e785d120e20b6ca4b84cc83bb004460c8005182e307437586e9063a0c8c193869d05460ad40ee8c2f0b9e0b6459588d70b1a169ca4c41dd8d7a0af416d8b16834f001460b8c1d063a0c9c33181d5056a30b460c86af054652542ed8c2e81d7044409881a7022206ac02f81d5000a0774646826501d6096464b4265800a320c643832906460c9c1f783e91912322c228844f0b4e0b641788c5104ca325416d8c99048e0af44614259800a320c0278c870a561494294928b1912169c12c924323ca0bbc64c4259800a320c6438323064e0b6417882db19320af447041dd822206ac098805f03aa00ac12c80eb05060b641c781dd1a16335c1658cae83bb00ac14182d9071e0c9c19182db000a0c7415a81dd199a329415182bd162507762e88005064e0c7415a81dd02920be41518838871f33546848cad1a524cd489891d885b30c8c19391fd05b2525217cccad05464a3c4688ca10b4e0bc20eec02b0d0a335464f804f03ba1d9c9ab41dd8022167c37586e90dca42b486a91ad222e332410485a703ba163466889170c262482141c02b050633346848cf1217e01440a1919e850700ac1418ccb193e464c0a291c4850700ac1418cfb19460b2e85f878126690a0e015805122be1d9c3b290d5223242fc8e08cad05de34a2075c011022206ac09886850a561ba437285a5287a49f435881c70b02174407580ff016e116a12cc11104b2526493f852b0a4a14a414180c90a350a0e1f480c91879096608881ab02621a148eb845104b20fbc0618c5884b3030c62e41ab822204c402f8323063a0e3437286e7035507762d181dc838b00140e28c85186e085465e41dd8cf218ba088c05f0262044418e81c986460e342c44111800a017c08881f7064607240b941cf85462caa0e4c06b03220044612832301aa0324620803d038300940dcc08502e9044608881b9006e44520dcc005191e017c667831d06460c9c63b81b9053a0ad48388ce303a6168401982d9194e015c0ce877f20da44f44058d15092e33ca0dccc7702220014647805f199e06e41518d1320e200dc67181d3194e020401b801500c6041c679849f1a020f849bc41b98222017c0e98c77199e0c8c19382d9194e0aec09c89a08223052c867405f82621b94373811100be07041fe8cf30372309465d81c902ae01740028c8f27d202040eb8c410076329c1068ce300b64d9c3bf906d2362114c68841c99976031c62f41c180be044409881b9184a114462f81e9018e32ea0dcc6e50dce033c1fe8cba836f01441f4924680bf044400281b704ce072402f807103e9017e203805e834b179c0aec6590cbe341468c83ed2919017e09881b704ce06e40e781c9000a0ca419181a505060f9c0ee825d00be30bc6578c991a1634940ae84af047a159c32c8a69031244a202fc131034a06e40db81c904ce073c14183e702221b9c12c86d9219e1314473934700be07020eec6e90dce14a433981dd1a16214c8a7921885071ba4373852919fa0a0c3398853243207748a742838596328c13383290646126a12cc323071d069609881b704ce06e40e781c906520c8c0d2825905060b2c17c86730937097467b823d14d90be616581dd268e4ce455a865f19e90b2e0028c8b0dca083c1068cf5187a19f4a1742838d7a06dc098852907ce0a0c15781dd0ace057424d42af800a323410782f885070f9c09881b70392096413381cf292600141418c8d0596165c34e82ae850704c40db81c904b2099c0e7800503ba159c0ae864f0ce61b741418379225232520e7c31d039e0b8c33e81dd268d12be294820f05f207742b3849b8cfa143c0e284d700be4fa217cd485268d0a0e2cb8282859714ac2928529268e34242d8883f019a146a141c01107ce04c40db81c904b21af4a4981110dd61ba445e8283268e0abca4285b10cbe163455a86450bc10abe3738abd07ce0e7435e8529099e34249a38aab0d1e521436292010cbe34143398ab48507262409885250a52159c36e850f155e135c0bd805f13e64fa4854425999460f9c1f18ca51942159c0ae849d0a2106e60db81c904ce0444098832304b20a0c15781b902e6017c0a893e9019a30d2157c32302e6017c0a893e9019a30f20dcc6bd02621ba437286e700b62ef415786c503722d6c2c784af05f21aca157c529226e2ebc3ea84cf103640cc0ee4283800a07d212cc00504b2306460b8c2f1842165c32d93450d2d09660028259055e0a0c2cb85950b22322499c8c92855f00143748323190605cc02f8151059e4fa48ab8c351bb632aa141c0050a56149429482832486196c9a285d519290a0e3748323050605cc02f8151059e4fa48ab8c3d1bb633da141c3230cb64d142ea817300be0a0c622925524f509660028323195e326467e805b0b2e05d487b84531a4907260db826702620abc0eb857f0ada30bc0d28005182e0c8c0b981750596096461486591bb6304424d81c923b6307a24dc267000a0ca418e822f074e2a520d2cc21073a) (ReplayFast.packedGroup 6 0x15b446b420d9e1e3dbc1068e208adb1a8c49f4441a1160d1c007801d014a00842b684410afe44fc9a0457f8b0215e420d81ef10820e522b6c5870af218bc2308afe8ad70da428dc3492115133e0a181371d9d13362c3857901460d443168b92887f22a4309888285e710fc17944af889e1352251c883012e224a24fcebb0bda3c6224dc6e506aa422a24bc07b034607c2218cb711b55007e1b493f3291249a4372834925e61d24997839104a2007a209c377238e02dc2109080880f0dcc17743fd84d244721e3c5a521610ad615a871c87770d1c1ba9244839705d49f981ca876711f409484d2871f1b3c365815c86eb522416c9268869b0da4a38432787a2134217cc7430ea50bc6325837485df05d4008817285c742fc347877f106e1b2215fc2bf05763cda03ececb057a3afa03cc07d00f2009216dc595009e4a0481f42d9810a00f400842cd82ea0c5c0b542cb86aa491498f817502e6021400842b58baa42bc300810a855f1b9c1bb9080855b1b6c50886d48083010450b83c1055716c438440118022419a14ac0110bb10a0e00889d684cb00449df42618022509212cc01128f5094e0089178844700449fc422180220d320f2c0110c85077600893cc83a7004414a40b7802202da0e7c0110d99072e00893888393004496341c38022189a0e0c011263906c600890bc8357004435641a9802243020d2c011228105de008843082170044085415d80221632012c011004904c63a680b48223072c3b2405f92e626b40bc8a1e803304c400c82cd026200642b3805f063a0c8c11140eb80760eea00cc01102ba06ac0c883230a5200648d1806f01d6134c02280d5004a02cc0ba40eb82ee0062065c02b009a01d200cc1ab01960064294852b000a149492181a5022203ac35e841281d700440d580cb003214a429580050a4a490c0d280eb0222064437586e9193217742c6858f078d069600284a7095212ac64c822118d100660ae9071002203ac2cb805f0356032c0ae8111032206c400286eb0dd20c7437383270a520ad40d285ad0b1a16e42ee85eb099e20545d78bbd165644642ae81c303ba48545ad84a906c200620d2c005064e0c7402f82b50222069466881cf1a390696008805f01d6165c0d580cb02ba04440c88323034a07742df9187008a205c40a881b21aa44643b5819b242a06a461c8c6f00d603540e041a98546457c63e8c2d00d647d20d2c005064e0c7402f82b502222caa065c15d022206ac075805f000a14ac2928529191a33342cb80cb19e2461c40b90d520e2342412c90bf033200ac0178c230a36074c8ed8cb9041e340a065c005191a017c0ae81110356064418e8327019616c415a82591655057608881ab032203ac02f8131000a05746468ccd19c206a406581a50ece205c0e491fd18ea18f461181d319724834a4d41c9800a32342cb933d1a1506960028c8d0066165c37290ad21aa43b49b3819d034a09620d4c005191a165c37486e519e243848c3829d04b2205c85690d5076643b49b384830d7206962d58d03041e185430b81e519710576008811103560644075805f02620c8c203815d0b2e06946648cdb0b7e461c40b88151036435488c876b242a457c6388c1f006e01ac06a81d3004a32d482681b9187506960d48ccb0b7e165c9bf9187183a205c40a81a5223215aa0d4c5970dd21b9c294928f035207249bf8cfb04a600cc2cb86e90dca42b486a83b321da4d9c0ce8483053a1ae42d58cf5041e185430b8cb703cb1a245db41c98b2e1b946108c2d21c2461c14e8817215a07941d941a98b2e1ba43738529039206a4129c817267a454467e41c98b2e461c40b81a9864605cc0d2c0d5029600dc8ef415d800a14ac29285291912490c2ca8005190e057464282ab03a6305a0aec5bf0b2a0014643831d0646099c8c3937f102a305c88c9215071a31a40a3837b029626b2088c1ab032203ac2f1805f02620014194831d06460c9c129869d056a09940889347089e032c22885b70cfa06941f983ed183e32242518c5903a60a8c65a826102ba08fc56141a5a68e113c13282530b2600146468ce11a0a0fc401985bb184642fc0e990d51972205c0d241118262017c07581ab04ca094c34e8005064e0c7415a85930322044464682590352032c2d68d030392074c65c82e3050507260028c8d1846113c0158d05217e16ec86c8b648353178c67885bf11ce52140d490d5102e179c5b2865f1a0a0ab465c41a999e2178c4738005191a066415782ca8223094c34e8005064e0c7415a859307e60f9c0d48c8b0222308499c8cf5039233dc2dd8b65102e43540cc820f03a632da0e4c00519160ab43398cb705c6083c32f8a7683530fcc13282530322032c2d681c903520014193831d0d3a0ad42278c9518520a8c0e982e3197e0a0e1078a788393064406585ad07e60994129869d000a0c9c18e82b506520c8c0e48c271926074c151845104c232f4630823f158907262dd83f304ca094c34e8005064e0c7415a85930dca19442ff81c9182e11441518c1316ca205c40a90d5104a066c0cc92711822082460d843d0d12069a132c00506520c8c6668c8724d609941f681d3199232cc171844f08a20984a45820f19a6315c11f8a6c84a7094c14181c9863a074c0e442cb83a632e2129c19107e60fac1f88d0919e2094c67042838322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1622f89308cff2524272887a865b430c04c809f0659182e1cd83a10a321a8c89243f587360e7403983f48083119c4ae817d008222922eec67f238d01062ee82cb06e61524327842506f2118c30588cb04e21a1498f909f06aa1b941cd839d051e50cc5df8413275a079491084230a5a26a426480411eed1a1698f909f06aa1b941cd839d01e20384111804103ca004c2118121051e14b44e28f768c17177484f8099263e182c111c0e1044517762ee89648ceb1b8c1d0839f0ce919fe39e82168ceb15743db92a48c5f118c48e462d85b2430a2eec3350a7e1ccc2ee460b830621ea2eec39b073e184494e92f08bb709bc88e45bd8b021fc425a45b9852a22922cdc39b073e166a2d8c179110112e61d0839d0d8a12e22d7c61126a1166e30887c68b1b1d0c2b4451fa54e147a2c5d4210b161cd43978c0e8b1750845d087271745161e2c38ff507ca40522c3c3f107d63f8a2c0c39f07421ed22bcc57905d20bac5914579934a0b9c4db456d8a921c22126cb3f17c61a8c6014111849a05ca065c5cb0222032a266c67b2129128e21d8a24888310842aa80b709420c8c008c01102e50d361a3834c887f2de49c1874088270d545b3400f86d60d242a9800e880f12b42548ecc87f33b3476884a91d9d0ad601a805d228606449f441b38476014c0d9400f801e0ad21ddc00f0bb90b6600782d880f3003c03c438f801e0e3a1bac00f08250cb6007840685df003c1774299801e0dd20e5c00f03950a5600783ba8023003c0084283801e0a52132c00f05310986007828284b3003c1324253801e0fe2126c00f04c1088e00782588443003c12941e5801e088a0eec00f0441073e00781e48393003c0ee41c5801e4f4205bc00f016d070e00781ce8383003c0e141b1801e07020d5c00f036106a600781aa8327003c0d44191801e07220bbc00f02ed042e007810a82bb003c0ae4025804a003e0c88189001d06460c981c51209063e1b1906a802f49cc286400f92a2119c00785810af206440c785b9001e118c00b41c5801e0714266824d060e21e4233818512a1093600781c5068a2e4c0c8818f27ed064e2c68905001e07141a2818f032608bc126844328750afe18f89ee849b003c0c9818f23da0712052c34f0d6d00860fe824c801f0084146800e809f14d495b8518804300844a8818912090086233800f92b6003c0108962801f013c052800f004210fc0be88a306a20afc3a7404f801e099c2de804f065a163444483412172128c31c8440894702b42d78441a212117c479404f8042003c05285bd0412161c2bc8193031e0d44051862d046a15e42c3862d120a0cd404882670322063c220829d01fa26140f4892f0c2219a42e38f2d1ec23774019860b0306013c1f8919e888324142208611125d11062bc858b0d66412c0c1856d01e221e221fc00f12090296007801da1720a3a007c02108820e2485c824b068a003c00e8347014a16c42bc85870c5e128c21f80b48947117c25186751c9110fe2c385810c9a15e4317843f208e05fc2cd44418042161c2bc85db06d2422c00c82870c5e1494007817508ba45a49d584a31886184c22046758c2622f22edc7250bb625a2339c5530e1119be33e86f9235d18c62c186308cdb108c248466388a2097a32fc47721bd196e1aa8b988cb316942d187008c8b013409f91a12679190e01683ef225d04ce0068009026518f62b384170a1d133601084cc8c6b0fa45b8462785d24cda2c2c72b0b09126e27b92348597126c16545b586ca16d215cc5450571011e0a680468c1716843bc4005800a305a2f7c005190917b60028c9a8483091c12045eba7e64eda160c6e3058117a619b8a0c8bcf231c9ee45e1867e4e520e9c5a320f106560ca81d28bbb0d241b582b58e7e0ad4164423f84ce08fc758823b1ec5176e0c981950dce0dac19545d98dca51ba2dec733120916c639289688ad718243aa92da804315ac482802103122542153c2e705220a9a196c32d03124c322cfc55b030d164e1aa85570cfd008600e85490b3e0d5401092b90e8a0e5c9c540218b2600840c188788b2700841bc859f093616042bc8191031e164c1b985b10b7308142c085790322063c0ab81f508c617f22d8d2b1051d00860108749120900862d880208b6f0ac418445b18b3e0d542a4801d258a117c9c540218b3e4c2c2a4800f004224141ca883b0ad1164e2bc858b01de1dea251c593094516be48088c50c7624322cfc8a302fa24142b5c6e50ad5166e443889f0c7622b22c9c093012a22ca2c6c17d114516265d6909c8aff1af48c8451b8522516a00bc5810af206440078017031e02042fe81f4857f1b9c1bb908a80fb146c15f807d1d850afe16182bf1e61146e7b982bf1d950e1e39292ce847f18e42bb823f047a39ba0e2c369070e1b9418e83930dce146c3a6867d070e1b9445e831d07261b9c28d874d0e460064007801d038a11ac054451b870e0c741c988bd0af20e1c37285870e9618bc28d845f0afd146e65e827712b5110630888b2870f146c1c3844121160d0c1a38588887f05fc21f4589801e00840ab8100888322f4220838c8aff15fc4b08615126915fe30b861312591106220834712c6184c4ad91f3114605fc4a84387870e16241ca83470afd16261c98387832606541c3832a8aff003c010913e870f0e1c52a456d92c6) (ReplayFast.packedGroup 6 0x1a7e54c809314751a161b4804101da072233ac7230e6202d2020c041139d191e13c8bf4855b1ca43998bf68083060c1564039808200e2317c0411021001e02080068c170d4408842ad939e0ab40bc8a508a7714ec3519474843307f41358218861b18ec185c61104e64424332830d061641a22f0c26b03fa17822dec33f273116e65fa872517f50ab61568295171d166e21193fa855b166c5f84297852e0ab22cdc185139d160683a8aaa83bb4fcc0ee457f850e4e322a8cafd04d62aaa29ec3770dca0d24164873f2722022c8f193868373152c373910705f21d0c965844b0b7a4bbc2964111a48a00f41b781b9022114e616c909e870f0dac43a43658132088a01fc36505f61c3a00fc36906921d2400f803f0d650d361b486e5069a104c0ba40e981360882020c04102fe0e1a020c04101d2254a08cc07b0232147e03b8024897312b47f040e9914a03a44b283a50b010f0621e83c08967048c050909e87ab1b942ab84210a5a11f423d83d107ae0f640e090710142429407785ab0d6d028604d80a100490e862d285a30cb50e6e1ec84d081d30e6c1d083d509b221ec27684e3123a03a44a443d587aa21ea1d0c39b074203c425944b581da0882259c4b50c1a25aa1d0c39b074212ca25ac94909b62502259c94909c6136c0c484b310e2137c43444b381e225021d0c3a101e20e841cd84d91282139c9c7812126260d5c07784b307a2062447844b38e4e156c26a86bd0e22215c42385190312233a1eac4e9128103a623a80e901f6122404681b1004a0f54960448988ea15440b88175059a06c4191920e890f07f40c744418afe1c421cec0b308810e6e1cd88a5073a0e1c2438949030a1224393818910d20da493484df02e621c4094851f0856219a244c727271e03c40c488f70a3e03bc4674487914a166c1d28964885b011483892cd0cb50e761cd839c874b49a41b4909f05b205ca1cec94912d60e1c1ce83a4885703e405b43a5920e4e3c1d0c18510f50e7e38e87210c8e1d5a1cec0410312060c4a3860d10e50e6e452838708560e7c1d2855907360e841ce80ed01e20384216892709121f9c3f784b5021a07921d2c42b073e121c078909f01220e944a04487897216c407780f10082121c49e88d311fa147c39187290a7a2562243c0f1090e12cc0c488f6896715641cd83a1073a12243f387e90fde201425986bd0ac21c8c39a8727270e243a25cc04107360e841ce893712ae156429980f1128a12243f387ef096a04340c494891215121e02085350a7e24aa216c041085a24f429c892a885b14c42998926873f10ac21680f1070e0e7c07681890b5a23da1cfc3870b72155407780ed0312182c29a8559094e0e6c1d0839d06760e7c35184870fd6212c37b86090d6a341c67c8ce9087a10cc36884b9188e0324615460b8b5a233a2dcc5b10312242a2d8c0ed0b5b0da40e4451f8a76182a1cfc6e107360e841cf853b0d46147a216c42d0e464bea216c42b07360e8407883870ab22504298842c8b3701044a985818312241a215c42b10f514f6020869e89bf0d1c1b481ca8783011493783c10b5a196a25cc06317be4482216c489244e1582215c185070d0fd63ae88070ac10e1e0208952833f46fc84f82d9238d01060cf842d070e1ae4020842b115e4a4404886af074b0e6c1d0839f0749067e216819f0082118c26c83f509ba4b2c44743f5885a067c1fa92cb113110b61c3819f0d7201041b4842b0b62117c181893911b60254366929f05e910ae36786b88853114c883438780820e6c1d086dd070e058429e85b90fce166c2ae86e30b021fc435c804108c65224086842d0972137c471907310d50e1e22f83870d7218bc33a8429052a2252214c3870dba157435c84290fba1fbc14a842a8b371374244442b8d72010423183a1073a223c26e859a8853067c35c839b073e10a421586110c12185c0489291114222141a2828b250a4f4a33ac6b9052a22aa317c6dd033e152431784d90ad118be35c85b30d3a1574020839b07420e7424387e70fde166e25a810d29110e1e02085390d09067e1fa89490d5a2294317855d0dc61ae43a587490e4601040b0853d0cea16e42c088ed108a215c4b2895d0b360e1c19e88cb033e22fa317c62f0d711b761fa89488b730e841cf86e30aba1fe2020c041120e16e4367896a8d5f117c49c467f88a649a2317c74312d516f63739107089649ca2dcc5bd0b721ae22dec5bd0d720fd4a449073021a25044a488ed213a157425c87230eba216495245bd8d72166e0b086e307ea118c48e89490cfe1574a44801f021a25942a185bc885b1b8c2ae85bc874b14e421583a509110fd622f89310c5e1ae42cd84ff09ee13641cd839f0d5e21c41fa87d90fbe1b3444b9291012210ac216853f0c124bcc4a246cd87360e7c04a854108551abe2cd84d907360e8429c86af0fda1222357c62f0d72166c27f84d907360e7c3ed87e307ea10ac04880952522218a322c3f30c89166e2cd86ad852a1ae22cdc041120e1abc22f86b3114a05e423386ad0b364e3c43f459b8e4a166c9c7886e8d5f010436686cf271e1aba367d46b220d1b36445890f02f2183443446b98082241a359c5490e9215a2357c5b1115d1ab60bc938f10ed16f61d0839d0b7911668e3845915b51a5e0d881708d2b0064296468b81da0ddc0e440418082)) (q (ReplayFast.packedGroup 6 0x16943844863937605f44be485184f226da218cbf30c3210c2425c9b710931cb44f042f9812e02544b741b98e860be488386e70a9606e4965844b261120e685c88508eb31d644dd89dd0e66278a3acc7590e4a1cb44dc4759936a1ca44ed46d78a7e1d62043c747010d147636b8a60896f147425b483794be1c9c530427184e227c23f6c27715151f165518be88f6b175414b469f8dca155c34f47ab8f562d42357d31f22d5078e85c81e28aef50749d94515906e20e2273cb4925b229e2220c723216e09ee2af87b524ce1cdc60541e384f6078c1ddc1851335078e8b381e322aa50441dd842b030a1fb442541e383c609ee0c289c683c7078c13d8185133d09ee0f1857722ce156c215812f24d206144cc898f12fe1cac1b0817f12e20d1c1d284df27562674290827b0a2a211426c84e720c211020f1c57722ce078c0c283a524d21abc05787c513c610ac42447c5874a10ac3e2858510b61e7c01082b513151f164ed9075130d078e0c287c50aee06143fd855b0856218c0f1817f12ed1f160bf897c8daf1cac52d4577a2ce15dc3e283a50dad1f162bb916708561b5c0c2899d0f8a267c4bf855b0a2a137c23284e68daf061436b4577a2ce15dc1d2915490c705fc4b741cf8dca1fac888852d0352073c1eb893a8aef10ac0c285771095214e14694769097277c83a8988909341d44c6484382fe25ea420c615255120ee30b8c0c9073302c3988c0e906f1cac3938c088f4f0d8c37187a69067025c04a89f28777155c1dd4831851a00fa276c6110c2a262a274c6110c2a2a12273c4e709da13a457243d98dca51fc21183d9032520a6a119436904702bc9344815812a025c4f2430d9366208a181c72306050ad6392830c84470ad48ce405781da088a01cc05700711d663998828896720543ac42a986960aa2010c26d0041046e08d84b2899b168c266465f8dd2197a2cfc72b0b3d1cd639a939c8ceb193c33a42418dc6090201cc5c9007106a61a781a90e0920a63089480904747ec4df481f8c72199630a866487fb0cc41fe466584da199240bcab90c222afa3acc75915ba09dc532475984e609ac54442cd82ea0c843ac82cc902b09e4137827514d506be02181ae8fd71fac95a42db87e20b6a408d0b510221342409c4650a21204685a8aa8901f0a1c1a292d4900f0e842fe47fb93c21cac4ec457793be1c9c4f0423f847e15da36bc17f12e10c9e36b84d48247048c19347f986d21f721e7c5cb079d1fb64ec873113bd08be1a29159045d1fae372854f13511fa6373852c8fcf168ca2043d387a6173c26a47e38aea41ea3f0c1a327c11b5e23d86d68403080404744af8f761b4c25747dfa16a1e8c2e881f88f4707e43d181f08fbb05cc09480b68fb715c475c47d9a53608c23e8d0b522c213523e3c5350a6627223e2c99f0e4e2672273c99509ce264a3a9c4750ea51ede294946306550c9e28083268e6b1edc39b873518111ede5cd873117411ed65d1872b17351e163c293868f5f174426a47ad84de28023d1c5a90bf91e265c0809514511e1626291be846708cc118804303491e060cf87568af31e042bc8b508f0709e41378b068f0315e44d582ed162d0bae5b982eb13bd1dee5918ba10d462e223bcd3b904590aa619282a8836302640d84775a1de00dc20f45878b0e21923b8c2a31e5106c604f81b08eb3148c047459b88f64642091c1230b35154604c85508ea7148423e877d013e041a3a0c06324bd1c4619093f303491b7e1d585c68b37046c01240798a02009403c92fc8857166c1b4938f0dbe0e940c2842b0e464f4c28d860f0d5f1abc4ee873113c51abe393872b13b510ae0c286df0b360e949c789df0dbe166c05184df074a253c934938f025e10ac0c284df06d2269437f89ab0522426417286ae8dff1a8c4e5451b885649a2174c2e90a35166e37f9166825b039c07c81e5016e04b40d881a50b3510ae073842a8dff1b7c37bc0ed0de34c5405982228dbf451c9c791548da30dcc02087490d0918c62ba86308d9f005400481068d5b01042ab83730dca0da434fd31f0b01191e4e98bf08b033d7c0e2437395da0104368858106e6067c84f83550a921b94233845f08264eb45df943302e202248d2852d01e2118c24089c5237224ea2c0caed00822e3c0c18365139d0dce1b982ca8aa3027c012436581da0d9484f42ad8c52187c0ae4253904250b41294041855a099c02085510c8e160434f830723e51a7e1568647155609dc5fa464780821b742a88467055a191c5c74551855a1a7c85c85508d3f1b4436e80408b7305fc5284581971e09d455542ad855a2fe2181c54708d21a52156d0b90d0a117c15642c18c7607f41608844855b16e434282ad0e9616040b1804106d2029c84e830301561a7c35686b51c2a1a047228aab0c2e2f222dccbf50d0a0ab493480af0d9e16e45fd8bc9061a2bf236ec345050e423a2c0c685055a0a5452842ada1720ab42338684855b2bb436e8581055a2e343928b908b031a1436f845f0b011b7e3428041032303b40c8801304451b7634580408d0b1a14368cbf103122e3a342c68517e10cf619e918910911a160bf868514a11b3618391448d730284855458195fa16045e446af850e1c3a1bac5550dce0dd2356cb3b0d462f721ced2ed0a5903a60768555073a05c407482cc8d3f1a7c04b809513d9) (ReplayFast.packedGroup 6 0x164c14743bb81d2003e0bf90b9096e21441dd800f147227f443590750492292a25bc17f077618344248871049214621ddc00f01560eec428817f160a28e4526886b012e4e3c3f88a45148e42e44fe9075149641cc3a388650db239521ddc17f077614dc43843bb801e2c141dd907306d215640b9810d096d0eee26d886920e60eea2d8c2e7054d14de9c78a50896f136c2b088030fde11cc1ccc86514c1003e431800f0a2e14dc2988a59141627ac435938f04924b745228a4d0e1e42e42d885e920e62852007c17f096e18340078a4510d615641248a4b0c8e27ac1cc9411148d003e25b860d109218340078519808215644318a0f009e297a007c00f10e112de28c8a4d10d64e3c522864713d64e3c52283690ab6218c50590b920e605cc4fe8a15021a4a94362885710b21e9c3ae84b68fe34e3c5228647271e291436390b913f91466438938f109221d4839938f25ba01041b48a612172058c0b9810d10ca11cc3f8875d108e216428c886d143521d6438938f14a241cc2ac8871271e21d485c816310ee21e428c884520c214f495289f490f329743638a0490ef013c531487590e24e3c1b488630dca154c1a490b90b5a1084840852d001612044178583209121ce0c48a2a90e30624514486f89b6013a0eec8fb03ba26c2436ca53254a298a435c17f0312288a1ddc559077606244ff486982fe062451648658d8a2862431c29d109521460bf89ea909742e40b14817902e2a7a424c64714a11cc655584db154918d629a85311399186652d873114bd10c65f984310c3218d4573481f9ba235842588dba864b0c9418d94348a7f14fc4dd47ff8e5e27822fac5f50bf205723f9c5572332196a3cacfed09623b52193c32709a11b1e2ac86c70d851d66373910c8e570b640af4727932e49f2243c63b090d1c3e29b8531148d16c629b853113f90eee36392a482c7058c1dd85b1158919d69528aca8b6303bc0bf8a028777058c1dd44e7961e1b1456943978e622d22187c4e71661058e1cb842b0e1e058c0c485b10e4619d43738377015a4e1c2ea87f30e4e0d14839830f237e434c06d87950656087c3818b488ceb1d8439180a7164516c638781630b621a2c3ff45b182c61ffc38783970312058c21585b1164e2c7498d867502fe281a366c6c5162d19d605180f116d603c458d84db0ac241cc40193ef16210e5e3878163103e0e5c3ff87230312157c3668b210e5619d4593819f16490e5e0b187ff103e1c8c38781630eb250441a391450e2a0e5c209814d2491207e0b1881f0ffd20e6410939a903f207c1bb86e70e1e058c0c4819f20e6471c8df811710720d1c04580d78656035ca344839964a29bc83a80e91631207e3ac87f3103e058c3ff482f8d360a6a40fc70f0abe1b341a6874c8fe7058c3f987ff82fe283a3f9c7590e1e0c1c8a286890ccd1e9604a809314e51e562af867516890dd61a387ff06e91d865a5872b16891d660b1872783122c8a38acb4b0e4e2d22387c1630d7706144d24555868e1552333c3690e1d022e8e383772742022c82a939a89c709ac1398ab483bb138c4db416382c606240bf858503b9191e26d8a488b0b03cc2d641dd81de28a20b1c163031207742c291668c6f0da482245858e4616120eec18522ca07741d2897883bb07748b245e78c26167a0eec18512f207741b489df138e41d49ec898883bb0da40ee45b783c615562aa829902d516161b492e88a7f4a944d3417ba6fa117400c416382c605ec8a942718e5e2d2a134c26904e114f62c28b6f254a293a276c03522f90d760bf8a5e832b065496143518c724612152c6e706ee02b49c391c706a246fa105c291066e1efc10587a50549082e37087bd0f7e1ecc423820a86a3022c31b42f9826a0be2188c1330d750406004810085f34f0432342498a7a471a0d7c3550aae4b840d7424184820922153c35d0621027e3aa809e830f093497f40e381c603cc012411181de03c404fd2db249a4c2a04cc9d50132119c4e3818724d2044485c948903ee027c4ec41f78dca152443286b2830f119c4e389d9003e04444ef8725085e14fa073c76105e9027e04f80e6822349a421489e081cf277c217899a813f1c944ef40998132119c4ea4099938e26dc4ea82f909da2764425885113c205f44bc832d21860d444cd80910132027c088842f0c76061c4d589df0c12179c2b683730d3a16dc38a885710b61e943af82a70cce26942f1825901ce30040f293e300d701ac0fb45e78a96430c0d8809f02e205cc0f283230943113425044ed93aa0be48e391bf0c5a452217cc9d513b20be437684ed1302179c3ac88388bcf26bc8e383770bce1e0685c89908bcf260483a872328d913b64e382f9131213b429fd0b9133513b6399907485f327644e382f9131613b404b853f13c61d640c385dda172267229fc9b904f2471c8df90b90c660a3c16c8e1085f30be44c08615012e17744dd90b9132214fc0c342f9a17226243c088491336185414782790bce02ac17c88631c2218ec35f917f1c25179e30a85490dca0b2c1aa8413213e05c41b793ad0122179c04493010a5a1fcc264882f103e24ea3c0c73d0c56452229fc70b10962762217c53f0c220ad405f842e8b3b16743c080b48a27025c30a85130f29070e0e1872090cf15a4432c44d097d061e0c385138a2610ba384c3530c52))) (q (q (ReplayFast.packedGroup 6 0x72e0078be283130a247474185801e02d20bfc00f1809058e0078c02810f2e54007c18902fe021c8aa90b903ba003c04381850aaa058c1b481e30dda01041a382710396272a0eec185136e021e1b282551451003e13d8257010e297c13d8257010e157c007897506d20a34949400f84ae092400781dd0e8e0b120eec27b04ae28a4043c08704aa06144ef4087810e09540c2846103c626bc3568255030a156c12882490a661a7c1b7853f10ba1f940ee856084af09ec1428257145606141b2884284af061412a825713b6177414d8369068e1554356818504920e6c36381cb13a10a1614282c922aa0d9612486dd001d0b261d2828584f628a40c282550f02061412a89b504a2157c2b5859e84f709ec0c28284854b1b942bb429ba71e0eea142c251050a0da4934869f02e602cc25a89e2850b09441248ba513760d94007427b94c20946128884a84e31564124886e84af06144dc425584920b34007425184e2067c12841e38492078c215800e84a3061412a825122cd095612b833b04aa0a741288271031203c4124842b06e6156429a894d0ef60a6a138c251228d095e12a89df04a205fc166887284ab06241288249001e26da128d0b902c6095439f836b06920a7416493870baa4bd41c391bf238e0a9416780db0856434c2ec82510e0509560c2825702c60954a088249085601042ac82710146137c1cd89d3085e1584402884713b2515c4ef4271a2a6095e36e82558492003c0b182570776137c356863513a6156412a833b08d5095e124800f22a50956124800f13bd023e114808e8493095412482570882058a12ac27104f609540c2824901de121a138c27b0492136a12ac27b0492095c1388b22849309541cb8249050a1c8c31b8518872f0a1428a825584920d0c12b872304a9092614282570ec21c8c124834504ae095612a816284930e5c14282570ec2092435d4397850a095c1cb4285896e095c1428162896f095c25b816306861c8c96f44b7a822095c38a427b84ae1c8c324816284af157c25b84e104ae09ea02bc0e103ca015c37880892331095e12b84e1096e06143fd425784ae13ea28cc17f0a3913ee27084b70a29138625b851909f61382166c0e100ae0b340098550859b03b40708057016e0b3227dc51909f612dc14e87230abe162c2ab930b25b61894078909f0b561adc04491108a3313ec391885289f712dc26d818502fe25e427d82578e460d2412b44fb896e05fc41b44db82fe136a270c185090d136e514872f14c10e661cc8a50896f504c391855f096e1cd4315817f14b61cdc51444b7a8261b9c14e872306d6183c9c380ad0baa46fc8e380db096e0d2497a8387054a0cac128842b219a1c0a25bc17f0c310e5e1cb8b44890f1ffc4db43d587aa2e8a239c22102e10abe157848088d71bfc14d442f830a270c43789c881c7006c071412388fa048a1fac6d714bd0f66392842e87ab129c3d5418f865e063a1ddc3470b6d0be649482f8861b0c34360427b84f650221cdc7c701310d7e0b18ac081bf037c41740cb87ca032a1aec775020d0d661ec83d482f705ec238434d9e863f949318ed485374adc379426997120eb45bc418f86b24b4a04fc61317b5003e007809f0172063a04fd1c7013d047e08f943e813f003c04f826901e24e3c2dc4269801e027c1b984fb08ea04841cd9315031f02cc0d5409f813e03c4007409f82fe063c04f800f10e20da453082690536215c423818106b909a62a792930e8e1a0497b418f82fe063c8a3809f04d214d41a6846b14650d362ac84e10ac2200c830829ba54a41cc50c4269a5ba297a0c7c17f14c1027e00780f102fe42e40b1907304d202ac2538a610dc6027c51f89f114022dbc865833706be14f40fe86c50522215c3ad86d91895027e53082692172058c839809f13e60cdc2898a02813f058c2ac89e913f6284c13b863b03fa027c0c78823144109a6074817f04d215644388369217241cc0ba8a1d13ce2dbc4fa80af04ee121a134c17f056e003c2a688632172108432f887106d216b40ba800b001a0edc14d82690dca0d2419582070af6181422e8673088e114493e848d006a10c4519426994c2296c4f98a5f0bce280a0c0ca4125b227ca04fc32f0b620604134404f865e16c2007c00f013e067c30680e9009e253c356855921722fac5e1834d109e1f9457a856120ea1cc21a6d2d91549013e007809f01d246fc08691c7015e41cc1bb860d033e1b9c43190b902c6022c356855909b60d341dd834728220cac06d939b0c72013c26d85590a622f5c2b0880310121e743af8abb04d64614332835f16dd0eee26d85590a62157c1cf86bd07ea11ca1a6c4db0ab2058c0278b0c813f0d341dd809f096e2fac5e19075154912de1a690b90776027c00784b70a3214dc9c786ac8a6f299c5748af725b2211483990610ce914660c48ad8896f2fbc5538bc720ea2be21a6c00f096e42e404f834d0dee1ab21a6c16320e6136c2ad85310ac2013c4019061254a2dca04fc00f0776104c98a909f06aa155c9d6808901c24c7c37288630abe0d340f291990fe6027c33e930a896f003c1dd8189096e4e3c98a922b170a2a34571841320ea2e9225bc00f0d5a156426d90b902c612dc0278c0e896f003c1dd86ad2172136c3728557263e427c209835501c24eb4044834d03ca053c0a591990be6) (ReplayFast.packedGroup 6 0x38672280c91bb102866cb80c31cf5022602b86ad263e1bc203cc1910fda2e6a034c2cd00ae1ab4034807901420224070858b01e207bc00786b5049a095c0f694471f4a049412480cd02320db40428e5281c3003c070808900d201e405082cd00ae1ab43838649288e07bc12480f10d6a09340f68f7081c30614044c06900f20224050c0570d5a03c40ac814b04f60e84050867904a2196a050c3a100fe09c203cc00f00d20b3402b86ad00f2028407886b5049a1834915858b033e37940678687030d028603c806901131a0c3ab407980d20b3402b86ad0aae427c1d080f100f2022498593191c8e073c403408980f201a484f82cd0112196c33c880708861afa044c0f100d201e498c8683100d01e6078806907420d542ab80570d5a140403c930b2632391c085407980ae1ab42808069074201e43aa86790be2215432d815d08f61a448c8407980ae1ab428080f100d20e8484f82cd0e76028432d8079029a0f4c044865b086e0702044c65b06aa155c209866b105101e602b86ad0a02038498f909f02be01e408d8539011219aca1b40a18a02391c35b838f0b3501a6088815701e2003c05081af02220b9403482cd00ae1ab435a824d0d16162c6f29041025e4c4c1ab80c91ca63f347ff83f101d22dda0d7c1af08ca06120d7c06908ca1d5a088c00f00d2015c35680a101e21834097858b288e095a050c06900ae1ab4306875080d3015c356855706aa03c4088815b029a01a498592db2632391c2d5827480d304440a6815b01e2427c070835500ae1ab40d78755050a505c0509319025e4c540348326850b0b3402b86ad08264c520d7c00f0222055c0ad80f1050a10b439d84711762015c35683590861044602b86ad059a06bc98592db0b5603c4723909f0aae04440e7c6230c4a104c04481ce82234bec08841af81c20b340d7909f00ae1ab430693150eaa104c050805d0d1207ea144c7190da61e5a085c10b0b361ada142c0570d5a1404078909f0512015c356807f213e4c7c07080790112140407885570dca057c86d82848513055c1e882858782107a13dc3a126160d542ab80570d5a03c498c8e4704eb042c98887ea81d3003c5488b29176603a45ab4271900e42543d74257801e1ad41268fd284a31adc23d869109a5092600793ae8487003c5d842418cfa1d3210bc0cf018e35420c3c00f030d082e23381c5838a082c39987291815082e5cd8725174507166048c0f0e5a2e82074c27501d1064613c8275156903a619d838301d213e2076c00f16d103a628b820a80af42e402b40b5801e2aba051c7570309015e02b80ef158a008605a8295016a03bc02b907301da00843768217265a2d2c2ae86cd25ae064442b884701d20c3a010c4a7016a41cc02b80ed0db203bc10b835b04de2d2c5a48b170aba1b340518b450e5a18ec967885b10be1e7c3b1819114f20a3c0fe833100420ff4661824081db152c37391bf06ee045c07681c484431ccc5a2421780ae03bc59141d1a7e21bca065c28d0e9902d602b80ef0137003c59f405780ae026c34580cb03a202d4166829501d2085a05ac723213a02d210bc4670dda1d3c14784b30c6642747cf8aa30c26184454b41d180ae032c166809b0d160a540e887330e52119c60541d189060a7437686b50d46119c0cfc74f051e12cc7d240cb80ae026c34580cb052a1bb42c48b888197026c8398295094e015c34583d50db20b34065410d82e205cc18b93aa81970a7437684830d6a1a8c14a80cb1f46119c25940cb852a119c14740b58e522fb204dc00f1602003c04d805706761bb4370829d094e02d41bc80cb0b161d4413790730db2078ca238d2d1f4e3f542ed81d10f7a3d9c33b905104864a8c5b440cb816a026c02b9413001e46fc0868379053a41cca23837706761bb42ed87bd0f520e7c35e87fd16d102d60078057016a026c376829d094e021c07886b5049a41cc36c81e3051a199c7d18157019e378a05ac00f22ea026e00780570dda04c4007805706761bb4370829d20e602d412a872306ea03c435a824d01360b345e786332226346c42294732545026e00780b50e462d7483a82cd1501015e02b8b0d01360a548398057053a067c0518adf065e2c3c3c18ad3160e0b9c39682a68137003c580805780ae119c02b82170136032c0c880e9065e303c6048abb17ae1cb428940cb81d2038414e80a3213e03c41aa86e50a96129c0c88413275a05c4044852d0fe618c4240409b80ae0a5414e809b1742028e2a580f1213e4c7c3a292b92616188496d409b80ae41cc14a821707aa129c36c829d026a2e84078909f263e0924070809b014611a4050822108e606bc14784b3085a3b2c033806900ba3c147c18f371f1a032c6cc4249a0e6129c36c829507aa064414784b3082605c473e814b0186366210bc057049209bc8df91c70c5a02bc086819f20e60944391821684a32dcc1ad818f0f7a1e743d487fd0d7a4e6c1a88aba8493067c14a8ba080af003c128824918061b942ab80f1213e4c7c12b872300ad095e0078379065e0a74253907303c6511c2ed87bd20c205fc2ae92d684ab003c2ce425184aa094202bc057261509560078c03059a03a41aa85572756021c1b48747249205341c84251801e02d4987824904a101d61ef807484a31a7c0984249801e067c60141e3801e1aa20eec00f1601)) (q (ReplayFast.packedGroup 6 0x1b9437380e502e6071495082c507220c0408240d18246117c0ba817301660b1414a80d1024605d4097844d01b614b49ec87b681b715943e140d18246117c0ba817301660b1414a832b01a2148c2b282b30722050418080da81a3048c22f817502e602cc1628295053603440ba817302520cac226852d08f61a620c0c86702450346091845f02ea05cc05982c50582118c072800f07220e34391874b04ce029c22689a905d203441658179146228dc9d889f281a302bc039883301a21dcc42381790302297a174c17914810b2e5e98bb720ea2a4a162c54b0c5a4eb2000c5c900010b06091939b015a132c22685650fd10a5614a81228567158c25f41418f9e15a209ec1411db63ed409e8dba82830504766813f1b3d05060a081491abd0a6e09182cb003e0a56072845f0517452c007428994b605f45cd4283848e2c1a13fc179001d048e09180e5017702ec0bc82c884c3184c39282c10de9048e8ad80e5a71e039427f812281cb0484130827f00f64c5414190730dee1834072845109aa0c9c2e7843102fa28ca13fd315024209fa130c46304c10a0e915812104c241cc98a80b90fa202cc37b845f01ca4e3c09a84a703560a0c2318289016e009c01e8b810f1209a47018e251a6e449c2288e2285134c54090910085074c54090803704ff440405b4261a71e048e09180690249048e130931481cb18340229315016602dc091812f076603943f183be84eb0ce40b081fd01261ecc3bb82f484e3025c30b879b0bc1096637381c5003109062038fba83870dc40e14237895212ac7724233862e4f22110c5490e11080e159876483ef09245cd87491811065e3d583d5172105961ce939a82572ad455e8725157503862a192a50197059442b40c1968a0cbc2de833a8177004408c40a78502077400f80a705022c32053c281050e29b414080a701761c949348429161d02ee05d80a70c261bb4143828d0502004422f86330156392440a809313f502ee1c280a70dda0a1c146828108be18cc3a186130dda004405d800f02f2280a05dd38f20e6175c02084e70181029e1468281160d027e40b80a70c2a027a053c83b17a9011e4f486131485010e4f88841147d0046008804328220a5402380a7068e0da40b981b102d61494094938f0aaa137c934812d08e2114422981970d960a2426282030bea0d72021c295008e029c39183690022010c9c78555001e137c1d2812f06da08841ad82e927b20c3a053c0a70309011e1b48295068e04ac2aa8043074a0a543918047019650441e986330022137c1b493f324d20e9414a80b30fba00dc14c82590175032e11b81f720ea088205dc24d0d6a0382023d269052a02ec0ee4043802249a402180370ff1010e0218011271e1554007836927e649a41d2812f052a0d1c02380cb07221c8c12080b304b202ec1dd837505d20d7a065c38b030a4b7c0ee40478022199c02380cb0e1608cc9c7829509be204a023c36902e6137c02340cba8ee1c2c11986830195090626f829521720d92065c3470022155493480cb2756148409781f521722042119c28328ed032e385801106d205cc09493f3074a0a541a381b1019651dc12082328197010c008938f0aaa003c26f83a5025e0a5413f828b06ea0eec1b281850e460ba4096835e80871c2c008926906d20e9414a87dd0196010c138828b026109c61b4801102e606c41d2829528ee090411840cb86d2004493487dd006e4e3c2aa800f09be0e94097829501960b1414d827104ea51dc39182e920be0d6213ac01106d249a43ee803701960a541d2829b015e155414282b5051a09d2065c011052a09ac28d836924d21f7426f83a50196093435a8d97019200f470a4283874a0a543a640cb8e160a5414183a501950a0e1a38369052a04ae0c28127851a0e4a008c6ad00ae049ca4488c70022049c356805706d204cc0b9412786d205cc3568057024e04ac8d28539024e0a5441880b7006e06143a6812b050614e43568057024e1ae400782950a160be4059845304b24e6c12686b5059e373c0a18fc480230da400892688047157401143c188260f041e880ef0249104e8ae907305910ff60be811885c7105401d83be80030af434782e30d92000441e87932279026614a81ce801f003c04c4131801e04c2126c00f049906de00781b687a7003c5e743d1801e511a1e0c00f27790eee0078b02873f003c5e6439b801e1ce21cbc00f09dd0e3e00784f0870f003c2794383801e13d21bac00f159d0db60078b6c86cb003c578435b801e2f921acc00f14e90d5e0078b2c86a3003c4d1433b801e2cd2198c00f163d0cbe0078b40861f003c5a142c9801e2752162c00f15010a6e0078ab0850b003c54d427b801e2a1a13ac00f155909c60078aa084af003c51e4251801e2bea124c00f17f908de0078bd08443003c60341f7801e2aca00fc01f291207dc93442178012005411b877c84232c8c1108b48841b297c3998a5a810b0214a2741cf81de02220e0c45f220502360ba808d05dd064e05c80b3032506be31691be833f1ba4375815c83230c5c94240e781ce14ea0c3c06307b904960078a5702fa2e5208dce7101863622050c217014104660078a568223099c106820f042237e2085c84527de27d2074c6f90949022616680570d5a01a427f854b0ad20224306931526261d3c18b846d2755) (q (ReplayFast.packedGroup 6 0x40fa16cc0d30832359c1ff8ef900a2102c77b81391dfa04dc0168595207e003c3b38425090d04de06480c3026e37dc16c8e6081a70b7409c8efd01a63be41f5848881a70b841cf8ef7087a37dc06980c91acd034e1cf8ef705c210cc21c85ef01a6468c09c803b00c64daa1cfc2dd02723bf41f8848885c30b7424481391dfa0fc447f8ef685bb0b7409c81f502723bf416e8d6707e23bdc1f58ef90bde468c25d84950872440a16ec4051dea0b740eb8eec85bb04e477e841d05c23adc2618ef907c60b7477b42e182723bf41708ef722464ce47818eff073e144407585630ace11b422a439f85c2127477b42e1883a04e477e84051dea17bc1f18ef905c2018c2278f0527d20b0c6fb84a109ee11ac9be80ed073e1eec2138eff0cfa12d617d875488d73c047828f070e3611aa250cf011e0a04e477e85110ace3c1c38d86570e1a302c5f6846d04862f6222ac7010ade3c1a20ec1391dfa115477c83e31dee10149098ef4880b04e477e84051dee0f8c77c806327d237dc22880bf1cc110161728139007607cc030808082731074202813902ed1016202848982b2359a20ec4051ace05642028d670272107424483551e0e18f40bd8510891311840074139880a359c0f78ef5091204e475b4489880a359c20e83a2880b101477c841707ca3bdc93f80c91bed121e85683b088fb113c780446b8e1a05fa22bc5c5048e18fc221c82b0f260342202c4511cc21014221845580c647c2221c0c31acd11061d680e71dfa130477b42d985b23ada1fcc379030605f400781cf13e509061fc82411f6a12c47e34241895609021d9c415103d0ea61d483b2887f152c22040218a96008421f444180ae10fe95f86ac88570f545c443a988560ea481d44378f6a1c7a218c4ad1be110be7908f1b07c23c52216c5230ad110ae25584a91dd510a67bd8f8907c23e421f7cf7907ce3dda1efc7951fad0e5e1ef8396870f0f7c1c343b187be0ec21c1c3df07050f361ef83cc87970f7c1e543c987be0f22073c3ef01cd0fc61f880e687db0fb4073441589ca039a1f9c4dd01cd0fae1f580e687d30fa407343e787ce039a1f2c3e501cd0f8e1f180e687c30f8407343c5878a039a1d6c3f301cd05ee1aa817a846f08dc1d6434b86961de219dc5c10675023607d808c81130de4044436d8a9e0db2068c05301a10d962008458804308e401040e3802a038a0d4c36503510b8e2d382e2880f0d945e2426580a603443c68827048e17142ff8640833f067c1324101802a04021eac4eb01cd0f465a283191511029685780a50e010eee368837325ee01020b4c169095612a47654237846e3b84258902a8767407c8048edf09aa12b41b985b300810d9e7638169095a3e320ffc1ff068a0d9c19543ad9dba400c2569012874b1eb4513407380e6039a1cecf69018e3a021bac00f22d20b348a142858f4a0a121b6c6ab272d0d962a482548403149c23e820100490d76031844902520f721adc5e501cd0d563918184861f10c407342558dda02ee1aa830f0c9e02ec12a897486ab03bc2c2812484870eb407341b9a8ba51920bbc45f001d039e073835516f1039e0738bb508ce090a073c24301ce007c5dd40e781ce2ef41218725002228cc0bc89bf20e64e3c5ad8baf254a215c42385af08be2ea2073c24306aa2de40dc8a3302ee2eec3a1835b152a024c1ae8bb50c2605e44df909d25f22eac0738b2a86bb0d5421f435b84860d543d88b7886ab0de40c1817d137e073c51942a584f202545e9428590662822096c5490dca04b414282a50ea6115422b805e80d30c1c182806886772074931432fa1720d7a0cac0f3032909c6138877b065e2694044817d141d0cbe0c1877a84e309c44d2801102f2283a138d0b9049a2b14138845f166109c6197824d16922cdc2318b2b04e21b7453c432f865e0224507432f82fa1dea194cb4518121a8c5f3432788c245740074325a37e01948e3430f85f20c3c164431581ca0dca135c1dd04d602d2187c16304924b8c072837300ae049217cc2f922b90a1698f84890d5e05c204bc833012e0a1217cc13501750bd6306897485972dbc162c4e916bd0b0660592b316dd0aae0fd92d103e10a6e2ba8314830306041ac4259816a184c1244257801e117c1644111822250a20c0c32f0c262d1204bc0970126095a0a0c6e504b103462e2921e80bf048c068831700be00f41b480e508be4914145405f80be116c211869680bf03441918123016e017c2a584a080bf03440b680b708fa135c1bb836f0246134405c846308be23fc072808106d20c8c02f8549089a507202fc5670fc6119c0e290950b0e017a068c12301a20c740b981750582050407282ab0302117c233800f0536007c1aa914a85371d3c008829a8557117c2a5828b05370d0c082414181a20c740918129089a05d2068c0d102e60b040ba40d1824605cc072845f001e05d405982c501a2452a097c3b9144a0aaa068c12302ea05cc22f80b3058a42e4233846301ca007c068800f02f227e40bc8a3514b628bc1ec8a3681a3048c233845f003e03441948175089a04a40b980b3058a1f7423180e5025e1c9c0a081eb064a04120a0d05f020904be09180d1065205cc0ba844d05661f7423183a3008a10c2094c5451351036e139827915b10346091845f01a214ac22d812308c6006439180b308ce) (ReplayFast.packedGroup 6 0x9bc0434069a17209aa028c74f038a371c6f384a91ba5013619482790ef5012e0cb817d073101161f08db6807301142e8804b08a201348cd91a320c60024224844f04be00e46a18d951af23564123805103ba306c22f85450a5a0eec23b8415095a003c6cc93050db501466a18d951af2091c12f8b3d00a2362c1f9824304a2117c575403981ce01a422785d120c6468c228868324fa17f48eb8f810b1e39cc7bf8f7d1e663b142ff824704ca00e4385829b1f0501a6073844f08a2468c12f919b001201a4233846103ba04547398f7f048e3cca026c04508a2012c2e880290892113c02680e700ea113c07381d900e2114412f85d10d0649f48eb82b91ce63dfc0a88f3280eb00ac22784510ba2062c03a868324fa07642fe91d71f02097c799858f1ce63dfc7be85c5048e03442ff8af50f16435431786a1033901d6227807188a201a4233812280d3475c7398f7f1efa3e140ec865304be0a0c799404d80d201346c585a721f611842fe40699b2a350c60d812903b2097c0a88d78809b01a40268d97090a0764028cd9500a2350a026c5a50562076402686b70d26134a034cd951a8607640a6825f1af2091c57a83d51335014612f81f31af101366bc8d43212a19c46ca825f048e077457a846d04862bba025d333008b01141f483e11b1649fc699804b0cf6128c99f843b099a03ec6cc84a908e2126c5e4809514a1012e02283e907c2362c93f80291b2608c41f483e11b1649fc69982150b4e4c9c6ca85c3009642542fe8d990ba612a46bc819b00b61112025c467016901166c680e71eee49fc0648e0c805301a4014804503f500a60258ef900d2359c0148eb701a63bec0228efd075a0fdc77b802d0b2a01343228f04809b011477e80d31df601a46b380291d6e04fc0258ef9075a0fdc77b82db1dda0b54781804d244640fc25382d10ed101160698efb00d2359c2f7805101ce110477b85a7008a10cc24883be80a3012c2008ef8809701a40258d66805301a46b380d31df601440a480291de901460348d67017a3be403880d31df601d477b80e7001e11a4164402980d2359c05e8ef900a2034c77d80751dee039c0148efd03b23bb42e581b7079a1f4c09b82d0836f01a46b380bd1df201c403a8ef700523bf40698efb094e12a478285cf219a3c0c8e887c9106a06dc36d868d0d4e0a74188801105a502f60698efb00d2359c03a8ef701ce00a42008efc80eb00a477e80691ace034c77d85a700ea0fa477c883f08a237dc05e8e6080eb00a477e80691ace0fec77c804b80e204dc12b402983ae012c101881b005201d2101c1d7040601a46b380d31df60eb402593d50b2210ec77f420380d2359c0698efb075a16fc167402980d2359c014843d1bed01d63b581d700d2359c0698efb075a04dc03a83f700a23be209bc069026e359a0ebc04b084a01a46b380d31df60eb477b82d7005a165488790a10761012e0348d6701a63bec1d685e304063bdc20f82d7221e206c3b580691ace034c77d81d71dea052481f804b08a239820ebc0691ace034c0eb8efa85af178c03480d31ace3bec1d6841f0b7611f2101c0691ace034c77d83ad04060b3e1fb8ef883af05340eb420380d2359c0698efb00e2075e0a2800e80d301a40698efb0836100c77c81d7095212ac1018f0523023ada0ebc0d31df601a420d8efd081e3bdc2018ef90b7e443c03480d31df6075c77a88190fee051c1c3420381a63bec25384ab0405075e034841b1dfa103c77b84031df2075c8b78eec84074dec75b41b781a63bec25484ab04063c12034c0d31df601a477c83e71dfa0f8477b924b08c2034c77d80691df20f9c77e81b703de3bd20dbc0d31df601a477c83e71dfa0f8477b85a7212a3c140ed8eed057a473c0698efb00d23be41f38efd07c23bdc2d390951e0a12a417184830f1e1fdc0a3838e80d3034c77d85ef00d2117c23381b71dee0fb477e85d10bfa034c77d85ef00d2117c0db8ef707da3bf42d28f03090a1124204812908a239842278f0103b63bb412f81f3848e2bd20dbc03b036d01a60348efd08a239842278f0103b63bb412f8151848e0772034c06300d20f74253844f1e02034c77d83ed1dee00ec99c8eff0ca2092423080eb0102120c09a838f21921e82034c44f1e02018c0698efb0ba2177c77e8eed07da054477b8eb700764ce477f85910ca20cec77a8081060e01a4092415181a63bec1f68ef70076178c03181f3059e177c0a88080859f048c83141f381a63bec1f68ef7007617bc22f81b7877a03ac2b8835c82a305440f94139a19a0b3ca3384a480e3034c77d83e902723bdc20680d31df606dc2558eb700e2053477a407180e20b940fd42d18fee0e1a0dbc051026a034c77d83870fea44641e44139826a034c77d81b701a60f0c03883ab083e173c09c846f005a014409a8efb0bde17e432180751e061d943b4869122321fdc0ae82d7224e0f341cb8eed0b86120c78083c70d6e18043038549069e0294168916c85af034c77d84a709561b6c75b82ff05ae081216ac48523a21f243fb8382827300b4028813502721f343b6807484070b3c75b41b7836e3c1209cc0d31df6474478183c300e20eac20f802d00a204d403a876522320b5478285fb06aa3c1c1e583c90b86129c92840d382723bf4069841907fe102c6b38ef91dee014416c81350406))))) (q (q (q (ReplayFast.packedGroup 6 0x113c1528d4e8273033c6a68d3f041e06146aa92650cc24a0c0cb4027802e033c0028451002e07bc2d380c71a8d001601385a7000a005c0f780cf1b55009e11785f90bee16942d185a70b52005c00282bf03de163c11d8d6b1b62083c0aa85671b5a04e40ad817b0f16435488b8199004e0a748b58d5d027605da0bdc5cb00b646c48e68db308a6351a0adc139045e05542b380170b46169c0f78005047616946da85f7060e0c1417f815b0fc609cc026415b9b5a36dc25486d1029a135209cc5a50b4e08bc0aa85670aca0ae411d800503de36b42ba857102b636dc09c91bf0da9056e25486d082ab005c2d185a703de001411d8db10b5235ac10785a5045e15d42fc85f7057e163c12486551b6605546db815b1b5a12a434284d502f60534186415b83de172c391801908a6112c6a391cd0f161e4486a87d5222e066430d8027053a35740ad927322d508be2fb8185000a005c0f581ef0b52169c2d185a50bee08ec9328d6b1b6a36e46d8820f045d0afe0ec81eb1e8a3d24777820f057e3d2c1aa86610dde49940cb42bf83b23d040f78d7d07d23d0c2b382490caa3d1c22980c51cd90ac678f824520350016002823b819e005a0aad1570e2e12d2002c01703b207bc2d485a70b4616942fb85f90ae215d42c780051ada35fc6e18dbf006609143bf878720da20943e581551b7612141da842508e20a946e084531a9208ec0d991cd056e17246e291570db61f8c15c90b715e905560f785a9000a35b400b85a31b7e083c2d28dc303d617dc0ad81550ac6159c32c822f1b8d05562fb85f9056100160ec81ef0bee17e41f0800502aa36040ad82b1002e07bc2d481d91aca168c6c1820f0b4a36140f585f70ac6159c32c8d87045f1984377819787022adc1178b9c800b005c0f581ef0b52168c2d285f70bf21dfc43082bf000a35c46b7815b0586117c2b18567032e19646bb870b0cc207145e98301045e109c1558d308587001412485110a1e195424c89a9089635ca15fc01703de168c2fb85f90b1e00cc9b38245033a49ec10483a71b960a7469d815b05560ac6288817b0a1d0aae01e845f086a02a4939944c832f159c6bb8d75070219841cd41558bf207bc00b83e10b4e41b48e782b70b96473402d91b12232055413d84a7032e14341558d4f1852113493942ab88a6112c6099272832f24cc6a541558b96016c8369119239e46c48e6827b094e20840cb84531b9a377c0aa82c31ac5065e6a58d5302aa0b0c0cb42a58caa17fc11e85c50c7d09ee02d83ce807313fc41040178b5207ac0f785a70bee17e413d845108a600e400b835503520a94183805f0a1d0a962d185a50eae09541d0828303e60c5c9e28308802f17e42d385a903de07ac13d84510072114c22685f70ac6159c0d482a50cb2071400b871a854b159c2b1830705f60da402f82fd0bd500e601c815182a23e1a13dd26904f50a0e339847084f717dc13d8185238e1d5213dc1eb03de169c2d185a50bee17e4141856704f649940d491c70389005e2fc85f7028215c42ba852d097a1b6c17f801684f709ec141c5a903d607bc2fc80390be509ee8cb817084ef1c8c2b28694840b08146df83e11b9509ce39e926484db00a40f68d6a84d72e6c54586151701099625186f9253109866e283f11fc109466ee901b07ca3fea118c2311b7e372c1f08db0846308147f383e91fb5081607383e52009080e0eb8ff0808f404c7f983e51ba9010e02189f30c2a011a0fdc4370e3907de17b834305262d34146909503aa16d20f9d07312e9075e1f683e1201d06de136826083533e147c783e51b3505be049816e833712f441041979cb2395c1f28d3c82df07f4136833c82a3363c1f28f7882930fa41f08d8a827f10a41f783e307da3e1a09bc31723d504a60948137095a12c474c41379cb63962094ce9f1d4e12ac72e411587aa090c6d640fb81f63a3c74c83e31d4503ee07d8e8d07da3a6a07dc3e107ce3a42071cde91bd60fb46f640e181a638e471983e11c4d034e0698e2507c638c2069c3e707da388a05ec2a30751029613b80b480af015c356409d84ee09e413d407580ea0f9c1f08ff280eb40ac1f18fec80d301a4233802580d201d413390b9096603941b98025237e045c8399057238e02dc03d81a303ea02661bb93eb08c6114c41c85fc80a31e0c56f827317350096012807521721d3c376878315be09cc0fb4025894e42e403a84b300d2099c84e8025017a15241a987050ad242bc98c85ab0d6e44b4888844d084605c4239815528a9009613390b900d201d425984a7213a41cc0d0830501c601449c9945528364aec03f82bf0e2200942be8141132e420c2408549241d014685c8075060a12cc0d0806920e6129c13380cf0db2074c04c857d0b0608142fe81a9216a076c28380508133099c85c807509660c140e980e3034201a4253909d090202643728549014a15a429682ad0a0e174c155816f0846147a04cd0b900ea0c1425981a104ce01a404c909d20e6071435880d301e60d2c18f809d05dd034e06980fb019a038207dca2704e627da070c0fb04e62d3c5ce80e1173d03ee5638ae115c603861a080e081a709e413783a516122b445858333054a1ca407040bd80ea01a48398099038a1b643a7909d009a1ad4025905280eb42e436e807189c62c1c13b8a6c80d342e403486dd03ba) (ReplayFast.packedGroup 6 0xfc2d385a50ae615c40f6828107120d9409191c702aa114c9d0824d052e1c8204ec5f70bf211c4210803f0492009400285a70b46111c05e8757078202741d081f320b20bd42d38821233643f41478026817b0dac2108447007a1c8c00c8580807f17dc2fc803f08e215340918508807f17dc2fc8471004a1d6401f84bd033641cc287403f804a00fc038c36b0cfe1c8201fc5f7004a168c2d285f90eae0e84141847103e60c5c37e8759033651ac390402584ce00fc008845f0ace00fc2d180250bf200142d485a70b4a01c418f93d9017a417a038c03f06d2117c2b3803f004a00142d485a70b4617e403880cd071a02f605581ed0462114417940718aca159c01f80250bf21c8c00c8389068a17e42d285a30b4e033c07a882d01ca169c2d185f70bf2466c11882d3017a01c207ac0f50b01033e0828101057247bc8cd8230807f009400285a90b4e168c2d285f70eaa1d3c37683a10442159c22f80ab21ce38a46ff8e3b1c8a1a9471040258b4616942fb85f9007e0092066c287255d00fe2b38214804b00942d185a5019e099c01f84070ada08843a4845f019a29e430a8b30817b07b40ed80bc819b17dc00e85f70b4a16a42d385f9019a01e401482a31f2a365c0738f80819b0c5c2fc83a302e502f618d8317026e097201fc5f70e9e099c2b285f90e4600640028575007e00dc01e9291019a1d3c22f85650e46006414380bc819b4a4422f85750fce02f60888042807f03fc2fb874f04ce117c2b280cf0bf21c8c00c80050b52168c2d285710aea09fc16c80cd007e036406a82770892134436886d5017a127a01fc0050b5215c408481072522059c01f82cd2866426c862825b03e103fe2fb874f04ce117c2b280cf004a17e43918019000a16a42d385a30b4a129423c80ff019a0a64136800f01ea079214cc4a508f20ae4391801903ca002401b80f52336003c0aa8143054635ba0f2c1e524d205b42c0427f870a160207fc5f9003200142d485a5063e03fc2c0426d882a0f5436882b917d618445e142678b4616942fb85f90429033e2d185a50bee17e406782158e9a1d541a48282819f009439180050b52168c2fb8565019e1d3c05080cf08be00142fb85f90aea085412d804304fe01ec2d6425b83b607b42fb80050bf24a4401f83a328fa1f8c165806900f9085622f8019022207de00880428223117c0bc800f02be039493485ad022e113407a93e4819f117c00285a90b4e168c2d285f70bf20e842b686b3044202ac0678111028e056c70f80e71a69056e21382151539051e78680e71ad1044605590e71c35033e18d831708be07b40ed8111153a033c7b4865509663ec409bc453026d033e21380cf1c16096c25940cd8e9e069c050c2870625009601285f70492159c2fb85f90e46006400285a90b4e02840f681db0492117c5e980cd0486109c0678147049215c41708026828f031c7358e851cc60f841228e830efe113c41282a51d11033e22882231c3a0f8470f40cd873a3da411180cd1c3502860508d9d00e6032406189d91c361cac74040a18492117c5e98427014236841f08d9f08a2113c6a28da5018e17fc6c481d508ae35ea050c0730186039c4ec8e850e56387a012c5f7000a16a42d385a50bf215c4012826703da028412485670e4600642b2814700e6033c4ec84510e56055415180c91bf60fa46fe41478492117c5e9815b054605546e78449028e14b44ec815f0992418a0adc24904da35bc12183e1028e35b45f389d90572418c0af40cf819e0a8c0618e6501ce399a067c0c302b502862fb802503aa07b412485f9000a16a42d385a30b4a2d14203831f0e9e4f640fb87e30ace092422f856505322f4c5a2831f04921c8c00c92911066028412187c505722f0407b85ea8143380c7178d3709163892012c5f7000a16a42d185a505b617e42fb85a50b4e16a400282dd04921c8c00c857108be2f4c2b280250f460284151802905c6090c17b80cf1ade0f846b642f7a7fa2f9a050c15508a20282171c029019e35aa012c5f70b4e16a416e82e3054600a417780251e250bbe2fb824908be2f4c21385f90b52031c0128dfd0446399a012c5f7028e00944ec42e38bee09242fc85a50b4e0b7422f82e31f023fac06380cd028e00dc74a83751c590b8e124845f17a6090c1d182490b4e16942b8857505c62f9c15c86d10daa0ea2171c2490e460064170c35d17cd0b762b3824885b72d1416cc407063e417c3a742d7862e4ab216acfbd1e7e3c441098e8a85a73df47c583e11f2508be117928c84b309640b142c39ad20f9478542bf8b46169480b8ff707ca3762102c155058608141f08d8d1ada083c35286111569076615f8de482730f940618ea08237499409c80c701860e5408d93f503b104e609c8d431ce60f9473a42d19b0e030c73742cf9ea20f946c342c381ce13640aa83e1090a35b48538d9e82b739ec7528e9503da039c6a8415582b6055215fcfff07ca408211dcda91bc237946dc8d7701a208be01988e483b30dfc5d041979b423eac1f28fb482f72dcc5a8873316dd05de0bb83e901ce3f8a0bbcdc707c236e20adc15b1b6a0f846e1415b87d2039c7ef41559fd640241f28dce804f3da47b583e11ed9005e93491c722f615b43a74005802e031c013800508a2005c0ec81ef0b52168c0678d411a7e3534122877f104a)) (q (ReplayFast.packedGroup 6 0x109c04e877f20da013403c820f03b20a8c07f40799e3e38041f28078813b0ac412283e51cd2380403cc2231aed016e2fc8025005617dc2d285a30b4e16a400280270002061422f802d0052195402d878b21aa09143e08e68805316a42d380291cfe06a411187e702b6386202dc02d0bee0094013818508be17e42d285a30b4e16a4002802b00021954026845301863cbc11187e702b6393a026c0250b5217e47508e6907ca09146aa877f03b64464737805b227a014c75a402d8bee009401381850bf216942d185a70b52001401580010b1e3ffc7c28f170546083c0cc802d0efe19548368ffd009a114c74b404d9fc63e147ff926500f20c6402682b900820f148e68f4b03b603146dc402d804e00942d385a51ffe16a478b82a31f0a00142fb8b4503a601e2000c451089e00040ed91a3005a36e47c280c51d2d00b6224844f028200b404e86551bc20314758409d9b36039c7cc9415030900b6124845f05720272000c1f104be08fc20484a7005a00047798f391eca3d8c151820f0caa29ac18c8b448003033c00085c501a202840da91fd057a3ad2000cfa1209e3cbc75880010366414415d91fd1dd1033e3c5878d21aa209c05e8245054a3cba05ec029274e3e92016cf4b1f0a3a5c7fe8443054900ae0138025000a16a42d385a50bee17e40f681d5005a36e47ff8f4b1e2e00ac85f877f20da44648ec900100a63f8c228844f23fa02847fe40538ae215d48e791cb04f500b62d285a90b4e15d401682cf03b2014c229844d019e35dc6e38033217e016c05e40cf830a05dc22f814107ca403403980c90ac6017c0078e370a5a073c282945d0901030e80e83e51bc1014e09c8d551aee371c0298033217e02f63bf906d223244f48e7827b1bce0adc2538820805b16942d485a70ae2114422780f5005a039c06180bd2071030e22885a50b5215c40618ea91cd2434406740f59aaa08ec6c340cf819e028416840cf8f16435485f80c31d6502862e280d11e3a397a013c5f90bee050401280050b52169c2d18571004e3ecc7e780a11eea07b46d483e501ce3ef47e48451017b43440b840a19e2209143bf88250142076c6d483e501ce3ef47e4844f0892468c7e894150caa0922050cf3f054a3f44227845305a9009e2fc85f70282009400285a90b4e168c2d2857106aa499422f81c5216e009c7e58faf1e1e02840f681db1ede3cf4259820906321f9c026822306ba3a1ca258fb881433ebc05e8da307ca033c7dc40278bee00942d185a506aa49940e285f9028200142d485a70142009c0148f0903da0b0c0a380cf889e1124a0a81bb10421c6a013c5f7004a168c2d2835524ca117c0e290b7000a16a42d385f901ea003c01381ed03aa0a3c10480731b4e36746bd86ef26ce1dfc88c8bd7084e34d4112821d019e0c7c38f81fb089e129c13d8d9e819f003c0e28da70372060c3bd8193238d009e2fb835508be03d400780a1004a168c2d29265038a17e40a080050b52169c7b48f710dde01cc6c4810906321f9c16b8b49006a4fa438f80cf0e820054225854b004e47fc083410982b651f470540f58bee0d5401285a30b4a499404c81c481ab113c8cd871b09fe4e7a067c29d0b4e3da4067815b0f71033e2d485a70b461f9c16b945d007a1c7c084844f089649cc01340a1804a17dc2d185a5007f0d5493281c5216e0142012c03f0ace009401f87430b4a168c13985f90b4e17dc2f1845f019e17e42fb85a50b46169c2d48005004a00fc05080d503b607b407a80291f2a3de479a8033217e1dfc836911902220d947c341118ae215d402d91cf04f644f415b84a70db63e5a07ac5f90bee16942d185a70b520014012803f014203540ed81ed0aca1d0c39180190b1e04dc09180f51fd63c4c7f38f430546083c1bd85cb03320f443bf865520da47340c440f58bee16942d185a9000a009401f8743014207b42fc85a701aa1c8c00c856503b604dc09180f5022240bc7aa8f23206208f411741238246401209bc451089e11242048263096643cc16b872082473c64804837b041e0a8c1e8865501ea401a088c5f90bee16942d185a70b520014012803f014203540ed81ed0e8603d408881231e4a1954177412380b615c42ba82450efe41b488c91b1239e44f413d82b7239240da088cf591de23d5c151820f0caa03fe1bd83d081eb192c02840d583b607b406a8fc11e1a3eac7b68f3b048a1dfc41282a51f86113c2298fb504263a1206ac45f0e8609cc2f180cf819e026400740cf8e460f5420a86d105722fac5e18be708560cd413c8668814300fc22f85650bf21c8c00c80050b4e15c405080cf1b4236741f08d9f014a057c6ad813b001d033e0678197014a057c267800e819f051407383e9001e3ea4052815e817b3f047d780e71b45029686e9062813303948398099238d02862c785f90bee16942d185a70b520014012803f0142117c2b287430e4600641b291c7064a46fc0b681af0166114c22680d50e42017c29692ed03560a2a050c74301420d9485c828f09660542050c7430142039c1b2801d040902863a18079003a05241b28f76813b2f4c1218be6807f00142d485a30b4a17dc2fc8471007e421c05080a2807f17dc2fc8471049200942d185a5013a154c2a680a306d600fc82f824d014a09647cd403f804a17dc2fc8471013a154c051836b0a9a) (ReplayFast.packedGroup 6 0x2d400585670646035a077c17914b5035e9748140811b023414e80d70016159c2f6801907fe105c20580ed99fe345c8708cee81af002c37286e70416002c046856706464ba2060c00b08ce0502046c0c1064614a404640c1801614940b5803d0ace10fc8b590ce817715a42318276816b119c00540a3889e198a04dc5790481025e231800a81234374910408b89aa04f41b9841507660f941ef4089883e0c3a043d0c3001501e6196800a80cf00042fe403582a200d40a48f76806b05440a480e71b19002e0058067051a021c08c817905921b740348079271e0da404581e30db202240e48461006a025c70b408b801650440334089823205e41648067271e01e436e806900160a340f186d91b32032470b84610155021e008806780ce002a02cc3ad1f11002e043801100f2021c044818500b21cfc1a486dd001602ac04b824906d24e3c0ba908f0db2078c053817f0c76114c7264059810e022436e800b0156025c034818500b2024414e81310c660f4c238836b1c220e24140807f05e601e42d6808b001a035a005c09b0016024408c808701121b7405a8079039605fc07686e305220d8413a90b903b9026e08c808701121b740c2835501360922005c18501120d5408c80870dba024414e82490016026e39f8163013602d2005c4210dba01643a6834906d242e42d6817502e6197c00583b7023e0cac103857b0c3a19cc852845d08a2123493e84ed061d026e85c816f03b9022617c82c8810f0224043409181361bb405182f904ae024436e80ef023202ec1aa809b049205bc05a40bb814e4172048c09b01120be41aa824906620d4436e8359012204640b7832e8123026c376808906620be41a886dd03020d641aa834701e2030442687990122426c1af40918dba0d6419f9075043202441ab409b8176026a044c18506f21d5c17c82c904aa02241fe40f581ca015a06ac02b018e04a2068c1af238d033e13e81be819b10d425f40c597061cb45ed40c3a07a40841f08ffe817b3fac80483e32051028600090948127114c228805e8123024404990ab023102763a481ce80fb0e8c0b840798826004408c817920e6095a033c125039e0c9a02dc001038d01563a193de80a7124c7fc404d850e02aa01fc34306024f640d0831f235e0332015c16906cd00a62a5810c804b05e40c18a20804300840eb820307ce3f6a010cfe7204a0f8c802400585524b0a000c5a30b52001401280010afe168c01f802b005217dc01285a50b520014000818508be1c0c2d385f90ae615c41ca937503da029c140864d0042003c02981050202013415c8da31f5e466c1f28fb880a74a4496592e506460aaa026c0ab009a2c540a18d3a8043061401080ab00a6013458a8dff05462d2a026c0ab009a2d14142863b1c8501361b186e3009a04ac0fe833705460a848738c910435014e6d180c91c4101367e782a31e5900fe01580290bee00942d285a9000a00040c2845f0b461c0c2d385f90ae615c41ca81ed050e029c140809f0c9a4dd40d3803f001e0084021804d24d211440bb80390a0a0ca431d80c31ff901360b081a7013e04ac377833703fa06140729073213a0104194829f0c2a2d8201fc17903ed00e63b88fc8805700940028001072a00ac01485f7004a1694000818508be168c38185a70bf215cc2b8857503da0a1c140809f0c9a00e40ec812b0022017c05580430daa024c728870d1c9500e6000802d88a249a2015c0290bee00942d280050002168c2fc85730ae20e540f681d5014e0a0415f8f5d0c9a114482182471d5500a60128001004f19fc8824001804a00142d185a50bee17e4013800106aa499422f81c5216e00a401581ed051e00b401c86ef174200fc10881ad05260bac0e7817d041900fe5d082e705da05ec839800e805b16a42d28451005900e62d185a506aa49940e285a90b4e055401f871f03761c6c18f80390af100fe1aa85a50b464994a3581c4805717dc00080250b4616941aa9265038a00142d485a70bf215c401587a3216e0d5401f87df218a019c08d403f86aa1c1c0dd91a308a6046a015c5f7000200942d185a506aa49940e285f900560dc40dd83a328a500ae0ed8029004a00042fb85a30b4a0d5493281c5216e009c00285f900a2168c2d2835524ca117c0bd802b104200fc0e9837f04d500fe072857880570e8c03e40298bee16942d18025000200a41aa926500560712016c44f08921c7c0dd871b063e15e4410930301a900ae05791c68053009400085f70b4616941aa9265038a17e40a085a7007e00a40f680ad089e114c6a68e9d07ca3a4a014ce7908a2114c22682d303761c6c2b1819b0a59000601385f9004a16a42d385a30b4a00047fd904b1e5a00cc85f877f20da00a4757845108a6094480d904703da076c7cf92751ec100a60148f9f0056094480d81db1ec2172c8e6402b889e411c0688f6103b603146ee402983da07541288f61089e03448234001804e009400285a90b4e168c2d285f70bf200ac000802d0052013405e8f8f03521dfc02a81db20da446479c913d00a63e9a026c0c7005300b42fb8025004e061422f85f90b4a168c2d385a9000a00ac000802900b62f4c213809d0efe41b4412804d08a601e40ed82231c120a9472740798bf2009401585f70b4a168c2d385a9000a009c000818508be00b4014805b17a6))) (q (q (ReplayFast.packedGroup 6 0x48b4011800d039e022484f947d045204fc03c8050804719f400681cf245a1144227802300260054004806300de0f6c01e80fd008a01e410b9483013900f607f9077020e02a411490ba80470034391801901fe11242968451039e03640488170801b0034228800d00461c8c00c8105089205c40b5806d01ba0242006c0230cfa48b4044800d0186019401e92051275003633e922d020a02243918019007e14b4225844d00be05c4006924080cb19f4082922d094a00f403e40238cfa48b4304872301361be4032814300461b42032c67d245a0194044807700f604143918019007e023c29684230191026e33e922d00ca1d3c8e3808f820a1c8c00c844d007a14b2032c451023a19f403284590e9d0196047922d0cfa1144032809b01ca0f7204dc44908a20414391801907ae05c429681171389023e22881bc81173e446c783eb1f0d008e09d90b900a20a2402d802315be05f4501405b94c205f45d1401d80b6113403385d1003a05aa02dc0670fb61be408c81090ba24d2c02d85a3212a041422d80cf1276479c05184a50da2022c04792b101aa0e8c04d408f88b6479c0b8817506de04cc081408b80b64d2c03380cf0212001404581ef0135022e0848067000a4d2c02d845b0846174c24b847280cb011437c8109020a4a641b6861f0c5205745e08065003a0222032c1050e4600649fe85d107b605c40ba808b064205340d5808f03f1011608281090e4600649a586bf00fa02240528170807b114c01f84790212007449d8089006e02da00ec03f08f211d4084805b2696019c3ed893b02321bec00e805d013e00dc0d2401d80ce011405980b9016e05cc0d581a3007a0c8400e822c808b019c03290b9016602dc0d58133008a026e0288034807f00fc02d80670afa026a04fc1ed03ce0524116403f821200fc3198119217201c6259828f027d00fe084803f0afa01c4229809b80be3fe2038c57d0112149c22d85d5001a12041d184d48037060406d400d8036003400a80c8807f04240448723003201c40888119101e4a5c01f80df03fe45fc49d809b0126120204dc00d0b5a4f2a038c109011219bc08287230032027c22990b900be1b4406b809b00e1035e2939297055e1d3a04dc227043e07a4293861f0c520ab40cf869b08fe0cac96180b706de05b403d809a813f149c22d90b9238e45fa04ec0670212027449d845b0846028c044809f00c200dc064409f813e04fa064c4730101030e082810901d2180a051c1050212128c1328602813b027403380a3030e468c0fa40a3820a1c8c00c80a5089205ac04e806702124c0c23d84c7055a1d3c17884af0e421f4418b832103ea1f840728740813b435c11581a3018611240b5809d2606080204ec0670212061c8d1809d01460142061d0d700ce0424044813f039a027e12f8050813b035c7bd8f9101ce3642048c45121ba4692045c06d08a20242038c051027d012e1ef804b095212ac76c404b89723b4a022c6870b9a15ec2b8914d038605141b7869f0e9d00762e781eb0ba60b7c26a8373048215e42e68045003a03f40f680f9167a02ec045800e803b4e6c025400580e20114002801d023e02740728039a0e6012a00ec5cd0d0e001403885cf27361d3a002c0710d0e00740f585710d0e01c42e680bb02c2116c08680f1024a1f6c0f683b90b9e1c6c395816f030a05dc06181e1000a00e4138407183d607b40af8121050e07b406485cf00e2011434380bb028e1f6c0208231013e1b1483982c50581061684980f7132d03262b880bb0821011606481890b9e06140f680451b8903260c483e90b9e039c7f0927f019238d20c4c5cf03da374480583e51fda061605d84c0830306047df83e11f5906061e183e30301036e0c28fb681a302ec05590e701a2036c1238e0307da381206dce2b07da38f2068ce41048e381a062c37d01b6034412180c4830b3ea41f68fb482ff174405a806682f716640bf40c582f603120c0cfab07ce3ea20bfc65d0675036e06d8af304de03420bdc7330e4a2e12068cb8704862f4a005c0d10015027604e800a80ab0154005416f8416002a0b5c277001500a6014800a802f005c00540998132002a0b4c43f0015059e2c6800a82c7182c0054161885a002a0adc2b3001504b6096800a803f007c00541558382002a0a8c30300150526111800a828f1acc0054145a596002a0a1c2b9001504f6950800a82774b240054139a20e002a09bc4f7001504c6282800a825713fc005412789fa002a092c5450015048e283800a823f1cf4005411b8e96002a08cc749001504463a1800a821b15a400541098ace002a082c565001504062b1800a81ff152c00540f18a92002a076c5470015035e06b8f7907e2363a06bc3ad07da362a060cc0f0d8a2dca05dc45f0015023600585290a4a14ac05d8043801603041918567024e1b94373808d01ae03b400c80ff23d203c41c9839103d205e4143845f0dca010c3198c268183023406b80ed018103fe078808d01ae03b419180ff278a002c37285050d6a00640ac8c2d183a0dfc3bd40ff8016159c191824e81e3002c04680d701da159c19180f1016a093c0a040f18016023406b80ed00321b9437380f1001e11b48f440f1811a035c03980ed8016141c281810481af002c2b3832301ae0ffc232841708164ba414e86e50dce071407685ec81af) (ReplayFast.packedGroup 6 0x7400c90b9012a05f456f8b230672001408f845900862e8436f8006800b0ce404a85411746032c361400380164532000c0bb0016025c14a80b5217201448a680b50042043400a874f00121134224917b0066000c002800100690026043852d1ff202d4010810d001a15d42be91110772019c00b84510011005604391c7237e1134229811702c9002e04b80bb001603d4040400b802a03d4007803d0d5a105403980fd2172002c00880f5001e02340228109101a060c5d08b8115be0f645d1400b816a00440288d8f03060a3c591800b02c62e8c3138b50807b00f4224844b00bd005607a80970102025c05d801501ea003c0399103030600445c481151701005600a80bb008e03d4007801103062e22023c097004202ec88180f5001e01cc0088081022a060c5c04015816a0052021c0b50131005e05a8016806f040425d403381e204ba018c02302b500be00c810c80570cfc0db4029803e452a010c0190a1900560938014803b0dcc00dc02d04ad005600c80810022042400a8785038a018c008814101fe12ec02f80430039005609b931f213e4bec045812d0051004e01580190a1a1274004c047000602d485c8050800f0224001800123de017406380fa8007002400a8089008e0dcc00081df0006105412b4003811200048f78061074607a400d804b000e000c931834d07c63d32003cedb07c63b52001c78b21aa02240f4801b0746012c00091ef00c2004c01b80b5000e034c4de8021005e0f8c7a18f130062000c089403181120004400820900dd00be2c88089000247bc03080371fae3d3478c817b00664d9c85f819d201a082405e829d28fa10d4367849302a1001e3c590d5215a1e44044800123de017407d80610092020c0178fd71e9a3c642ca8031031a0674003829d021e1b3c163800e805f020c3c6876f0f1643541f18f130b2e00bc88b8209016208e4038404b811200048f7805d01f60184024842f20063f947708f5303161684019880b0f161e4485690d526ce0674104829d0d9e120c1da8425001e51f408780e10106001a023c01501120e8ca444015802a0064080850d091e01ea00ac1090032011c00e80370029011e00c850d00820116084824a8083042405a81c5101a00648a64009827e00641ad91ef027e00641ad8009002900e604992688003052c0004019829e048c02380b50032042401f4019805a048c0988047016a011405d90fb00ce15f4050804102560064080810900b207140b88173089a0c5c01c80530e090066016812b003100ae22781090055011e016812b0082048c83991bf02e21c4c0b980190db2114418b8321008e04240808123026200b405a87d709463f3411a90af051e12cc0e28fa68083054c000402b837604240808449089e094c38d4001817605c40b98317000203fc16693aa80031c4c0b88173237e41cc000802d012e0c5405a800d010a00b425386d900820644259810908a200aa020c02d016a0a3c0ef823280031c4c0ac8000807f0284021871a80030434072800120e600fa000c07700fe03b409280eb01ca00b41b98001009646fc0ab8241008200ac0f6801900d9010601680ed024a03c405a837b018a2e241f9900c800303b403f812501d603c4072802d06e605a405a804100960f8c11b817302e200040f681e7062e021401587d90965010683980e5007f46fc36c402d805a053ca44403b9406290452f82b514c100b60a38097005a02ec01d402d807e07b4016403b80764e3c02b8075007d00ee016803b089a11449c78057007e013404380e1092203aa01dc06b271e015c01f804d0082015401d806923460a1c053807501a2038a03ac28721cd00ee016938f00760ef42b8829b030e052c03a80bf025101ae016938f00ae00fc02680b500aa113c22981ed00d200ec1de828122e501a607d80bf01c1015601f938f005a015c183813902ce015422781ed024a03b41a280ab00fe03ac070845300f900fe05d803f271e00b402b808524d100fe9c78307072a1b4404b800d250e01a4839803e80d34e3c02b90e6807f046405a863302224e3c36c80691c2e384416083af018100b6047806b005a025c034803e805b02ec0168087012e01e2016c08f005a0222035c097005a023c044806b024a0552035c0bb011e022486b8087021a0e2c0af91030cda01ac0d5408f811e026c0484005816a001204dc0b5012e001600280668123023c05d8097098201a401a408f880205fa046c011016a04240b489d903062e6a045c08701fe06c40664081806e0e8c9e58170802b4f2c0408171002a4902043c31d011901d603a808714fa38c2043c4a9086101d66fa8e3f095638d2036c07500da3f841f6901280fb02fc07d4065948205f45c0404780ca011a03dd269089a00e203cd1030892124203bc45102e101be05d947c80db01d4805406584c20f8c1f58db680c712740aa4059a002408c1f28de6808b1744033403f807e022a021c5cd00cd00fe01f83e900b100fe6c683e71b2100f609284750071007600e90151fc60fc46e3401d803a0f8c1f58db8807305ac296810d00470c74021401d9bae0f947fa401980ae00e2006c109001a522400e800d023604643ed872300320414052401d801a046c916808f24d10036916867d003a19f4916800d0046022401e86330e9e021c0a48229027e0bc4028403d8cfa)) (q (ReplayFast.packedGroup 4 0xdc02f400780021c8c0a28039052900160008723027a02ec0008723000a009c002801b0022001c0bc8002800f001485c801b24d2007c0578179007500160008723012e04940868041002602d401f4003816a296a000d0b9000203b4002802d001e03fc1748007000203b4002802d001e03fc078817924d2000c52f4007816a001400080ff01da00b4077800e800b02d4002800101fe0a22002c00101da001c0c1800f04f205f4002812501fe03c402d8a4914be42e41bb90731406072450c8b3901e6283a003c001024a03fc07880ed000e1e245148ba10682171c04b8268800f03b45c04005800203b40038183001e09e40be852f01fe42e4072907306e6002c19a8009000a284c015804f03a20a9c1fc8a090d3a0b940ca400b800203fc0788a5e801305f436b83d90215001e00080f101da42e4005800f17020394839800906e6001c5d0400b81fe03b40128179001303fc0788a2b07b227da003c3d90b5e4fc45634005a17227ec0be8ad6800302ec000802d001e002c17480bb000200b40078179016a02ec000802d001e002c52d802914be42e49348003940602bc185803b0c7204e2000c0b50176002c85c80510002025c001813501ca00bc83980f7003a0a24032800514522864507818f009e1efc5308847023e0fd2002c0e5026a) (q (ReplayFast.packedGroup 1 0x5ba001c0010e46001400380970042043407f90b901e202ec12b914d02f249a400180af08a602b401d4007800e0024229844b006205c2004c0070046) (ReplayFast.packedGroup 0 0x3800500021c8c04b8021021a03c4001802d0496)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31470 : (runProg 6 (evenMask 217) (s31470,get4 s31470 0) p31470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,Z7768,(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z5111,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1850 104),Z5865,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2708 113),Z6958,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4119,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1232 84),Z5449,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2133,Z6292,Z2133,Z2133⟩,⟨(R u104 Z2882 104),Z7118,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u74 Z506 74),Z4538,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u84 Z1450 84),(R (R Z5578 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2277,Z6632,Z2277,Z2277⟩,⟨Z3205,Z7508,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z793 16),Z4955,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),(R (R Z5722 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2514 113),Z6811,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7649,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,Z7795,(R u65 Z31 65)⟩,⟨Z1133,Z5139,Z1133,Z1133⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5996,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2771,Z6987,Z2771,Z2771⟩⟩,⟨⟨Z291,Z4175,Z291,Z291⟩,⟨Z1311,Z5489,Z1311,Z1311⟩,⟨(R u74 Z2180 74),Z6412,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2956,Z7144,Z2956,Z2956⟩⟩,⟨⟨(R u79 Z545 79),Z4582,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u93 Z1490 93),Z5604,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3263 u111 111),Z7546,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u84 Z920 84),Z4979,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5750 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z6832,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3545,Z7684,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7841,(R u65 Z68 65)⟩,⟨Z1160,(R (R Z5162 u60 60) u124 124),Z1160,Z1160⟩,⟨(R u104 Z1965 104),Z6080,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2813 u39 39),Z7023,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4360 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1375,Z5516,Z1375,Z1375⟩,⟨Z2223,Z6484,Z2223,Z2223⟩,⟨Z3012,Z7323,Z3012,Z3012⟩⟩,⟨⟨Z575,(R (R Z4663 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1510 29),Z5645,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z6735,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3299,Z7588,Z3299,Z3299⟩⟩,⟨⟨(R u84 Z970 84),Z5019,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1763,Z5798,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3619,Z7713,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3887,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1198,(R (R Z5191 u60 60) u124 124),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6152,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2855,Z7083,Z2855,Z2855⟩⟩,⟨⟨(R u74 Z486 74),Z4474,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨Z2247,Z6544,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7377,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4714,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5678,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2456 u40 40),Z6772,(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3337,Z7626,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z5055 u60 60) u124 124),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1820,Z5843,Z1820,Z1820⟩,⟨Z2626,Z6880,Z2626,Z2626⟩,⟨Z3674,Z7739,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7779,(R u65 Z19 65)⟩,⟨Z1095,Z5118,Z1095,Z1095⟩,⟨Z1854,(R (R Z5869 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2734,Z6970,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),Z5460,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2158 u10 10),Z6364,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u104 Z2886 104),Z7124,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4544 u60 60) u124 124),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R Z1462 u124 124),Z5582,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2289 u124 124),Z6644,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3209,Z7512,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4963 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1647,(R (R Z5735 u60 60) u124 124),Z1647,Z1647⟩,⟨(R u113 Z2518 113),Z6818,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7820,(R u1 Z36 1)⟩,⟨Z1137,(R (R Z5145 u60 60) u124 124),Z1137,Z1137⟩,⟨(R Z1945 u40 40),Z6016,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2778,Z6996,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z4182,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u74 Z1341 74),Z5494,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2197,Z6432,Z2197,Z2197⟩,⟨(R Z2972 u60 60),Z7157,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u79 Z551 79),Z4602,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1497 93),Z5612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),Z6704,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3268,Z7551,Z3268,Z3268⟩⟩,⟨⟨(R u84 Z924 84),Z4996,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5758 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),Z6838,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,Z7688,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z7846,Z88⟩,⟨Z1170,(R (R Z5175 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6092,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2822,Z7030,Z2822,Z2822⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4408,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1389,Z5522,Z1389,Z1389⟩,⟨Z2230,Z6496,Z2230,Z2230⟩,⟨(R Z3023 u60 60),Z7336,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z585,(R (R Z4683 u60 60) u124 124),Z585,Z585⟩,⟨(R u93 Z1530 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6739,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3306,Z7594,Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1016 84),Z5027,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1787 u39 39),(R (R Z5804 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3637,Z7717,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4079,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z5426,Z1203,Z1203⟩,⟨(R u104 Z2067 104),Z6240,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z2866 u40 40),Z7094,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u74 Z492 74),Z4499,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1416,Z5552,Z1416,Z1416⟩,⟨Z2255,Z6557,Z2255,Z2255⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7394,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4726 u60 60) u124 124),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R (R Z5699 u60 60) u124 124),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6795,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3355,Z7633,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z1032 84),Z5093,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1827,Z5848,Z1827,Z1827⟩,⟨(R Z2651 u20 20),Z6891,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3708,Z7750,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,Z7784,(R u65 Z23 65)⟩,⟨Z1111,Z5127,Z1111,Z1111⟩,⟨Z1858,Z5956,Z1858,Z1858⟩,⟨Z2748,Z6977,Z2748,Z2748⟩⟩,⟨⟨Z247,Z4152,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5468,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u74 Z2171 74),Z6381,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2921 113),Z7131,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4556,Z522,Z522⟩,⟨(R u29 Z1474 29),Z5587,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2294 u124 124),Z6660,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3234,Z7521,Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),Z5742,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6823,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3505,Z7667,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7824,(R u1 Z42 1)⟩,⟨Z1144,Z5150,Z1144,Z1144⟩,⟨(R Z1950 u40 40),Z6028,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2783,Z7002,Z2783,Z2783⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z4328,(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R u74 Z1349 74),Z5501,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z6448,Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z7169,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,(R (R Z4611 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z6717,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3278,Z7567,Z3278,Z3278⟩⟩,⟨⟨Z936,Z5006,Z936,Z936⟩,⟨Z1735,(R (R Z5780 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6843,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3585,Z7693,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7851,(R u1 Z92 1)⟩,⟨Z1177,(R (R Z5180 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6116,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2841,Z7034,Z2841,Z2841⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4430,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1401,Z5528,Z1401,Z1401⟩,⟨(R Z2237 u111 111),Z6516,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3043,Z7351,Z3043,Z3043⟩⟩,⟨⟨Z599,(R (R Z4698 u60 60) u124 124),Z599,Z599⟩,⟨(R u93 Z1534 93),(R (R Z5660 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z6745,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3313 u124 124),Z7604,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z5045,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u103 Z1796 103),Z5810,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2604 113),Z6867,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3644,Z7729,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,⟨Z1210,Z5433,Z1210,Z1210⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6256,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨(R u104 Z2872 104),Z7107,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u74 Z498 74),Z4515,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5567,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2265 u60 60),Z6576,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3180,Z7494,Z3180,Z3180⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4907,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1592 93),Z5704,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z6801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z7640,Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1036 84),Z5098,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1834,(R (R Z5854 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2660,Z6923,Z2660,Z2660⟩,⟨Z3718,Z7754,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,Z7789,(R u65 Z27 65)⟩,⟨Z1119,(R (R Z5135 u60 60) u124 124),Z1119,Z1119⟩,⟨(R u104 Z1862 104),Z5980,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2756,Z6981,Z2756,Z2756⟩⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨(R u93 Z1292 93),Z5475,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u74 Z2175 74),Z6396,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u113 Z2934 113),Z7138,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z541,Z4576,Z541,Z541⟩,⟨(R u93 Z1485 93),Z5599,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),Z6676,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3244,Z7532,Z3244,Z3244⟩⟩,⟨⟨(R Z905 u20 20),Z4975,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R u49 Z2528 49),Z6827,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,Z7672,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z7829,(R u65 Z64 65)⟩,⟨Z1148,Z5158,Z1148,Z1148⟩,⟨(R u104 Z1961 104),Z6060,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2787,Z7016,Z2787,Z2787⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4352,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1362,Z5505,Z1362,Z1362⟩,⟨Z2215,Z6468,Z2215,Z2215⟩,⟨Z2997,Z7311,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z571 16),Z4619,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1506 29),Z5638,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z6724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3288,Z7577,Z3288,Z3288⟩⟩,⟨⟨(R Z960 u20 20),Z5010,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1759,Z5785,Z1759,Z1759⟩,⟨Z2575,Z6847,Z2575,Z2575⟩,⟨Z3596,Z7700,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1193,Z5185,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6132,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,Z7059,Z2847,Z2847⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4460 u60 60) u124 124),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1407,Z5535,Z1407,Z1407⟩,⟨Z2242,Z6532,Z2242,Z2242⟩,⟨(R Z3048 u124 124),Z7360,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u74 Z606 74),Z4707,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u29 Z1554 29),Z5668,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z6767,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z5051 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u103 Z1809 103),(R (R Z5815 u60 60) u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6875,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3653,Z7735,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4110 u60 60) u124 124),Z176,Z176⟩,⟨(R u8 Z1221 8),(R (R Z5440 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2116 109),Z6276,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2877,Z7113,Z2877,Z2877⟩⟩,⟨⟨(R u74 Z502 74),Z4528,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u84 Z1441 84),Z5571,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2270,Z6589,Z2270,Z2270⟩,⟨Z3195,Z7503,Z3195,Z3195⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4918 u60 60) u124 124),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1606,(R (R Z5714 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6806,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,Z7645,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1040 84),Z5105,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1846,(R (R Z5860 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u84 Z2670 84),Z6948,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3733,Z7761,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,Z7776,(R u1 Z5 1)⟩,⟨(R u93 Z1077 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1851 104),(R (R Z5866 u60 60) u124 124),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2713 113),Z6961,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4130,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1234 84),(R (R Z5451 u60 60) u124 124),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2136,Z6352,Z2136,Z2136⟩,⟨(R u104 Z2883 104),Z7119,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u74 Z507 74),Z4540,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1451,Z5579,Z1451,Z1451⟩,⟨Z2279,Z6636,Z2279,Z2279⟩,⟨Z3206,Z7509,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4956,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1628,Z5723,Z1628,Z1628⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7650,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,Z7796,(R u65 Z32 65)⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6004,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2774,Z6992,Z2774,Z2774⟩⟩,⟨⟨Z293,(R (R Z4178 u60 60) u124 124),Z293,Z293⟩,⟨Z1322,Z5490,Z1322,Z1322⟩,⟨(R u74 Z2182 74),Z6416,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2965,Z7152,Z2965,Z2965⟩⟩,⟨⟨Z547,Z4584,Z547,Z547⟩,⟨(R u93 Z1492 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),Z6692,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3264,Z7547,Z3264,Z3264⟩⟩,⟨⟨(R u84 Z921 84),Z4986,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5751 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z6834,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3546,Z7685,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3868,Z7843,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1161,Z5163,Z1161,Z1161⟩,⟨(R u104 Z1966 104),Z6084,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u103 Z2816 103),Z7027,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4374,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1380,Z5517,Z1380,Z1380⟩,⟨Z2224,Z6485,Z2224,Z2224⟩,⟨Z3017,Z7332,Z3017,Z3017⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4664 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1527 93),Z5646,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z6736,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3300,Z7590,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z971 84),Z5022,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1765,(R (R Z5799 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6853,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3620,Z7714,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1199,Z5192,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6160,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2858,Z7084,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z488 74),Z4475,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1412,Z5541,Z1412,Z1412⟩,⟨Z2249,Z6548,Z2249,Z2249⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7380,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z671,(R (R Z4722 u60 60) u124 124),Z671,Z671⟩,⟨(R u29 Z1568 29),Z5694,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u104 Z2472 104),Z6775,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3339,Z7629,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1029 84),Z5056,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1821,(R (R Z5844 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2628,Z6881,Z2628,Z2628⟩,⟨Z3675,Z7740,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7780,(R u65 Z20 65)⟩,⟨Z1102,Z5120,Z1102,Z1102⟩,⟨(R u104 Z1855 104),(R (R Z5870 u60 60) u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2742,Z6971,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1242,(R (R Z5461 u60 60) u124 124),Z1242,Z1242⟩,⟨(R Z2159 u10 10),Z6368,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2888,Z7127,Z2888,Z2888⟩⟩,⟨⟨(R u74 Z511 74),Z4547,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u29 Z1468 29),Z5583,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2291 u124 124),Z6648,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3211,Z7513,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4964,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,Z5738,Z1650,Z1650⟩,⟨(R u113 Z2519 113),Z6819,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,Z7655,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,Z7821,(R u1 Z38 1)⟩,⟨Z1140,Z5146,Z1140,Z1140⟩,⟨(R Z1946 u40 40),Z6017,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2780,Z6997,Z2780,Z2780⟩⟩,⟨⟨(R Z297 u72 72),Z4183,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u74 Z1343 74),(R (R Z5496 u60 60) u124 124),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2198,Z6436,Z2198,Z2198⟩,⟨Z2978,Z7164,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z555 79),Z4603,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5614 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2325 109),Z6708,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,Z7559,Z3272,Z3272⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4999 u60 60) u124 124),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1712,(R (R Z5771 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z6839,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,Z7690,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7847,(R u1 Z89 1)⟩,⟨Z1171,Z5176,Z1171,Z1171⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6093,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u103 Z2833 103),Z7031,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4411 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1394,Z5525,Z1394,Z1394⟩,⟨Z2231,Z6500,Z2231,Z2231⟩,⟨Z3037,Z7341,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4684 u60 60) u124 124),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u93 Z1531 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z6741,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3310,Z7596,Z3310,Z3310⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5039 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1788 u39 39),Z5807,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6864,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3639,Z7724,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1204 8),Z5427,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 Z2068 104),Z6244,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2867,Z7096,Z2867,Z2867⟩⟩,⟨⟨(R u74 Z495 74),Z4500,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1419,Z5553,Z1419,Z1419⟩,⟨Z2257,Z6560,Z2257,Z2257⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7395,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z4727 u60 60) u124 124),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),Z5700,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z6796,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7634,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1033 84),Z5095,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,(R (R Z5850 u60 60) u124 124),Z1828,Z1828⟩,⟨(R (R Z2652 u20 20) u60 60),Z6894,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3710,Z7751,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,Z7785,(R u65 Z24 65)⟩,⟨Z1113,Z5129,Z1113,Z1113⟩,⟨Z1859,Z5960,Z1859,Z1859⟩,⟨Z2749,Z6978,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z261 8),Z4154,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1281 93),Z5469,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u74 Z2172 74),Z6384,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2927 113),Z7132,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u15 15),Z4568,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u29 Z1477 29),Z5588,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z6664,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3235,Z7524,Z3235,Z3235⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4969,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),Z5743,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2524 49),Z6824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7668,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7825,(R u1 Z45 1)⟩,⟨Z1145,(R (R Z5154 u60 60) u124 124),Z1145,Z1145⟩,⟨(R u104 Z1951 104),Z6048,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2784,Z7003,Z2784,Z2784⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4334,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u74 Z1353 74),Z5502,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2210,Z6452,Z2210,Z2210⟩,⟨(R Z2994 u124 124),Z7171,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,(R (R Z4612 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1503 29),Z5623,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z6719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3279,Z7568,Z3279,Z3279⟩⟩,⟨⟨(R Z957 u20 20),Z5007,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1736,Z5781,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6844,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,Z7696,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,Z7852,(R u1 Z100 1)⟩,⟨Z1181,Z5181,Z1181,Z1181⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6120,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2842,Z7035,Z2842,Z2842⟩⟩,⟨⟨Z406,Z4451,Z406,Z406⟩,⟨Z1402,(R (R Z5529 u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2238 u111 111),Z6520,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3044,Z7353,Z3044,Z3044⟩⟩,⟨⟨Z600,(R (R Z4699 u60 60) u124 124),Z600,Z600⟩,⟨(R u93 Z1535 93),Z5661,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6746,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3314,Z7612,Z3314,Z3314⟩⟩,⟨⟨(R u84 Z1021 84),Z5047,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1799,(R (R Z5811 u60 60) u124 124),Z1799,Z1799⟩,⟨(R u113 Z2605 113),Z6868,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3647,Z7731,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4103,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1211 8),Z5434,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2874 104),Z7108,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u74 Z499 74),Z4518,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5568,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z6580,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3181,Z7500,Z3181,Z3181⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4911,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z5705 u60 60) u124 124),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2507 113),Z6802,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,Z7641,Z3393,Z3393⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R u84 Z2661 84),Z6925,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3719,Z7757,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,Z7790,(R u65 Z28 65)⟩,⟨Z1120,Z5136,Z1120,Z1120⟩,⟨(R u104 Z1863 104),Z5984,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2757,Z6982,Z2757,Z2757⟩⟩,⟨⟨Z282,Z4170,Z282,Z282⟩,⟨Z1304,Z5476,Z1304,Z1304⟩,⟨Z2176,Z6400,Z2176,Z2176⟩,⟨(R u113 Z2939 113),Z7139,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z542,(R (R Z4578 u60 60) u124 124),Z542,Z542⟩,⟨(R u93 Z1486 93),Z5601,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6677,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3258 u111 111),Z7533,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4976 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5747 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),Z6828,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,Z7679,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,Z7830,(R u65 Z65 65)⟩,⟨Z1154,Z5159,Z1154,Z1154⟩,⟨(R u104 Z1962 104),Z6064,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2796,Z7017,Z2796,Z2796⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4356,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1368,(R (R Z5506 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2217,Z6472,Z2217,Z2217⟩,⟨(R Z2998 u124 124),Z7313,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z572 16),Z4654,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1507 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z6726,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3292,Z7581,Z3292,Z3292⟩⟩,⟨⟨Z962,Z5011,Z962,Z962⟩,⟨Z1760,(R (R Z5786 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2576 49),Z6849,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,Z7703,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1195,(R (R Z5187 u60 60) u124 124),Z1195,Z1195⟩,⟨(R (R u103 Z2029 103) u111 111),Z6136,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2849,Z7061,Z2849,Z2849⟩⟩,⟨⟨(R u65 Z446 65),Z4467,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5537,Z1408,Z1408⟩,⟨Z2243,Z6536,Z2243,Z2243⟩,⟨(R Z3049 u124 124),Z7363,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u74 Z607 74),(R (R Z4710 u60 60) u124 124),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u29 Z1555 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z6768,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3325,Z7617,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1025 84),Z5052,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1810 103),Z5816,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),Z6876,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3656,Z7736,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4111 u60 60) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1223 u20 20),Z5441,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2121 109),Z6280,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2878 104),Z7115,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u74 Z503 74),Z4534,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u84 Z1444 84),Z5572,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2272,Z6592,Z2272,Z2272⟩,⟨Z3199,Z7505,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z790 16),Z4919,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),Z5716,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2511 113),Z6807,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7646,Z3455,Z3455⟩⟩,⟨⟨(R u84 Z1041 84),Z5106,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1847,(R (R Z5861 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u84 Z2673 84),Z6950,(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3735,Z7762,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3759,Z7777,(R u1 Z11 1)⟩,⟨(R u93 Z1082 93),Z5113,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,(R (R Z5867 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u113 Z2714 113),Z6964,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4131,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,Z5452,Z1236,Z1236⟩,⟨Z2150,Z6356,Z2150,Z2150⟩,⟨Z2884,Z7121,Z2884,Z2884⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4542 u60 60) u124 124),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u84 Z1453 84),Z5580,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2281,Z6640,Z2281,Z2281⟩,⟨Z3207,Z7510,Z3207,Z3207⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4961,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1641,Z5724,Z1641,Z1641⟩,⟨(R u113 Z2516 113),Z6815,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,Z7651,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z7818,(R u65 Z34 65)⟩,⟨Z1135,Z5143,Z1135,Z1135⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2775,Z6994,Z2775,Z2775⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4179 u60 60) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,(R (R Z5491 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2183,Z6424,Z2183,Z2183⟩,⟨(R Z2969 u60 60),Z7155,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z548,Z4588,Z548,Z548⟩,⟨(R u93 Z1493 93),Z5606,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),Z6696,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3266,Z7548,Z3266,Z3266⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4988 u60 60) u124 124),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5752,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),Z6835,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7686,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3873,Z7844,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1166,Z5172,Z1166,Z1166⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨(R u103 Z2819 103),Z7028,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u8 Z359 8),Z4378,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1383,(R (R Z5518 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2225,Z6488,Z2225,Z2225⟩,⟨Z3018,Z7333,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z583 16),Z4667,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1528 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z6737,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3304,Z7592,Z3304,Z3304⟩⟩,⟨⟨(R u84 Z972 84),Z5024,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1773,Z5800,Z1773,Z1773⟩,⟨(R u49 Z2588 49),Z6854,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,Z7715,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1200,Z5420,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6164,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2864 u40 40),Z7085,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u74 Z489 74),Z4476,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1413,Z5544,Z1413,Z1413⟩,⟨Z2251,Z6552,Z2251,Z2251⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7386,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4723 u60 60) u124 124),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u93 Z1580 93),Z5697,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2475 104),Z6793,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3351,Z7631,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1030 84),Z5088,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1822,Z5846,Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z6882,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3677,Z7748,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7781,(R u65 Z21 65)⟩,⟨Z1107,Z5122,Z1107,Z1107⟩,⟨(R u104 Z1856 104),Z5871,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2743,Z6973,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1245 84),Z5463,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2165,Z6376,Z2165,Z2165⟩,⟨Z2893,Z7128,Z2893,Z2893⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨(R u29 Z1470 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2292 u124 124),Z6652,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3216,Z7515,Z3216,Z3216⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4965,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z5739,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2521 113),Z6820,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,Z7658,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,Z7822,(R u1 Z39 1)⟩,⟨Z1142,Z5147,Z1142,Z1142⟩,⟨(R Z1947 u40 40),Z6020,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2781,Z6998,Z2781,Z2781⟩⟩,⟨⟨(R Z299 u72 72),Z4186,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u74 Z1347 74),Z5499,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨Z2979,Z7165,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z556 79),Z4606,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5620,Z1500,Z1500⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6709,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3273,Z7560,Z3273,Z3273⟩⟩,⟨⟨Z927,Z5002,Z927,Z927⟩,⟨Z1723,Z5775,Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6841,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,Z7691,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7848,(R u1 Z90 1)⟩,⟨Z1172,Z5177,Z1172,Z1172⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6096,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2835,Z7032,Z2835,Z2835⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z4412 u60 60) u124 124),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1395,Z5526,Z1395,Z1395⟩,⟨Z2235,Z6508,Z2235,Z2235⟩,⟨Z3038,Z7344,Z3038,Z3038⟩⟩,⟨⟨(R u74 Z594 74),Z4694,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u93 Z1532 93),Z5658,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z6743,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3311 u124 124),Z7598,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u84 Z1018 84),Z5040,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,(R (R Z5808 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6865,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3641,Z7725,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1205,(R (R Z5428 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u104 Z2070 104),Z6248,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2869 104),Z7097,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4503 u60 60) u124 124),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1425,Z5554,Z1425,Z1425⟩,⟨Z2260,Z6564,Z2260,Z2260⟩,⟨Z3158,Z7489,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4728 u60 60) u124 124),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 Z1590 93),Z5701,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2492 49),Z6797,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z7636,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1034 84),Z5096,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1832,(R (R Z5851 u60 60) u124 124),Z1832,Z1832⟩,⟨(R (R Z2653 u20 20) u60 60),Z6895,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3712,Z7752,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,Z7786,(R u65 Z25 65)⟩,⟨Z1114,Z5131,Z1114,Z1114⟩,⟨Z1860,Z5968,Z1860,Z1860⟩,⟨Z2750,Z6979,Z2750,Z2750⟩⟩,⟨⟨(R u8 Z262 8),Z4155,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1286 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,Z6388,Z2173,Z2173⟩,⟨(R u113 Z2928 113),Z7134,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,Z4573,Z536,Z536⟩,⟨(R u29 Z1483 29),Z5593,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),Z6668,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,Z7525,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4972,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z5744 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),Z6825,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3528,Z7670,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,Z7826,(R u65 Z62 65)⟩,⟨Z1146,Z5155,Z1146,Z1146⟩,⟨(R u104 Z1954 104),Z6052,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2785,Z7007,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z342 103),Z4336,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1355,(R (R Z5503 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2211,Z6456,Z2211,Z2211⟩,⟨(R Z2995 u124 124),Z7172,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z565,Z4614,Z565,Z565⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z6720,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3280,Z7571,Z3280,Z3280⟩⟩,⟨⟨(R Z958 u20 20),Z5008,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1737,(R (R Z5783 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6845,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,Z7698,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z5183,Z1184,Z1184⟩,⟨(R u103 Z2016 103),Z6124,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2844,Z7036,Z2844,Z2844⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4456,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1404,Z5532,Z1404,Z1404⟩,⟨(R Z2240 u111 111),Z6524,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3046 u124 124),Z7355,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z601,(R (R Z4700 u60 60) u124 124),Z601,Z601⟩,⟨(R u93 Z1536 93),Z5666,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6747,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3315 u124 124),Z7613,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z5048 u60 60) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1800,Z5813,Z1800,Z1800⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3649,Z7732,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4104,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u8 Z1215 8),Z5438,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2110 109),Z6268,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2875,Z7109,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z500 74),Z4520,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5569 u60 60) u124 124),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2268 u60 60),Z6584,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3182,Z7501,Z3182,Z3182⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4916,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1594 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z6803,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z7642,Z3427,Z3427⟩⟩,⟨⟨(R u84 Z1038 84),Z5103,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1840 u40 40),(R (R Z5857 u60 60) u124 124),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u84 Z2664 84),Z6930,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3725,Z7758,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3800,Z7793,(R u65 Z29 65)⟩,⟨Z1124,Z5137,Z1124,Z1124⟩,⟨Z1864,Z5988,Z1864,Z1864⟩,⟨Z2768,Z6983,Z2768,Z2768⟩⟩,⟨⟨Z283,Z4172,Z283,Z283⟩,⟨Z1307,(R (R Z5478 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u74 Z2177 74),Z6404,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2946,Z7140,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4579 u60 60) u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u93 Z1488 93),Z5602,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2308 45),Z6680,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3260 u111 111),Z7537,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z907 u20 20),Z4977,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z7680,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3857,Z7831,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1155,Z5160,Z1155,Z1155⟩,⟨(R u104 Z1963 104),Z6068,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2802,Z7018,Z2802,Z2802⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4358 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1369,(R (R Z5507 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2218,Z6476,Z2218,Z2218⟩,⟨Z2999,Z7318,Z2999,Z2999⟩⟩,⟨⟨Z573,Z4655,Z573,Z573⟩,⟨(R u29 Z1508 29),Z5643,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z6732,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3293,Z7583,Z3293,Z3293⟩⟩,⟨⟨(R u84 Z967 84),Z5012,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1761,(R (R Z5787 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6850,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3614,Z7704,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1196,Z5188,Z1196,Z1196⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6144,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2851,Z7066,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z447 65),Z4470,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5538,Z1409,Z1409⟩,⟨Z2244,Z6541,Z2244,Z2244⟩,⟨(R Z3050 u124 124),Z7364,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z611,(R (R Z4711 u60 60) u124 124),Z611,Z611⟩,⟨(R u29 Z1557 29),Z5675,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6769,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,Z7624,Z3333,Z3333⟩⟩,⟨⟨(R u84 Z1026 84),Z5053,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1815,(R (R Z5840 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6877,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3671,Z7737,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4112 u60 60) u124 124),Z182,Z182⟩,⟨(R u84 Z1228 84),Z5443,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2122 109),Z6284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2880 104),Z7116,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u74 Z504 74),Z4535,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1445,(R (R Z5574 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2273,Z6596,Z2273,Z2273⟩,⟨Z3200,Z7506,Z3200,Z3200⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4920,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1624,Z5718,Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z6808,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7647,Z3456,Z3456⟩⟩,⟨⟨(R u29 Z1044 29),Z5108,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,(R (R Z5863 u60 60) u124 124),Z1848,Z1848⟩,⟨(R Z2675 u124 124),Z6952,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3737,Z7765,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7778,(R u1 Z18 1)⟩,⟨Z1091,Z5116,Z1091,Z1091⟩,⟨Z1853,Z5868,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6965,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4134,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1238 84),Z5459,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2157,Z6360,Z2157,Z2157⟩,⟨(R u104 Z2885 104),Z7123,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4543 u60 60) u124 124),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u84 Z1456 84),(R (R Z5581 u60 60) u124 124),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2286,Z6641,Z2286,Z2286⟩,⟨Z3208,Z7511,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z796 16),Z4962,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1645,Z5734,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6817,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7653,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3821,Z7819,Z35⟩,⟨Z1136,Z5144,Z1136,Z1136⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨Z2777,Z6995,Z2777,Z2777⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4180 u60 60) u124 124),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1330 u10 10),Z5493,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,⟨(R Z2970 u60 60),Z7156,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4595,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1495 93),Z5607,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),Z6700,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3267,Z7550,Z3267,Z3267⟩⟩,⟨⟨(R u84 Z923 84),Z4991,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5755,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z6836,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,Z7687,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7845,(R u65 Z71 65)⟩,⟨Z1167,Z5174,Z1167,Z1167⟩,⟨Z1975,Z6089,Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z7029,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4402,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1386,Z5521,Z1386,Z1386⟩,⟨Z2229,Z6492,Z2229,Z2229⟩,⟨(R Z3021 u60 60),Z7334,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z584 16),Z4675,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1529 93),Z5648,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z6738,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3305,Z7593,Z3305,Z3305⟩⟩,⟨⟨Z988,(R (R Z5026 u60 60) u124 124),Z988,Z988⟩,⟨(R Z1786 u39 39),Z5801,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2589 49),Z6855,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3633,Z7716,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5424,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6168,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R Z2865 u40 40),Z7088,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨(R u74 Z491 74),Z4492,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1414,(R (R Z5548 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2253,Z6556,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7390,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4724 u60 60) u124 124),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u93 Z1581 93),Z5698,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2478 104),Z6794,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3352,Z7632,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1031 84),Z5090,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,(R (R Z5847 u60 60) u124 124),Z1826,Z1826⟩,⟨(R (R Z2650 u20 20) u60 60),Z6883,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3707,Z7749,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7782,(R u65 Z22 65)⟩,⟨Z1108,(R (R Z5124 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u104 Z1857 104),(R (R Z5872 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2745,Z6975,Z2745,Z2745⟩⟩,⟨⟨(R Z244 u77 77),Z4151,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1251 u72 72),Z5467,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u74 Z2166 74),Z6380,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u49 Z2895 49),Z7130,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z516,Z4551,Z516,Z516⟩,⟨(R u29 Z1473 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2293 u124 124),Z6656,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3233,Z7517,Z3233,Z3233⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,(R (R Z5740 u60 60) u124 124),Z1654,Z1654⟩,⟨Z2522,Z6822,Z2522,Z2522⟩,⟨Z3503,Z7659,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3827,Z7823,(R u1 Z41 1)⟩,⟨Z1143,Z5148,Z1143,Z1143⟩,⟨(R Z1948 u40 40),Z6024,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2782,Z6999,Z2782,Z2782⟩⟩,⟨⟨Z300,Z4187,Z300,Z300⟩,⟨Z1348,(R (R Z5500 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2203,Z6444,Z2203,Z2203⟩,⟨Z2990,Z7166,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4610 u60 60) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5621,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z6712,Z2329,Z2329⟩,⟨Z3274,Z7563,Z3274,Z3274⟩⟩,⟨⟨Z934,Z5003,Z934,Z934⟩,⟨Z1733,(R (R Z5776 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6842,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3582,Z7692,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7850,(R u1 Z91 1)⟩,⟨Z1173,Z5179,Z1173,Z1173⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6100,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2840,Z7033,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4427,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1396,Z5527,Z1396,Z1396⟩,⟨(R Z2236 u111 111),Z6512,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3042,Z7346,Z3042,Z3042⟩⟩,⟨⟨(R u74 Z595 74),Z4696,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u93 Z1533 93),Z5659,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z6744,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3312 u124 124),Z7599,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5044 u60 60) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1791 u39 39),Z5809,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6866,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3642,Z7726,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4087,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1209 8),Z5432,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u104 Z2073 104),Z6252,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2871,Z7106,Z2871,Z2871⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4504 u60 60) u124 124),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z5556 u60 60) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2264,Z6568,Z2264,Z2264⟩,⟨Z3169,Z7491,Z3169,Z3169⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4906,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z5702 u60 60) u124 124),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2505 49),Z6799,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1035 84),Z5097,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1833,Z5852,Z1833,Z1833⟩,⟨(R (R Z2654 u20 20) u60 60),Z6896,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3716,Z7753,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,Z7788,(R u65 Z26 65)⟩,⟨Z1116,Z5133,Z1116,Z1116⟩,⟨(R u104 Z1861 104),Z5976,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2754,Z6980,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z263 8),Z4163,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1287 93),Z5474,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,Z6392,Z2174,Z2174⟩,⟨(R u113 Z2933 113),Z7136,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z539 79),Z4574,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1484 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2301 45),Z6672,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3242,Z7530,Z3242,Z3242⟩⟩,⟨⟨Z883,Z4974,Z883,Z883⟩,⟨(R Z1658 u80 80),Z5745,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2526 49),Z6826,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3530,Z7671,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3850,Z7828,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1147,Z5156,Z1147,Z1147⟩,⟨Z1960,Z6056,Z1960,Z1960⟩,⟨Z2786,Z7008,Z2786,Z2786⟩⟩,⟨⟨(R u79 Z343 79),Z4344,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,Z5504,Z1360,Z1360⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,⟨(R Z2996 u124 124),Z7308,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4615,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1505 29),(R (R Z5635 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z6721,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3284,Z7576,Z3284,Z3284⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5009 u60 60) u124 124),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1756,Z5784,Z1756,Z1756⟩,⟨Z2574,Z6846,Z2574,Z2574⟩,⟨Z3594,Z7699,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1190,(R (R Z5184 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z6128,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2845,Z7058,Z2845,Z2845⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z4458 u60 60) u124 124),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1406,Z5533,Z1406,Z1406⟩,⟨(R Z2241 u111 111),Z6528,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3047 u124 124),Z7356,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u74 Z605 74),Z4703,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1553,Z5667,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6766,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3316 u124 124),Z7614,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u84 Z1023 84),Z5049,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u103 Z1808 103),(R (R Z5814 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6873,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3651,Z7734,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4107,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u8 Z1217 8),Z5439,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2115 109),Z6272,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u104 Z2876 104),Z7111,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u74 Z501 74),Z4527,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1440,Z5570,Z1440,Z1440⟩,⟨Z2269,Z6588,Z2269,Z2269⟩,⟨Z3183,Z7502,Z3183,Z3183⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4917,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5712,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2509 113),Z6805,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3451,Z7643,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z1039 84),Z5104,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u104 Z1845 104),Z5859,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2667 84),Z6947,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3729,Z7760,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,Z7794,(R u65 Z30 65)⟩,⟨Z1125,Z5138,Z1125,Z1125⟩,⟨Z1868,Z5992,Z1868,Z1868⟩,⟨Z2769,Z6985,Z2769,Z2769⟩⟩,⟨⟨Z290,Z4174,Z290,Z290⟩,⟨Z1309,Z5480,Z1309,Z1309⟩,⟨(R u74 Z2178 74),Z6408,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2952,Z7143,Z2952,Z2952⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4580 u60 60) u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6684,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u111 111),Z7538,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z908,Z4978,Z908,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5749,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z6830,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3540,Z7681,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7835,(R u65 Z67 65)⟩,⟨Z1158,Z5161,Z1158,Z1158⟩,⟨(R u104 Z1964 104),Z6076,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2810 u39 39),Z7020,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z4359 u60 60) u124 124),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1370,Z5508,Z1370,Z1370⟩,⟨Z2219,Z6480,Z2219,Z2219⟩,⟨Z3011,Z7320,Z3011,Z3011⟩⟩,⟨⟨Z574,(R (R Z4662 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1509 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6734,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3294,Z7587,Z3294,Z3294⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5018 u60 60) u124 124),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1762,Z5797,Z1762,Z1762⟩,⟨(R u49 Z2578 49),Z6851,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,Z7712,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1197,(R (R Z5190 u60 60) u124 124),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6148,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2853,Z7067,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z452 65),Z4472,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z5539 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2246,Z6543,Z2246,Z2246⟩,⟨Z3051,Z7367,Z3051,Z3051⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4712 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩,⟨Z3335,Z7625,Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z5054 u60 60) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6879,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z7738,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4115,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1229,Z5448,Z1229,Z1229⟩,⟨(R u109 Z2128 109),Z6288,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2881,Z7117,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z505 74),Z4536,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u84 Z1447 84),Z5577,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2275,Z6600,Z2275,Z2275⟩,⟨Z3202,Z7507,Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4952,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u16 Z1625 16),Z5720,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2513 113),Z6809,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7648,Z3488,Z3488⟩⟩,⟨⟨(R u93 Z1070 93),Z5110,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1849 104),Z5864,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2682 49),Z6954,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3739,Z7767,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31470 ok31470)
