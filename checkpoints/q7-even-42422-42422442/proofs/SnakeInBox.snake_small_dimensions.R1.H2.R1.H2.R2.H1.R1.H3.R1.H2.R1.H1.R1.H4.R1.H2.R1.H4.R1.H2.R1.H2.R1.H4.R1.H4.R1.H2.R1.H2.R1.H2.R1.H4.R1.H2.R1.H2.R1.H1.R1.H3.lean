import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s39781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1112522164304265398) (lf 6493992586751244533782) (lf 57349)) (node (lf 10330573028832560988180) (lf 918817891968114712) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 6715389545532692463640) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 13355835527) (lf 3277079) (lf 135255500439656) (lf 13355835527)) (node (lf 10846928735012479320070) (lf 94568939421740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1466523) (lf 7527055295275178770462) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 13154607172) (lf 778327) (lf 778327))) (node (node (lf 25839664226315) (lf 3260741) (lf 25839664226315) (lf 25839664226315)) (node (lf 59926672416781) (lf 963877535526600768) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412634141899923931268) (lf 123158725460064) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 78074452492296) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 900814493138124816) (lf 12953460911) (lf 12953460911)) (node (lf 114912724033677) (lf 918829987132964910) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 127552879132686) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1204359) (lf 16443613373) (lf 127554355527716) (lf 1204359)) (node (lf 972878684850651272) (lf 810734798842003486) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925142) (lf 7084360455804573614104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 891797947766325260) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 110511187370119) (lf 3522847) (lf 8560081973902582349860) (lf 110511187370119)) (node (lf 97318121824421) (lf 109964250431534) (lf 97318121824421) (lf 97318121824421)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1071946881670430756) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745239183) (lf 3391829) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488486564) (lf 963882476215304227) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502125765) (lf 7084360466799689891884) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 101164465455116) (lf 16040927463) (lf 16040927463))) (node (node (lf 98966248267922) (lf 92368640958480) (lf 98966248267922) (lf 98966248267922)) (node (lf 3691405331) (lf 7527082309176361648144) (lf 3691405331) (lf 3691405331)) (node (lf 14966907023) (lf 918844287226576948) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 7674593210272011567118) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 114361021104176) (lf 4630618117)) (node (lf 855771350710796430) (lf 963857187447791646) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288719529) (lf 918844285347528728) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905540248) (lf 936833944174329870) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379454317793767399558) (lf 3457325) (lf 8781695104366632828964) (lf 7379454317793767399558)) (node (lf 101716705222793) (lf 918833285130903604) (lf 101716705222793) (lf 101716705222793)) (node (lf 12819226783) (lf 810742502201393196) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 972874286937866288) (lf 843811) (lf 843811))) (node (node (lf 26939175837705) (lf 3375457) (lf 26939175837705) (lf 26939175837705)) (node (lf 91276186993368266130636814) (lf 6715299469142098378768) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013001) (lf 918844286689706028) (lf 119311039013001) (lf 119311039013001)) (node (lf 24160051302) (lf 8707601870102859120652) (lf 24160051302) (lf 24160051302))) (node (node (lf 87421443301523) (lf 918813493921603600) (lf 87421443301523) (lf 87421443301523)) (node (lf 64324987297813) (lf 109960827142160) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712333) (lf 1008916279908368438) (lf 1712333) (lf 1712333)) (node (lf 130857454665904) (lf 108861583835156) (lf 130857454665904) (lf 130857454665904)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 135253084520516) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 13087604820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7084382990303170461848) (lf 92369580621854) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1728667) (lf 1044920335634071572) (lf 1728667) (lf 1728667))) (node (node (lf 3020005381) (lf 3277113) (lf 3020005381) (lf 3020005381)) (node (lf 90068884478223274941366282) (lf 918841538581725238) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 565315) (lf 109963243749428) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114910844559497) (lf 3162479) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959233624260750) (lf 7895918111459421437968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 8264952088618760306734) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 972854493916626956) (lf 15906726059) (lf 15906726059))) (node (node (lf 7896026205551489900690) (lf 878296495538143256) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424759972) (lf 7526983234382605828120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 2007283) (lf 9076536755975767752724) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 155655) (lf 16577798361) (lf 7969732112650693017622) (lf 155655)) (node (lf 119307280507029) (lf 107212584943640) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104730989123407757334) (lf 774702704428941336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 1098963530357309448) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1122313) (lf 3424537) (lf 135255903092846) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 1008900880973791267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575925) (lf 6715425577628246376478) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 15570526312) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750407) (lf 3211591) (lf 25840603750407) (lf 25840603750407)) (node (lf 90673421238059478307651620) (lf 1008913531800387648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1468229559387742274) (lf 117659019165780) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15369543845) (lf 135249057988616) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704425491) (lf 3408255) (lf 5704425491) (lf 5704425491)) (node (lf 106114751766673) (lf 8264916043329066860560) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 1008901980485746734) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 9530507278) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 1335435) (lf 15839494332) (lf 135250937036836) (lf 1335435)) (node (lf 156134677839884) (lf 864780749256523806) (lf 156134677839884) (lf 156134677839884)) (node (lf 1515577) (lf 7896017195049270280216) (lf 1515577) (lf 1515577)) (node (lf 1549291054346977364) (lf 1071941932861472780) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 110510650499205) (lf 3260709) (lf 7231952429390097743908) (lf 110510650499205)) (node (lf 101716705222823) (lf 963877534318641198) (lf 101716705222823) (lf 101716705222823)) (node (lf 532543) (lf 7896071241543333707806) (lf 532543) (lf 532543)) (node (lf 123709890961617) (lf 792724804284579878) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911367) (lf 3408215) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488437388) (lf 1008918479804039244) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 7896017206044386557996) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 127552744914956) (lf 16577847527) (lf 16577847527))) (node (node (lf 1237015) (lf 878296495001272336) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 7084369458605781860368) (lf 12282388627) (lf 12282388627)) (node (lf 1071971074081079438) (lf 918833285667848244) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16040960177) (lf 792711608333107214) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 107764488110136) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 94569275613228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416639145) (lf 7896125281440327368728) (lf 12416639145) (lf 12416639145)) (node (lf 778323) (lf 1098963530759962638) (lf 778323) (lf 778323))) (node (node (lf 5033287691) (lf 3506479) (lf 936839990548758566) (lf 5033287691)) (node (lf 6789194545579406164104) (lf 107214463991860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288241712) (lf 94569274966060) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892581) (lf 1107982275759226928) (lf 1892581) (lf 1892581))) (node (node (lf 10035244958226898321416) (lf 3539297) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 97318524510351) (lf 684626313834856464) (lf 97318524510351) (lf 97318524510351)) (node (lf 7969930299079227113608) (lf 918828887621337132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908965) (lf 738667313292935180) (lf 1908965) (lf 1908965))) (node (node (lf 100615985504407) (lf 963849490866397200) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973740197) (lf 7896125277042280857616) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843409) (lf 963870381587464246) (lf 1843409) (lf 1843409)) (node (lf 7986896979) (lf 129752305074196) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1543626759) (lf 3162383) (lf 129755660517446) (lf 1543626759)) (node (lf 99517413531813) (lf 783720904101576748) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 6641602572536254922782) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 747682760361295894) (lf 6510321749) (lf 6510321749))) (node (node (lf 95117487743115) (lf 3473723) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745452171) (lf 963870386754863158) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 864791195288076342) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181))) (node (node (lf 936845489248256140) (lf 3285391) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622097) (lf 810740301567524880) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132727140421) (lf 819750795330633774) (lf 51132727140421) (lf 51132727140421)) (node (lf 59930162339885) (lf 6493920524759159963662) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1253401) (lf 810737553325326360) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 774711505085366296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1008923977697722454) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 9076770943156391444500) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 548883) (lf 16443449529) (lf 792716006379618326) (lf 548883)) (node (lf 101715094446217) (lf 1008889885857701912) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 6715398552731947221016) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 698139315498287116) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1188959098322862084) (lf 3473693) (lf 7231871364596804927524) (lf 1188959098322862084)) (node (lf 127005875314855) (lf 810743593928343587) (lf 127005875314855) (lf 127005875314855)) (node (lf 499765) (lf 810734799982854174) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 1269888) (lf 1826975) (lf 1826975))) (node (node (lf 9961448981879765196806) (lf 3342663) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577771) (lf 13423370324) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736550504384708614) (lf 6715398563727063498796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 6051198665889813790732) (lf 7047274567) (lf 7047274567))) (node (node (lf 3556941829) (lf 3539327) (lf 3556941829) (lf 3556941829)) (node (lf 12953460905) (lf 900815592649768976) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898132620) (lf 819754093865517108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960495) (lf 7231862345302922264590) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 7158066364012550996100) (lf 1720445434319323198) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 1279072875734794252) (lf 109962102816798) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 35737953542169) (lf 819738700702728216) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272279) (lf 698140415144149006) (lf 15101272279) (lf 15101272279))) (node (node (lf 92919001391241) (lf 3211559) (lf 9076626836764408348708) (lf 92919001391241)) (node (lf 128105521160359) (lf 819754099167117364) (lf 128105521160359) (lf 128105521160359)) (node (lf 4228243487) (lf 963880282023968798) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 972868789379727398) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 6420178585566483398790) (lf 3277145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 123151745450051) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147913) (lf 819749695819005996) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 135249326424076) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650343447) (lf 819744752043212816) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579237) (lf 7896026197850478526480) (lf 31339638579237) (lf 31339638579237)) (node (lf 1712209) (lf 1008905279020630068) (lf 1712209) (lf 1712209)) (node (lf 15906709713) (lf 7231799298206673846292) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 129754720993336) (lf 10000375941)) (node (lf 417827) (lf 100066833752118) (lf 417827) (lf 417827)) (node (lf 12953526453) (lf 8265105198911463276568) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 738675560972320788) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3375413) (lf 1071953476928258096) (lf 13624270987)) (node (lf 8560118009301034123400) (lf 1008905283517022260) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11806492703664571351088) (lf 819750800967778350) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1876131) (lf 972878684984377400) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015053) (lf 3211625) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 6346391609265000529936) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 1008900880974118956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908905) (lf 7305703363693911605260) (lf 1908905) (lf 1908905))) (node (node (lf 100615985488019) (lf 1008913528579162128) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 8265105194513416765456) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432137) (lf 109964048367680) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 9933160468) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764917767) (lf 3326223) (lf 13288603718) (lf 4764917767)) (node (lf 99517413499013) (lf 864785697394393132) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 7527046288075924013086) (lf 1564861) (lf 1564861)) (node (lf 761941) (lf 936833944711200790) (lf 761941) (lf 761941))) (node (node (lf 112711552835717) (lf 3375425) (lf 112711552835717) (lf 112711552835717)) (node (lf 1417261) (lf 109964048228416) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1008906383364194358) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 1044949473161969744) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381414416) (lf 918826692624613392) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 59928551661581) (lf 7527136368864564609070) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194458083372) (lf 90169483231246) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 31337759301641) (lf 819738699561877528) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 864783497632940056) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632852) (lf 698134917183275016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986798647) (lf 114359276273686) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204357) (lf 135256306548920) (lf 107763145932836) (lf 1204357)) (node (lf 972861642219094152) (lf 774708756708950046) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 783709903683698712) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 747682759690207244) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 84122371432583) (lf 3408159) (lf 747687706687225892) (lf 84122371432583)) (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581245) (lf 900819991635869726) (lf 1581245) (lf 1581245)) (node (lf 53332555800657) (lf 882795697320525860) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 87420906365063) (lf 3211601) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511117) (lf 123158725681248) (lf 103915728511117) (lf 103915728511117)) (node (lf 15503909063) (lf 783720898799976492) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 6051207673089068548108) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 878285499884830736) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8264925050528321617936) (lf 1466419) (lf 1466419)) (node (lf 14027382927) (lf 7527136372163099492404) (lf 14027382927) (lf 14027382927)) (node (lf 16040943791) (lf 9002749776382260445198) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483101701) (lf 211114890362944) (lf 129753513033766) (lf 2483101701)) (node (lf 1288081174635470870) (lf 918841536971112478) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 106115288719541) (lf 7527136356769936703512) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384921) (lf 792718756098211854) (lf 14564384921) (lf 14564384921))) (node (node (lf 6198790635083801870468) (lf 3326247) (lf 7969885242734605287460) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 878307492533633076) (lf 128104984289445) (lf 128104984289445)) (node (lf 12953575599) (lf 8265060166213724373022) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 1107976778201088038) (lf 876645) (lf 876645))) (node (node (lf 44531361898509) (lf 3473755) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049810447) (lf 756688309945827344) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668906181) (lf 7527136367765052981292) (lf 128107668906181) (lf 128107668906181)) (node (lf 197919140266084) (lf 7231862344203410636812) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 30238650327059) (lf 109962102702096) (lf 30238650327059) (lf 30238650327059)) (node (lf 33538930286629) (lf 864770298930003984) (lf 33538930286629) (lf 33538930286629)) (node (lf 184723389906960) (lf 864791189650931766) (lf 184723389906960) (lf 184723389906960)) (node (lf 130857723298000) (lf 91269397528596) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 13221666949) (lf 3227913) (lf 12349079608) (lf 13221666949)) (node (lf 1466531) (lf 13423149123) (lf 1466531) (lf 1466531)) (node (lf 106115288604825) (lf 819747501761806366) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827027) (lf 882790749048438804) (lf 1827027) (lf 1827027))) (node (node (lf 5167489035) (lf 3408183) (lf 5167489035) (lf 5167489035)) (node (lf 3020251147) (lf 864791188510081078) (lf 3020251147) (lf 3020251147)) (node (lf 106115624304824) (lf 95668786593838) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 972885282054144068) (lf 1892515) (lf 1892515))) (node (node (lf 114910844559503) (lf 3342697) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715651750) (lf 7084261372214724771856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 900818893197967406) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 9076590794773249785868) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 92369916723224) (lf 118208171532423) (lf 118208171532423)) (node (lf 103915996881045) (lf 6641539518842936737816) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 7896125303430559924288) (lf 14027399313) (lf 14027399313)) (node (lf 64329148440629) (lf 7305649324896429572116) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208302727) (lf 3490067) (lf 13959692368) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 109964250415148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 6641611579735509680158) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 11007123492) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401546) (lf 3547567) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926403964965) (lf 105564055699520) (lf 59926403964965) (lf 59926403964965)) (node (lf 11953940565910645915652) (lf 963875884648546368) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 1071975468972752984) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 3277175) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 6420241635954756255760) (lf 106114751783081) (lf 106114751783081)) (node (lf 100344827939107644646129676) (lf 918844286823923758) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726093) (lf 107761669537806) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 48929945329673) (lf 48929945329673)) (node (lf 30239992635415) (lf 963862689435271192) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254355) (lf 738675560167014408) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 134150485868566) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 16577896681) (lf 6789140491931134230550) (lf 90117)) (node (lf 10330573028832560971784) (lf 918841536568459288) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 93696104730989123407855654) (lf 7084324427007554584600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 936833943771676680) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 11208417415) (lf 3326231) (lf 15570305128) (lf 11208417415)) (node (lf 10847144912193109418018) (lf 94563637682220) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1400987) (lf 783713202218582046) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 13288824902) (lf 6376054815) (lf 6376054815))) (node (node (lf 25839664226311) (lf 3293509) (lf 25839664226311) (lf 25839664226311)) (node (lf 59927477723173) (lf 1008911876090232867) (lf 59927477723173) (lf 59927477723173)) (node (lf 1026930679425286276) (lf 112161461010508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 96766150443016) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 11879702673) (lf 7527046280379342618640) (lf 11879702673) (lf 11879702673)) (node (lf 130306155323533) (lf 7896125293534955274286) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 129751902421006) (lf 1941709) (lf 1941709)))) (node (node (node (lf 1335431) (lf 16376496348) (lf 129753378816036) (lf 1335431)) (node (lf 1302683) (lf 878300893987373086) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 900818891721572376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 936833944040112140) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 110512261111943) (lf 3178789) (lf 9002803831672416895012) (lf 110512261111943)) (node (lf 101716168335525) (lf 918829992434565166) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592311) (lf 900825489194090526) (lf 4362592311) (lf 4362592311)) (node (lf 12987084341976450695256) (lf 1098968479434702884) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 96217938911371) (lf 3424597) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707655931444491223180) (lf 963882483530252364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595147973) (lf 900818893063749676) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 108861046964236) (lf 16577798375) (lf 16577798375))) (node (node (lf 810731505810817156) (lf 107213659176976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 810727103401459728) (lf 12282405043) (lf 12282405043)) (node (lf 16040648847) (lf 109963243061300) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 747675612059320334) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483200005) (lf 3227907) (lf 129754184122416) (lf 2483200005)) (node (lf 999886538786652302) (lf 963877533244899358) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115288719513) (lf 109961364013080) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 972862741193359374) (lf 778333) (lf 778333))) (node (node (lf 7379454317793767399556) (lf 3506477) (lf 9076843009546522525732) (lf 7379454317793767399556)) (node (lf 128105521225897) (lf 98961684070435) (lf 128105521225897) (lf 128105521225897)) (node (lf 1581121) (lf 864785697729937452) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 1044931880975925296) (lf 942187) (lf 942187))) (node (node (lf 44531361882121) (lf 3408225) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169894) (lf 7084234350616960499728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107132035209) (lf 109962706190380) (lf 128107132035209) (lf 128107132035209)) (node (lf 24160051300) (lf 8781388846397831544844) (lf 24160051300) (lf 24160051300))) (node (node (lf 100615582834835) (lf 918841536031588368) (lf 100615582834835) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 963880281084444688) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 918834385179476022) (lf 14027432081) (lf 14027432081)) (node (lf 129757943038128) (lf 114359142055956) (lf 129757943038128) (lf 129757943038128)))) (node (node (node (lf 1543577607) (lf 3195149) (lf 13154385988) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 117659019796566) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 516157) (lf 963862689837924382) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1071941933398343700) (lf 1663131) (lf 1663131))) (node (node (lf 5167489029) (lf 3359035) (lf 5167489029) (lf 5167489029)) (node (lf 11745468587) (lf 100066497560630) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 918833291304992820) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 107762542444612) (lf 1876069) (lf 1876069))) (node (node (lf 792713258540826760) (lf 3211631) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1450033) (lf 8264852992934283558928) (lf 1450033) (lf 1450033)) (node (lf 44535388921925) (lf 7084369475098456277038) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 1062926486464200716) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7896026202252887867526) (lf 783709901133471768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759956) (lf 711652309645639704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 112163608494156) (lf 14430134419) (lf 14430134419)) (node (lf 16443662517) (lf 6789194534027151147028) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 286727) (lf 16577798329) (lf 8560027923010472411158) (lf 286727)) (node (lf 101715094462601) (lf 963853888912908312) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 7895981166252251250712) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 1107970729612066824) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 13745036271623) (lf 3375389) (lf 135256305746036) (lf 13745036271623)) (node (lf 100617059377319) (lf 1008900885470511148) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575917) (lf 7084360459103108497438) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 15838961772) (lf 15101321375) (lf 15101321375))) (node (node (lf 81604190059559036492267526) (lf 3227975) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 90673421238059478307651596) (lf 112163608428579) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1468220762288046086) (lf 123156577386580) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 1892455) (lf 9127854088) (lf 1892455) (lf 1892455))) (node (node (lf 3556974613) (lf 3441023) (lf 3556974613) (lf 3556974613)) (node (lf 12953460909) (lf 6641611572038928285712) (lf 12953460909) (lf 12953460909)) (node (lf 130306960629901) (lf 8265105211006091182126) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906676909) (lf 6125057700878335901710) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1597579) (lf 134156258083004) (lf 11006902308) (lf 1597579)) (node (lf 156136825323532) (lf 864777994370547742) (lf 156136825323532) (lf 156136825323532)) (node (lf 35737953558581) (lf 8264952076524132401176) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549287205854937112) (lf 1098963530625744908) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 92919001325701) (lf 3309861) (lf 7305739405685070168100) (lf 92919001325701)) (node (lf 97318121824393) (lf 1008901984982138926) (lf 97318121824393) (lf 97318121824393)) (node (lf 4228309039) (lf 8265006123018195828766) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 882796796832153638) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10671480967) (lf 3424599) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 117653516222531) (lf 1433647) (lf 1433647)) (node (lf 114912455614601) (lf 8264952087519248678956) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047))) (node (node (lf 17044108140563) (lf 783715955024183312) (lf 17044108140563) (lf 17044108140563)) (node (lf 16308953267) (lf 900819990696345616) (lf 16308953267) (lf 16308953267)) (node (lf 1071978771065159822) (lf 7896125296833490157620) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040927441) (lf 972855593428254734) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 108863999754296) (lf 10000343173)) (node (lf 303139) (lf 107213927809068) (lf 303139) (lf 303139)) (node (lf 12416639129) (lf 8265060162915189489688) (lf 12416639129) (lf 12416639129)) (node (lf 778315) (lf 1107970730014720014) (lf 778315) (lf 778315))) (node (node (lf 5033517067) (lf 3178801) (lf 972868787567788070) (lf 5033517067)) (node (lf 8560118009301034123428) (lf 963869282075697204) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11806492703664705601592) (lf 963864889532268588) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 882806692436803640) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750796) (lf 3162467) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015240155303) (lf 7895891089861657165840) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 7896125292435443646508) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241449) (lf 6494001588452941152268) (lf 15638241449) (lf 15638241449))) (node (node (lf 118208171548823) (lf 1008885487810928656) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702591025331) (lf 8265060158517142978576) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206673) (lf 1008906378532257846) (lf 15101206673) (lf 15101206673)) (node (lf 13651122103080490516530) (lf 130851816718356) (lf 13651122103080490516530) (lf 13651122103080490516530)))) (node (node (node (lf 2617368583) (lf 3211535) (lf 130855172161606) (lf 2617368583)) (node (lf 95119098552453) (lf 878297596391964716) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 6715389548831227346974) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 792718756635082774) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3506491) (lf 112709673787531) (lf 112709673787531)) (node (lf 15772016811) (lf 963877534855512118) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 109963377967158) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1071965573368102982) (lf 7047258149) (lf 7047258149))) (node (node (lf 936845489248256136) (lf 3309935) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416605713) (lf 819747500822282256) (lf 35737416605713) (lf 35737416605713)) (node (lf 59928820162629) (lf 7896026214343152943150) (lf 59928820162629) (lf 59928820162629)) (node (lf 1639370194860933196) (lf 82472901722126) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13745439023113) (lf 810731500307120152) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 783718704340123672) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 963882476215369804) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 972858891963138068) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15638143161) (lf 91270471270436) (lf 77978150488493595035746308)) (node (lf 119307280490633) (lf 1008913529116033048) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802102669479) (lf 7084333434206809341976) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 698140415009931276) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1188963496369373188) (lf 3490077) (lf 7305658340891777351716) (lf 1188963496369373188)) (node (lf 100617059360903) (lf 810743601377476654) (lf 100617059360903) (lf 100617059360903)) (node (lf 499757) (lf 7896017198347805163550) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 747687708499165220) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511141) (lf 117661166649411) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430052551) (lf 7084333445201925619756) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 6493920523659648335884) (lf 7047274535) (lf 7047274535))) (node (node (lf 5704425477) (lf 3178881) (lf 5704425477) (lf 5704425477)) (node (lf 11879653521) (lf 7527055287578597376016) (lf 11879653521) (lf 11879653521)) (node (lf 8707854107422429315212) (lf 7896026217641687826484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 7305649321597894688782) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1089541) (lf 1720445433782452286) (lf 114360350015526) (lf 1089541)) (node (lf 1302559) (lf 109961766527006) (lf 1302559) (lf 1302559)) (node (lf 1405154423445291032) (lf 7896026202248525037592) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622509721) (lf 10403037198) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187435657) (lf 3227943) (lf 7305793448880598712356) (lf 110511187435657)) (node (lf 128104447402121) (lf 878301994975412276) (lf 128104447402121) (lf 128104447402121)) (node (lf 516143) (lf 1008916278297755678) (lf 516143) (lf 516143)) (node (lf 123709958062288) (lf 1044926383417786406) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1187857) (lf 3359067) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 123158389325908) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311039013061) (lf 7896026213243641315372) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 9396289548) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836387863) (lf 819734301515366416) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638579221) (lf 8264961079325340647440) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 8265105214304626065460) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709681) (lf 7674521155976508391444) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 130854232637496) (lf 11074117765)) (node (lf 1351843) (lf 105564391891008) (lf 1351843) (lf 1351843)) (node (lf 101716973658265) (lf 774711505488019486) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 1062968267906056280) (lf 7453250302387237781643)) (node (lf 8560118009301034107016) (lf 1008905279020490804) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691389105) (lf 864786797241565230) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1071957876786708536) (lf 1925351) (lf 1925351))) (node (node (lf 114908697059469) (lf 3228009) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 6420178585559972954128) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 7674638245168773726220) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171532435) (lf 734173610880778264) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973625493) (lf 756691609017630744) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 963880284305670208) (lf 15101206733) (lf 15101206733)) (node (lf 16577880243) (lf 6125057704176870785044) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4765048839) (lf 3375377) (lf 127557308317776) (lf 4765048839)) (node (lf 125906229502117) (lf 864785690951942188) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 774706002963824670) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 1044920335768289302) (lf 761933) (lf 761933))) (node (node (lf 774698310208405636) (lf 3408193) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131685) (lf 109964250579008) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940565911115702338) (lf 109964049055808) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564549) (lf 1071971070926241872) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422740499) (lf 3195253) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 92368641097744) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827939109294114947140) (lf 864786791604420654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941739) (lf 91268994875406) (lf 1941739) (lf 1941739))) (node (node (lf 48929945346057) (lf 878301993096364056) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772698647) (lf 109962438311960) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726246480931749908) (lf 698136016694919176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 118757322850326) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335429) (lf 1108019664322756792) (lf 108862657576996) (lf 1335429)) (node (lf 972878684850667668) (lf 774706001822973982) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968320663) (lf 7895990173451506008088) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 792718755963994124) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 92918464454791) (lf 3440927) (lf 7231916400593078714404) (lf 92918464454791)) (node (lf 8486285992611741450374) (lf 864786790463569966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12685058221) (lf 7527091324072197799966) (lf 12685058221) (lf 12685058221)) (node (lf 70925010313297) (lf 891802896575283236) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 9731956871) (lf 3244369) (lf 9731956871) (lf 9731956871)) (node (lf 130304007577741) (lf 112161125466188) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430036103) (lf 7895990184446622285868) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 90169349013516) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190661) (lf 711647910458277904) (lf 99516071190661) (lf 99516071190661)) (node (lf 3691421747) (lf 6715425569931664982032) (lf 3691421747) (lf 3691421747)) (node (lf 16040730767) (lf 864790090139303988) (lf 16040730767) (lf 16040730767)) (node (lf 1958119) (lf 9076536752677232869390) (lf 1958119) (lf 1958119)))) (node (node (node (lf 4630585349) (lf 3162371) (lf 135251071254566) (lf 4630585349)) (node (lf 1288081174635470862) (lf 86867056287774) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 101717107974313) (lf 864774696976515096) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 828747553117241358) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3195179) (lf 8560181053094384680996) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 109963243708468) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575583) (lf 963857187447930910) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 882802294390292528) (lf 942181) (lf 942181))) (node (node (lf 26939175854089) (lf 3490139) (lf 26939175854089) (lf 26939175854089)) (node (lf 34637770711055) (lf 6346364587667236257808) (lf 34637770711055) (lf 34637770711055)) (node (lf 119310502109321) (lf 864785692092792876) (lf 119310502109321) (lf 119310502109321)) (node (lf 197919140266084) (lf 7305649320498383061004) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 47832447049751) (lf 109964250185744) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339638464533) (lf 7896071233846752313360) (lf 31339638464533) (lf 31339638464533)) (node (lf 184724396580880) (lf 7896071254737473241142) (lf 184724396580880) (lf 184724396580880)) (node (lf 130857723297968) (lf 96766955749396) (lf 130857723297968) (lf 130857723297968)))) (node (node (node (lf 13221798021) (lf 3260681) (lf 114362363281476) (lf 13221798021)) (node (lf 1351717) (lf 13423370408) (lf 1351717) (lf 1351717)) (node (lf 12953526441) (lf 864783498035593246) (lf 12953526441) (lf 12953526441)) (node (lf 1827019) (lf 891797948303196180) (lf 1827019) (lf 1827019))) (node (node (lf 3020038157) (lf 3424567) (lf 3020038157) (lf 3020038157)) (node (lf 7181017131) (lf 109963377926198) (lf 7181017131) (lf 7181017131)) (node (lf 106115624304816) (lf 963865989043896366) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 1044942876092203076) (lf 1925315) (lf 1925315))) (node (node (lf 97316510998665) (lf 3195245) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781442908838841073806) (lf 900806796556615696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 7527082325669036064814) (lf 1925323) (lf 1925323)) (node (lf 7449960523) (lf 828739305840508940) (lf 7449960523) (lf 7449960523))) (node (node (lf 118209782210711) (lf 107213659242520) (lf 118209782210711) (lf 118209782210711)) (node (lf 134702859460757) (lf 6715326495137909162008) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101206673) (lf 8265060184905422045248) (lf 15101206673) (lf 15101206673)) (node (lf 64328208916533) (lf 7969732111551181389844) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 13355786375) (lf 3277077) (lf 127557845188696) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 6715398556030482104350) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135))) (node (node (lf 918828891447050372) (lf 3178821) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350181) (lf 105558753960000) (lf 33538393350181) (lf 33538393350181)) (node (lf 125907840344261) (lf 1008911880922333248) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1071984265065775208) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3342711) (lf 14161191059) (lf 14161191059)) (node (lf 97318524493969) (lf 6641602564839673528336) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886871749) (lf 109962840408110) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 108861181181966) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 48932092846101) (lf 109962102767640) (lf 48932092846101) (lf 48932092846101)) (node (lf 65424633258023) (lf 1008898685709058072) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 747682759421771784) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781975) (lf 135249997512726) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155653) (lf 16577896665) (lf 7231862349700968775702) (lf 155653)) (node (lf 84122774184073) (lf 89620398899224) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855638) (lf 900814493674995736) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1044920334828765192) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 13355901063) (lf 3375385) (lf 135255768875116) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 107213927120940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 855787295240175770) (lf 7895990176750040891422) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778271) (lf 13959913552) (lf 778271) (lf 778271))) (node (node (lf 25840603766799) (lf 3342661) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403915789) (lf 1008911880586788928) (lf 59926403915789) (lf 59926403915789)) (node (lf 1026932878448541828) (lf 963882481718313036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677893651) (lf 3359103) (lf 1677893651) (lf 1677893651)) (node (lf 106114751766697) (lf 774698306382430224) (lf 106114751766697) (lf 106114751766697)) (node (lf 130306960629957) (lf 8265060175009817395246) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941677) (lf 130851414065166) (lf 1941677) (lf 1941677)))) (node (node (node (lf 1597575) (lf 16376496316) (lf 130852890460196) (lf 1597575)) (node (lf 1269907) (lf 819741998096760862) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 7527082313574408159256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 972862741059141644) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 84122371432581) (lf 3195173) (lf 9076590807967389319204) (lf 84122371432581)) (node (lf 92919941079177) (lf 918841538044854318) (lf 92919941079177) (lf 92919941079177)) (node (lf 4362592303) (lf 7527136360068471586846) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695248) (lf 1107975678689460260) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10671480971) (lf 3539285) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 1008918477656555596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 110514274869385) (lf 7527082324569524437036) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 114358605185036) (lf 15638257863) (lf 15638257863))) (node (node (lf 98966046916740) (lf 774708755769425936) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170899) (lf 7896017190651223769104) (lf 12148170899) (lf 12148170899)) (node (lf 1071978771065159878) (lf 963880283500363828) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040960233) (lf 9002803819577788989454) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 4630683653) (lf 3260675) (lf 135251742343216) (lf 4630683653)) (node (lf 999903581552459926) (lf 1008895937332641822) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526455) (lf 963880281621315608) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 1044920335231418382) (lf 761939) (lf 761939))) (node (node (lf 1138699) (lf 3359023) (lf 1044925282094219300) (lf 1138699)) (node (lf 128104984289417) (lf 98966985932852) (lf 128104984289417) (lf 128104984289417)) (node (lf 70922862534705) (lf 109962706878508) (lf 70922862534705) (lf 70922862534705)) (node (lf 942147) (lf 1071953478740197424) (lf 942147) (lf 942147))) (node (node (lf 44533509398541) (lf 3490145) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122169870) (lf 900803498021683216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906121) (lf 963880282963492908) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908967) (lf 9002749775282748817420) (lf 1908967) (lf 1908967))) (node (node (lf 118207768879251) (lf 79170474893328) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337364) (lf 1008916277358231568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712329) (lf 7896125297933001785398) (lf 1712329) (lf 1712329)) (node (lf 7986913395) (lf 118757188632596) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 114362497499206) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 123156577935456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 499763) (lf 1008898686111711262) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 10403102742) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5167751181) (lf 3391803) (lf 5167751181) (lf 5167751181)) (node (lf 11611234443) (lf 100061195821110) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 98967321477172) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 936857584546742342) (lf 7315726437) (lf 7315726437))) (node (node (lf 936828446616682632) (lf 3244399) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622125) (lf 774711504548495376) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928820162635) (lf 900819992709611566) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941613) (lf 81373390077966) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900678) (lf 783715955561054232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002839869819446395028) (lf 7895918115857467949080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369477) (lf 1008918480139583564) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662517) (lf 7305793440084505690132) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 548871) (lf 16443580633) (lf 8781388851895389683734) (lf 548871)) (node (lf 119307280507017) (lf 963877532842246168) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957911) (lf 8264916047727113371672) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 85221279006728) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9739988966106397196292) (lf 3391773) (lf 16509829238) (lf 9739988966106397196292)) (node (lf 96218610196615) (lf 1008900880973979692) (lf 96218610196615) (lf 96218610196615)) (node (lf 532541) (lf 900818892124225566) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 15973179502) (lf 1827031) (lf 1827031))) (node (node (lf 9961376916589078724614) (lf 3260743) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 90673421238057828838834188) (lf 112163609403468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1468229558381068294) (lf 1008923975550238806) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449944167) (lf 78074720927756) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3473791) (lf 5704458261) (lf 5704458261)) (node (lf 11879686289) (lf 6715398548333900709904) (lf 11879686289) (lf 11879686289)) (node (lf 8707854109071898132676) (lf 900819993112264756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 6493992582353198022670) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1335443) (lf 8658018415) (lf 101166210285606) (lf 1335443)) (node (lf 156136825651220) (lf 878307491057238046) (lf 156136825651220) (lf 156136825651220)) (node (lf 31339772813337) (lf 7084369463003828371480) (lf 31339772813337) (lf 31339772813337)) (node (lf 1549291054346977304) (lf 1107970729880502284) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 110511187370117) (lf 3326245) (lf 7969822192339821985828) (lf 110511187370117)) (node (lf 128104984289447) (lf 1008901980485607470) (lf 128104984289447) (lf 128104984289447)) (node (lf 4228309023) (lf 918844285750181918) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 891803996086911014) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11745222791) (lf 3490135) (lf 11745222791) (lf 11745222791)) (node (lf 26941189349415) (lf 117660831105108) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906183) (lf 7084369473998944649260) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 130851279847436) (lf 16040911015) (lf 16040911015))) (node (node (lf 30238247673875) (lf 878297594512916496) (lf 30238247673875) (lf 30238247673875)) (node (lf 8929043885775664726162) (lf 7527091316375616405520) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065127054) (lf 8265060178308352278580) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040927409) (lf 82473304375316) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 114361557975096) (lf 11074084997)) (node (lf 319523) (lf 95668787241006) (lf 319523) (lf 319523)) (node (lf 106115288703145) (lf 963853888913047576) (lf 106115288703145) (lf 106115288703145)) (node (lf 680011) (lf 698140415546802196) (lf 680011) (lf 680011))) (node (node (lf 9597722763) (lf 3211569) (lf 936845488106897456) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 963877534721294388) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11806492703664705601584) (lf 1008900885806055468) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990885) (lf 891813891691561016) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605734408) (lf 3309923) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318524477583) (lf 8264825971336519286800) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 8265060173910305767468) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 6789194529629104635916) (lf 15638241481) (lf 15638241481))) (node (node (lf 118207768879239) (lf 1008895936393117712) (lf 118207768879239) (lf 118207768879239)) (node (lf 99517816152213) (lf 963849490866536464) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712273) (lf 8265105215404137693238) (lf 1712273) (lf 1712273)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764852231) (lf 3244303) (lf 134153707094086) (lf 4764852231)) (node (lf 125905692598437) (lf 810742501865848876) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 7084324430306089467934) (lf 417835) (lf 417835)) (node (lf 794717) (lf 882790749182656534) (lf 794717) (lf 794717))) (node (node (lf 95117487743109) (lf 3522875) (lf 95117487743109) (lf 95117487743109)) (node (lf 15771984011) (lf 1008906383028650038) (lf 15771984011) (lf 15771984011)) (node (lf 1663171) (lf 918834390816620598) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1098987171132375110) (lf 7852630117) (lf 7852630117))) (node (node (lf 936845489248239752) (lf 3342703) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1369121227842879504) (lf 864783497096069136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 6051207674188580175886) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 31337759301653) (lf 878300893584719896) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772796967) (lf 810740302104395800) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 1008918473160163404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547829) (lf 90170020102166) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 135256306680024) (lf 96768029491236) (lf 1106053)) (node (lf 119309428007049) (lf 92369916772382) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802102669463) (lf 900815593186639896) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 10403020812) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 1188963496839159814) (lf 3522845) (lf 7969741127546529169444) (lf 1188963496839159814)) (node (lf 127005875364007) (lf 819750800632234030) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559221) (lf 8264952079822667284510) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018385) (lf 792723704772952100) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 96216999387275) (lf 3457357) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318390243469) (lf 117661167542358) (lf 97318390243469) (lf 97318390243469)) (node (lf 15503794375) (lf 900815594528817196) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 6789068428839538032652) (lf 7986864231) (lf 7986864231))) (node (node (lf 5704687637) (lf 684626310546522128) (lf 5704687637) (lf 5704687637)) (node (lf 12953460881) (lf 783705505637187600) (lf 12953460881) (lf 12953460881)) (node (lf 14027415695) (lf 8264961099116549947444) (lf 14027415695) (lf 14027415695)) (node (lf 1648378493627318318) (lf 7969732108252646506510) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 872488965) (lf 1720439936224313406) (lf 118758396592166) (lf 872488965)) (node (lf 1288063580368977934) (lf 109964250300446) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1405158271937331224) (lf 8264961083723387158552) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 14564384969) (lf 738675560569667598) (lf 14564384969) (lf 14564384969))) (node (node (lf 110512261177481) (lf 3260711) (lf 7969876235535350530084) (lf 110512261177481)) (node (lf 101716705222821) (lf 864790095440904244) (lf 101716705222821) (lf 101716705222821)) (node (lf 516127) (lf 918821191039942686) (lf 516127) (lf 516127)) (node (lf 123709823844560) (lf 1071947981182058534) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9346855575561) (lf 3391835) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 1008923970718318659) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 8264961094718503436332) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 6125057699778824273932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238247673863) (lf 864780748316999696) (lf 30238247673863) (lf 30238247673863)) (node (lf 29140480991253) (lf 900825488254566416) (lf 29140480991253) (lf 29140480991253)) (node (lf 184724396580940) (lf 900825490804703286) (lf 184724396580940) (lf 184724396580940)) (node (lf 15906513073) (lf 9076473705580984451092) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 134152767569976) (lf 13221601413)) (node (lf 1368227) (lf 107215269986368) (lf 1368227) (lf 1368227)) (node (lf 12416622761) (lf 783718704742776862) (lf 12416622761) (lf 12416622761)) (node (lf 1810635) (lf 792718756500865044) (lf 1810635) (lf 1810635))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1008913530995081268) (lf 1400875) (lf 1400875)) (node (lf 869299194305118384) (lf 109962841096238) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 891820488761327684) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3260777) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384938639) (lf 6641539514444890226704) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 6715425586424339398702) (lf 5167996939) (lf 5167996939)) (node (lf 15638012073) (lf 8560081960708442816524) (lf 15638012073) (lf 15638012073))) (node (node (lf 118209782145171) (lf 711652308504789016) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025317) (lf 6346391613663047041048) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432081) (lf 1008916280579457088) (lf 14027432081) (lf 14027432081)) (node (lf 1108019665060905138) (lf 6493992585651732906004) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 9597689991) (lf 3408145) (lf 130855843250256) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1071941933532561430) (lf 1843421) (lf 1843421))) (node (node (lf 918813498284261508) (lf 3506497) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131661) (lf 918839888039215168) (lf 26941055131661) (lf 26941055131661)) (node (lf 11953868503918561476612) (lf 918839888374759488) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564517) (lf 1107999867945271376) (lf 7852564517) (lf 7852564517))) (node (node (lf 10109185075051545919507) (lf 3277173) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 97318524526737) (lf 963862688898400272) (lf 97318524526737) (lf 97318524526737)) (node (lf 100344237589254090412032012) (lf 7896071250339426730030) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726093) (lf 96766553096206) (lf 15906726093) (lf 15906726093))) (node (node (lf 48932092846103) (lf 864780748853870616) (lf 48932092846103) (lf 48932092846103)) (node (lf 65424767508519) (lf 918826693161484312) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 698139315229851656) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 127553416003606) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 135255501242552) (lf 114360215797796) (lf 1597573)) (node (lf 7969822186296669536392) (lf 878297595452440606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7010591510958326464662) (lf 8264925054926368129048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 828747552983023628) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110510650499207) (lf 3473695) (lf 7305703376888051138596) (lf 110510650499207)) (node (lf 8486322021408760414342) (lf 878307492130979886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1548469) (lf 819741999237611550) (lf 1548469) (lf 1548469)) (node (lf 70925010280529) (lf 972867689868099620) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 112155823800387) (lf 130303739076749) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 8264925065921484406828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631))) (node (node (lf 810731505810817156) (lf 878288798419763216) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 7084360451406527102992) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 7896071253637961613364) (lf 13624729743) (lf 13624729743)) (node (lf 16040911023) (lf 738668412804562958) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 11141120038) (lf 1409392645)) (node (lf 10551960982613777367054) (lf 107212987596830) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 101717107974297) (lf 7896071238244798824472) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272217) (lf 882790748645785614) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454313395251101828) (lf 3375405) (lf 8560262117887677497380) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 918833285130780707) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819292335) (lf 8265105202209998159902) (lf 12819292335) (lf 12819292335)) (node (lf 827427) (lf 891809493645049904) (lf 827427) (lf 827427))) (node (node (lf 44531361898505) (lf 3539291) (lf 44531361898505) (lf 44531361898505)) (node (lf 61027123585063) (lf 6420151563962208682000) (lf 61027123585063) (lf 61027123585063)) (node (lf 128106595131529) (lf 7896071249239915102252) (lf 128106595131529) (lf 128106595131529)) (node (lf 197919140266084) (lf 7969732107153134878732) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 84022336846697872777953286) (lf 918813493921341456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 64325255864357) (lf 8265006115321614434320) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027432137) (lf 8265006136212335362102) (lf 14027432137) (lf 14027432137)) (node (lf 1071986469257216176) (lf 101165002326036) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 127556503011396) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 112161461657676) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953526425) (lf 109962438361118) (lf 12953526425) (lf 12953526425)) (node (lf 1826971) (lf 936833944576983060) (lf 1826971) (lf 1826971))) (node (node (lf 5167521805) (lf 3178809) (lf 5167521805) (lf 5167521805)) (node (lf 3154468875) (lf 109964250497078) (lf 3154468875) (lf 3154468875)) (node (lf 106115624272048) (lf 1008901985317683246) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 1071964473856475204) (lf 1990851) (lf 1990851))) (node (node (lf 114908697043081) (lf 3244397) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651726) (lf 7526983229984559317008) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 810743596075876398) (lf 1663115) (lf 1663115)) (node (lf 7449960491) (lf 7969930265536739541004) (lf 7449960491) (lf 7449960491))) (node (node (lf 6715326495144419672198) (lf 774708756306296856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702322458773) (lf 7084261376612771282968) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 963875879145603136) (lf 1728595) (lf 1728595)) (node (lf 1675403390463148084) (lf 8560027921910960783380) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 10134610055) (lf 3162391) (lf 135254426697816) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 918828887084392492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 7084333437505344225310) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 11812429872) (lf 794719) (lf 794719))) (node (node (lf 918828891648401540) (lf 3195205) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 107215269298240) (lf 26941055082509) (lf 26941055082509)) (node (lf 1026932878649893058) (lf 112163609182284) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638241445) (lf 76974940848136) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 6715389541134645952528) (lf 11879702697) (lf 11879702697)) (node (lf 112713566560397) (lf 963880283097710638) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941733) (lf 114358739402766) (lf 1941733) (lf 1941733))) (node (node (lf 48932092846089) (lf 109961363873816) (lf 48932092846089) (lf 48932092846089)) (node (lf 65424633258007) (lf 6420241640352802766872) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106488855) (lf 828747552714588168) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 10067378198) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90119) (lf 16577896633) (lf 7305649325995941199894) (lf 90119)) (node (lf 101715094462613) (lf 83568521404440) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104703966975552176150) (lf 7527046284777389129752) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215052822) (lf 1071941932593037320) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 13356032135) (lf 3408153) (lf 15838740588) (lf 13356032135)) (node (lf 10847144912192639614982) (lf 963864889196724268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1548349) (lf 8264925058224903012382) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 14496784472) (lf 15101321431) (lf 15101321431))) (node (node (lf 25840603750411) (lf 3162439) (lf 25840603750411) (lf 25840603750411)) (node (lf 90671650296583557193433100) (lf 1008911876090257472) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 1008918477992099916) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 114358336749576) (lf 16443547813) (lf 16443547813))) (node (node (lf 3556941843) (lf 3383707) (lf 3556941843) (lf 3556941843)) (node (lf 11879686313) (lf 7895981161854204739600) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 963865983540953134) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 135249460641806) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1204363) (lf 16376365244) (lf 134151425392676) (lf 1204363)) (node (lf 1269899) (lf 878301993499017246) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 810731501447970840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 1044920335097200652) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 92918464454789) (lf 3227941) (lf 792723702961012772) (lf 92918464454789)) (node (lf 128104447402149) (lf 95668451049518) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592287) (lf 864777995511398430) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 90170356400164) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11745222795) (lf 3359063) (lf 11745222795) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 1008918473160097859) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013063) (lf 810742496564248620) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 118756651761676) (lf 15638257831) (lf 15638257831))) (node (node (lf 98966248267908) (lf 774698305241579536) (lf 98966248267908) (lf 98966248267908)) (node (lf 16308936883) (lf 8264952072126085890064) (lf 16308936883) (lf 16308936883)) (node (lf 999913480043151502) (lf 1008916279774150708) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040960209) (lf 9076590795872761413646) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 4630814725) (lf 3293443) (lf 11812208688) (lf 4630814725)) (node (lf 999903581552459918) (lf 1008893184392585246) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 101717107875993) (lf 918817892505059352) (lf 101717107875993) (lf 101717107875993)) (node (lf 761931) (lf 1071941932995690510) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3457327) (lf 792724802472640550) (lf 1006739467)) (node (lf 128105521160329) (lf 98961684193332) (lf 128105521160329) (lf 128105521160329)) (node (lf 11806208975238779568176) (lf 918828893258481708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 106994141370981130044981282) (lf 1098975076504469552) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398537) (lf 3514795) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524510375) (lf 7526956208386795044880) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443769540) (lf 1008916279237279788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 9076536751577721241612) (lf 15638257865) (lf 15638257865))) (node (node (lf 87421443301511) (lf 963849490866135056) (lf 87421443301511) (lf 87421443301511)) (node (lf 93091568025196665124454420) (lf 918813494458548240) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027399313) (lf 8265060179407863906358) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 127553281785876) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764803079) (lf 3293453) (lf 127556637229126) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 123158389915744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 499755) (lf 6420241643651337650206) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 738675561106538518) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017446539126980612) (lf 3440955) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 107214598209590) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 1008905283852566580) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 972886381565771846) (lf 7852597349) (lf 7852597349))) (node (node (lf 7674638247921714299016) (lf 3260783) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 26941189365777) (lf 783718703803252752) (lf 26941189365777) (lf 26941189365777)) (node (lf 42336231399437) (lf 7527091332868290822190) (lf 42336231399437) (lf 42336231399437)) (node (lf 59930564993069) (lf 6051198666989325418510) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026205551422750854) (lf 783709902542848024) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 8264852997332330070040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 117661166649428) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007269) (lf 8781623037976501747732) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 155659) (lf 16443580601) (lf 9076536757075279380502) (lf 155659)) (node (lf 119309428007063) (lf 1008895936929988632) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091751) (lf 6641611576436974796824) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 698136016963354636) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 9739988966106397196292) (lf 3440925) (lf 6789149506826970382372) (lf 9739988966106397196292)) (node (lf 127005338443943) (lf 1008913530458210348) (lf 127005338443943) (lf 127005338443943)) (node (lf 4094074925) (lf 7527082316872943042590) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 16510050422) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390292645) (lf 13422460995) (lf 97318390292645) (lf 97318390292645)) (node (lf 12027736550504384708614) (lf 6641611587432091074604) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801155093) (lf 3506559) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751733905) (lf 7084333429808762830864) (lf 106114751733905) (lf 106114751733905)) (node (lf 8117504253868195217548) (lf 7527091336166825705524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 6789140487533087719438) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597587) (lf 1720445434319454270) (lf 107763280150566) (lf 1597587)) (node (lf 156136825651212) (lf 109961766264862) (lf 156136825651212) (lf 156136825651212)) (node (lf 35737953558553) (lf 7527091320773662916632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1549291054346960920) (lf 698139315632504846) (lf 1549291054346960920) (lf 1549291054346960920))) (node (node (lf 110512261111941) (lf 3162407) (lf 8560118002699601379364) (lf 110512261111941)) (node (lf 101716168335497) (lf 1008913530592428078) (lf 101716168335497) (lf 101716168335497)) (node (lf 516151) (lf 109961766666270) (lf 516151) (lf 516151)) (node (lf 123709958095064) (lf 936839992360697894) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 11745353871) (lf 3211609) (lf 11745353871) (lf 11745353871)) (node (lf 61026184060971) (lf 123156241842260) (lf 61026184060971) (lf 61026184060971)) (node (lf 119310502125705) (lf 7527091331768779194412) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 134149814779916) (lf 16577781959) (lf 16577781959))) (node (node (lf 47830433718291) (lf 810727102260609040) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482805) (lf 819734302656217104) (lf 1482805) (lf 1482805)) (node (lf 1071978770662473870) (lf 963869282075836468) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040730801) (lf 6051207677487115059220) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 127555697705016) (lf 13221568645)) (node (lf 352291) (lf 98967322124340) (lf 352291) (lf 352291)) (node (lf 106115288703129) (lf 1008889885857841176) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154291384394) (lf 10403086356) (lf 1558297154291384394) (lf 1558297154291384394))) (node (node (lf 11476787339) (lf 3244337) (lf 972874285125926960) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 1008905279020367907) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11806492703664705568816) (lf 810743601713020974) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876163) (lf 936849887965347896) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 3178857) (lf 79724190736521) (lf 79724190736521)) (node (lf 131403519221927) (lf 756691608480759824) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 963864884029325356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908937) (lf 7231916387398939181068) (lf 1908937) (lf 1908937))) (node (node (lf 118209782161559) (lf 1008885487811190800) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702322573477) (lf 1008885487811330064) (lf 134702322573477) (lf 134702322573477)) (node (lf 123709085556937) (lf 918844288031883328) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662547) (lf 135249863294996) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617434119) (lf 3293455) (lf 135253218738246) (lf 2617434119)) (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1414164371881738282) (lf 900814494077648926) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6241820749) (lf 891797948437413910) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 1008906378532118582) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 963870387090407478) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 972891879123910736) (lf 7315693637) (lf 7315693637))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 1369129474381430800) (lf 109962438246416) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 59928820162573) (lf 900825490267832366) (lf 59928820162573) (lf 59928820162573)) (node (lf 1639370194860736556) (lf 6493929531958414721038) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 48929945346069) (lf 819744752580083736) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424767508531) (lf 819747501359153176) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762089264516544363790356) (lf 8265105227498765598796) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023543) (lf 108861718052886) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1138821) (lf 135256306679992) (lf 101166076067876) (lf 1138821)) (node (lf 828746454143238280) (lf 92369580482590) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 100617327796375) (lf 7527055291976643887128) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 738675560435449868) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 1188963496839159812) (lf 3359007) (lf 8560036937906308562980) (lf 1188963496839159812)) (node (lf 6715398561535624495238) (lf 878301994572759086) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559213) (lf 7084369466302363254814) (lf 12953559213) (lf 12953559213)) (node (lf 70925010329681) (lf 828752501791981604) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9731956875) (lf 3178833) (lf 9731956875) (lf 9731956875)) (node (lf 130304007577765) (lf 123158724870211) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512007) (lf 7527055302971760164908) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 82472767504396) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840614172431630340) (lf 684626312694005776) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7084346957107568115856) (lf 7895990169053459496976) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16040730823) (lf 900825490670485556) (lf 16040730823) (lf 16040730823)) (node (lf 1958123) (lf 8560027918612425900046) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1409359877) (lf 8657838145) (lf 127554489745446) (lf 1409359877)) (node (lf 1288081172555022350) (lf 918823944785068062) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1405158271937314840) (lf 900825488791437336) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 119311441666201) (lf 747682759824424974) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261243017) (lf 3309863) (lf 8560172045895129923620) (lf 110512261243017)) (node (lf 97318121808009) (lf 864790088998453300) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953575607) (lf 7896125284738862252062) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 1098969578946330662) (lf 843877) (lf 843877))) (node (node (lf 26939175854093) (lf 3440987) (lf 26939175854093) (lf 26939175854093)) (node (lf 25841409253391) (lf 5829855753602429288464) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455598217) (lf 900825490133614636) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841))) (node (node (lf 47832447000599) (lf 878307490117713936) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987412517) (lf 7527136352371890192400) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791060496) (lf 7527136373262611120182) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 15638077617) (lf 90169885884436) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 135252279214136) (lf 11074183301)) (node (lf 1400995) (lf 13423149219) (lf 1400995) (lf 1400995)) (node (lf 12416622745) (lf 810740302507048990) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 828747553519894548) (lf 1810587) (lf 1810587))) (node (node (lf 3020005387) (lf 3359031) (lf 3020005387) (lf 3020005387)) (node (lf 3154485291) (lf 864791194952532022) (lf 3154485291) (lf 3154485291)) (node (lf 869299194305118384) (lf 918829992770109486) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 936856485035114564) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3309929) (lf 114908697059465) (lf 114908697059465)) (node (lf 7010555477762724118670) (lf 6715326490739862650896) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679563) (lf 7084360467899201519662) (lf 1679563) (lf 1679563)) (node (lf 1925227) (lf 8707655913298387664908) (lf 1925227) (lf 1925227))) (node (node (lf 100615985488007) (lf 878288798956634136) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702591025301) (lf 6420178589958019465240) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 918839882737614912) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 6789140490831622602772) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134560903) (lf 3457297) (lf 135253889826896) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 109962706837548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548443) (lf 8264916051025648255006) (lf 1548443) (lf 1548443)) (node (lf 1810637) (lf 1098963531296833558) (lf 1810637) (lf 1810637))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 918841539252813888) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953940561512599404548) (lf 105564391243840) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6778560549) (lf 114359612211280) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 1008898685172187152) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939109294114947084) (lf 8265006131814288850990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 101164599672846) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759285257) (lf 864774695835664408) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508503) (lf 92369177968664) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 10402988040) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 130851950936086) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1138823) (lf 134155989614776) (lf 118758262374436) (lf 1138823)) (node (lf 972878684850667656) (lf 810737553727979550) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651925158) (lf 6715425574329711493144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 882790748511567884) (lf 1777753) (lf 1777753))) (node (node (lf 92919001325703) (lf 3490079) (lf 7969786163542802956324) (lf 92919001325703)) (node (lf 8486322024707295297670) (lf 109962841055278) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548461) (lf 7896026205547059920926) (lf 1548461) (lf 1548461)) (node (lf 106390194929471084095537232) (lf 1044925283906158628) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 10671497359) (lf 3375445) (lf 10671497359) (lf 10671497359)) (node (lf 6936768500368374268044) (lf 112163272949836) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912455614661) (lf 6715425585324827770924) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 96766418878476) (lf 6912794663) (lf 6912794663))) (node (node (lf 83572884127876) (lf 92369916657680) (lf 83572884127876) (lf 83572884127876)) (node (lf 7717953587) (lf 900818891184701456) (lf 7717953587) (lf 7717953587)) (node (lf 16040845511) (lf 8265006135112823734324) (lf 16040845511) (lf 16040845511)) (node (lf 1958063) (lf 6494001589552452780046) (lf 1958063) (lf 1958063)))) (node (node (node (lf 2483134469) (lf 3195139) (lf 108863462883376) (lf 2483134469)) (node (lf 105014031999119) (lf 963859941058854942) (lf 105014031999119) (lf 105014031999119)) (node (lf 12416639157) (lf 8265006119719660945432) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 891797947900542990) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793297612932) (lf 3391789) (lf 8707836070477622345764) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 918833290969448500) (lf 128104447385737) (lf 128104447385737)) (node (lf 12819292319) (lf 783720904437121068) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 936845489918836784) (lf 843843) (lf 843843))) (node (node (lf 44533509398543) (lf 3318163) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026049777679) (lf 6641512492847125954576) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668971721) (lf 8265006130714777223212) (lf 128107668971721) (lf 128107668971721)) (node (lf 197919140266084) (lf 8560027917512914272268) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 84023517546404981246148614) (lf 918823943845543952) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 64325255864341) (lf 918844284810657808) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101206733) (lf 963880283634581558) (lf 15101206733) (lf 15101206733)) (node (lf 130857723101360) (lf 107762072190996) (lf 130857723101360) (lf 130857723101360)))) (node (node (node (lf 1105927) (lf 3326217) (lf 129755526299716) (lf 1105927)) (node (lf 55528894341157) (lf 112163273637964) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416524441) (lf 918826693564137502) (lf 12416524441) (lf 12416524441)) (node (lf 1728715) (lf 972862741596012564) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3211577) (lf 42334217707533) (lf 42334217707533)) (node (lf 7181033515) (lf 918834390481076278) (lf 7181033515) (lf 7181033515)) (node (lf 106115490054320) (lf 864790095776448564) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990819) (lf 1098986071620747332) (lf 1990819) (lf 1990819))) (node (node (lf 114910844559501) (lf 3309933) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715618958) (lf 711647911599128592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772246155) (lf 7896017207143898185774) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 936825696897597452) (lf 16040960235) (lf 16040960235))) (node (node (lf 7895918115861830975622) (lf 774702703288090648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 900806797093486616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 1008911876090396736) (lf 5839167571) (lf 5839167571)) (node (lf 1675403389523623988) (lf 9002749779680795328532) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 11208351879) (lf 3211543) (lf 14496563288) (lf 11208351879)) (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 900815593589293086) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 12349300792) (lf 6510338079) (lf 6510338079))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 963875879145463872) (lf 59926672416805) (lf 59926672416805)) (node (lf 918844288368394372) (lf 117661167321174) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443613413) (lf 9076428662987640897544) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 7084324422609508073488) (lf 106114751783057) (lf 106114751783057)) (node (lf 130306155323589) (lf 1008916279371497518) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 118756785979406) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330428896601853558792) (lf 109964250251288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 6641602569237720039448) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577650871) (lf 6125057705276382412822) (lf 16577650871) (lf 16577650871)))))))
set_option maxRecDepth 524288 in
private def p39781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1a440c96911010fa6163854501810f961f4847307c9478e33e84b523c320c48efd0e70471449e0439126a3bb072c3478616a3b7172434486b083cb012405c801f01ed07860f2802103c14766129805304e9475e253867f20e947562ab85a6a3a705dc0ce45d78bae18ec35948c192de2302068c5ad0b4a034409851d18e221cfa8e7c2d706894736384827ca3970334079424788ee11c43458246a3930494018429f897e130414f51c7897a10728e2c17703bd470e4778958a3831cfc8dfc83d129d0996125803f060a09928dec0cd026146ee06680f682ff088c0bf8664a37309548dbc731053d46d632886550b490e161c286b588b6030a122c69104891ace35a86510d6523b623788f911d9236e4be88daa36713a43828504a267130489951b188b613528d7c0cd01e946b611380f492e725444c0897285cb095c1728030a30f019c8c351ab87ea0a1a8d4c4b909a9469e42a883d907a241c28651a580461b828d1c71f0a1b138c28651a18cba169a8cfc4e300e6143a4bac96912e9467612a872d0dc1466e1439199a1e221528cbc2af0e5a01e414d4eff828a051c77f51958122229645291939302215a8c8c953119f25dc467518f8e7a4636142918ba1e2253a48ec93f123946264bf88caa30f138c28691858122460e483897f10a9248e4be8922a30313a429d917f809e140a8bec013114625fc41d517b891a132a27bc4e109ed14262718508a2f3228c8bbc97f120d45d632b86630b1d45ce00380e6a2e3092c132516f80ee02ea5a0cb4b168206ec59b516d89c21ba427b516b90ca229a8b4c5570b1d1ab634486ac8f9f1f3c332515f87761bac0218266a2af1ba439f48dd886622bc4bf88dca2ab45540a281371ef94556786813f1e4903f60bb819e81f303e400b80fca28f16cc0a55139897e43da83ad0750d4544de25681b1047144d63a785d10f8544ae3529075899a41ce4a2894711e941ae1118244a0d31814426889a89bf19dc41441a7904e20a43e686ff0dc106860d08019034d1376129804d0e0e0f5415d827a8187137c23884dc8183030c00a80c0a0cb016427f484190ae20fe0098841107d416e352904d906640fe4c28940911325f444450338df613f27f8c25508220ac414e48ad8e1a1d02005c06300ca019c0308143028222b48328f7b1fde40fc818834d00161cc4396906f20d620b48384f6b8dd60992005c05f22ca419c12a800b00020a6c14f82a10836406c83786eb0e1e41a2456c14300c601844568ff10b323daa7bfc4eb228d22b60a1806700c222b47bf8f7d226e41d27bfc8ad00c216642cb8f84915b05040a1806500c2017c00580011efe41047be9033069a0954399916522620a6c839841108360a84386904d203a1bac456873f20b6254442088a504ce0ebc1dd8fc302ee01640d1820910393dfe045806500c2017c89a8f7f22aa44ac8b285991f0144ae12a8733069a3e0429482ad2256457a7bfd13500ca018489c91550e6e13ac02f87332262104420d85991efe1474307881ca27344d4032806122aa017c12a873322720aa4208829ca2730d34399873709d6017c7bf851d0c1e184440e512ba2ae0a727bfc2550a4e147c7bf8f79115a44ac89c8f710ae23d941508f8300ae0c5c3818278a2cf183428e516584aa1c9c156829aa2c7033c1a98130a2c30eac242515f89d614a4392851ca2bb0e8c20f48dfa292237a8adc97f129d45660bb81e2a2af073c5f948e192d22382834c73f12a221044528265060a1ed483451558b323dca89ac1410286019c0309134a2a713a4129805b0061161638085850a0945468a6873e92c325fc4b0514f9c8e19928a6d14912a1452e384805b0a01240e49f8902a293260445251478c1e149c28e514580ae0f740d148ad8e1a1ba4005800122561cfc06f895904ca212e42588ac81a7089c06951398bd244e21a3c34b068e121289cc00d00021ba4386873f222e13e2498c969126109ae135803090a7228435288531291225e89c8896a2871e3c1ae51418e620a7289fc255053d44f60bb81dca27704bc1ae5139930e250289bc59b0b46419289ad0411eea166481f51338d22088c0978246a2630954399829ea25f23fc432c97710c944b624c84daa2571c3488d487b92d221ea4aec97712b944a64c088fca24f1ccc14e4927930e249a892c88d128522fe4c188be925b251c496484d909a24aa891c903127e22aa890c497221d447e3aa8550925f23f44c0892ea23b23544be888ea237003400086e909ee446639f911791fa26044a8511585c60d62889c45909a9444612b82590909443e1718324a21b127c3c6882aa1f7128c87d484f909e21dc0a5510b91e622364c1888ca21309a424d831e82ff05fc1225107878a23cc469c98311a5441627684ef0cc9440e4dd89b9006144062ef8604a1ff0e8c87ec2e30936121287dc39b080943e6223821ea1ef088c0e48244a1eb1c1428150f3914643c64bf88ae91ef214c47b494b907a252c36348c792de231a462c987118943be0bb8030a1db088c12350eb91e243a64c38896a1cf263c44fc947113d26164c38984a1cb113424a84d4a1c726144c388f0a1c312942468365099a036c47a822f10a3214444950df81b6437611790db82961346446898310e9133e2688463099d4366336848d0459435e33f84a70471435621784a3099d) (ReplayFast.packedGroup 6 0x5d64a3817491df251c4a2484991de2122438c8ef10e1217e477885e908f24fc423490f927e243a437c93f10dd219e49f8866922b25bc48a487792de21da46ac97d11a923964c188e4908b260c42248e9930e23a246bc98711ad24d64b48978923725dc48d42e193020b82431c98110c520ee4bf883a8f9725c43e546c7929a1b1a327c93d0c9d24ce49b864e91d724e432748e99266193a473c93b0c9d239649a864e88df23ac23748bb91ce11ba43cc8e908dd2116472846e85c322ec170417590f205d2009c8450025210e4218012907720ec0094847908e004a424c84900250c46036831087d308541f4522580e64892212c4eb08490a7e12a829ea39b094c8e6519784aa465a132c6f104c9468e03991a2a0cb13a4832458589d21612819c4e920653dfe0428f7ea2c701fc8b14181844a0602177c25705dd0a6e12a829a8533095414c427d84a609f213dc25304f509de129827684f3094c13c429784aa0a5a27fc4e909fd141627485048a3b13ac28e43ad84b20eb213ac25304e9090e11182428493088c124424184460902280c4e90a0113f627484fca283020c8a0527d8e5e49f27f8c0831fe1033e12b80cea2cb01fc8b25131810e44c28a5c4e92295443633b910ca5a31c4c95252cf8b021402966c47f08f6107a965c1c100614b26155815501794b1e16092c582b602e2961c6b90f294b061579126a57f1f3440042878e2609349098286865301e412a82ab069a0a6a191c32308ea0ca295ec6550b554aee382861aa5731e7c3de492fa2fe24bc31752b78582055405c52b582aa4852959c04524014ac60ce92af804e03ca956c70f242647ea937c52f09d6183421252398ca2456e32a85a68a1f1c44287915b23a1241e3809238915f093438884e323a2253c4bf88af120e49bc14350ff897a43fa449c89308de251c47552ab875e068a954c079055e48ba45cc8ef1171143e12684e3115e241c143850f07d617d40f1440b88161212436c97710da04328c6c24d115a0ccc8c645918aae16428c7c24d0666463a953c04f0a7647d2952c04522ae445c900497b8fea220e4bd8882a547484c04b514184aa106c8a052a18cbe187294fc25508261cc414c529d8d22155c2d2429d84aa0a7414d840b068d48be12a922e9243260c490520189c21ba4900529b8552449a94cc0650e7e470c9485297a216131a947c4e3251d13e627084f8a48f09341434761849a1c4c92340cf8ec2033a90fc24d06220cfc90f51a78e22469a94ac135012146de0418255083646da949c7110a19449e12a9126a52300dc0fc8092a51f17f42875205849a4812495c64f125625f449b51278822449a946c71324414a2e374870d0e794a260a08090a50f1b9c8e8522f8e6248ba942d11723a125664ac885ea387470c42f5283a326024a940c17103de06fa93ac21124e949fe8cc808ca3d702148f545a18b42199293ec4eb010a184428e400f801e043a82dc67d20b549ee262843492b70eac3ea45ad9302256a2d4c5a90cb616b293cc6fb230121a64bf886892cb25dc4b2524186021bbc2b89240a31346241b6524f849a493a93bc21324eb012c05f52238df6488a939c0c5021d49c609080c091c7261c471846ea4430934910526f836e143a936d251062149ae933808ea41b17f490652698d6e1432933c85f11de2444285c4e30a154836271871f241a49961f99224a4c7084c02580baa4c31d5405d521d80e64874912525f84aa449a92ec6390435496e3ff8422a4b3081405f52578ff21b82922c0732489487690e88b8a4ab1ffc30c450389d2140a906d20d0a1d494e2869251821e47b448552318cbe196c30948fd91fa26040399230a49f0a141b79189a31222ba926c0450bd205c427c81bf11f621f64bf887ca4970fdc3fa52498d7a1adc923c3f3050d48e627480552471491690c920d012d490e2ab85aa812f093404b52418eb21db291fc3d70341091612291bca3d71c94275852d23d545961a69164a47b1b5c36c8030a41b4834487523b89d61be402a852324731624280516789d61c8c296916686931c5c3ca43118e2e1432067c3490622033c17752378d6e461a4bdc8ef12f548d612a829ca46748a437052319212468a8d5c02701f5025e38e91aa812b02540008096a45f104c14e5159840e4562911c4e9244548b638f9186a457223444c52298ab61d8a8c9d19311f9489e01d917ea44701649115225849a1c7c1434ff18e4e3fc2911c5390a05466e12681f107e6466c04a522186620a1290fc90f241a0a1290ec8ef1222468a90dc05101f94866271871b0bf6143a90bc34f22c9485610a82c10181484e4ac88b8a3cb0fcc1df88dd23c943d600a802521e9484638983f323ca462c904520fa2522422906c93f116d20f641e88faa4170c6c2c480f6a4131b9439f52078632472a902c333050945fe27086f30bce13e230dc4eb0a4a45fa30cc6190cb2186a901c7cd0e0a1b82900c5e909f147fe3829180a3fb13a487a51fb87fe47924acc8ef12b21cea8fcd1d100ce255c8fbc09310bb24fc42e51f5841a01dc05f44258e5e01ec28e4423884611e421251f38092053c8dd515f8496457a8f2c24d23c947c60f181e10032047c05d43f5849a0fd4143918b0e8147be45991ed92ee21b28f5c60f0a3947a600c801503b9479e12682852332024a8f2c71300de)) (q (ReplayFast.packedGroup 6 0x6ac986901a930306ac986930a835f06bc65881b11b7d06be0db81b3193106ae7b892d903564b8c932900d130206ba971d013201a06ac4c080c10266056c80d901d2346242c48d8f1b0b5216e42b787a9204526060d5898125c528be97f8bde930306ac96c82c1262506ae80692d9203a01ec9798981018202fc0998033009e012402581aa835f4c6497d8c5c83574bfc7f68069263606ac6588a33035e28bc0638f1a835701a48109013035606cc78d9019049a2c4c992c0c726054c6e03489fd20263c6c812931b018e0cfc435810e98bb2fcc67f81b318b94c665f98cff036e33aa903c6e91305260696c807b25e6109490382c11301210e421810ea60b013c37d8500a5df04fc80a51ef8e261c7c85d500f827e47ba806cf7125de0854109900d201e4b64982901b101a0f947f68fb7204e4c641df9016a6333694300880920514c16024901b263201e498280b10b524c8e39693218f3e0a6a982c07900da407405e82ab20424054388813f0a1a242c8bb891b129e16e48ab873d0ac24c1480c5319842a4c4a98ac79f0b514bbe9778f70a60b1b8c28052efa5b2403497780b11fda406c982901ea61f2434498862ca4cb49947ff53058bfa33fa932c06b200e499480052ef8b524bfc98c92ef020a4c5c3cf8d7ca5f712fc12052efa62e32c296bc3f32439403696c807b084a479c8f8900d042a481c7b68f8f1f363e5c7c5806f07e9481e9039016a15b42a47eb90af254a42b2806d2d925f601ec97991f123ce109480792d7260a056c4c0d00d00d24084809902513024052806d00b1ffe40349779000a60b01ec024930ea5f74c547ca5169856601e405e500f9e36407498292fb25fa4b6410a900f203215b48b45303a6064baa8b4d01d25fa48e48b48bbf016233f2807c07b084a479c8f8842326423db47c7900f1f154c862119003202e403c8094a2f821a28bc421d1ed10854bee7b8932125f54c7e155807924414c462f48bc0907b1c440368041107a4baa97dd2fb0422407497e932325b216a498c9017016202640b492212622404a97dd2d9260a4c8c10d901d25fa4b642d492fb263e05a41a79196a6474c1496c807b084a47c4991500f87e633ac0588baaa007402c8019005201e3ffc374806b12f94c8e98f821125af4b5c80b531f9fda407c03490211f6e406478d9013256605c401e84e1018e09349815305a60a3dc298acf6d00f610948f88f9b1f160ffc2ff8dbf0896108a982d305261a4c54109821523fe407497e85a90f5a05a498f5321a03a4bf498692d90b521eb40b49318a60b4b649829315042608548ff85a91fda407497e81e9263e02c404c8169244240847db9017204e4794809531f87ca2e7c80b8fb7077e409a3a1c94f0e831d0c35b8740a62b4c1498a8211203a4bf496c9319016202640b485a9263e4884809531fa036138c8d18909263701ac1268fb71e363fb40b8803d018e20fa98ad01d25fa4c1498a8079263602c498ed24902d14c6e96c931997864c5e80d901f0bfa3fb298ad30525b24c4e809901726234c4490e901aa6230fcc7f65305809e01ec982530f88be02f2986c07b23cd4c2e3d685a8a6133a6c33253079102004a982c51d0d92140a980c47f084d4bfe3488242a5b715b427b5269a4d213da96cd30100ee4b648f392db00924bfc80e5303907623ea980c07725b6006490152ff841a029497d92fd9ee204e478d52fb9786456c5e28bc10c42407a96cd2db003201dc901807725f6082c10692d9202d4bee03b92db003202ac901518ba316455a97cc06b021a47b44599247244a1c4c85d52f590da22ca978d1570dd201144a8912909f14b6e96d807725ea4bc496d82c7202d4a36035928ca5ef1c4c142491d923a255a979c72b0a394bc696d807725e24bcc97a9017055e4b8a979d2db00ee4bcc97ac0bf0416405a979c2c1202d4bc696d80770a3a47c43959017041602fc16090151ee24084809902525df01ac4c051ef80d60cc414291ef02214bb61d98844a5d715b48b652e9903e1f3440e52db885201dc80e92db23ea407c96c91e70b52456c3d690152056030c34e84c51ba94b6680f901d25b2456c68092e78d3a40aa96dc07725b60b1415991e725c54b9601e85e90ada13d2971cf712036404c80a92e180da4992926d24d23454b6e96d92df9ee2408480d92dd80da4836388920ca5b701dc96cd27d23e24b5e7b89207a042404c9039028a5ab05dc90152d38cb2197c2d352cf8aba00c23b5c5ad0ed54b2634590eca58f15b402092b78dd24a8e88c916ca4cb468c38f8331249b244445c8284a49316a4910c34f243f1cb414d520d8a1a45dc4a78740a40f01ac1fa520383be078c25f869121d947c6399851ca3cf1c9428e518f820e20fa8adc6ad0d12456a87dc1ef24990a76154829ca1bf01f48f843f58e260fd27b5c06523cd261e24990de93071c4c8c749818e2646324bfc7130e8125f638992a292f31c5c90f497780e648324b8c4e9259d25be03f92c892d30124963494d80ea4ada4a3c061251925160329220927f01bc924493d82a2481a49dc4e9240524e60399264926f092c7b542638496098a130c24b04c1099e125826689e7138427944f589c213d247cc42b21f50a261268288850309341404285849a0a12141c24d050514462718510914323e4450489591f22252473c94711cd) (q (ReplayFast.packedGroup 6 0x16dc7a2462f8bd213d22dbc1ab0a8a407c80e81ab049a01ac8d1890d12623d1c31789092252138c2988545193216dc054815b1e363d9c0638041107e05bc0cf4c99a5fa0124394802100ee3fb498b92e70c5a18a40fa81ef0bce405c7db81a307ae409a2dbd01d0356468c485891b1e8e18bc78c85b70ac215b42b58f1b2046079618d81e48c5f151480f91a3121a24c40f4862f040a3fb42fe8c988c5f4b9c317862d0bce17a42fd8fdf10063f827b3cfb725ca3c6a7a3c53d20313d160d581791e7f14c480d4f3da43217ec987417982f2404a79bc67510453c66973901c9b7f223486c4c99a5ce18b20bcd0211932404c0bc8f70932f10340f1476180de1d824bccf1b12d326042b688ff91fe255648d85b88e530124962418591d2222a0bcc1ab0a4a01ec297901d030a05e44b48729217a42d49718f3c8e5301ec4b4901920421c4c8ab89512252260497e8dbf1e9105e60d585250a5e08440bc901e830b06ac297901f203a06ac292806b0a5e04344aa81850e52056c81087130e8225444a7912921e2491c4bc89811e320fcc79b4979a00a0fcc8544729830a01ec03580b9009640843948978830b01ec0c2815b25aa4084389874112a244a480c92a513023c420c2c06b00f602e400c80490096077c0f1823307d64b6496f81851e7e04e459c4955835601ac292895520421d044a790f1202e1d847f649798e2625e43b09005254a3eba4aac20502f340843899019254a3eda086c1ab0eaa06ac80e810d02f23e5c84b90a125c242ec29790bd066204fc03580b7016a255480590c50d3a16ec48b886921e20444140823307d606c45a04955a12e3e5c8508331027e0b2c05180b7016a14bc29290bd216e255438c871d2182430c20a91591fba17a43cf8b9492ab3e5c84b90a10596403c119844903c105e608682cb035640740bc8955132e01a47a2920d2125255629785251ece3e2c7ca8f9100de1c4c3749157255a0a1c4aa8f9b1262201c7cc8f9d0bce3d1a7b3d01300d21c4c41e909f21361ba48ab92ad050e25548528931100e428c2f390a71e8f1a7431781b70c5105e6086817903553cd68c5928c82f30b2c0bc8f35132f3e2c4cb8f929e6b3cd47a2c83d132e42720bcc0a3016e02bc297852502f23db47c58f951f221c4c9528f6702ee456421d81a282f3404c41e909f02f2426a41ec729251905e6389806b0dd2455c9528287129e0fac878928d200245647ea410da042043416081ab02f23e2c7c7806f0e261d841f988b7121e0a1c37386e91f323e448ff85251f2a4a3c7c94179821a06ac80e90131e8a20f416090a90dd21c4c03480b7016a02bc39f8287255a25444a783eb216244a48bb898123463cdc855852f12f21cbc0bc4f458582149441e8997215520f638983f3107904360868f709e87253c79dd177234504360d5901d021a402c7ff8f3b132e401a79dd00b1ffe1c4c03582c1016e02d4057852f0a4a402480190050e5e4b7c952915707d63ebc4a8912913023c640bcc19f004e05e4079831903424afc1f0486d8e2221b42864f39a34621b68bb894f22ad0436436810d0356028c05b80b5015e3ce485d9097243a0fac0f181e1004e1a448ea838701ed3ce664c8f35a5ba424a41ec06b1079326680d8997a3461d0e8bb874290db04340d580a3016e02d4057852f0a4a21b24bcd0af0e2642b2436d01d2042404c126806b0e2621b485a84e10dd24b7c1f581e3004e05bc0bb8fdb008a25e427b88fb11fe43c441d891b0b72040414249798ac215ac07b831b217d21b6389806b20324b7c95283eb03c605dc7db483da48e1ca68788742821b0b040d580a3016e407464c8979132e1ca479a810d212620f4848410d849a043443684e121653cd679d8f351e723d068d186e9132b45dc4a791d090db031c03591ef021a42cc02092648e5302dc4bc80a3016a02bc29d89950e5207ec4368f3b1e6a3c440bb900d243921b609c80c71e82424c7e9806d0e2214348e2890b046621b27a0c10d2035265e855908f021a3cda4cad0b9212a043479e4979a176425c0868f3e8e53265479d8f3500da491438891a312f248747a391771e860fac394894f03c64a1c904802d1e8a3d043af893a932b04e44cb89951fb201ac8f78fd702ee078c1f59247116a238495584329fb336fc84c4fd7818e01ac0868fd9007a3f5c1f581e302de211c968c9570e813f5e01e91ef00d6031c09c9247116220fc0b781df04664be2086c06b018e04e48d1921d12160fac8f681e10466043264cc2c10356028c05b80b5203a14bc2928c98830b0614975908f215e4b447eb418589c242547ed8f3d217a0934035803d018e260447d818510754bae0fd8fd31e223f74971c713258d4b7e3748286a5b342dc8488f3900d61c4c9238139018e4bd2932c98111f643c441d924702de40361f581e29b7f1a7448ec5bb123a1d0264ccc9925aa32c67db901703f6407a64cd2fd240626544cb816f02ee406464c8fd31e223f7403580c700824c0a64cd019132a265c0228c99212a3cf485e806b2649326680c85e9169106ae0d58079201a326415980c1017e01248f8931c993306ac03c91f125bd28be373873e9303010497541ab9ee2404c0d5900d25b226047f691a3122222e438f806d145e4bfc0d783eb1931311637984f8945f311451781bb19330a2419890148357) (ReplayFast.packedGroup 6 0x4cae03f8952a6531bac01c885710aa4524878893704ce4bdc24782d710f14c9e01c8141232a4b62992c0930016025243cc71300ca4bdc923839b09560d144638878a63b1c4c7b6531b898a030c6795283a50645fa98cc0372522464c9004c458bd6311298bc133230d25c6384853312e123fe03f88fea62721744ab930f8e261cfa981c1b9107d0cde37580390e26018442b8855229243c449b8267128e4bdc923839b091e0cdc19d88bd91c622f4185518f806e3ffa0dec85510fa43c442b824d212a0fcc0b886bf0502463c0de52fd87760982924c70924914be637a83c1011a4bd64528266a1ff015c87f4f478dee3d1a977c2a704f54bae0b580f8886f131421b52e780a20692972c70900b63f6a1ecc05707b2474a971c0570e0e0f7413d52df9252180a27fc05509fd4b7609d9186a5b700dc0fb91f8a5b31bac84d52d18e12016c28252c581224afe42e92d0a55b233c1b652ab8e2200e4954c6eb0c154a5601d8092a51f1bac386915121354a1601a8061252949a60bb83d3034549961519126a4af183c29091f0a49b0ad41ea827aa493016c2815245806a1c340a1860b92b20242304c60b0c1219920cbc19704cd487e0fe8094a433147c4b851c18e1a4702906c6f71ffd481637b84f722e2158417891baa3fb1bec29a8970a3df016c7ee519180b247f24b8c05512e123ae48a88eaa3170bf41b64fdd854e3f722d0c6fb215516762ce85a0a2df1c64902515b8b72246c42c512f85fa039a87fc2bd0dfa43161e9827aa1871c644a250bd877a42f2860c561217f1bdc27b50ad8e3200d409a90aca17b1bd413350bb8776338285cc6f725b542de38b80350286461a2acc5590ec5237e1d1842090f7237c219419790f6065a85ac719050942ce79d8854a163108c1f98ceaa15f1c64032813d215b0cfc048919905090f460418fdc868f0c4c14e86c904f609e41e4830f068e1214207829686270c4c1e88274a157148c28050a98e660a6a853c30f0909429603083112306023a851c079017d4286106916ea13f15b467e509d8ac2143490784f6a13700fc17e9170a133011484bc3bb04cd425603783f3248d24ce4918932a1271c1c13d50919f262542086c10d0179423e1d184bd0841409e1b691910e8140963288616a03f126c887500f838a0602806c33119a9402e03b820b017d402615f804d00f23f72803c6fd04f1401602386f71ffe0eec801c9051096099a800c2fd1fbd3ffe2f484f89fc33cec4514fdf8dee45c489184f89fbb1c9c37e8fdba46a0a6c13d90ff04f13f665e18b4503662d6a7ebc36516753f5618a82789fa701dc10580b89f5f013413a4f9d8e263e6e8af8f998dd64542424c849122214427cbc079055602e27cac68d0c253e4e8a482669f2301ec29880bc90f721ec4544f8f809e14f405e4cef8852108c1f98cee9f17011c375873d12a244a48a484f722e2158417891f29edb1bac39f4f678e26455a7a3c0472556099a79ac7131e691d3620891310e9a497a7a2c06525213cfe38f807306664932317c0450c5d3cf63998121053532c63749285130125e632885a492a70d5448ec72d227d23fe1aa921e8f9300c40e881308e9b0a2c09781e08e5312fc21041bd82e207b40de471b80e24a3a361c7e10dc100160028f708cb301042b686588d33230443c46958d4623944a146598b72246448b912922ee49a2314c06d06220cd492845b585d61b821a4c6590cbe16aa0d5d1170e81032632e86630b4d0016064800500da06ac80f85450a7640844369018822345dc4a78738821b18fc05c40c9800a01b480e8507021a01e40d5861f0b6a1ca448e84f10a8e1c9c14d923506560fac1a4811125523fc481493172432032448689310c52179c47f4349800a141c086901d0b6a1ca403c924925dd04460d5810d000a141c80e85b50e5201e430f891d09e2151c3939235053601b412a901725ce0444814914112a63fb405981f50e99044680b861f1e7a07a40fa8cb125aa3fb2064c69d0d2a1a64036871b243217ec485890d23da259449a8111021e1fd406486c30f9212d44728989069220ca3a6c5a922b61e84509874c92a716a48ad87a113a21d363a69256923b16d40d590190a7a4082394c2b3204116d696e8005800a1ca480d4005800a3d1c80d4005a03a001409f92e7123900160d580050b6a406a394c1ab0b6b14bc80f4005821a01e40d5901d1e7e25e409992ef25fa406c91087290a621494399925f204a07a4810901905360fac38686e906561ce44a8894f12a644a44b0891b25661e547db8759040a408c7f6831b00d200142da856101f100162d986e912a2253c894887d22da13cc0028621037d25e680a81ab021a3cfc7a28f67021a01e4394901d0356406c292897920313d1608680791e7e48847a285a91e8f3d1c0d54f67a0363d1e29890209e8b06ac08680791e7e48847a280692036149481290191fda1c3437482051f6e44649594f45a03a06ac0868f3f00f2488405680b300f2406c2928733204a406414d870d0dd20cac39c8951129e254c89488691236260408785b91e3603142b080f49e7f0aac80a4f198976136a086cf71021a404a47fc80f204d043647f92e1021a405264cc6ef018e010418080e7225e13da47fd01303563cfc0869015107a40822dbc56b22d905e647f916c821b3dc48098179021a)))) (q (q (ReplayFast.packedGroup 6 0x37dc1eb8e8728421e9c2e685990a4e39f4241847708fa12041ae946316de2e44a0f8733227e47c47bf860d08420a8c220831f176a0d945c0546382760504707542f8cc619742d2525380e6260a91fc0c7026e18a2700c5a302cd37e6036925287af39f4112822707ae48fc6f88dff22a638046fc523fa47e3a02a06c5971da948fe73e8225044e454c91f8e170dd600e43a0895112ae452442e82671c120ebc0f481f303f2384c708805923a548fe7008141044e08948a992bf1cef00d41128223264a02440f481fd03e6019474b8e67285e3a4a704d40d1bf5380696c914928c937ee04a9325028e388a1ebc3d71cf9104e033851087af4afc2098e01035600ec27892b322fe39fc1eb8141264a02440f48dfb00ca3adc91f8e529bf70f5c0a0809100ce4c940f981e9044a089c12a8dfb0546382472d805d28c538261118e0887af384471583d7034207a4103809300c6384a6fdc22302824c9404881e903e6019c6fd8e09a74e06841eb8e769bf7396c8938e4c9be7089402b819e882738046f88dfd1c121c2c386870f0e26381c7058dfb082648bc89f932b05460cac6f98df928c304dc813c2fd204d382602086e9044a1cfc95289511bea44a48a4917f267a38246fc83d700ae0692700c6e9044a380439f92a512a2255c894914910ba51846f88df500824cf48bf8df91c12015ca33c3dd03493806700946592a21d02700c7130e220894113912922924acc3a0895710ba51846f88e011bf637d499e82551bf2015ca31c4eb0061518601d81fd012a4c940a3940d1c45517e3af919ca8bb13a4275854ca8b71c04a295459844a088c30781dea8af1ba43758ebb00b63a52a2ac7010a66514e2bf8500a8a3019ca27c1fd012548f611282272479513623b8657101a209aa25c8a501195106a208264a89305142b68b82a88f018c0f5808ca1e743cc1325445814e2e0c0a28e84a887019c37287110c155106455885d264950fe27b943da326024264cc571193150ee4af890309ed50e60268e78919b45244665437a86e016c0278df8a86f37fc0268e98a86b10448f454338b323bcaa18c225044607a40fb81eb1d2e399ca17c41103b950b633f93e4a857470c0485413844e088ca0954298e4e0a6aa13c60d0841509603394238122470c8ab542188ee195c414541fa83e0cd41988eb4a83f198c32e86570cc238dc199914ea83b3aac1988e3ca82f08941139416a83702d43a9854aa8334664048541784f2094c3678030a82b129c265541382ae04c2a08c711230d503e8a8893694d708941138a6b14d200c2a06c093266e019c70785991c414b96399808725c9502e072822ea8130a2c22382d08eff117c3a8821d00ae0b4a3bac7750efe1b8298ac5c50a2604bc98a540784ae09541ab54058cda4d820ecc1d303b200c2a01c67d0cda2392a00c3dd0c994ffe174835ca7fb1df43b986e0a7f71f943f686e0a7f312fc34781db20d54fde25f81c90481090e34781cb04854fd634781cb20d54fce25f81d70481164e3c18592a7e319b49ee53ef8cda4f749f6d1250d454fae33693dd27d3449435253e78cbe196c30b53e584764f8e44b86a2a7b70df49ed53e1930a43a425a93b104761e3c07f85aea5431a3495085aea3c71fbc0d491e2a7bf170492153dd8926036c11753db85160d6a9ecc11b0a3616a29ebc5df0c4617c29c9c0b107264e4a9eac6510caa4e529e7c48b06ca4f3a326c70704f90d7e32685630bdd0d6e1af847b06b54f4e34681c50c72185a9e8c1210f3e0e0c1ae53cf85ae0c2a9e6c7830b194f2e14592cda59a0d628edc67523b54f263988298a78f1d949dd53c588b24e6a0c0c5e303014f0e28d91d4a783012c05e53bf88ba13629dec6752777126441453b98cea1aba9dbc6530c2d4ed603f8296a767497c2d453b1896a4ebe342883281a7157406953ad893213629d5c70304f14ea617983c2a74f1044041913ca28703fc8a153a58fd20f829d1c45109b10e3e22d838ea7431c0c13b539f913e23229cec8c310a208c29cdc39101850de61bc84daa73312e41c084daa72f155c2c653958b9a1e7c09085aaa727117c3a882d2a7231fa441341178aba045a3bbc7810eee1b829c7c4a910614e364968604a717110426a5387893e4e1a074c0ed01d200c208bc11701a54e262a988e8a70f19d49b753858e5a0a629c1c07f06b94e063cf8358924b2254492537f84d20f829bec5190dc14dee1c5937988ba030a9b9c67526e54dde33a86868d5b18cc356537580fe00c29b9c6890d5d4dc634485cb8b9619d4358536f8f0a20a29b6c45101854dae4088826a6cf12dc9b35369896e12649b3c44509b14d9625984b518fd4d7624c935ca6c712d441890e7a1ce08ea9b0c18b04594d7e23d832091cf239c4c746878d0e18c4357535d86fe12e426d535b8fe620c29acc3b711c54d5e1cd88e2a6ab123c33780e526a70654118535188b20e3e1c780c2a69f04741ae492d925a263a9a6c70704ed221e4468886a697015c13a534983524d1e3f78420a68b0a2c1ab5343896e110c26c514781be04141b3823b228e4d0643b889ca67f019438f80932306144299ec6f721354cee37e804d04f14c36298930ca67342f41de887aa66f018409d808ca66b07dc84c88a5012943be03e90eea667051c04a53318e3e0a12997d09b02824652996c85d0129) (q (ReplayFast.packedGroup 6 0x1340184e05890611f411382230262168c1ac4a4b844a089c5248a4b006138061b6836f1dee0bc417e84c5203a3b3c02682bb282d2466283942e87af512c97e4007808216e432c8919000e218c0734271a2b6024211ece7d28f250841eb823d1c0209c2701c7a51d413806331865d0f4a1692585cea11da643fc73142718cc6089432b82271c4e38147788ee9006a50ac27180671c0609c417e8e9f04a6454c2c7854b1db62c2c58680d70062015c73084f510ae024227ad129107e062427a42719c4e38147788ee92856380c03380350cc6089432b82271c023a7c12991530b1e152c76d8d41161a00c402b82711cc236840c58195011e464c27a4e0180ce00d47004e0380ce00d411282270ada3b6c8a98e9f1c0348dc997423d87ae08f47444dffa8d24cf211ed4210f4a08f26fec6f909d61d7c8ce84810cc2497c3fc8dfb8fc21f526f8c255284908f6700865d0cc208f41589127102648bc30b85e58e9e479a1b8cef7105a3bd211ec74f0cc651e432b83710b1e39f423b847d047a37c47018dff1bfa15b470684d7098a373a11ed4790cba198c2d58e011cfa50ac11e82a728f908f673e94792856197433185ab01fe088c70091f10cae0dc42c78227044a13ac12a80310066120c23b831f28fa381c0d491eb1c2a37ec0f481dd0516397c17e8c6f1a8219cc9b28685047a399c2b38899200215b447285e51ddd399e76581fd1db1397e74b81fd1d3937ee6fd885722923a0499e8e789c0f50ac32e86630b56397c70a82fd1c0d397e23e8481170204848988e0b8ffe1082703d42b203a3a5c7338e9903e215b48ad8dfa86e3089c11284eb1c02095401894791cfa198c24184770cba12048a9852300b20c7c8f885ab06e250ac705943707be381c93e821d28fe397c17e901d1d3a39dc42c891b01ca16e2703d47d08ee12041ef91f10cba198430b81a91c0e44c41f581cf28fe397c17e8e9d1cee394474b885b2862238460a83650869397e6918c050316395e72f81fd1cad51fe23b848107be385c7088e1d03ee0eec6114e07844603fc090828b16b62e045cf8bab09220e6c25a86851c0e08f2a3ed0a928f704845b754378cba198415891271016185a705c227044a13ac12a803100b2148c8a98813044603fc399847709020f7c6fa913f02422d6c5c08b9f175612441cd84b50d0a08ec703c899108a0bcc17a8e169beb11f4240916723d610821b8c52323e2089c11284eb04aa00c402c84f1006637c47018e07286e051417e837124be1ffc706882d1c150dc66fa82b11bfa4bf445388cf06e2131470654258df21204330875f0dc2203c40587d49c033804a3c86630906197423e8227044651ec1ac94250b55462e8c58e98a4ff019493f916ea8f71e94a105469a24642e2700d47907ae39f4241822508ee089c7138e051de23acc0a0947b1df651a476d9153063e3a7c16682fd1c022d92a34d47b1df601940a080350ada024442b8855225243c427b86b7128a51a2a3dc065028200d4a0c916ea00300d4800547987ae51d474454778a6613f2a3ac7b1284151ce70c8eb51d5a48fc71b5471806a00ec70f546f8cc619742d7546d8e2e461a8b5d16b01cd51ae01c80351c2d51a62d18e44a8c7015ca0044138bea104aa12c16d0261254e3808952a30b03945bc4f7f9c8e398c73a894702e207ac75a81bf07d644fa721cef925163b62704c06100c6390c7bf8e3099fb461420949698a66254e2bf84fc8883516473643d79cfa37dc1eb9421088250ac704803512d233f4a0887370cc6197432b866126124c9c947806500c2018c7758ead1c7e39bc47f89531c5b10441694e2b9daa4aac74c4cfd806a50ac39b8663044a195c11391530b1e152c67e94111da933f601a8cfd1dca1c44a124cfd84a600d41128227130215b49638905161a33f4388885f006209bc99280571b42062c72d49699bee508473e83d70882382401a87370cc6089432b822709d625a47778e2b1d3a094c8a980311db2163c2a88057130215b472f89051bc6063442f93249c574c9c94780611df2168c7214969a84239f41eb8df7088238247168e790882508473e8df707ae3824715942b1c5a13ac112822704a6454c018805712d23b7472c88ad006a25444ab912910ba4c94a2381e928b2518a4b4c4eb006a25a44a8895722522174a348981264a511c0f494591ce125a694589691de538aea1592bf1c5551a6112822704a6454c01880571cba260472c5463844a089c7338e7122a626047364e2b806a4c94942809103d2018ca2c8e2a9c5b00d496c9327251e22ac030806310ba4c940f494591cea38ae2d18e309c1350ac71294631c56385c01c92bf1c1202440f480631c5938aea3184eb044a089c129870322a600c470f803300ae38447158e09288e07a4716d4591c2538ae42b885d2252255c622928b22ae38ac714870f0e261d7c7168e190f9a4672a31c225044e3884a31871100ce454c70f803b284550ae0a381411c4511066fb8e7d088250ac0a08e14a85750843d38e7d0cc6197432b86612856518ca349309251e3baaa34c0352821518e70b8e212557019c955542ba8421e9c112822722a6518c70f8e291c4200ec94580672855518e113822522a651a476e8eeb0e22518aa34c035044e08948a9870d28c6461c76a5463806a455c4ab885d0c1b02440338e828883) (ReplayFast.packedGroup 6 0x3a247418e7b026e1ba49298e330b363a3226ac0af047a029c2c785431cfa385448181370b3638ca057d421047a029c0bc80a90b1e02d40578e7d0906089423b822709aa00c4129831f1cee269226ac0a7047a163c295942102f202a405b80b50a8639f42418477133238547408e891d061ba426a831f134603944d444d588ee11f415282bb1cf6135473f8073136e10bc143458fa84229843c3858e94c3163ca10823d014e05e40548e7d044a11f41138a6104a61c0c026827d006229ac8728af306d629e2535c225044e17548814a619cfa08f4053942102f2163c70a8561134739e48d08e808b1f029ca108477090608f42c7804d063e1e9c0bc80a91cfa11f470a8e8d13460d6415989029347013473c82fd282638cc09b83351ded240e7448e151cf24a3c746458f9c2a089c112858f0062508411e80a702f202a473e847708fa240c3d389a3055e0a9426b8a6105fa3a5c75384c515e529865258a749347120c23e83592826507c53580e51549240e11382250b1e00c4a10823d014e05e40548e7d090611dc18f82a5090611f43d383592826507c550458fa84208f40538e7d090611f412a87a706b2504ca0f8a9e82f31c04027853728a502a6053823d1cfa120c23b847d0152094c12a831f149205e417e858f2826166c1ac458f84aa386423e94071c1e0cc4526417984a6385c07280db14ba170c4cf40a988ee120c11e8179009a0c7c02580330152029c73e94391c2a3a0472782fd25b222ac48192011d0e15046624179844a089c01880a702f2268c2ec8a5a82f3029c11e81330b8a02f2054ce8928ea029e11e9421015205e470f80a71de20acc6fe40a7847a02a412a8e1f1c4605e473e8225044e029c47f8e41026e163c02680311346296c05989db14c206346f98e5c8b1f387c7118e7d015205e405388ff1c8204dc396829b065608f480e92d9114e233c70040a7847a02a412a8e0d1c3e3b5c3748e230cc6195c2c78e7d0906089423b8227055e0a9418f8e67203a426c8a48951014e00c42758ee51d3f1c448ab40a7a03a3b3c23b84810096029c72e83df288a0eec06e8b7a9c3f198c32b823d01520954706858f1cfa120c1128477044e38540a28e1f05660a9418f9127213e3b6c74f92378ada468602082fd23171bdc8add171224613da84fc6630cba195c330909f13024b1c482871110964b64984509f9daa3a643888f999f324b6270fc0a9264605e26fec8ff0cc619746fe85a69c1700c427585a682f308f405482551c1a08947058179055e0a9484f8e171c4e38a470f8e1d008e1bac94589512292099c8af83af1c22012c0d2509f9cfa08f405482551c1a382c0bc82a5213e11dc241831f0cc6195c2c7865d0b4a051412a8225044e449e2758031014e02bc5df509f9c463b5c7798ef1203a4cf438686e922a105e670586630cae08f405482551c1a163c73e8483044a11dc1138179213e388c778942f09d642a4018832b009a0c7c80e92d9198e229c06e92aca13f08f405482550cc6089432e8227224e013484f51279cfa08f40548e0b02f2198c32b82551c1a163c241847708fa0c7c8ad8033009650bc854832b06ba449c0a2918b024251228c5cedb1d32462c46692d8a24f449c70f515b8cc6089432e8227213f00c472fc4eb0b4905e61788e5f02f2399a72fc04d282d05e612a8e0d1cbe08941138919213e13ac01880330096449c0a282fd0ada05e474f51279c2e389c7148e110dee1c34978928b12a24524800c19504cd382e331823d0152120c32e847d05661c9c14d923506ba382c2d24e679c460bf480e4e5f9cce387a705c47d09024c34298927114bf112c0e78e0a800f15b40034a4b9d22131473f40a9847a39f4241847708fa089c1118e5f063e02a48008a4b06b204c40998a5f1cef39dc70a4a5f9dee29aa525c0a914be292a84fc6630cba195c3308e2105fa4c22800c0a91cfa297c5258ed39cf60ccc7464a4b8b463a0a054c4770906397c18f8e85047a39f4a108ed30152507c3d2886f05fa3ce496c88ab1206292c4c0941c94970514380804f1c1a269452580b50f06140279cce4506623aca437ce93066238d2054ce851cfa3b4c0a2847d09060d5c23b8e5f063e5084331865d015229a417e80d71d2638d403585ab021e21bc45b87a51d264a3474f40a9847a38340544ef796f2029c65f4e0d844a089c274804f006102a67428e7d1da6051423e848306ae297c23b8e5f063e08f433182250cae089c2c78e0d006202a45df80a719a93b4e52f823d1cfa508433182250cba089c7108e191c1e13ac2d58ed30062013c70f87a51e6a389a769ce8508fa120c1ab8e7d1c32383c09f833102d226aa52fca5f08ee120c72f831f1d0a08f473e86630cae385477b858f028a3b4c0548bbf014e427c7404bbf977e03945c040a9815e02a45b880e516c93b4e0a28225044e3b4a77bc145044a089c0278ed380623b4c73c82fd149602d44d24ed394ee39de17e8e789cc33d0c98e4a5f9cfa50842748a5f1c3e386438f8f3f1c521e9479c8e2694bf398424186630cae13a42c78e85047a11f49c08a5e9ccf0bf474c4a5f89d2089c11181311d0215b452f4e618cc6141c8d04e5f9d0a089c11291530cc6195c2c7823d1cfa3854113822504a6013401891531d0205142b689c314bf2c3405a8a5e9c1b13ac7414e0784a6))) (q (ReplayFast.packedGroup 6 0x3a341aa84eb1cee3a1c7394e8d9d16089c099814701e63acc8918efa9d0f3a2c2c4856110ae2174894895722da4c74755462986aa13ac73b883d1276089c07d91ad05e204cc314893711562174739c0911cb7019473d4629a35a04cc745822701f60c7417884eb1cee3a5474980650e2605e40488ea110aa21748788957128e455c314483d86aa13ac49d80891d16089c0008033007600e401b8e8d1cee051c306858901f60bc418e8e9302f23b2441e86298b4638d2306ce991cb21c0c900831d04fa0f4c168435592763a2c3148e7306aa00cc01d80390c1a38ae2c48e808c1b089c07d831d1d321c0428243559d16089c1aa860d1c5604cc07a91a101e638fc178831d120a3a1c80e4e2b8c1a0d54a088e2a9c7f15848b68e449c573a2c1138ee50b0646840a980fb1c7e0bc418e80611d36024445289368c1b0d540a38e2b10ae1832715c1471d16198c32e86570cc2089c89491491c563a048b6856101f60bc418e893728224c22715ce8b0e02162428243559d16005402a80531cb638ac2b080ef06aa44a48b68ed51c8a3a64737c1472555396e029801505e203b41aa9149126e39e21aac35512124a4c7414355844e088c033806500c23ab471f8355026138ae029805100aa088c07c81331c56215c048809500ce019403181e91daa396c74d8ead1cde1ba499a94351d9938ae71591290dd2504472d8e9b266a31149598ecd1dda20447734e739d16089c75e80671ce63a34048885710ba44a48a489571d663bec07d945723a13bee2b0858922da3aea759ce8b05e20c7449b8e949d1b089c7594e7380ce3a2c11381331ce600cc01d80f50b123aea739c1331d16089c73980f501e615842c482f1063a3aec8b68e95120a3a1e42589369ce704cc38880531d2a3a1c02a8ebb28ae1c4484e462992763a2c31481331ce63af476280671d1a198c32e91a10b493a36a2b91c09d0f03e41788e8c9ce704cc74581471ce6019c3888e871de6160c8d080f90066014c1788ea11d1b24dc8bc850c9d0f1c447458e871c8a46b407c803300aa014c1788e990dd6503a743c71100ce46fc9454e739d163bac772858323423a1c07c803300a63b541788e9b2516453449b4629927608941118e8d04aa39cc31494111dd61c3477d928b12ae2174048809500be018c0f48e6f03ba104476681f72436396a77dce8b044a089c76a84e900aa00c477d805f2551427e17880fa9e730c7480e4e458b06162476b462984aa3a2c1128227000200cc001803b007200dc7648efb0c5238d403f803109d238ac72c831d2802391476f4efb8cc6197432b8661044e4c2477d8ed49d93089c76e8efb1d4138d61138e3d1df638d2739c93b1d16089c7398eb380663ce2746c93b1d16089c75987131d1a3af476491871e7300ec01c8ebb1d2a3bee2c48ee9863a03ea746ce8d1d653b2601991869d1b3a34389806523193ace49d80891d163ab475a806725563a4c3819201063a014c168827d07aa3adc722c6e7238124ee49d80351c2924ee05480a700be24ec722807f1dd23b249168eb29dd33ba4710803525893b2638880a9230d3b1e38f89449c8b24ec722946e9d8738d41888ea09ce73af47618ec50e1a461a722c93b01921e9c745493b814e0224043808112760b3472281671199391605380871276020402f85971c8a3acc7498ea9264e3862723c51f28b53916053805f1c8a3b1477d8ea1264e38a2722d46b014e017c05494190e3245bc1428e1b867e38e249dc0a70102021c02f8e8b1276165c7138e451d8a3aa471c90ad1c3539167398e471c8a38dc9038e3c9ce73b1c42a885d21e2255c724894721863bea724ceb31d6a4a2c7554e278a3e4ab249dc0a7015224ec0408085010e017c7248e271ce639147598f39213d392604086630cba39242d5410b9c8239c47118eaf1d8e00d40638331021539260118e8b0ebe1c0c012872b0dc20204042808700be3b2471b8e311c1e1c4c01a809110aa2174878895723f61cf472586e70f9a3922764c0871d8e2154878928d1cf53b1e9428e149277029c0408087010a008c7458ea91c723b0c70d8e6b1d7e1c4c01a90af250a3b1442b885510ba1d7c395912921e2255c4c091fb1d763b2449d8a2f1d8d4ab62bf914aa4a751cc754520180a64802917c48308fa4a7c9c1922ea49b015c893400f801e06fa922c20501714806381831d04f146862c191aca32b053c0aa80a687cf1fa41f3518980ea0322893c3172755440e8c99290a1cb1c1c92650a983f247e20cbc6f50782065a84fc035250a031c085c10b10a93bde19881f107e64cdc8cc82809de322948af4edb8e0a51da743c0550b0246b2742c48308ee089c07a80f900a60c8273bc225044e095404380309ccf1bdc0238e1fa32a45c270bc1f10129381e38c92c6907708941138e068217093443490f1050a0a0408586bf037220ea706c713255138061988b929bfb1a1411d4df3a8463b5a535cebf1de645bc7574a61810e42a2525c8f3098d268e3759244920703945b848cd815211dc23e8657119a2ddc73e8e851d22136c34e8b6d1d0e4dac52548cd8cba195c358458f8cc619742d544d5919a0db211ed1c3241105e6199918922dd02be0f985fd267d02a60538e7d1c2a04dc0a08e3300ea37da053d4211cfa08f405381790152163c2a1852b015e13541528e151d02) (q (ReplayFast.packedGroup 6 0x8c39080250ebe11dc32b81a68867019c054809110b6238442a917721e2215c05384e31cfa0d5474583370df2198c241865d08fa195c330883d06ba25143938083230e1adc36087171c52453c73a932f018e3b0c41f82a725de05c414c83af16160fac0f88432907b02a4053807f107925162839253283e4cc241ed22d230e1c5c75a471d9d16089c07a80f30ac20bc418e918b1d291aae29a945a8c53158484f435586aa39f2306c71725b9110649d81f723ee22aa1aace8b066e0d541b886630cba1ec42d243719d161e9419b4355802a029c19b8e8b090611f41b8827f0f620d548b391eb0a5a1e941ac848108fa09fc2138ed31d1e39941ff8d6486ab0194392805300a20154019801b002a007474586f906aa110472e814701222154878916f0f4a398a220c06500663a2c220885710aa44a4878916f0c1a463c3d28ef88c1b014c74586f71c0511060489291028e3bba1aac0651d16396474c8ed71db20d540a3929124fe4be442a8edd1dbe43c43af86e10f9a3b8438e89450b4638f21b8c3371d161ec473d83370e4a0054053805300a2015406a801d1d16110431481470c1a0ac46f8922f06e23bca314ce8b066e005405380d500a2014c73d844100aa00cc314883d1be607e404a885710b644a48a488e10d563b2c9068e968d570054053805500a2014c3068df51d3217a423b865d08fa195c26b86ab1d4e131434e8dde9beb0eec49d84371dc537ce76c8e9d1da2251e37b933492771bdc84c486f832a063459f483d802a1c9400e8e8b090611f41588df124be29841ae8f3d16e606340ca8b39087a2da2314c015014e0144727460d9dae397480e8ecf200a3bba220c0150cc611dc32e848122ce47ac29687a5102616ac1ef8df501fe44c40908441028e397480e8ef51ce23b3c1dd83f71b1911061118b5b173e1a1425a849104762264446822f0ce22f0220dc8a310fa06fa1aac1f91db207a40f58440866f3a2449d80891d16089c1aa84eb08360cdc019803b007200dc73b8e450c1a03ec4378f38866f106c1aa893b0c520cdc70d84eb0a0e39dc02a940d1dad0cde49d8355083618a427583371cee015402880531dae3aec71c813b0b3238f219bc93b06aa106c31483371d160894113883d22a621bc80e8ef31d7e3abc3758e08907b3aac6f980651d7638f409d883d012121be3809218907b3aeca0f8e0c866f3a2c72280d5044e005402f8087010203ec8d68947063a04cc7238e9901223aac19b8e3c8c53106c1aa893b1d16089c278883d0c52005402f8081128e160c2cb91a101f604cc178831d0122399c74a886f1c19251e75f89471d5d18a641e841b06aa18a470dc5971d5e019472185970b46251e720813b2832251a314c83d0dd213c420d835509d624ec044848308fa0d643148ea91d7e3b140328e3f00a2014c72a82cd26323b0429385991c36335271fce8b0b06089411391a1006203ec099825305e2399c74a46299be6507c31480611c1a38be09d80909c1b215442e90f112ae4bdc72446299c6e18a4704c065130537ce07f8e050c5204cc0a9870d1d5e01946f9483d88360d54275893b1cee01447068e7d027620f472e85991c5d20f6726813309d639dc0298733010e1ba4745813b0c523824386895112ae4bc4894914910ba17a47258e3f012603e441e82f10b3224dc80e4e4d8b46165c75f8e3582763902706c93b06aa13ac73b805300a21ba420d8e4d1c1a397494585971cc538361aa84eb1cee24ec02880530dd2393420d80891d16383442b885522524524878887d1c7e13e49598e350b46165c80e893705e24baa721c5971d7d38d62758e7700a61ba40288089090611f471a835d14c244c416984111c86400474a4e438e6620f404384f12516390c7798f7f0a4e17d48f84e3581fe3822706c4eb1cee014402986e91c9a1ccc048809500c207e441e85a31c134a2c314483d80c2382472046298cc6197432b86612866453a20dc355127620f4314805500a2014c7068e350836168c71c86e90e82393600a822312a2255c894914910ba13e4048809500c607a47258e4d286a516472b4e4b9ce650c271cc2231d3239643758edd0e1a1cf44a88957229221748af8095288e3b2c0f494351cd9106e02a8e3500a601442758e8b08363a6472c8e3d0dd60184048885710ba45244ab82670e7a0f04387870d1dbe3b8471c8edc8837015471a805300a216c427580891d16106c8b6856102d603e41788e4b10ae21748a48957126e4a2c8ab8e510e1e31147294e4b81220184719441b84462414894885f12a2024404a915700c2018c0f4870f1c62392c20d91e89ce7063c1334e539d423a947518e398ebe1f3437f919c9c6b3a2c0998147027a3aec71c85a31d8a1c348ab89512252452477d8eb301f13836314801506aa38340998147027a381471c4e0d927618a40288015107a0d547068091012a019403181e91ca639a4a2c81f91d61383649d862900a6014402a801b107a0d5442e89571c6a39cc0328e0c9ce721744ab8857225213ac7458eab1c92394c3af872b188a455c75b870f0dfe3ae43e686e09c6b3a647b38e928c5320f41aa84eb12763a2c11282271cee18a42b085891d1a39cc743809110ae215489490f11df645b474c8eab04a6251c01880811c693a1e112822700be019401882531d2539ce49d883d0c52) (ReplayFast.packedGroup 6 0x19dc2c94e5d8d0a4d8a72dc49126c1396601a93249caf126c9bf4e5580864bf2729c03f217139460238fde932f01147ff417d82fa265a727c05524150b8612782e09c9b07b48f24e4b892638a2710c6851c41386e2578e1a8b7f1a242df4969893a25a2724c047217d39160399330988b01146224e43840e4e9a189c2b5062539060429256927b014449e4e3f89764b2271ec717066a1d643ca4e0f8d22383a331c7030cc50dc638283709c7713ac73b4e39857e4cea71bc53d260938d604391f09c63016c8e64e2b89764fd2714c6732815389633992972815388e33984cb2216502a710c4b51061387614591c69c371a049ad45bf8aae16fc2d54e1989160dac2634e138ce24f72708c68521d2261411c83f7106120ee339883a9c1f130409782489c1b20dc705c67d0d453826147879d2229381633d866d0d45380e0ed92fa905f41a411c43fb930a20bc1fd88e29c031a0c0d982389bef047c0b24df58712136a6f9c6911be3047c8764c5d8d462c2e81f8830953f18848804a6b897a4d12518d0730d4926f60e484bf083925a63f4882492ab126425d93be928b0d641ae80cd26e924663c684de919b17042c8483b81ba08ba392c7510f751c76251836505ae131c23783ed06811b0603c82ab01791aae02682b7224d198e029831d04f9102637f945e880f102423484068cc300e437591f88cbb01448d592e68c53019497b458fa2923d1a1b8c0590a090cde37d861a857b011c37b84f8844f1bec0d3c5230a05042e2ea9168819301dc0bb820503c502a61e08266814f1c044b440a380e6470204ed2130509026e2de91d481330fcc1434005819237dc002809900ea465204cc0050e3a0cdc7458663044a19741138099014e0af404d8e0b1cfa38cc23e8255280e2a7c1988e7a81371c7433182250cba089c05a8e0b08fa0954a038a4d1cf638cc1988e7c8133120c32e847d0cc2088c03d809d00f201dc04d809906ae185466a8c5d0c510016745871d000a069c053400586e21c7419b8e8b0cba198403d80790146028403a80770c2a1aac054810b235a1b042c4858f00091aae23e848306ae088c5b38b39169e2dd40d986298c5239aa1b8c3370cba19841b880a7015201ec03b86150d563af47358ec10bfa2f0a355c33706e2029c054847d00f2120c03a8357172201ec32e866100ee1854111862916de027c7ec46299cd20cc4718458f844e03cc17891ad0ac23a2c360858f0d56120637b862886e31c740d38e8a86ab1bdc0238370866f0cdc1aa807b0a5e13ac38e8e77044e0894018883b247a1474307926f090211f421387250e3a1cdc466822314ae02c45188adb13f606c473248cd817602f410a82ca86ab03246fb8355119a2464331865d0f3e169248cc2230cc6197411385a7232a04c2466d18906ab1c741aa8e8b090611f415e810b014e01e403a83571232233473e491980ea38ca466c0791cf64034198809b17211c96a268e888e3b005402480a68d83089c18e80f28d573b5475592e11c7918a6023915a8b1f3a5475d80470e390dc662283c120050d560648df70a820d54053809d014623321aace8b0cc6197402481a7029e169a19bc0c91bed0af60ae91a084e3011c37b9170834f089c07981798f0e03d2085c133234202a2064ce8b066e1ec406481a71d0503260648e7d06aa0cdc74584eb1cee48ec15e810b1c0a04cc72d8e8109d639dc11382250062094c0bc803b01222154878916f0b4609c20bcc1791d55042e27583551cee042c03280611c6d042e27583551cee39f41138225057a00c412980c9066e3a2c91d87a5021505e61138e9302f218a473342bd81920cdc745923b09d60d5473b8e7d044e017c04280810d821e94a0f810b24020c7415e80fb0ac20dc401d809110ae215489490f112c213dc35b828525863ad21b8ce6d1d563b7476587192335042e360827102163b5c535803b283109c61138ea11dba00e4733809105e2215c07d91292181042e113810b05e203ec2b0817922de255445941799d263aac01c943d217d042e0bc8e931cce3aaa064c10b1cfa069c05380a900be3a2c19b8e21006a024442a90f1019201fc756916f0f4a3baa085c3551cfa069c05380a9021609c402f80251d160cdc37c8089090611f43928e77010a0204855835702ce51c404888570b1e0dc470c8e131c1e3bdc70e4371890211f420e822306e23aac7348e3709c215b406389bd16ba4c0c5d6437192320dc473686ab1c61163e0538023004a3a2ca12858e92333b2c71d86ab8ada38021b8c47d090210a41f98ef7083a38f42b68bac8217017c0128ee51cee0214040810a84e315840538025015239f41aa8e8b066e0224241847d06e209c473b808106ae059c5c887a5283d09c6053805f0152069c1384371a2ea1584053805f0152069c19b852304e3388401a8270834f0d5419b8e8b034e00d401b83710d5602a4a38946b1c22388c91190ff1c4a38740fe809510b2246c96885610b711aae0d380391cf23a2c1aa81a70076089c18e8e2b01f50dc601c803b044e1aaca388e990b063ba20d3c06706aa0cdc7458227034e0dc448c86ab0b0646840a980fb02660bc418e809110aa45dc7618e671c7a0c4476e491986e2246241ec2a724011b060a38e34886700948d241a79d160cdc21980a700461be439080250ebe1b8424086611bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x2224100537d8b5616a42ad937ca31312fc8c450038d0a12d4874898520054dd63f7861ca6c712fc20f52f98aae17042d5879725f142769b083fa9d973b2c84e8d76a4371a0c311921aa6c3227c237534185960b4c03c913e9dab1e3c76a523da6820522397c6550ca21cbc2d2482b8cee20aa84ec36906ce34fa547d361213a12743f487710266209441387650cee03e491e8d3f151e2a2c6a684531d96037478f8f210f664d8c76b482b8f0620aa9b0d09d1aee114c60e81330ee2347406d8ecb091a2abc555849d0fd220944138677214e03e44468f1f11e61ecc9b093638ee61df47498816a13b12743f4882521321d949b1909d247b124c06d836705ae384c77acef5061542769b187e9093a209c33386550ca220943be877321321dc4259923d113249b484e523d8ee235345458a8f111a48f46a3818307c617141d386e11d1a14542d25363893a42643b88d1d1c26222c874926d0fd2127441388250ee22abc55586550ca21df46438685096a08ec07f936327363b729b1c479074e135c74687b50b550d0e25988c506854d867608d6d085e131a9adc07d03b94d2616b8306a68b16442c6805523954cee3478248a66b18fc3a7881ea66346f400a91caa64b15ac72453238a32169275cc6912271384e2498e131d714c26428898e9083210404953058ea21f0a981cef5060d4bf62e290c0a5f317042d5879b0dc21dd4382858ca5ef0b5c44952ef896643a41fd41e78442085c31c81e6a5d733741b38ccca5bb1cc440b52cfa216132a443c5df105f1a0c4174203910e080a961c67125854b2e92f85aea593071c97f52c58ce21234961c18d04594aa63d1923506ad0f3e23f83cf06413ace7598cfaa4af114492b527f831a4f5a937c01d005e067a936c4bb09b11fb624d87ed0f16209292bc0c30936136423c849b0fd225a418b83e0a3c31fbc0d491e0a4a71e143dd523d81ba08aa91dc79f06b548ce2e087be8fc717843fb87e31dbd48be3bb9232a437177c41751df896a1a148ef93b0a43318e430c417982f20c7a906d06b00fa43b2905cf3d048147ee32886550b5d47de28991f18d1a169285cc68d217147a60828f72a3cb1cc403f829aa39b262470d401780ea02e400b8130a39347a403b80b8a37f1a0c25a8e1b0376477a8d6c8d7111546ae3488f3d049216ac0e392cea34b18e410f51a18eaa0b3a8cdc7ef1069465603c9234a31b0b4c165918b80f246e248ec0791239221646b88848f030ddc171913a84e71e04139513b898244ea880c623220146263ff81db084145d60d88404a2cf1a1489b515b81064a828aad2d30c29451e06e86b8a1572fec2178cf0a13b31dc1fd8d1c88a71dc484e836b1da6114c3f48751103e18fc6a3509d88ae04cc3b8909d228603e43f4914706fa1d4440f863f2156351a8a3c49d0fd2209c32a865112d21df48a78a6704b211e423f83a727fa39f43a288170e621cbc1ac87b50b4944ee3cf913aa13b1dc48a387e90ea2207c31f8d47213a35fa8a3c771228d453e24e87e912d245363be8edca28f337484e8ccca287127484c51279e7a43b23b8c78512d11dbe94b82288d731dc435c876ea2471a3471a51158fde43f63c78834a18718fc80650c18e9e153a84ec0db093a25a484c909d0eca3bda85fc2eb245142e67688614a15b3bbc41d50ab81b63c7a853c6772139427e24684c6a13b123475c883b1c26353284cc78309bd41a6246883aa07f01d403e8218a03b083c835500d8eaa207a755ceab1321401e28985a8a00738849a482389fbf1a443cf8fdea00322341b58fff91e613327efc12f27bd3f669d891431bf93f560e58e0e9d771a349ef43fb8d0a3aea1a1c3fb06853dfe0e392ca913b01d405e484f909e22727a3c7bf0f721d441cb4f3d8256472279cc39911c53bee258823a9df308941d290fc9dc704a47714ea9820a12c47544ef7a79e3bd646088909de7020c14d4eefa2161332776c1c91c1d3bae87584cc9d5f1d4c1be8eae9dd343ac11d4ee78eaa401a772c47f08ea0f82771c12300613b86835817f03c53b7e1d387d49dbb0f841f1805704f13b665458a8f0dc13b5e69a842f18193b563a787b89da70dac6664ed18cbe1692767c3591d8a0d722dad1110b6a1212766c4a709463282765c36906d63472764c053200d3b062528ec0880f06a413f84069d8b01fc91a4ec3a2aa3c7c82081391ee93b062518d6c9d7f0e9c2424ebd89d213ac2a34ebb820a08ea75cc83b1bd93ade4ae88a69cbf13b472f43c989360f248534eb580aa1412759c36919b93ac603c82969d5f0a2c05b82d09d5b0b9c2ac4eab91ee132a754c68304753a9e253823a9d4b23dc2664ea38352086a750c2e70ec53a760298fd49d3706ec34182389d330df473e87ba9d2f1b847498e95852a107a72bc3a31cad3a4e3fc87fd0dc13a363cb879b0dc11ca61d187289d1717143e04e898a26151a743c68d0b5509ce24d837704e63a0e17183209d0317143dc4e7d8f321e7437041bd80de06f273dc4b1228d39e602192f8868f0a8c1a3410b8a86042a73bc0651ded191e389920886bf191c1af4e7580ca513a739c03f288139c6036926c87a30a9c1e84e6d80ca466a704c3771c1137d625d8df4953f19ec54f40a98dea02a26ffc0391bfd39ae033850c9cd3178c9e94e6589324efa731c037288d326609b8c988b27) (ReplayFast.packedGroup 6 0x54262d98dceaa0f22347254eb58e023ad2a82c13b026e3bf2a22d4452a063c9409a8f06aa0704e409e8efcaa0301ec02680bca9ff225c11c54459efa3c340a18f00a0833dd4a229040a7c719fc9f18238a9fb013444e409980de0262a7dc19b03323cf2a73d4f529cd53e61b58c5297072e4c1b28b82997f0d9c6ba4b6d997e2db28f3c75323cd53de47786a4a9cf31b463e836716b12db66698b6d198532fe65f94e6a9eb53d4633836916a153d61b2836b16a553ce33f84a729e31a9444b823aa9df12c4a164d798b6635e25b6c36716d953b662a836518a54f9633f84a727c9539ea738b66997f0dac1b48cbea9d70da41b58bfca9d319ec30154e786ca2d92a72d41d24563a6aa71c11f0485538601080150349537e08f93f6825f130409754dd9c96442c9d554db897e37caa6cc19528b250723d1c2950f460d6aa6bc4b92259429e0ca90a7283937c634884bb1be153561cd94aea2eb12b48ba444180761102a69c093114a45c2219c46d08661b82a68c70304f94d6e013935aa99f33c4673842b19f53c0e78f8f03026a3dd2a66c20b20d5009e0138021026110ce219802b02611e2e3c587e71049532e6d88c2b0c4636ca096c12d06b54d4e2489352a8d3117c10f53538ce24d4aa29c1c328d11a66a298699046153263eb8822a55312bc95443fb89660feaa63c7d70b153f6625e8fd8a69b4d349d08824a98b1ffc0ef54c38932522e25b948aa9830e6c2c550c7867e431aa5fc489078952f617b83c2a9570ea4a5554bb841a2072744c6351d1152e624484cca96f1fdc2f08612a96b1f5c40a54b38fee1fec3bb52c99e7a4b2401854b1831e4f5a8bac89b11b645d2a57c2d7091e21128bac39b085a45d2a56c6c90e064d02a55c4491c3952a621683c4a3c312f414584b50d0a38748f0841e861322fc42283b70611529e74d8d0c9233127c48c54a5893e1212a06c0d5281909b613682caa947117c3a882d0a74f062c0ce8fba8b1712442c5941c88db00a40118130868311b41cc93a7068110162168404a94312ac9ab5479892251e2a4fc18b092251e41e1511da23a396aa4ec39b1125526e248818b214e396aa4cc49f0f1a114c88652bd8f0a114c41252618ca24af2755c4a91d550b2693082c8a92f10b41e152a98d024aa2856c48d215952563e1859b0f75524e446941ca92310c49678e5aa91f094c12a82caa91b18e43ff881ca917111426b458b832a162a889c4bb222552261d48420a88f511c47854878f06208a7b5c71f1ed550c627484ed2862164aa42c899111a08a23c4c6770f1148ce3c19232a9070654787544f8596513c1684e0f84b60f1a203ce0f080e48eaa40d11d04510de625c83788f131e243f388228d8719dc26f88270ef21e24361538b896e4e2aa3fc29108454d1633b87830aae4d1234cc3bb07661a6418352af80a24abc9735453891e514aa3ec391225938a61cd88931c5151e646a88baa8ef224c1145475876a0c1aa38d47114d551ce1c886b4a8e311fc70e546f8f3e4f6a9bfd37f111d51ae1be913aa5630144958546987523872a2dc4a31c315166445888f11c623549d4545785e6238aa29c88b1122238c460944ca89f0134326544d88da0ec4183412f91ae238c16a8e0f025e06a41ab827f0801512e179846ea8930ea42425447a1d237f2801d22b1bf93f668748985200611fc7ec543d8ffe073c92d8a61243148ce3cf9232a83b124433881950459506625184ca9fb312d47ec4e9b895a3a6aa06c2d5064942ae446822ca14f223c46a83c2a13f0e048d44ed791aa226a2c5d11d0789006600c80210171114e192832100a6424a226c029003603d2137c453089a162c3b883a3093a1fa421f914f07c60f8470e826f01f9162e22691330b15384e9158e4a8b171fa42c5943d08a6127422687711056209ca068e131e3e0df48558cfb1d9a427c479888d214d384e2c587710fd21274415940d1e6650f42299419283a11547908ed7098a32ac6de91672456384aa22c13d1e0550f622693a389721f723efc4b9070244b23eec49d2745114ea1e845328891aee3ef86bb0fb9511622b94371ba9510624e9390a87b113425c8e64a873122c18454378fd24cd2808c1b1202150d61f1805707c150ce00f801501ed50c6015801d01e538462578e11111550be34284b5047150ae25a8e108d8301243604dfd896a37f2a12c63f0aa14b2e2178e1886c303fc1b050eba1d6459a855d0ab19f50d869658360a8471e7c9ef46058c8a1812a10c4a3098d507e28991558d1a455291dc12f2475507661f836b181950667698cfaa82f1e3c07f835aa7674ecc1ad541384fe06a420052dd8e8a4b72755ceab1065034e17480d2a823095c12a8358a1cf4ec425a868521cd503e147835aa18318fc86052a98fe620d20ebc98503ae1e3c9d841d7895a43a44c28dfd07fa03fc47182d506b907460eb81d100612a3e547808306ad0ff625786851c420ff411c4a8fa5520d72226ca8f08aa1132975c6770f062332226d2eb093a1dc4547844d02660e5c3f4858b1e3e20aca06458b8ee204cc3f4849d12d2209c2c580f8a81b036c06e8d4ca5d71144547444da5d61134765540b831a3c4aa00c7531d154f4e4968602a77f178c3324ed79dae34fa893c691220a449a9d5c48b099908d687488c5046a0d040d493a784fe10729c1c89b26ff)) (q (ReplayFast.packedGroup 6 0x1e1407a8324a8bb1d3ca2e55ff816a57fab04c39526d9574631f95d0ac0f00bc00e81a4ac0b0e8cafe56038f0a4eeab00d60101860e44533560188b6299a741c7851d053b763f48edcabe312ec3ee4ad595aa57c2affc5d90a9557f63f4941b893a0f8a599c5d928352b5656a863f16312b5658c81831666065456a84572b8e02cc11055fba21608b2afcc5cd20f157de1d18439096e1072afac74f0f8557ce58680e514f157c6599818d14252c7e58f818d1405418e83f90630bd23f42af7c6a30d4a5714aa955ed8b661a927cac7ef1f29560e33e9582aad30634ab455ebab662bcaaf4cebd15e54f3627684e92799579e15f827aabc319d427684ef2bc144861b99120abc3088caf0461583961852af2c39526f125b61ca80c290e325b4438810eabc70bfc13855e18d161992904c70d2411577e0d881b714853e5627584ef1f29577606e8a7eabb706cc7d652d7a5ae415aaecc4c121d9397e3448e5eabaf06347e255d5849e0944422501f86ee407a748ce9120f13af63a785c51d79574e2e395ccaba313ac2748755016e1532a0dc4eb09d2506aae6c4eb09da1a44ae655cf911e248c2f755cd823e169aae5c49509b5572625484caab8f27441378ad4ab8b16c4ad9499d933a16cc51c4e919d221a9c3549104a9a728d489b8adca2331bc4a69440fa2322602205c40f08153396672818d17d9570e03c9274ab8304d404655bf80c204f4048558f80c6563a70fc0670072387aac7c03903e2024a738c0c7026a39c27f7c68b0d5d17f6377958e8bf717ec7f785ff20dd17ee2fe85fb1ff545f60b8917cab131bc4ac448fd91fa4c92adec6eb23a139b638f81471cd913e602384f8ab1719d4ac54e3b80b638ec972497392e61aea8e1c713028e470aaddc215017d491603b9244ab73019404e55b7866618a288bd17f222e455a32cc06d02721962adac06d2525563e020958eab671d3c75e55b187d617d406455af929e45dcad6c7111cd556ae033803703ee024a00cc019034556a640884d8a18b015c86255a782c2030245cd21325190a2645c8288a84f497ca138e34ab4b018c0f89294ab474afc04a55a1807616daacfc1470b7156769338092ab370f74331526980ae49a2accc90f2525470e39e91c3287542ce8599290ab2f014c18a959582a246eaac9c6e523f1519e02d9466ab2300d40a18090ab1f15c427b558d8ff6184a86fc52f0c1e083486f46ed8dda179c2b584f2ab171264413558985fe45c2ac3c06b06620272ac2c079009a0a9405e5583906e4e3a390c7210e5a0b32ac0c6fd05720c5c13b476d8eb20c143b6409d8e2602729bfc18d26fe4b0aabfc4970716136aa8cc0b12a31119e2668467068955f6253867f22554e4624e8675272155ee34584bb20d555e60d89137085a4e0aa69c2ff29a5496603b804b24b155de45290bc91bb23749125173a2e60232abaca5114a610ac5275289806a4a22764c2b91d9155ce01c8090a87701940484ec9862a3b228cfc71f233d49062b8804128764902ab8c71712953bbe77790d8aadf1884702556da5f64e3aa70c47108e649f471a841ca78353849e0556b892a551426b4b0b8cfa2c2a497c5e7125d55a61159567a24a1a82ab2c4991049558e22e9334aac348ac11c555f9cb648ac700545389324262a28c7790ab15016248822ca3cb01fca144f7d9efa16a28a0d1e52281494e2598c5ca1870e2c9294eaf88be430a223c4471d5d4f8601c94508f17127c3c550bf888e514a360c15b0d8102a602180a89beb125c6fa48c989225012069c12701a51e863d090be8907120c002876508ee0c9238ec8c90e39143e039850e89eb138427a5205808e48124a2d411128943ee34293e099df06a467747c980fa1f22457c073115d389627090fa947f124c712477f81561dfa4e9ca3f0c4a274aaaecdd10c4e30daaadc4af1ac50e9624683a4aab312cc50e504d8cfa4134351522f8c1e48baaabc493045d555698490d8aaa72c543108b10aaa32c5456e91bf1469553e00f801501f54b3e7258d2c874b4b3c117419983320e92a77c10529dd55362538e00a2f7129c8bd554b9ac646fc6ba55499c6a16a277dc1051df554163468614a45f021428e5041803e00540794f038cfe222c44690e9128608ec09f86a49e033c0ca828f0102823c327bece870a393ad62c48eb49e0f41047838f01028e3df2176c2ed0ec50b9e37082e7245d551e33e912aa9ef124c11652fba9ee263a585cb0b0d4945068a092fb2791551623c847107c14fce9c293f30535550e33e84a9225554d61299534aa8318fc2a7553f8952416aa97c2552a5d46a624a91a89d9f11fc1d18eceaa7b44c4168553b982e43846034e238926388a991c68d264554e633e86a4aa6f1234117553584ae0c82a99c66b0cd2375aa98c66b0cd23602a7ccc5b29f22d3aa97c4eb0e6638d43f186e0aa5b189c6f1552b80ce21b2a94cb430c4e2ee21d2c5e30749549e3358669178d3b46768861caa4b2e0c5db5523aa4630ec3128ddcaa47189c3108c3c879f126c1e755218cd619a458f551f94920dac5294c5d8cfa3172a8ec6770b19546e3be87830a0954661c9816aaa2f46dc309551584a60954167551396a2392c5ae5511aa1e26ac1b289a4aa1f0dac1b48a68aa1b392c636550b81de00c2807c4b119a50e961d2900e9e0f410409d813f1e0d) (q (ReplayFast.packedGroup 6 0x47c2506c48d2b91280e2ec802b09d616a40aa96110f82151483f49d7a03a49b221cc4b70871270e7d490c721a126de81d9089067e3e1a4d6c5cd2369103601584eb08191b3e25d957e821b04341c586b5021a0e2c367801d0186114413d878526bd119e2ec84668d5319f4af6440d8b9a16a20f3c39127150436206859328a6079c4db810d0b62009400e94730172270c33e866d0d42250c44689ad13c21aa4ab48a849387187ca2e89f2936f173408649ad8926392c58f822c86ff0dfca6149a989264b0a4c6c88d128654e221cc43911bd1b76464941d14111b6e25a8e0082fb05f424246d78e9e2072219cb2d1c362b9a0f3c95503ce1b5c36d86dd0d9e4de41c08433021a1ed401584eb23f64eea4bcc4992361231e25a909c83cf4d44086937902c21b3c017802509324d0c22e8e6512aa11e40f38edd2c0d11f6090835a88cf1d3c3e0410d821a119c3a88a5a88cf0434233839114b50436086839508f91aa6aee89a88d4f1bbc920447d8e9e119e01587c0881b00ac9b984eb09da10343548978881b00ac72f958b09324dcc353910508fa56a2015c02b0797476c2c943ad8bbe0634107c35f11d100ae3c78ed91426119c463820f075a00ac00e80f50cda1a6caef8af6875b270c4db866b0d35083e3cf88c71426083c08689ba841f3b64463802b003a03d450984eb004a083c09892391d860bbe3d493ba841f3b64463802b003a03d42338a1309761a44abf906b0796083c1d6840c841f0bbc10793ac881b57cc7ae43cb897655fc76c88c70056007407a84671426187c1d695f31e490eb625d906b05de231c50984eb09d2280c2a494cd01850bbe46384670cfa284c275802500560bbc33687df026248e49dd87a913ad0bbe25d82230db600bc36e802b2afe12643ef912d09b20bbc3d48691090a559483583cb081a0eb2463ca132b9a3b64509867d08ce231c4c68837135a0e5433689d78932522c9378a0d13ae1144afe847909ad283630f95b313e72c4431389fe93af1a844a0894321d222344eb8a09283a27b24ebc8c9144644dc55949ad8cda2bdcaf5861f13f2299c57e8ab92ad21dc40728a74933b12ec896498d88ce2a72463ced9118e20dca90898c918f284c2338ed90f1e267407f95e52a32231a4cec66d133a43a44a0898d1426119c33e96190d424de430f95ea933b19b44c68a132b9a58646fe93791459263650995cd0f3e119c33e878f25f64ec4aac8832918f548452a869b906e54fa233ca1308ce573476c88c7161a231c3cf869b0cfa284c3c784eb0cd628d49b293b1209a263c30f889f047608e407f81a922aa554a463c69b14263b643c7879f118e28e450e866b2c25231e34d8a131db21e3c25a96112a424132233c69b14263b643c789d708ce270c335879f2c2626b2233c69b0cfa284c76c878f09d613b42d9879f154a12cc419898d131e2644463889f11ee0fec4ce86910b4e03fc4f98af706d2119a501c4eb004a007427487ad0722152c2a3820d017127ce3c7869b0cfa16cc76c879f154a12cc419898f113e262444689d7142613ac00e84e9005619b407a93f1209a0fec53f84990c3e26741c5878506462c642a484bb09ba135a34dca131db220dc34d88af021a275e4dd85b3161904362758025003a13a4ad9874f0a9651cc08648af9e0216cc57b469bac3220dc5098ed92bb64de434d94c324de2c7c4578b0d0c6a56ca457cae114061b5c01780250dba078c4008b230fe606dc7da469b9426586441b95db26f222bc937869a915f573493786d7005e009451e8a3513ae530c3cf818d0e9e077489f88ae8d3758649bc869b0cfa00bc01284e9046627cc4ff8b11031a530c0ee8add29a606c444c8fb1111a15b411549f3896a08ccb0c93790cfa284c36b802f004a2cccad986350e9e077c3e189f3264228324f9c6cf003a2824a61878513e609e47e0c4510fd255aa506ca0d04722264457888d031a392c3c28a84941b08cca618a0c915f13ac2748fc11f8e3efc7dc8fad0dd222baaedc02f004a57acae68af3145a18fc31a89f924de077c58095db15f9586641b8395072629524b6c44f12d92a7683c8a13942619b4b0c85b10f1e54fc54e905aa6bf125c9af957eac3f12bc82d561d8cda2bdc57e89f901ba586e3139568ac33284c2e29617906e2bca780c837136d284e3d787a71db2007401585c50b9a166c07a80c32aca009400e845b017a20447808a12ac2b0bfc24050e781fe439aaecc11d2bb1584e259904d2c23187cad94a9d89661e7c54e560f81aa05a2aedc18d2bb558360c68f0eac1703540b35601894a1332aefc0dd1e4957460c68fea95d719b45334a0dabbe2bac0d98a2693e7275c50689f329ca27b2abec66d091a55f2101d2c3031a080aae3c7d7163150c683984caa79b03947994ed9a79a2464a184b298c4e1a84584d12525852b563368986955f063cabc4a678d4244944644a13a8ba26ea44bc8970d4127460db937e8c2b201431a81df084513be27584ef0c721a3c30a459394ce2744ae38ed914262b5427684e92c02124458484a908622abc479888d045220ec06a859316512c6624f87851049299e5338b3316314dbe24f936ea79b175433b93cc9db32c64ae88a66924b507449285f0955f580458484c706c6580458486db0dae1b3c00e86dd005627441b48e19155e3b641718919093e) (ReplayFast.packedGroup 6 0x560c543898b0c4a21343029252a087405481182fd2085405618283012029434625e846d0f663e0a863c37d202910161cd8404a13b10aca6050918516457271fc07d010a48e226cc26f178905f61ae94111619026e34685130135033e25d868b241a55ec71f822309324ef489684d9019e05f221ec3a3087a0f8a839c67301ba0e92831c4a506ca5372775c4a706d23bac77d501d85d651422c8c5c30b2140660d9862527c5400608f92fe9fef130408e82409fdb45542d481a91f6b1e3c8ef4fb189e217ca7d4c6250d45074e2f181d30c2d3e563128e049f2719b47064f7f81b63bd49f84f6b891a036c800955699fb12a49d54a7f906e33f2276c5132a090c7e1718a7f06ea0d5c88784ed063d21c643887949ebb1234afd8a0c9e7b43a486b4f03a70608e267ec4a918b924963388195124925f60d9921a8fa700e40a38cfc815b1c8c3e986e0814302b405080308dc71ffc0e792188c231b8c374861b20310326372921112fa0a1c7f6902907d601dc0bb80c90a1e184480d4f018dd2019498992949dc700ec032943e9dbb0c040734abb819a014400e46d583162aea369c6d3087e0e8c36a86c916013b66035916e9d7b010c39e92f112a2063c7c944f98dee17a427c4e2f80c238ba74cc1eb14793a5e37b8a3d232613e2395c75f0e561b82749c061006a5702748d0771f0e04f478444d1829213441174e8d8cd21a8a73ec7510f81399e34284b521d226146fe883301fe1e3c2df440b8cfe53fc35042998e5a0d3c20582989ccb1ba438685712545007600e90ee85cf00741734e5f803a53ea0e8c01d03a1380600e92c89b7f00747bf4ce5803a52ca361c01d0d852cce00e92f8965b00748d54b23803a4df258fc01d1d192c5600e920a9623007479e4b0d803a3b8a2dac01d0b69251600e894496130074a2f4409803a10223bbc01d0eed2c0600e8e9695fb007473e4af7803a3a62579c01d1d25076600e81d895cf00749fe4775803a1dd2570c01d27f503a600e80e88f9300743e442e5803a0b9256ec01d23391b8600e86e0806300740184acd89c655c24acc71300ca1bac01c8acd248e2564049842d21224c3a4acc6eb12b12b363898ac98dd6484a18dc31b2b292ae6032932913b522760ab889c956704f48c34aa980ae3f72552c083047e106489e4aa185424b9254ec1472b452a5e02695e694f3440c8c74a559ab2348c1b38b9e948701e41559276947b00e40318092946b05dc102804b0b1d289e09f810e944701449024a1d88565062509cd2701ca36a2504c1fd1ed527e603c82b324ed27ce39382b3232927b672991932b21278615590a293b70194ab949bb8dd60a1a04ec33f00d602724ccc15b242922be15795ba8e0704ec17f8e668dbb1e7c3df4689894e1234336822f111a3c0c7ff45a5831a08aa135c01d064a0c84066826a81d70074075950a8b27062c67244ef89de164c68586251a11164e31386231a1913be5fb8bfb0c422fe2274d52309d113b600e870328bd000e6fc8003230d13ae3d8882489d3377c6f08623187d10360729482805710f4847402588523f6200ec4e90b2619b400e840d0c7e00ac4a084e90b26009441b867d0db91036015894109d2164c01288370cfa2c4433486a514262952015c01d005618fc75e402b89d6007401284e90b262614ac187ef21d213bc86b81a9243212a4015867d047603fc41b955108962c443348a55129223dc20689bb07f613b45508a7906ee3f62277c98509de00ac00e8a350c7e00942748593130a3e54ac144ef89d2164c0158a35003a28f4334863f004a20dc33e95ef1486250c3108e1b111a0f9451390d9283a10a40c19605144513b601284a909d2164c41b843386d64eaa1e5c751102d00ae1e5802b09da13ac34885a50b62007489c913309de009441b866d0cfa009425486a5091a25044a189492256261444688f70866507486c95c9030610a434d86892bfa0e64471832f1552386c54b4689959a386c559410d823a4fda012c10d003a2bcc31f95e8803b0434012801d09d2164c7808ed90cfa20dc457961c89d31a2433a91050d6211dc41487650f6a001200ec01d0b264dcc748801d0b2600ac50e43e58cda38348398a0c805f0374787401d821a00bc00e819f07ca27e457e818d1fa10f96017801d033e13a41f2861f13e626648318a08933312a433e848d0cda52444cc89431292223447b8a9d1419266630f86ddab8a1a921f2c02f003a067c33680250cfa38344a18949111a23dc36e8a0d08522a744cc89ed27de1fa41f289e104d2276a54ec429091a4b0c2178ac92c0a2b9a542cdbf128529fe171837506b929d62448a749463132c3358a3094eb10c42654a5b831a53da51cc4c1269d28b68928e0c94074f948eb8335209927fe34795d8804b0434015802f004a280c2c993730c7618c430f8af313fe2c5458885df2bc228d40ef84a7036620bc7fb882d1ff9280e0868a0315e6574c0868a2d096a27e401584eb005e009427685c723ee16a40ef8b010cda03fc31281b31c0250b47fb889b105a213454f8afc940728e45018a35021a585c4ff802b09d600bc01284ed0b9a169434681df162a06cc7fe4a03906e13ac2e384e90e9e280c2a54a398d2228e252ac6a30c3e57ba51cc2232ba627fc8828667091a27cc5888b091c1928762d88e5e942700ac27584ed0b62)))) (q (q (ReplayFast.packedGroup 6 0x2a04a0e888b21d2459c9bc89dc90e7095c12c8499090a195c9e3800490431a8c89295568eab062c7dd82ff1f6d1b5608e83568d071e3424f95348c2b177c49246118c4e575a302c223097622d22e7c19513d116d67f58fe9105a3f9a0bcc4970036095c1298029071605e4a9a41df84aa008c016825903be4d8c0f1451d9d4650ba24ac9d90593095400d802304a60b24a4744818fe61012212d37126e61b4400d863b0a0600b431e81a304a610744fd86d513723efc7878fb701ba036c240441d803600a4079891908990f7e3a8948e87b7073c92d42cf908a292a11ac4912921032600d802d04b2094c0cf83de812f0ddc741408b8b9e1aca005c25904a6125404b87d7001612741f0400b84aa125412c83db083a0b3c0648089012e1f5c045800b0266006c0118a6d046a4fe44de80bb084a147454982d706ce05244398875118a22fc3a9948f07222ad49e784a50eca0d143c7900d0a821ee228ec08b092a0b3c1ed800b01920224536913304691096011802d01fe480a11ac25504ae287c11a84250a3a03fc1be83568a3b48f46fe442584aa095c1b19380846b287c12c8a930b6a0b5c2588367029208d443943db859e032404480970fae12540058253096e12fc25e9545156a287c2da8a9314da0dac91e83fa859f04cc129800b092a025c2128f1b077a3c82140c751103d032624a808b04a609540644097892a022c12a8253012e03263a882ce812f025c00584950c0a0f6c09984710db2095400d802300520324140925b0a3a184484c80f68c233c747908f271e4625dc78b4281812e04cc00d8023017607a41f5800b092a0f6c25f84bd08e21b6412c8253040a073c1ef851d050210947908f0f1e463c6c1dd88dc850304cc236825504a640b48098f7310423ee2064c255003620148508422812f022c24a860507b612fc12a8023005a22a405b861502660f6c25e849501160fac25f8755291e22a405b846d04aa094c04b902d202640d481b8f730dbe1d047dc894f019245dc29295b52061025e09983db097a125404583eb097e1d54454846d012e1494140921d20cd0a063898741129e43c4912924700d63dea04bc3eb0016022c24a83db097e12f409987550bae22a405b846d003600a404b87130e82253c878924700d63c347bc80f70ac2446a04bc01b005a094c1f5904f20f640847c0905d0d0601ac2c788b1012e0a0484081050ffe274c52240c992ba01ac30885470f6a21ec064495d84aa006c0168253202640dc817858f28c918461298713248e43c44a7873d1eda1842454c25504a6468243dc06b1375032612a8253202e404c8108f71204601ac0644821877616d21edc605092a022c005813304aa006c12b825900520fac20f841d01e638542428f2104a63c6c00d880510063c9ca8a8f290dbe3c3c1ed820523a51b7e1dd915f03f621ea341d04f20f6408482e90051f8d1816099801b0052002c0798f2e8b6b287c0828a92892b1124045425faa220cc454c408b9492002c12b8259092a38540458a53096e1264242408b8016022c24a8f211c2a04cc36c86d10dbe0964261836b1e3e0e5c25e85b5093a094c78d801b005a293c1dd81a51e1d022e21f82550016125478e82531e3604cc00d802307d6293c12f844b0172276477e808b14ae0a1c3a78f28892b04cc212c01b005203ca005c0db149211242128133001629a424a84bf143211b40828f76892b0954212902d04a6405c524825907d6107c20e8495114645248788951244a412c93e8753263a413a24ac03f22e224dc37a904f10064152005c253084a405c01f8255205a39fc52486d90da21b7c12c83eb065612f470e85b5083e002c458914904ca45c482886f510424152005d22505060a048258713001649f482785311e09109621480db14921a0c21284bd04aa095c1be948f0f4a0d62212c0db0852095412c84251432088c25f89bd083e10744ee81a9092a22d4538449594d210c4536860527222a2a212c0db14d210a40998255004600b412c8233020a11b421289dd092a29c42188a6d21de1074a62841e892b2774719801b005a12dc8888495033a29b40c58f64884b036c5348105026608cc2368e330d061d94524842901aa22a43ff842514e212dc45ac499222110961298f7104aa3dcc09995111eea1ed43d487b3288a3e147c080b7084a1bac0518f7a915304cc119846d14d2041412a8259083e108c25b8a712a223dd486894bb2a291a0e06d84290266095412c825314ee26f450c8683083e12f4534846d020a3e0c7b88265114e25748a3468381b610a412a8a771492094c34180b723411a0e06d842904aa096453b89bd14321ffc54386830fde04cc12988b5202640e413288a911c2406c534846d23d1406e12a842904b226f450c81e91492095c1f584bd1c3a10d40d484a70472227c4c790fd06fa0d6245ac42904b2036c1f5825514ee26f401186d90ffe1474879832b143207a412988b5244a0a0c140901b0e2600048339339100641b245aca490da2006c1f588b1116a45244708435218e0994138850320bd431e214825923c2094c26290c6a1e72864099825314d211b40828f831ef63dc4879922494ef036c53b80db13ba2924214825504b21d4ca47837d072229a4538843114da175c54590ef083e10740d48604a1df094c3f495448c0b20dc33e87ef0ffe) (q (ReplayFast.packedGroup 6 0x183c83e4bed856e0a9418e9045207647cc76c8f86965f1c348ab895122521ba49518e49000200ec8148f09056e0a94822898320752c9603c804d068d2c8e0aa8b0196022c6e3888e9f254a253c7e79177150e2c1638d8ffa96031ba416082b70556415c814903b013240147b38ffb15db3f3c51a895095d327b42208f3115c72aec7e74adf80fa02042fd4adb83f207cc7e78abb1ff52b5e3fc83ab084105be1bb910e801300ec0b780090b1e215c0494ac580764a0a55fc3bf03ee2fb2558c17107ee07b40df4aab809a428a1bac56f0de2099475b876c852712f41ba940705252a9e46491251f290c7e0c18230852712f417183570526127c18f80e9044a512218fc49f097a0b8c2419161063d2a8e24690749533123447888f321d2223486b81ef0459169633885a4952f01949444a5b91fe296a54ac67f1cf511b624e846c952701948b740ad84b202b21edc44b07b52a1e025924483a71a3c0e949f98a8a27e2540c2af2b85081e10392688dfb1bf454b477b8ef63ab253dc49329b10c2624783088d33124c34c4a77a41a3b8238ec8f50e3911a60329328868311a41a04a6f8446449a536c4bd160113d602284f494d31a345914a5d84fe33ba52dc72d27e50b9e58f82e6949f11e476746f98df252b2232c4652899292e01f932e946f0e448d84a298896523250fc5570b863a1a50cc68d28452816530842293df50c435149e9894e403a4c6c363131a05e624f817893a711c46f9498d931a29221efc3df2829095e12a825706b20d5c3c790e6931b0d8c06449879bfa0cd49d8415984aa40f4129902b06660cfc8238f89071a0e4c0aa815102b23c2c799907900ca268c5249083060a1ecc8434605807e45ac8b8446d84b2094c9d2441d956a006c01693a713e90fe633983a485f71884443425f8fae427211bc42b073652fa0bcc7852a6903d624684a70cfe55f426681391dd1002e07a84250266006c12b825904a600a40bc809701e6097c23689d31c2a002c78f837d083a127424284a1098227bc2d98a3715ea20dc344400b84a604cc00d802901e6274c78d82551e3a002c302836b05fe0bcc17d8af515ae3cac41d85b30cfa12bc4458f2521d2238c4f4913307f203fc11b8a288c0b29ec53886730b6641a441b898c88db05e412980970266006c01480f325d510761298133003600a40798f1b0016294c5248a51149e55d4246866d09460e6c4dc945a84bf04cc00d802901e62c14545836b01b63c7c1be8a64812f127c04b41798266107407a842502f211b4975800b026609544e989871e3a097c3028b0504de2a2c57684a915a210ac51f46058266095478e825f1e3e094c78d85b30cd6281479287af0f6a3cb4795833f06061ab454c446d82f2002c07a842525d611b44c3860515562a6454a950f094626f641b94dc930f2864592468389161ab2302c3670ce6124c7258987111a21442d988f3160a1c74576446d93a62a2c5348a7b14e216cc1b490db20d1113600d802901e611341c3868282f3095c129849f0f0a0c9a07ac4250266006c014860528a61f7c236817901ea008c4e9836307223c344de8a65149a287c50a484f81ba213a522c48d1ddd287e2d9884e8d5b12a43564a1994f62bd455188370cda4382502ca71095220dc85649fb892220ea4f7ca6514a6292452e848b0cd61ab641b95468c6718cc35681cb0486166430c49e98f4e1ed41ad4425a7221092427c95d020a213a4f2c44b2879277624686730459276631093e293a7036c06e8a7a93870e340b449bd954628dc08289be937710ec84849b991e223cc471888d05ee555a1efc8f121d226142e740c98192068e22f83de8193006c01680c9033a068c7e840c988aa127406449b1a0863cac80a8f1b05fe3c7a43ac2fd1ca11b5633f91368da30d9426345cf9bfa505c9d8449584aa095c26086d487ff19f441942c98c4e3a320d2c8512895068e0d185cf1409068e0c6818b1589008e439802308e2096412984512749008e43984bb0046285422d88730976008c9cd8a148047069443984b926f2008c43a8a68804700b443984b7004612ec9bc81dd097200a43688131034a068c1648a49133e04141b383fe8593116c16443ff84aa3e947b783ff0362201c24a41a38da24de443984b9004600a425d8131096e006c016825314de2ac44d882d706ce123c08288c71f1a068c1da8f6887ff3e7c7d383ff1edd1b460d2887309721b44534937910eb12dc25c8a95152627940d88875113250ba43ac4b709722a54216839b091e234c0c583c48da31b444468873096e26e49bc8425111a21d4568941d165d21d64468873094221d44dd94d5158926ee334887b14b627a24dccab1283a2b8a368c873096e1b4400d8899285e4de44dc89ef03662ba42e694530a0a2b6c3a78e88937321cc250889926f2459c4f489dd10f628124aec67f1df524960d88ffc91bb1e3c4e1833506663e8a454c89326a906963eb801b005221cc23888270cee03ec33384b9096e12ec2508875005a006c0d288a9143e2ac455f80e52aae222c874937922ce27a245ac39b25ed22a624788a9154e2b8c58d82d71c5122a6247825311522a5456f82d726aa03940ca888b26b23c42454c48f04a60e6c43d8aa3283a0654072888b1e22515c789487b8736123c16b88e31116507243ac873096e12ec5368a1914de) (ReplayFast.packedGroup 6 0x7e40338e79011a422c42b91491caa0f5e407905686eb0bf402192791e12050403383750562415c10583d683c73f3c0a8903b22ca411402186fb03c641f429c92791e12051c1ba82b120ae082c1dd84fd0a06158402a8f3105fa098445388ab10ca21748b94375a4f23c243939235101a204c1f5908b20ae082c99c41e39f9e054481d81e322ca41141ba86f11e120acc02780bc8de3187c044814703f22dbc5a282b104410dd67e79165208a010c29e85231e1241bc0a381f900ce51b488c8e7b2111078e2d89165208a010c0f1907d06ea14f42918f0902da41bc0fc806722321ace75a908486eb45940f1907d208a0dd478482b3024247921bac1330b62010c04481f902da02544838857210a4524ac441e3826616c4822853924f23c240b68055120e089c842906f0de20bfc70f4151807e4114359906f0b461664844907703c60544798837507d11ace01f90450086161c314c7b720ed182676790568b0f1c7c01f904501463c2498b81e28afb00fc82280a31e1200e437d801500fa02047fd906f015e41f429c850283c701ac840803f208a028c78481e30586415c105803900ca024c42b8855229242f484585871f9e15f48c8458780d6420401f904503c60b0c82b80a31e1200e4032820b0126215c8a483bb04ce1bc41f4c7b32109082e0fe81f720fa488c7e741e3807e4114035908101463c2401c820b0a4614e4837907d015e3fec1f48fcf00b205dc0f185f5267e07a40cf41e3807e4114035908101463c2401c820b0a4641bc29c907d015e3fec1f48fcf02ee0194747858710aa56440498f3103d22b6c49e91c503c612fc888458780d64204105857d8a46134e79d906e87d300fc822806b2102028c784907d06070194859420b80d6420401f904501463c2437d8b6f02863cc402a8502814701d40aa82c51f1d01ae1058f3101463c2403a803f208a054402a87130dd61cf44a8894f229243c479d906f0a4a02f405d82c120ae457c84a806a8147082c798803f208a05440668e4f210a015438986eb01fe3a3c032803912b2191cadc905712a2253c4ab832b229243c442e893704ce491c04982f106060be41cd84ab237622ec42288790afa161c46d88f301461014263906f035207cc0db8081048a41f426985210c12374a105c0ff007e082c78480650286268c55c420b8e261bac01f904500ea055402783e920de22c429d907d0416253482b89771f363fec7e781770a1d082e83e906f0b6202dc3149057041618642fd908d0d661a7468648b1809e00fc82280bd01760b0482b862920fa47fc850926321163fec7268fce8c531c4c4bb8f9b00d513561028fce87d3013c01f904502aa01d438986eb0a4a02f405d82c120ae3e6c04c806b9f9e08147fd403f807e41bc3148f0900d6418419b908107d23e1c2d1908906661354099814f204e3cc226ac06b20c218a4784803f20de0fa47c385a32112013c71943e98c523c2401f906f00d6418419b908107d241dc2928331251a518409f88b31e62233c483836d05fe42121f4c6291e1200fc837806b20c20cdc84087130dd6135445c8f8680d701ac458907680d701ac7c3803f20de2b240358f870c523c2401f906f0e3248dc7988049029e3e2c840853107d138a62d1906e9593168c84448b180d63e1c26ac03f058f1664837406b808e00fc837806b058e04fc83b8597211245bc45891492b1242143d8920721010b1e1988f3521020b1c56484d504e12b2617f8e7a858f18a4784806b066203fc1b1827f21120d6c38c924f23b64234262883720ae0b1c66e46299db2420456490610dee00e401f906f0c523e1c2cc9077028e38a477190890ad639ea314c13b0c513b6656490610dee00e4032803f20de260c8e18ead9d5a4222564c065007e41bc76c90810e262b248b7928d21123b862d18f869db300e4032803f20de148c76c8f87066238bc42b8855229243c4ac48285210a1adc483909b1e613b6601f906f0b32168c83b8e292111387640990568c530cc475b9589210a18a484087a51c3a4222314c713159218a2767c81320f93ade455885d1c5d3ab62cb90769d47165c8444e89a17a39fe406908a84c71eac844403f84c600fc7844263807239fc83b82631e6205049164e7f807239860a3922c84c700e413191fd20c21bdc79d8855114623ec71791711c923e1c17885611c2913fe2c084fe807f00fc131ce61210100fe9708f8700ea00fc79880491e76053c45188fb240a418429e89071f1e421416386f12b120bfc82b804304c63f3c1de9191211500fe79f90891fc200fcac48e7b8f4a4212211c71f00e628d44588909248e56c48cf43e988460fa403b90a1017a02ec83e82c7040a39ec82b43e9a0de39fc16383e920fa3a0e30c85fb19fd39fe96b8ffa884709fc03d8f9101760b1c82b8e7f1ff6108c1f98bab1d0642242cb85a320ee04fc7c34e8386c609fc3c783331d06359483b859906b53a0e79f906f1c523c2403d8719026604fc0a28f871e62012471990611f1642042988f9101760b1c82b8e7f1ff6425445891292292481273fd1eb040a41f473dd0051f9d38ce03d836304b609fc19b8525210202f405d86eb13060b2c105806f1ff538a60a38e1d93b646645494e1582a603e23a6c70d04aa051ca36860b0e7a41bc03189571ff6217455d80951f9e07a40fc874d19df))) (q (ReplayFast.packedGroup 6 0x3fec0b8806914b2112c41f925f12a24c3c81d40a79f36415a045c08b03c641ba045c003208a1aac8428709056e3a74798808b009e09e4178807521021c44372873912a216b435c408b8ac215bc8a5853720ed000e03a9081014e41bc38880030bea1d0c2844003827e40a438480032302029c8378003027e40a4384805b00ea420413092d101161d04161894e81174204837907d0e223f3c0458ffb0bf61c6c0f7890f12ae28bc84584dd04362fe2045c27b01163f4c3f4881a811741f4059808b09dd0cde8d1903a85870a9479d903a84c304fc085d2492051029e001813f03c640a2001c0031f0e01d47e78f09006e042c053906f0b323c2481d8065210241dc0a3809110aa43c4adb8ac8814f3c24085903b1f9e00dc0538e6120ed029e03a9081021640ec0328fcf006e04fc81480a704c24214323944312ae050416142619f9e00dc02d807521025154854907c814f01d48408fcf021640ec3729085014e41f4113cf4510ba255c4bf410b80ea42047e78037027e40a408590850dca0984844870d044e41bca2180670e7a051c0a0895720ee0b0e798885d12e24a4483e422780ea420413090890e1a042c84286e5027e40a40018f871f9e166439e907712ae217411342618216421403a9081027e40a40018f871f9e23fc15190571c521c4411e95aa821704fc81480031f0e01d48408fcf04c2422447f82a320ae07dc2cd810a84c301d484092bf027e40a402d8fcf044e41dc713945520de41f40339290844f00dc0a3946d1cc602548378ffb03ee499482b413f80063e1c03a90811f9e010c09f8227210a09844a8914925b23ad47984261a1020cdc84085a304c1089e784803f20764204021825b06c65624455914910ba25447b68e990e1a3fec84488ff1c5a4caa09fd081027e45244a882c3044e0cdeade906e844f421484085a3044d0b0e375870123a2186c837413fa5b224dcac48f3105e242142c491f2800701d4840800320521bac09f82c31e12149483789952b690b0e001902900ea4204030932705860bfe3598f3084c342243868f6c827f000c814803f207601d48408fcf008604fc19583352112098484295892292254417f82c31e110bfe7e7804300ea42048cb891d20ae0facade906f05fe4aec7fd908b03da4ce217fd05700ea42047e78e410dbe41f2161c00320523f3c0218eb72b1109860019029007e40ec03a90811f9e010c09f833521121cb419586eb06c61c044838f31026e031c96c82fd0c0a22ac2b0885d0a020054027829b227e3c241698e6308223fea10bc59720dd04fea308f31120e085c842906f2b120bfc4539149119e25441b6813f20ee165c113d2092111085e38886eb120e42148a89588800701d48408fcf0006000401e80371e623c2410b870900b63a3c15280791c7648047ed906f210a1cb48448e3d2b3225aa001c70900b601d48408e8f00063c2411382a500f238ec7ed906f0e5a01b48449293247e242c7988965240238f4842422780063c2403a9081042f40ec94688b7121e078cada906e83c71c2430d400380ea42047e7813b010207dc0f590571ff6000c81d928d116e2174a1d400388220a8c9328083052e48d4837832b0e16000a040d249010241bc28f810b953a41da040d33710aa45dc030929280eb3f3c03a8f8701024114085906f03c640ec01f820b860640a20f1c3371e1204ec01b8061044e0c0c02a90291e620bf406381e3021e0cac53082b120ae082c72a88a5266d078e01b886b23da452442c826103163a4a085c081208a01d47c386fb1f9e042c83b91fd0a6a3cc401e82172076078c71b850122963c2400a902906ea219483e41e3a3fa3cc406381370ac215fc0f19084842f47f479880c7026e14d401f9029255a452c842856103c73b7443089610f5638f4844410b80ea3e1c0368081208a1bec7e7813f03c6042c027850282173f3c040904500ea3e1c036813f03c616c4784816b006e48b481d82c31026415c10595ab15662d1442b86b7042e4524747810a858701d404085b102d63c248228fcf0de241f20f1c5071d1e14f429c8f0920fa00dc91681f92076023c42b8855229245dc286850b0d6e17ec085c0831fe247bc82b90972051020603a87b701020544784408da14a4222040c0811f9e01d47c387b720ee0234044810b20de204c8f587b3101a415c10b908b12d22afa085c5072615023609e803700c20b0c15c82ad20ae40a481d820b0776023442b81bd22923fec13391eb0d6e2acc837408180ea3e1c7e7907d01023c2419b804f0a7a0b1471b87ad20de4224271806d0e2e05448fe810b02c23cc481d80bd007a031c12680771ff617ec0b8884882a30cdc9854081a0fa01d47e7803703f21edc7c38061011241dc748808f10b2246c2dd869d211901d67e7815100fa01d4040807f1ff63c24837903b03d600dc2be902903c64114314907d15be148c8c1919e83c700dc02f80af20fa14e487a908b1c3a00dc1df8e6d086e41da0a8c1512052078c83e86298a72492221bc20b23fa3cc40a0808d10b6238421b908c83c70544814830303c641ba291cec91e62019404781430c510c0e291924883c7054481481e31e123a3c8f7903b06063f3a0f1c53d249105467e781512076459482281e320ee47f42cc85351e6241bc1ba907d10ca3c24159804f1139219617e80430282) (q (ReplayFast.packedGroup 6 0x16c8378067264e40a40f1807f01063e1c7fd81f10101022e00182270116016e043805a844f0d8c39b808920ae40ec16889592052094c971908b0dce0264ac3813f9ff62aec7c3408ba0de415c04581e300fe020c7c38ffb027607c409f822720f9022e837905704aa022c844871106c600dc39b808920520b4c01c88ff1f0e04ec559813f047f41dc299907c83c7017c822805b20de1c4412a80030e12042c82b81e31e6200d40a0918683c741bc04480370e6e078c7fd81f1044e153c11ec58125a1089e38880370a663ad483b9085047a4cca0f1c00300b22aec7c3813b027e41f410480fc827f41bc3888089006e1cdc001861f03fa153c04a858110ba0dc4088c957145e422a045c7110006022c83e81fd115a253c4ab917710ba1c6c1888e591ff601d47c3410b8546431202fc05b20de1c4412a803700063a3c08590890e5a0d3c91082270542415c814805f007241f4299907715663e1c955813302863cc455d8245053e46f2085c05b20de1c4412a8089006e1cdc00180591d1e022c83e854f00be415c15483472052042c79881111ff607cc38d91831479044612a800300b205dc7218411052e0cac5868e711f0d042e045907d000616041b8908b250e19844a78adb22ee02361888f868117019c01b853320ee470485b86e505fd017e00181fd0cc240a438482a11d3a49347989085006a564a02dc255006e000c74785210a3e41f483b805b21121c3402f9045154240a401c8f6d12ae2174adf8f87069a2984154905703fa563c72c8ffb00eb2aec798405f806e147c83b805b0a4241f43998363153a0954001805903fa07cc82b8ffb02ee390c2088031053e44fc58693fe80b700dc28f90770a4241f4399800300b6415c1139045153a07cc7fd8e430822167c14f932b21d9016e01b851f20ee148483e800300b23a3c0fe8a9d208a2a841a7902922621bac01c83eb2672422c1b8805b210a39cc3a08f3112a2255c8a4885d04ce563c1d78ffb02ee4b9a02dc705161216142bd859f0f9d00de001805920ca1e24281400380be41bc085805b1ff601c4046803720ae000c822807521023f3c045908b25b63934784903b263e4704844408b8216017c837803720ae022c03a90811f9e47fc78492492b563bc4814410b80be41bc01b9057011601d48408fcf0a763c24033813e80b7016c046c07521021bac085405b80be41bc01b9057011601d48408fcf011a40a48af88ab10ba016c84591ff2b563c2202dc03720ae01d48408fcf011a40a48af914912a2016c51740a982c241da046c05f20de00dc82b808b0006411403a90811f9e4b6c78482b7254d017e04585210216016c01b905700ea42047cd8fce80b700dc82b808b0006411403a90811f9e3a3c38887130e1a41bc81d90890a422a847208e35263e0d3c8148ffb0bea3c24898915f00c607ac0b883eb083500de001904500ea420401b80438e220b0c83740378116000c8228fcf1d1e010c81d82a901523c2402f80372052016c384831315420d1c74e827920de01fc0418f31061e3e1c7fd8299026a07ac04640a9809e14ec10a90a280bf022c02f88112115017e7e780a92292254403a8f6d2101010e7e7824d022240a402f8f0900ca010c02a8f3103c6422c05488a311562174ac8928520ee3e1c79d82c683c720440454043849a044481480752102017c78480651f9e010c0458003047e3cc40f1908b0e0a140c290853320de41dc85b8ab308d256420f1c0651f9e022c05488a311562174ac890770a66078c269423f849a044481480752102017c78486eb1f9e08fc8459151015108fe03a90811f9e010c04587050a0a140c2c0852120ee41bc0358ab31f0d017e7e780430116000c822804f0a7647fc16092b5042a4a9c05f899914b2422c7c38ffb00be3cc405480c722f9078e723908503c60c1427f8f3083c701d48408fcf008609fc49b88a321e20a142cb8599136d0446001904500b61c2415a82791d1e09ec1e48e9d1e624394845808b00ea42047e781111e1214ec1c6921482231b9c032803d0e7e0a1c4a7895707d643c442e828501260244942832b03d207ac0998f871ff608fc9ad408b8006411403a90811f9e3a3c83e808b1e12044483781e320ae0b0c1ba902900b64394550908b20761b9c94c437580ea42040019045022241bc0f19057058641f40458f091f9e1bac1ba929920750dd603a908101163c243758003208a044483781e320ae0b0c7e7907d03f200dc94d82a91ff608645f98a6100c6147c1a68e910c150b0e389870d207642240438227855248820f1c11120de01d4840907d01163c2400190451f9e078c81489591f361b7c81d870d07d642241a7913083c701d4840907d01163c24088906f000641147e78e8f1542089c81d41119f9e022c78480752102019c0889057027f469cad5411180ea42047e7907d01163c240fc803700064114088902900b6439484586e723f104460fc8660811741f40459029027e41bc03a90810e221bac00190451f9e078c7cd9057022201d48408711009e000c822871b1ff63f4c0aa8261ab6a3e1a0f1c2c1014d04fe04590290006411403a90811f9e04fc15582c120763e7482b413f811640a47e780752102000c822804f0a4a04fc82b83bb19c2206c3f5861a827f01ec05e815b1e6205547c380c7017e1bac021824b2016) (ReplayFast.packedGroup 6 0x1b4748807700fb2dbc1c1816a80ef000c830806100762984779906f1ff607c4935406d80b23e1c00e8f0900d73a3c035906f010e2aa481487b1210a018400190610f6e1c0c822406b80b6017e3db904480b7000c830803b1c5e21548bb831104c50166004801d1e12000c8308e8f00fe459447f91e5155241148449029004241dc2cc87b120de421403387172bc645e42884021828e51ea004c01d1e12415c12a800320c23a3c010906f0a5a14a4043925f20fa41dc55483eb03fa40a402c9165208a48dc0a38f31243e2aec02888551ff6087c43e8063001206fa02ccf0903fa41dc748921f10b624c4846869d0c59008600e8f0900ce000c8308e8f004201fc8b288ff1552411484490290e2e1bdc28887d31496242483b8f31225245240a98a2280430074010801d1e12019c82b800320c214fc83e850b12122444894885f244e4f8484592e32051008678480670006418401d8e9124ce024200ec25500f2012ca14832b003a49640bb8a870a6200c4099811520de03147c3806d24a2142a00ec07928520cac3939195097a3a3c804902913f241f4025905704aa000c8308ffb211e10840fa83a90062031400e85430a6241dc837807100423e1c8b280cd208a00d691b8f308043000c830850b1212242c486912923da24c4724810f0b6618b200ec04b04aa01e43939195075200c423f916925ce045a001ce8f0006016400e8f09004200d484092230a7a41f48c8908b00b640ec3939009150201e4159829b232a40a482b80bf24b200ac37183bd0bf6369202dc003006a4204911907d003a3c2429e802120de09fc039871f00b649647fd85fb00be411405187ad02a226dcad382110a22415c48883f30511017e0108003006a4204911907d003a3c2429e805b24b217ec30c8ffb007e40a487f8a5d20ad016e01a9081003a3c2401bc2c5057e411401f9028806b00d4814802120de00dc48789572b7900de02d80352052007478480370a7641f4010906f0e22000c38d95b51ff63e1c5438155029e017a02dc0352052007478480370a6e41dc29d907d004241bc388800300b6253c8bb871b2b6a3fec7c3806b207609541558abb00bf41147cc8f3080b700d481486eb004247448374035806e00747848003006a422c1ee92e3016e068201ac037004241bc388801d1e1214ec83e80351ff61c6c4878957145d00d6384801d1e120084837871100060164747817700ee08148a980c5006a40ec15280b904f209ec1ec813305ca0f342428419154a3ac47c3832b1bf100d600e8f09000605dc102914521161b9c03b80210a1e41ba010c01d1e12149401b401d8042420402d9029003a0c0c837401d80060084840805b205243fc82b8e8f00b2017c7fd83d120760194126922320fa07f4129818309c601f47c38abb003a3cc406280351cb22104504933f10ae21542fb886321e248941f883ed02ea492496885350ac241dc0a180e709260b5c237407d80b640a401090811d1e000c02c805f1ff60f4481d871f244641f487f905703fa01f48228ec90f6e3cc483b8035156501f6763813b265a22da02fc00300424204911907d00b640a487f905703fa02240d4821f00be41bc30c85fb12ee40ec1538bf880bf0084840820b00b7000c01090810df6016402d81a720dd016e00180212102488c83e80670a0e00e402d8ffb0bf607ccace405b80fa40ec12a800300424204911907d00be158401c808900b205dc7f8808320ae00c49f0805b018a215c42c908b10c6246c8c8853520ee020474885b8810309548b28abb208a3cc477f912e80fb000c01090810df6016403e90770a6a140a03ec03900060084840922300fa41f202fc03900060084840922320fa1bec02c85a10a0241bc29a907700be40ec03ec0af0e3e3fec5598f8700fa161a02fc00300424204911907d00b2168483783712116016c82b8ff11ff617ec0f9806724ce28f202dc6f500724f841de92f48043000c01b80812076016c837871100420dc4845805f0a6641f404590290cc24a1c0fe81f3129e415c7fd917701061044209915881170084968405f804241dc02f92d120510086040903b00b641bc01b8089000613ec010907700be40a40f1810b00fe020c82b8f871d223fecada91831c2d017e040903b00b641bc388803915663e1c03f805f1cde4112010c037000614cc2c0857f20fa3cc48428021205239cc0f48110804300dc29984fb010240ec044800300b2078c08580210106087c0cf4081806e000c38980810116215c42a914922ee026411385330a3e16042bf907d20de3cc4842871b04ca3fec1039028844f00dc04c84fb0ac2022c42c891b0102000c83b82272052431415a959f2089089e045885d12ae4c7204cc08b10ba255c001837121161b9c987408b80ca00dc0448003011640a401c89db012607a404c853320fa04460f98ffb00b203f204cd07700d63a42045c08100061c2486283d3056a411454b8f3125a216040d0907703d24cca040c713006e000c82b808112b2411481482530222022c798831528c6422c3738a2f0132253c7fd9177157608f40448e912346025483781fd0a4241f2088c7130006215442e90f112ae1d845178ffb211605dca33408b806a0194ac88e75047d020682b87370112000c1b1808b1e62020481d82d10e26256454b902910ba4b8c0884081806a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45dc878800720761bdc12684e11f0e00d43d3908505f21d9c2cb906f0e3e39148cf894b0676177c47687ca806b40ec84489b72169008600190611c921584003903b007e4114032803b13da4c94798908500a21e9418d9089215e3e1a004c0072076000c830803b1cea563c83e8ffb23d641bc003903b1fc23a22003c0091f9e000c8308007054e40a437b82b31e1200ec1589057055a411412a802120de019c5258f3100b2215c8a49589006a421403a87a528da422202cc00320c200ec717958f027d00d60019061000e0a9c81486f7055a41141598f09004241bc0338a4b1e6200ecac48271210a0bc42c187a51c2a42243068f868043000c830800705663c2401d82b120ae0ab482282a72052008442b8859225245244679589210a1e948469089098a020400382ad208a0a9c814800320c24cf479880091f9e0acc784807500d60cd41b7402180123f3c0019061000e0acc784803b0562415c1569045054e40a412a8e2f2b1e3e1c7fd8599157600d483b40098006418400382b31e1200ec1589057055a4114153902903ee24ec455885d266e3e1cad5906f0b3201d44a340078042017c036902900b200840038f09000641840048fcf02763e1c2cc906f00ce11041aa807720ad01b602c80071e123a3c0369045028204ec7988f8700a601fc7ee406d80b2001c78491651d923e1c09a8f3080b300843db8059000e3c24001906100123f3c022904500da3e1c03e890510be4cda03ec02100fa1ec4842407d800e3c240048fcf00064184377918f20fa2034622908a80db008402c80071e12000c83080091f9e01143938ec50b320fac8378067011e215c42d912911c201640038f0900fa415c93d908c804301640038f09000641840048fcf008a3a3c83b807500da415c4a390290116411404c807f11fe47947ee90890042014ca36816d20de2ce429682208133001c03a806d0116002402c816b16de2ce431f8220811700247e7800320c2001c784907700ea01b482b89472052016402291651d923e1c7988061018e15b40478857225213dc35e84f480eb41dc78481471d224594822406d800e3c247f88ffb00c6000c830805900123f3c022808f10ae44a4622807680b3001c78480091f9e07dc0f590571fe23fea003c00320c200247e780451d1e402481480591e62001c7c380c700da41dc2b6813900ea411498f90890116039c18283e8811715b437b886712be1db41f440759f0e3cc483b8139000641842b680c70dee0bf4302406d8f6242143db904500063264830400780b23cc400190611d1e4024814807928521c9c8ca80091f9e459447f90452112001c83b87b10d4e4212003c2fd000641840228145000e41bc986853124e204840f481cf1ff605c4988907d101a422c02dc5eb032d016600190611d1e402481486f700f250a43939195097a0fac0048fcf009201648b288ff06a6053c4a28f9122d202e48378545038641f47fd807100d901667c3804900f21c9c8ca800900b60164837930d0a6202fc225925c80b33fec034800320c23a3c80490290dee1c9c8ca83eb00f200247e7850700da41f42a288af00b202fa036c5fb1c4901667479009205200247e7821b00b239fa02dc00320c23a3c804902900f200247e78ff120ae01b4106805a80db01240019061017e151402dd00520f90166001835520c1007698f9088801300242fa801d1e1227e4025930d20fa17ec10280fc803b016c83b800320c23a3c044803b003a3fec0318059205243fc55492e320ae01fc84581f11d221bcc0478857225213dc2b5856d210a20f47984059803a3fec02d9077001201b402c905680db000c83086f700c600ec0f8958f1d2e27b442b885510b2177c7989129229245dc48d932509ee42142b485630f4a4234844806b027a0c442dd86970d3a24aca74406b8006418401d86f722e20bc427b856100a23e1c06680fa803b016c83b872704aa000c8308e8f02ee3fc40418ef320ae2aa41959029003a41bc8f5907d03fa01ac7c39165157641146ff8f3080d7000c830803b00c204f44f680931e622154028886924e600c200ece8f01062aa48148ff120ae1c9c77981770006418402d90770076022412a850700ce27b45748f311f0e3a44028801d0122152442b82090b1d016e0048727000641840368f090076016c29f852920fa41bc2fd80671fe2020c82b923503fa0fac049885510b645dc4708435211a13148229165242e3e1c188908880b701b478480090bea3a3c71a906f00d641f4406908b00ea3fec04590290f6e2aa4822807f00b63e1a045c00320c200ec70e95772b1d01d6035907d101a422c3d88e8f1fe2020c82b8aa920520ef44b48ce080d701b478480090bea38d43d8908504aa3a3c2fd8ff10106415c554806b03fa40a47c38e7300e901b600485f513f2150c986907d24b217ea004c00900da022c78485431501022e00190611fe23fec03e89011262204c407907d211607cc2f3862a8103000c83087b70f624114af1908480fb000c8308813101e41f4913908a80db000c830800921fe40a40238ff11ff601b478489f9150241f4298906f00e2142c484912922fe01de407908a80db002487f902920ee01660019061008e3fc47fd8813211a203c83e869d211607cc497401da0ee04f407f808900f900263939057003a3c2400480591f0e) (ReplayFast.packedGroup 6 0x40a482b90051d3e3f3c4a8894f146a45dc582405fa0fa001c840802b20de1c4400190611d0649649528fce80af00ac837800920760aac3608f3100ae41f400390810006418458d8cb10151015e0039081001240ec015906f00ae40a4155871100f249dc7e780a7001240ec98f82ab0056085495a95a70b51015eac2804d00064184360896f02c23cc47c3865920ed00ae004903b1c6a017c307806d24be298402b9029009a56145558121052600ac13a405780be002481d807900da49dc7e78a6124be38d43078057208a01ac7988049115e415c84790ba80db017c004903b000e420415282af2052415ca32800320c2011c00390810dd245248af82671f9e0ebc10981a080d7001c840800320c24a3c91b8eac80bf41f4001906100be002481d82a520520abc82b90051f9e001c8408057208a1ccc8918e3500d628d4a32406b800641841529029008e095430b85e100ce25448a4958915ce4212033c0070e82420202fc057208a41f402c8009207638d42fa912300f209540019061000e4204374925f14c20fac05f80bd039e00ac0908ffb0c2e3e1c03485e31c4a00c47e792e701a5016600190610092012c0268f311f9e40a42f4887480af002481d8e350bea1ccc891807904aa000c830800721021ba415586c10652497c5308f8707d6034c02b907d00b23f3c95989051096017c026902922be415c9608ffb00d2389202fc07904aa278401881cf00b70ea40c0405980964964018817b0c2d015e36082ab14c2034c1a5832b24be0fac39983291f0e38d42fa807904aa001c8408a430c1e3f3c7fd817100d2015c82b942703da0ea40df803110fe01348a4915f2051015e3608f31018e000c830804109c23a3c5929215205204cc12588428013002401b906e801300248148059210a1aac822804d000e4204389800320c2017c7c3805b00ae227479892c720ed017e0019061000e3cd4840405b80f600248148059210a1aac822804d000e4204389800320c21ba42d1908913064a2c199800100de25444a792a31ff644a4878856117da0a0c79883eb258e437c83b907d02ae265c26a80ba80b30024814804d04a6001c840871300064184374873d12a2253c89490f10bfa3cc401b906f00ae0adc15d904520ae4a343b08f871ff6053c55d90a11f9e4acc83e4057800e420400190612a02056c0a790451e6a3e1a01bc00320c2001c7a090808013001c840803712a2002201bc0072102000c8308047229224dc178912922da00fc8228037007e411400390810e26000c83086e90f521ed484490771c0e02747988f8b1f0d00de2b080072102000c83090850b6e15c483b8f3102c203e2004c0031ece4182003c00320c2001c81d80091e1200dc02c9029007e411402b8fcf00b6084402f92750182569c03d815b20ee41bc79891a3241e394a02fc00720760164814803f208a002478480571f9e016c1088037000641842a1853120ee41bc8d1890911fa44a48428e491ca61584798815b03c9016e02b8fcf00b240a40048f09000e40ec001906120ae017c83e805b0a6241bc4bb84231ff5016e003903b20ae015c7e7803700123c2492c805a80bf001c81d905700123c2402b8fcf009600dc2a291f500b742c47fd4057800e40ec02c9029006e0024784800320c2016c82b893b200a228c83e91770a8a015c02f405b80b240a40019061102641f427c890112ea17a4407908b07821aea02cc0091e121bf43b88e38806f00247848007006e40ea02bc00320c2011c0048f0900f647ac93b880d1ff63f3c84581ed02e2016a004c00920ae000c83080072076015c02c8fcf03f20194562807680b3019c0049057000e40ec87f9029007e0162033d08900ce42143ac800320c21bbc003903b0e32015c004905700ca00ec12684e100d643fc814806d2116179c9138ac51ca223ec48281f321e2252c4258285248e1f1c133833d295e2364202406d80120f5a035c0072076015c001906100ce42143778fcf00ca29e2033d08900ae002482b800720760194001906100ce40a487f8fcf14f24a443798855211643c41ea8a932b024112033c007207600fc3d9904480af1824004c0072076019400190610076002445b885d121e39d4049907d03e23fec8f5805e8013001c81d80650006418401d800911f6241442f8e75012641f40f88ffb23d6134a010c00320c213dc4cb856b0ada3f3c842959b1e610026010906f001240a4003903b00ca000c830803b0112019c7c380350b2e41dc748809100ae3fec49f8e77037a13dc8228fcf0ad60ae4926908480af001c81d80650006418401d80670112008483780350b2e3a44048885510d241dc7c38009205247ac042907d244e422c02b8fcf14f21bbc73d405784a6001c81d805702ee4b8c01882b9018a41141988a2680cf008483780092052001c81d800320c216642d1907721121c645499095208a3fec15c8ec923d63cc483e856d0bfa18bc842924d1f9d0086004902904a6001c81d80650006418401d89391c8a48947fd832b07d60084488885f2b56024c0488fcf03d204cc02b817700ce2c449ad4067800e40ec0328f87006a04ec02cc7ad2089008600383368013001c81d80650006418401d86f708823f3c004885710aa44a48a4917704e2099c85e83b10772008483b80590b32017e8d1906e80b3000c8308e49057a)) (q (ReplayFast.packedGroup 6 0x23c44c293ae809b013401f811f01fe0e541c6839307060d8c5248a1513d2511c9d5404d807e0e541c98a52808f1a44921404583524dd2021c0db1e6500fe0058363007e0df41c88387134a002c4da89ab094a11348ed92eb139a26f44df403f8016267a01dc4c1294900de2548a3e806b0a34096402b8f821d7c3e140218252048c01881d1295500763a8837d00130b4402682ca800f106420b8484800701a406388428003001c84092bf0056415c00380030002002401a854b20ee007482290611e1200ec84086e92b7e56947c38ffb006e019481d82550e660d34779802105424224814870d165e15b439e8f3112a22aec8a4915f1f9d00de00380090006000401a854b0aa23c24015905720c256947fd860f007641dcadf8f87012656440f481f71e62077c571402b800e00240018001006a152c83b801d208a4184784803b210200ac021803712a2255c894885d22da56844c080910ac2421479880511d2100de0038003003a4114015906122ae420201ac0011e12000c830800721021ba401a885510ba45dc4ab95ad00ad00d60008f090012001c840800320c200d429385990a26145c83e8f8700c24c6494a8fcf03d207cc96a8ffa806b000c83080011e12001c03a9080803b000c83080011e1200ec003908100ce253c4ab917710ba38bc7c3801d0b361664844906f0e1a39aa00ec0011e12000c830803b00ce255c42e8e2f1f0e2544894801d20760954004800721021ba483b854b028e26042d18091012a3cc484480630e9a3fec82b8abb00dd00860308ee0803b000c83080011e1200ec00390810dd201948e1898320ee422401b82168003001c840800320c2008481d8f670012000483b852b20de00847a1903a80030004842801d208a008481d803f2052013400390810e26000c83092c71e6a3cc47c3814f063a472a000c0072102008481d8713003a4114004800320c21ba439e958712a2253c7c391291e7641bc29590770b6e00044c18ac8804300748228009000e420400190611d1e01e4010870b0e2241bc295852f20ee41f402c8035210a15acb0a9029054a3f6c383908b03561bb201ac00721020024010871120de14ac83b852f20fa1c34844800320c21d044a8912913023cc401a9029008e45fc84587e1081100d61529200804300d4004800320c2001c84086e90e7a4a8c4a7856122ee011483b856b258e421479880210a5e41bcada8f871f1647cc18e90288043000c8308007210200d4374873d008a41dc9638f312546254489491490ac241f488b899721163f3c010902904e2099c17883af0cb901160019061000e420437489512252253c8bb80090a8214ac83e906f222e265c38d908b1f9e3fec1028a3502ee451481440358012001c840800320c201040238f3120520a949009085006a15ac83b85410a56057483e8b1b20dd00d60019061000e420437480411e62011c81482a52402421439e894f22ee254489480451f9e4b8c845800909e6179c3b5907d0eb214bc844906f11fe098200ec00320c2001c84086e900be421401a90770ad6007439e92a3258e25444a78033008a011c798912921e23f3c814815b062a13cca3182b71f5e422c54383d30bce3fec82b907d0ec2084c7cb903a803b001c84087130e1a007481d40358012001c8408003006a418202fc05f0f52422202fc00320c21aac81480470012001c84086e90e1a4a8c39e856112a2253c894914922ee258413882f100be41dc9638f310092056c7c5943301ee3e1c0148311013a41bc81d852f0e660aac8ca8f9720fa0a6c25e9117132e0cac8458fcf0f2a1bfc1088a350eae1b843e8842080bf00240039081000641842a0852b20fa41bc591808c806b15040b0852b20fa2c048374009800e42043a0807120de01b4001906100123c2401d800721021ba44a88957225221748b6856100be3cc401a90770b6e56fc8428f870b4642243868051208a470c3a6903a80a3000c830800721021ba4021959706364a5481480511d7a3f3a01ac0091e1201c483780072102000c830803b12a244a48b6856100be3cc4035904502be01b40218599129e43c474787af006a021c399829d063203e2035c95710ba01c4837800300d6418202fc0072102000c83080091e122544894895710ba01c48378981250a017c83b4071800641840048f09000e54ac840406d80123c24003908100064184038806d00eb54ac8374071800e4afc840406d80da41dc82b800320c20024784803b000e420437495bf2b4a3e1c7fd85a321121c3439f840f12a23cc4894807120fa463c73a8fcf2076095455d407180123c24003908100064184307922f1c6a1b6481d8abb1e0201be0fb8fce80db415c001906100123c24003908100da253c4ab95af21e241bc42e95a51ff6165c2cc8f8700c24a5401a81fd19de38d2036c00320c2001c84086e923a2015e39f805720dd01ae0048f09007638bc02fc5991f0d015e00390810e1a3a8a021c06500c640ec94d8ffa8057001c02190808013017c004903b00f201ac93b8fcf00ae4114015906f000e420400190611d3e25448948c452116204482b931b211901ae0039081005641bc38880092076000c83082a5055e40a482b806b1d3e3e6c576406b9ff601c40039081000621b4830405f800e4204015906f0e22002481d800320c241f402f82a5055e) (q (ReplayFast.packedGroup 6 0x19b433e820715fe2bec0d3820901d61fcc56c4209815619b427284e711d2247c44584e102b250742f68183031a2adc3eb89f7093a10f2103c0ab0cda139427388e911162bec1038159283a063455b818513ed081e0558afb03b250740c28ab6840b205c3a4895b007d07f61d58dfa83f320dc05541858c721f8c4b487e908ae019c3fd881882ef02ac0088177158e115c3f49335161d05de055862115962c4c22b943682a31fec3fb803e8157476c27084e701562c1c254848d02ee28440c28b310ce24b0c0c68151111e223430f8623124623cc59a8b170be61f5c58c93150e9e2a34556881f06ca10a426341f381aa1d942c8409585d202520f2c691023e170c9214185a3b6291c3428b3123b602ac58381771422123427384e50ce20614961417782ee476c27084e709ca07cc593867311d2222c489891f03ca2b4c4b487710eca2a34072857883cb19cc8ed81f9151a2c643eb81e5166107e68ed9355166107ce8ed817709ce139433b878316625104411867115a61f5c47481f882ef476c0558b07091a12a433c86850d02291c59a94e31faa273c556836904de2b4c0438b2720d2223458b88f30a26131c371842b15dd021e11185570f12170497586770f064264332858d08e217842f180550102021a0bac0d525d5050e3ff84388157476c59891db09c2139c2718671015628440c68143139e09bc56981a1283a222c447817712462cd42f785f30c3e1f5c58b8513093220947f2951b009e4bf20a1d1db015628443388df1148e1a1425a817502862a340d8838929862bba055c67123b602ac445941d15a609bcaf289ce8157476c05581f283f3247c0f241f3948e05dc7158b3483e3019c3df41eb88ea48a209fc4a5027d079627084e7032a17ca0adc5130aae16f48f840ab89ce13940ad409f815642fc04f803083c701e41a4401183c6189c00841e3940e189459541dfa7ce3a1a0eccafb0c4e27da0e8c4e109ce19a42f941bd8a365412008c62114150036008800d09ce139425388e9028623c40df83f70995057e27384e511ce12d40af41ab9482188451d41a795fe188457d40cd819a086481f8049006104ee27384e511ca04ea0d1c989028320c441987ef0f1e05020cfd4b70a8e13ec040419d888a427a0cbc45d023318fc36b41138232044c018415989c2139c272866902b1044621f811082f720dc2654179832a17ba0bbc4e709ca1a0447440eb89ce138c075417589ce139433881851351051e27084e709ca03740a3416d8f7e05963f0807082c3423c4f5415f828605762ff8e2081d703ac96f415b8d0a23a20acc9330bdd055e27384e50d02239c70d4155891a10c494b8e5a82a71ffc512415189c2139c338818d2b9e4b120a7c3a3231101ae2ae85470a9e013c035414791d615d20a1c4e709ca193c45082388283144c91891f6827f0da4856413b894e1b1435f8989113223cc71082392496505209cc0b302c904d62898fec825b12a416b848b059d04a625e828b06b20f7c23f842923c1048e8748985130d04461d1941a821f0324085d12513f503de171837700e21c9422940f39cb646b420240eb89ca139c47240e9897a4f2a073c8371a25034e1b4912a819319ac35440c7885a0e6ca6340c58f0a1efa05ec4d91b4d02ee08e835a817318f47f740218042062c0ca8c428043308c0c68da28017002c01040a180160282057c00b0e5502a600586d2814f002c13540a3801603aa04ec00b05cd02660058e5e812b002c0e8409380163802048c00b1b7d023e0058ce4811b002c361408b80162cca043c00b165902160058a688103002c58f407d80162c5203dc00b14dd01e60058b1080ef002c3bb4075801629b2038c00b15f901be0058af680db002c579406b80160762033c00b15cd0196005877480c7002c5704051801603a2026c00b0f9100fe00586e08063002c018402d8e9e140a014c65120d5008e33b948680371224356400b807e008c005803f01920144005804d084a006c016825904a600a424e819f07cd00a600d802d033a00a4031818b106e283a031c83715a100a601f817904a63eec7db80291e1e0bf441b8a8a805300fc0bc801b005203ec07987830baa4c12028c04d007e006c0168253005227d40bc8a7100a210740ce8ab500c6062c7db8fc905fa1e0c07d8f0e80a300fc0bc89f5003600b4014849d2132067c57c80fb00a25832031c9f5007e006c0168253033a1d5455a40619372131a026c00b007e068a005c03f00c201940bc8063208e002c4cf806114a60194026868b0b95018601f806100cb00fc032802314a5019650a803f04aa09642618065091a019c4c6836505e229341ef8257085212f48a7957480cf2854342848d00ca129c01f8255099a23c487489851bfa173c41980ff11ba2932032c4250099018e5248a53007e547c1b2899f092a2932011c1790045018625d887280bf115c8a7404d906e299201fc04d007e0e4c1ca91db14ca20dc529405981ca3bdc725405782e200f4001405194e2039457a404d807e0e541c6839307060d8c5268a4914a612942458051009a23c4264842929b611b4aba404d807e0e4c1c18a4d071a292416b839514a6122c02685cd06c6261402b8a510686386c3c78a630b52144c52b405780a2536c01f4051807e0e4c50a839514a60e0c52684a5071a29241b181592756) (ReplayFast.packedGroup 6 0x246424f805716c2088c3c28b19011a2e5c17184c106ee025c0b794a50e0e014c8d787d100e20d72046c0ab179a1e14259808d0b622f0c0ab8ba5283a222c4c28ed51065055e58c87850fda1f94040809d0e8e1ee2046c0ab179a1e1433686a512862234a0e808c8157055c5dd8b870cda12a40558bc929ba388c071ce4b06c610a4445888d130a250c9c788330d4a1a8c3f7878f0b62187c09d40ab82ae2eec2548b87092619b484c8783093a2e940d1898510661e3c05585b10f7e0d8c5228195179902ae35683630f761d445ba408d92d22e9202bc00d01c62eec0af938717a2023402b8b970d0a12d44e3866d091a291483a84cd11e223cc8748985111a50bc6fe8833045e05c40848107067200f40a980aa82bf023402b8b97170e0b5c0718bbb091612d49d588f111c6054c874942f02e637f408481070d0a261441980ff0f1e00349d588f511de23cc446848b138e418c5e485bf17a229143368f93250208bc43f80e1107d038e046815f01c60e445ba415f893212dc0acca3716e9055ea298bc902ae2e1a0a9c4b521d226141fe88e281c74de4071408d811a2e9402b8b970246068a046c057172e048c4458771170e0d945dd94531c962f2202bc08d00ad04a634284b5089204a48f0878f08fe20cc535898f01fe227c6fe408d86c6054c5dd848d02b22e940af8b8702c22dd45e481a321d226142e7828f05162ec40eb84710119068e4458177a83a2f320afc159174a054c5dd836312322f243398bcd032a50747ae888b085210ac0af41598ee205620b0c4b51c46392c07281470852222c0afcfd9176105665c3849d0fd220ac5e4815781f24f320a9c36329ad038e5a58233176207848084057801a038c5d2832b096a271c248805717a2054c5dd84cd11e223cc874888d285e37f47338bc90ce62774a9b81870322000a02bc0e3174a124419584b5138e19b43ef8bbb099a23c447990e9111a50bc6fe80572a6d054e24c837916e9038e0718b87096a127484c87df179253745dd40e3801a0cac25a89c702a62eec24684cd11e223cc874888d285e37f40ab805717a2399c5e489dd01c605c40014057801a015c86c4157aa6e19c45e6415386e611448d441478ce612d41fc8e112a6d050e9c88ba481d70e2ca4540aba60e4a02008c61f03bd003607584e709ca02aca0189890cfa051c44a866d0286060c116846310621fbca02800d0022117434a861f11d2247c40c87d70fd207445634143801a004422e80ab0cfa03ac33684e709ca500c34a861f113225540a1851d1465050e006801112aa050c27384e50156500c4c4866d01d619f434a87ef1c4220c40d584af02a5050e006801108ba02ac33684e709ca03ac33e86950c3e1b5a008c0eb09ce13940559403131219f40ab81430cda250c35285b10d2a187c008814113f9055e0a1800d028e2254055866d09ce1394075867d0d2a12d425984af13aa279c4f88445140e0044a0e81db0ffe05820a1c0ab0cda139c27280eb0cfa1a543138147112a396c0068157096a12bc51d8011158e2b940ed814282af02ac33684e709ca03ac33e86950c4e2c3c27384e5015603ac33e866d0d2a0044055866d01d6139c2729403128619f434a86a50b62187c0d1400d815619f4075866d09ce139434a800d03b202ac33e80eb0cda139c272940312861a942d886950c3e23cc4c4848d0952560c26584cd10661fbc21483630f1e04ee40c881d0f7e1f84076c74500cd0036055867d01d619b427384e52806250c3528147112a23cc0f480ed02b212342549537099a00340a281571335003605584e709ca500c4c495830cda03ac33e8695091a057c00688830275055e0ab84e709ca02aca01898901d612a433688f3091a1334ac184cb028e2254a9b8a2508560fbc50b8a2111da4e4c17a826914350566055867d01d619b427384e52806250c35285b10d2a187c44c898914564ec40af8dfd285e38843c78aff01fe06a43f781de82af02ac33e80eb0cda139c27294030d2a22640ab81a9039e435c0d5415789ce1394055940301d619f42548147112a43640c188f3091a132c214866d0d2a187c10d40ed81da536c07684bf039202ac33e80eb0cda139c272940312861a942d886950c3e26240ab8af11dda2a6c2598141034d055e055867d01d619b427384e52806250c3528147112a23cc4c4848d0952560c2659537099a1fbc214814511be26bca0e89c481db03b4055867d01d619b427384e52806250c35285b10d2a187c0a3889511e626240ac848d0952560ca9b84cd10661fbc1b181450f1e26cc0ab89c91342072c8ee81d30efe078a0acc0ab0cfa03ac33684e709ca500c4a186a50b621a5430f898915b212bc0ab8aff02822bc2076c0ab0cfa03ac33684e709ca500c4a186a50b62051c44a89890d22400408f8df3094220cc3c785ab0aba02440528df701aa03b4a9b955714e503ae0758895028f02ac33684e709ca19f432740eb81d602ac336814728a62c747258a830ee22b1c72d89fb140e57944e24147815619b427284e70cfa23a4489941d01d61384a2981590d3a05dc31381f9028e15cc3b2896913d657944d741f9940206145604159a8a602ac33684e509ce19f4474891f2806250c27086a102b217b40c687d7163207e45008a7d2bca4f744e041f98156392c2d989df2bca269a075c1f90156)))) (q (q (ReplayFast.packedGroup 6 0x9ae289826a85ff55fc23d838b092e0e1495e42fd83423f4214bc2970d1a298494f84110c39013e027850485d344c4a8b42e7a83a2d5215bc68d22822984768403180620ada172c4b70886135a168c653104d0b3e22c82d0859b1d9474242c78cda586a162d32b05a10b0e296852f2a790756289923880b7075402d42c1859a1c8489f42bf857a207a110c22106e2153215ec547057a153a15cc81d0572207a15ec04f236509a61348ee522110a5e89893b5270a0a5c9e4915a857719fc44b895c85731c1c0a841d78e96075a15bc63709d9001e9b786570ee20a6c00342b58736062ca5442b38cda2ca2158c74f14510ab63f482ac855f151c027854e855b0f8ca1a80fc85530e1c98242a7894612945c642a5a612560a151c3692c0104de3368136853b19f4ab641dd93ca1d4451440d19ba250746cb403b85c600ea013c63701a1001e34680f726de127c3c58b190ca61f84040809d0ff61d1428c958d0e6a47ec30e86390106458c013800703b9056e31a815a85371e04346878526de1e2c58c86530fc2027404087fb0e8a146439a87bb0c3a020c1c381db052d0a660d082871fa1067e2d9823e82b7170434685130e9e067c0ad401b86c6006a149ccaf0c4e2f7a147cbc1283a2e7a146d41d173901060208e64844b08949df4289991a043c656428790de2d240c58ba2850b19fca7840d18b8a144c0684283895225044a4942b11ee05ea0a7c43f029d09fe2d886a484f7194c8124279895212ccaad407980f2178c2ce950484eb14643fd861884e7178430b42718fde29fa069c48901a509b62448a1c80630734018426b8d1a54148f1861284cf18d413241c5889e1f743f4896926f20c5caa24031838a00c2068c0d1039a42e2132c5c50281096658c936f100e4eda12bcb1901ea0e2c3c284990ee2136c23d86b508a508fe33f885312b900660258018847b02043dc40f5a3b603d210ac77900d90526218818b0edd03d60a487830cee03d402b826f1bc21704466939700aa085411e879f01ee472c8208256847b015c65e87830cee233406a826f1b6612246c58369020a37f444c888d0452246411e8d52842b05240b7c7830cee23342e0939700aa088c34880ab2396022c411414981ea37bc02b826f1bc203740a48cbd02de362c07b8d5301f20dac78f837d1a1903de24f878516321e2c3f080f682df41a4977888a829303d402b8de1047e41a444688f304de36cc254889110ee222c462867301ba12241b48155098e3144214842b1b9a343425f93f703921d4407f8ad7029605241a085b10112238c6f4954105ae4cd428a8d530fce027207ac0f502de426423b84870cee1e0c411891900ae1704466939701aa410402a91cb01161a4410a879f04af16a4122c5e50f71085641b8ca91aea19b4117922b12b9022e2ab87cf011505be07a883700ae37642d980dd02de03e479285c51ba505be3c28b190f161f8404e80811ba605663a28e8081eb015c122825904ae05bc25480f50f0619dc02b85c1119a4e5c820805523961e7c2d4821506c60dac95c91e7199503d60ac80f5275623cc131c88d27e105be12b8259048a19f40b742158f0619dc3c488230fc201c480e803f0e8a1ee42d8821482df12a43c1867700ae170446686911fbe4e5c0ac805523964f7c3c788331322123475240f1a21a025c383849f0f0605bc02982e3044603c42609093294a38243e880710ef600fa130d0790f6a411a12cc05704aa095e122866d0f0a1e2c58c848d0fc2020404e87450f761ee41b185b10d59095607c8253801a3cca122c057048a376433b87830cfa246469e93eb0b624e5c6e9874f09f6208c3dc824d8fc20202122c0570b6619f408793eb1b3a1dc469e423fa266362a11ec8bf0912129416b9475295d089e0df80139102004a10bc66d1ed50856246866d2a8503d607a8c748403063c1004213887e423a105c4490fd2395a0b0c75108be4ba440f8161103905660ac8d1b06d234f2104c491045d081e2d9884e81eb03d434441f98852207a0f1c45d213d077e0d381aa83b346dc40e41d7870e09b2006c0dd01b6352a001c00d0005074600688408027003400941ab801a1b1a0d3c00d108d03ae24b80ea82ef062c0c68dae81e31304111878709360b8c1bb8273203e3afc078817683471124a38417d89e217b20bbc0711df205f20b9c36b0d050586a278731051620020afc38b2b9504de34480f5026e0514a79415986d632fa05cc6750171055e3b2805880af476c02b41438c4e299a02bcbd100ae20dc5dd8499028612ec0ac414380ae2f4441b8bbb179a12640a18b870ee20e2c3c28b19174a530c26d87d7092205dc0ca8bb108f6223c1cd832111aa383a0a1cb61096a015c5e888371776514c5e4849909260394725888b112243a4460942f1bfa050c5a5845d02ae427c5cb4157801a2d2c22e8069138e0b5c08388e3073205cc0ab8ba507362ec40df94c310fe0d8c41f825d060d055e24c89690fd21d941f0825b0619050e5b0805717a220dc5dd849922ce4d9c5d8408da2ea44da02bc05716c2023433e8bd10cea057c5dd84a90c86055c11a814282bf023402b8b61019e19f45e8408d811a476c5e8415781722d2a067c68b0976126406789d7277102ae3c286910446443433b92eb0aae1704a8e87cf0e0a03c4040809d0a06145494e408d8156) (q (ReplayFast.packedGroup 6 0x5ea1dcc66d15310b3e1c882ce856b124415a435b895e0d6a1d8c83707c903de3b880f684af001c12b41fd8ff207f21d5c4bd137502a625e80a88753124c4dc437589161c721adc1b709010d4e2498f7e869307a42c943438cda1a82157c6350a261d3c2a382af0a0a1c0415e92fd10460afc3e1894d03a903663a780d8862319b424689ee802319fc4c48899128638849d8942f1bfa1a8c3f7878f035203fc008429b987216cc5a1423f8c6a144c3a792fd00d60afc2a382af129a013c3809494840b12d411f4143840a373c10280850b62050c33e8c391ae212cc652823f111619b472d83311b3108160a1867d010a16c42d98205000e2e3c5ac8bb516fe12cc11f82979116392a102c68d0cd602140a1867d0b620a6c6518c37096a3744aae818d06220cc40688d970342222c44788952af243a44918db504720d7c3ff81a90c9e00042ee882d03fa18747e585190f2e020403387e70e921f0c4128205072611cc2388297084d0cc63f1896928821df4033865501024c8a188d42d05fa03fc188429b810a16c428986350e9e0afc97e80d9057a02d440a87ff08c108fe289868d21d2261411d823901fe06a480392d30f1e466c30e4143810a16c40a18d71187212cc14d8d3905ae08fc5db95090a2618d43a7806b057e4bf42a382af235e2534968951b136108fe14d8d391bae047c70183111b6e36644d484932939050e04285b10b660a6c0a18bb516fe2ee428986350e9e01ac15780d9235e2e740d0840c82870a6c08f8e03062201ac6b78dd11b6a34dc1a98d9680d71a3c28986350e9e169c035941e81b31fa43f18969102a1fec033408581b220dc04281431ae2304c63e867f0cd635cc31386a112862234198408581b220dc042420b8e9e52d2042c143041608fc33f80852a66375c31382bb0d422edc4a0894321d222346fe80ff0b9a0c444648d98810b050c105823f0cd6021430f955d0a261d3c2e282af0a8e0af4a8d8b19102a25a43ff835a810b19fc33584b108161a840d88941128643a44468dfd01fe021458c92cf068e1ffc24e843f062213ac40b40858cd61f9c3f087e9010202142e68007068d08fe0a1820b194a19ac33e8ca70c4e1a844a1888d05d9082e5ee820b184230ec0d081951f86171461b420b8fc625a4a20877100ce0dd43cd8519135903661a4820b094e19fc11f85f50cda1a944a08943129243a444688f704720a14253867f182e278c335829d0d4a53cc4a08943129243a444688f704724364a9b8a0d02e201a4558803d01b2004a105c349047e050c6408bd70cd619f435289431292223447b84a914ea31e45068343085e31ec1058c54869308fc33e8d710cd61a944a1888d1ae60cc6725941d066108fe336823e850b123486c81ed282908fe11f84a50692050c142867f0d4a25044a490e911ee08e409184cf03da0ec417e4285894a19f435289431292223447b833b14ea0a149628c90850b1dc49628c72847f54cc1d5867d0d4a2504874942f035212cc82d8285067e03fc091823f16161fbc3c783b125420ea414c43b184c225a21d5c1430cfa1a944a1888d06923294176c2ed0ee254321d4c5cd219243341c98a608693050c1d48371069219fc352894911ee0cec11f83ab2bf22cea1d5d5f9000d0d2633e869b0d4a1e3c4a488f706762f541a480068753050c61c8bdd0cd612cc82d8285047e1e3c07f8b4306aa30da1c4c8f706750e1661c91371b6d0dd661c8b43152a300a1aac5c7200d0bb672d8c8a84d317349304143828620dc1aa814304d212a433e93f9000e0bb45c68b7917262cf4217848b146109a608f8e0304d219f433686a51286252444688f7258a28342178d6884d319f460b8c110cda123435286ad128625241b1888d11ee0cf4a9b941904da03542148c0f17d61fa41344355828620dc9fc8355000e050c176867d2a4e1a944a18949111a23dc19d8b3b258a2e121b8c66b06df19a4623435586aa050a1aec42f14190d5608f8e030cda12342e6869b0d5a1e3c19983350b5244c47d04143828635c4609867d053635cc68983298cd60ca20a1c29b02864fe41768b43176e2dfc33680e50cfa586c5dc41438536047c70185cd062254cc1aa835b1b32375c33e814286b70d1c445888d128619f425986a10c4e34ec1a5cdb90696366a1aacc39180630b461d8c2106a712cc1a6c2d706190d2e16b849326ad0d262e68785071a1efa1a3ce4b1cb6348219dc4a506750d0e72592c51a310cf67258bfc86770d949d54337a58a396c6ae43319aae1dc4689432981ca586a18ec6351a6d0c6e0c68d9a86331df40a843138bb257d2028c05113850c464b487e328821df40409260861b124c1cd88a885db0c34003831306220d9c17680f9062f3c942e28d6e8623001c1868310861f19ac1874313861a001c189831701be03e478f8f250b8a1ed44b481a100423c3a18bc007061a0c4c33e83170cda036cb0d8dd6862f30e433580df27ba03e44468f251286171418ad55d0d410c4e0038311980634e4335867d061f0374b0d8d3a861b20dc2548007061a53ac1b583691a2e34442179072861b42b433e830d0d064eac33488f1130a099c6f1430d8cfa301c69790d511e226141338d4085db344c06f8d70859b157c17640858fc21f9c0424005800a0b3424142cf816e1d4c16743038d1a0ba689882e92a09) (ReplayFast.packedGroup 6 0x5ce1c183b880930124142840f17ba19ac14b8007166e2f542d98172862b122ca6e846b031d0a5e1428049052e005a14dce4b17a90a5e1f58bde850b0a5c41b8285000e19fc024866b081e300c5a1829b06290a1614b88370092005c07b828507d630da142c017070612e414285b1066325e4a6183f0850b005c335867f070612e414286a10c3e0cc47098499213e50bc0d483550eca19ac0728e4b112224542bb85530d1a4e521aad3bb2aca201c13d433192f22fa2142c943111a4e8c725828517fd0ca62f08dfa852f01242078297000e0ca42d983bf16890ca633f866b0d4a250c4468e4b167604dc6014297802e0124afc85b1017e03dc1948297070643a44c285cf1bfa4ec407f878f02d627cc3e0432987d63012142d41d18110126024840f06aa0a12187c83716b10126024840f066219fc1428007002e0c3c06f832906fa03e478f836b0b6619fc3358315a7ba22344a183bf06290ca633f830f0b6620dc1948cf6861f16cc0038837061d106e1be879d281d0cc61428049081e001c07c83f9082e106c2d88330883725a43f180670ff6000479287a7105a3cb220bc2870823068478743f981ca0fce41b8b7e850b012400380f9050a0f5e1eb8f3301ca2d42142c0490cd6005c33f82850d461a942d983f303ea54a21f9d3a305310a160248007002e25044a1894921d2261444688f70fbe3884a1787ef03520a1433f894121d244dc4a1888d259e084c20b43b98f3e39f41dc43bd8f3a0ef21dcc38302420fca07dc28b260229aa024c0fb07f201241aac837077e328a024c837002e10741dc83830cfe0d5444590e9226e01241df8db486ab19ac1a38e4b0fc625a469d877d00ce189c03887450d4216c43e040fb802e10741aa83830cf204842e680fa86ab005c1fc841d06aa104420d8943111a4b1420cce4b18e51046a86867d111a250c1648ca686ab19fc33584110d4607d4090879f06aa5572208c94112862524874888d11ee10441dcc67f128243a489b8943111a012496741f5891a10641dc9415111607d479e441d81ee005a20dc2c902421e7c1aa8cae8833436424683b903f6505220bc94911ee250c446894121d219ac1a38411850a435a0b4c1210d1a03ee9ca816902d6157407d40bf802e01261c181210f3e17340b5816908224f6c9ec8049017d104e090946e882304841aa440f8fbe005a202c2d527a10f4e33f83d287fb25044a190e9111a44dc72d8e4b1a3d0fe69ae801687ef22341f643f38b9a4eca1f8c1210f3e4eca1f6ce5b1c9631a21f5c1210f3e0d521f1cfb508cd0f660b4816b01f7012407d42c789720b8c9e84085a24a0d0a00bc017010a0b1c1e0d47319ad0b1e0428017058e0f04a398bea8783005c003808507d203e40d0947307760fda163c08507d2005c1df83951be2530c60a83c10cfa31fc6b280212af2356200bc66d002d0ade2d980dd031a0b1c2d2864b0c9222444478915124615dc2f8876507c50abe2e680810f7d063e72580e51de9030631a83d8802f021400b818f07d20adc06082af096651cc5b88ce305ae123c676839b05650abe24c800718e212ec51b8cc68183001c33e83eb0182068415740c1968e30bc61280c107f50abe07c82af135206344458f0f21d2036c8b38bac87d7301c6978d491a4a0f4e3138aae856f4da404242b391264f720c7c017096602141ca94c307d201f41df818f180e311c617887b1849063e03e83e9072a530c6f884b3056632d464d8c8f18e2063c24788b528090ace03e83e9072a530c157952d00fa0fa433e818d0566459cabc88991a4a22344d442b3872a530c1f88cec855f35246e18da922ce03061f2889880fb0e5402ec5cd0189016e03e81a10b69005e04283e9002e01741df9473000e12cc60282d71c96124c44588e3010a12649b3805a80bb005c04283e9072a17341f894c3055e03142598c0505ae392c249888b11c6016e1f58c22802f0fb400380f9010a0fa40d08499096619f400b84bb047e28dc9a680c100b6017416b8e4b0926222c47182b30b660fac5cf42b386520fac6d1405d9a4601740edc5b31701017624882b31a85016e25d87ff03b6380c222805b24b60f4c095805d14b60adca148edb102d005e1f4849926ce005ca3980f903420fcc07283f786923c3a1f9c0f90342348c0c58f0f01ba2efa1f6c08507d20e542e68df129860abc06283ed07e317341ca875108b61f0c3e0802b0efa054404087e1102d0fb62598cc505ae392c249888b21d2238c1f58c8d22ce36321f5c39b19d5031658c878b049a03121f4c7e90fc625a4228936d00ce1ecc3fd8816802f144c31a874f0b8a4bf415f845b2392005ca0f43e7a456459a1f2c4b329a90f8e3eb9564808703e402143df9cb634921eec2c9224a26a211fc5c5047d0f663ff84450dad0f5e06e8f3287ab171479240458a2601121e9c7ff088a281492a43d189321fa44b487712b9611441e6c47922990c663a8845b0f8600ac18c881c80fb1fa4228881880b7076c02d807c87931e5c3cd878b16321f8401f43c1982a189c6bd43bf8b8a0aba1dec7470f8101164c290e90d1a43eca178e210cbe0112031c0631dbd0cce867833506663eac8f290ca877703748c241eda58a08b40f693e31969050e0f68a84810b050c41b80850b620cc4157802105f901ae2e2806a853b20dc14e417b8952))) (q (ReplayFast.packedGroup 6 0x4d743c7879b0c9e0b1c41a80670bba0b5c3f787e11e721f52157cd291a660f4c6a740d18a2a0af2062c0d10cd6005c3c2936f16321e2c3b887e1018a19f4a9182af07561a841ae8942875716c42d982a5176a020404e851523690d76199836f1b350cce44688c8818b2c643b8866b1bea0e2c07580c504ae030c2d8867b0c4a203c35090c31282250c3c78985111a4aa4464836f1b2103460688332866f11ec95e40d18c4a2c643f087710f161f5c3c2866b005203446458615194d0346312866b036612d436d840b113216c444680d10e9e08f2014c6250ee219f407580c50b621a844a0894321d2235c493888d0db600a43f981b706b6440464840c587160312199c78516321f843c582af84ae0a961c682ae850b227c4c792a882f719ec7d440e380a6251204ace4b1709012633581f48053396c644401d8052012400e801700520254071866b0c4a38344a1888d14fe1fcc0bd8e4b0cd638344a1888d050905ee1d1866b0c4a29fc3f78693093a10fc3f4943507c2206440b8ee70c81038e04a8029002e015c152866b01c623d4477867d0d4a23cc446817b07ba0cc20bdc0e311ea23bc33e82c920c6353a071c4a90cfa19ac199848b2756038c0bd433386ba34ca152c01d0052005c19b83d70756189c6c38693141a07ec19989dd0fde0a921d5c66b14fe38343f78943111a0cc41d58e4b19950cde19b83d791e6223486c818302210cde24e83a30676332c0a1843b18ea12fc348811f055a0922199c3ab09dd02563b8801d80520074024c0c912862234834401d8052005c00e8049053219ac3128e0d12862234254904d0d26025433586251c1a09564a1888d1c9603f61b78d26812b1e3c3c2838d01ee0c4c3dd86410ea20ccc19b4049803a01243138dae809319ac7068943111a12349618dae803b12a43358234801711241be828b003a002c535809528e100a61eb866b002e012412a80f500b6189433e86a31282250c4c2888d1c364b3ca8684bf07fa0e8c21f87e902221274a20943501fa00a2207ce4b16fd0ff6335801701ea189435183f792860f8e446834682231fa408843d7802e012412a80f50cd619f431286930d46250c1eb85b3093e1dc43c281a120fe41e44128fd10c8215044088f0b03ee41621ebc36f1771057e25d815e85db1fcc9c6425580920bb412a86250cfa19ac351894307ae16cc1bf43d784aa0bb41eb866b0cfa18943518941130a386c4a193eb06de4da469843d78cd619f431286a312860dfe4468e4b170a0dbe490888d0c4a19ac2ef818d0b4a500c2b385ee85db0e2c24b8f1905d9095600b82548663392c68d42ed8cd6005c12a805b05da03e41eb42ed802e0954335867d0c4a1a8c4a089851c36250c446805b01d62d5c06e85a51939095602b825704a90b1e6b59137190909963c79260815304745478ff68093005c024866b058e19f417682651f2a25044a18985111a0d1c70d92cf015251044b4865303fa019a176c78101ee0bb47ca8941128643a444686db2a190bb633e82659a7a392c446894304c90b1e1c184b9058e047406c8ff7071e4e6423a8a8e858f0b1c33e93a30cd60dfc0fa83310d4907d64a183fd07ed016e25a90188093005c02d8df10cd61a4c0248f950c4a25044a18985111a386c72d8e4b03ea34b4689834724a610fc24e83a30fde0ab439441f5871a1dc43c283131b36068432095d08093016c6f8867d03ea012413241f58d260e343b887851b3a0c4ca9181a10c82062c7f5404992862234725804880b719f433581f500b63e544a0894321d2261444686db1c36396c7258c890ee231aa02dc1f503c2016c65489251b75016e3358693072a0bb46428cbb0966189c0c6904d18ba1e3c3f784670c82016a176c3950cd60bb41648dc903620f8c6f342ed9282250c874888d22ce396c7258d930ee234ca0fac66b01b207d47ca8941128643a444686db05d907d606c8ca91aea07d4132c2c91bb907d64a08943024622348238e4b071a34f206cc395298502fe40e8421083e1d443a28ef2809337c469e40178092103c06c8c39106e012406c836f0092103c06c8c39002e001c603848b168e12a41b584cd11e2261433e90750c3e09946204017809203641b78017017e07d41eec5b102e50ef618983bd00561df40338151070b1f8440a41f5802e012406c8383017e30bcb0f878f08ce31020b4c4a3094e326a06cc169106e012406c8169002e050c899866d000e2d7463884a91ed505a620780d9000e03e40248017176e34e433693dd01b6222c874816903ea44cc65241f5881e012400b867f070a1ffc000882d0f3e3cb20b4c66d27ba22348998ca50cfe10749f540d981b220dc2078049002e375c313866d0cfa03dc69c89a9111a250c0b486a082871234336867f094e07d435189ef02864f8a0f6ce5b1b31036600b8049081e19b407b81ed023a380c1ee867d095208d42128e0d0592187ca9680d91b5110964a18949111a23dc9628a0d085e370a0f6c01701ee19b4024840f07ba123402481ed0c4e07d465a43dd8cfa34e41ee8dd683db383425489431292223447b90d9141a07ec0f641698b620e0c0b4442387e24faa20ec5b100210cc62d8838109720cc21f8c5b1111a00421f5ce5b191d0ee672d89a91b510d561be8724852f106c0334201885a0802024c01722660122142d2c51a61) (q (ReplayFast.packedGroup 6 0x94711407da3b601f20d1c2d7058d01f60d182ed16321f5c627838b00fa2d3406180eb04de10a461a94c118550bb60d187df03460bb45f384bb093228dc5fd42ed981a30740d18c4b05da30ac137960916990bb625882d705da313c1868c3485db12640f38bfa854b03949818e4a83470a9407b81a285874f54a2041a3854a068c615826f28824f545a641a3834630fc6068c4b186a0e6c21584a3147e29ec62741a3854a068c0058bfa83470a9407b8c0d187e2f9c1528c4b03462d3406f836b01f23c7c1be8bfa83470e0c725888b21d250bc6fe81a901fe068c5fd42a5983a30fc62582a505850b261b282d7094a0b1a152cc3f05921dc43c28b190f1630ac62781a10fc206541528b4d06d23eec1c38bfa8593129407e8c0d18560b5c1b282c78ce6039434c8a3e858730d41618c0d0ee22c64615825f84be313a161c12d1856055c4b4412d86ca10ac1cd812c84ab226444689fa819f1a1c06741f58ce654da0f6c2871f7905ee61d819518410446248842d26fd00ce312867d095e1fcc019864518b900ce70d81b705d900a63368029106e00ca026c77101f900ce00b801d005200cc0bd8943111a43640c18e5b258a36a40888424806719f425482351b561dc407e8deb084a0b22014c66d058619ec014801d006657c43b880fd1a72375c6db89a9036e1fcc0fa888a80670b0c312867b0052007412a8d9903da062c575888b111e235c493892306b636dc25f82c7176e542489986910e9e41ac87681a11bae06a4092804d1f8e177c88080330e1e4adc2f742c78b6236640f6888b11ae0d6c6db888f1246375ca5887d7163200ac67a4255897637c424c8a370c4a007412a82c71116235c671835b19d90b1e0d08e5b058e36a46c7838b163206343f980c3100e20447f442558342126400e80eb088a530c07c909f06c60f042598ce303162dc466380db05ae09521a3cbad01b634ba161c01d002e3764a398d04805319b400e802905860b4c65242c380520b0c312801d03661dc407e82d31bae36dc2ef84ad0fe620ba169c9690fd212743b884510fba51cc1e64029858600740148ca507d6323c44588d726d20d6c64d4029803a0b0c25a86db2abe22646cc888d00520b1e1dc83de8587005c33e801d1bb232dc6f58627031a4da46e286d52af222646d5888d0ee226a46a542c188621224263401d803a20dc00642bd870604742e6879f2476119caa442b78916129436841f5924e4402062ce4b1a6d018e0db87f3220101260158cf8801b031400680490cfa018c0fa944101fa0b04312866b056e24a44a182bd0d42392c2d9888b111e2ee449183ac84d3047c13442c18c4a19ac15b89891252250c35085b1057a392c445888f12460eb46dc92a9023e099215ecd2d1a761fcc0db8a9e856f22341b78e4b1a7507d60318625018a0034024867d003a19ac0fa80f9056e0fdc35042b78b660fe420b41f580c6031400680490cfa07d2157c5cd005507d6312866b068e22344a186a103ea0d1c4478923111616c446b83ad055e0adc259834a856f0adc1ad81731aad0ade0b98d62855f34b41ad8d2083eb18943358347111a250c35085b1111e248c445802b075a33da015c751072611243e087c300561df403688170fc21024a274063802e031400680490cfa19ac07a8d3d1c96222c4468985128607d44b4944101fa1df43b986532a4636ec35084af0b62047c930878f0f36020441a87ef00c507d600b80c5001a012469e8e4b111a250c07a867d03ea16c46e9874f023e33e41c980b528020c4c0b3879f2a9e198c1698449058107d6335869309d21a82024c4bb093228dcaf88df101f2012415781f50b660dfc46c892916d61fcc0db835b153e2e8a157d4c3088a0d8c1c081a10cd607d42d9828716d22d9c5b284b305ae039412ac6991e2907d633e86250cd61a845758254809337c425d8499146e005c02b866b0d26342427782b6801b031400b867d001a07d402480f483eb07d40f082af192e54343f981b71116249c8808ca6855f18940d984b50db63fcc44c889b113e223446d884d131e4b3c1ad92a90fe625f430380010e2e20144048ff91fea25cc51741f58c4a19ac07e81f52a1a322c447889503162bac49182bd194d07d607e866b0db60f8c44c40fd893a1fa44b4843f07461df43b9914d00da0f2a024cca91a7a392c44590e90daa36ec0248dd30fd225a421f874f0efa1dcc0368816809334f4725888d128619aca9186a10b6237744478923112a1a4c6ce818b03420d7c308864f0c8217740fe8049072633e2024c74f0f820c4c3be8080801b19f424c8017009251cc9b381e1001a03f43ee87e908a206be1e68968801b03e402b85b3001a3c5c79285c5035d012600e80170d2603640bb804901fb03f40fa4201910a08020fac6250cd60fb40fa888b111e225435088d712460b0c64885df031a0aba161c18b06b6327415ec5df055d03f636d8899111a392c07e42af86be193a07ec6db113212d4335955f01f905de06c839527461fa42288fc107a24b443a8881f0c820b0caff404981b207841ca81a102ee012463a8cbb193e324c257842d073629ec631845b1fc501260bb80d900920abc15e869d0c4e379c6e485d903623eca15ec1770cd61a8425a80d9072a19ac72584931116223c44a90e9130a248ca1786d5035e3724233831306be) (ReplayFast.packedGroup 6 0x58c03f8df128a601f40aa8d2b1a6a31dc6a6842d073606c42568d510cde03cc088858b1a8e1fbc30f820a82ab01fca29807d1be205540d38c9507ce0b220d5d22b285d069e03f8df102aa514c03e8499034e0b2444590e922ce321c1bc8c64834f0e6c24784af05ae11bc42882c882ab01fc0b1838f19e101fe03f8c0d1a5634fc0b18d350736128c21884891aa219c4a0e815511160d8c87488d7040206dc4718d5305aa069c08e84c106ae504c99d41a79a561224606941d1116128c1cd88e311ae10c43388155213a1f643ed87d7214e2a246668d1d0ea20b7c16e832d0802100c0d681b50fde1fc440a81ab0c3e069c01c82028403303469a916718ed01fe0b1807f1b3e365461584a3085e122c6d8818d1352222c447888d21d2222447982b7098e35841b18ce722ce325408e84c104024cec0d4937f03fe187c0448da70626176488f825f9d6a059a100cdb1185636cca6589d080ff058c03f8201187e36f46ef839b091e12bc0db8de113fe35dc16b88e3061a23446ed82fd056908060b1807f04be10c4247818b04ee128c1cd81f306ca08040b694590591080653d8d88836f0d6c0db8623040109de2188dcb0ce2507444688f3056e35b41c1811d0952055453d8cf10732106c15e82c30626370212fc07d186a19dc3c1825f104501fe0b1807f195636f4256839b187e10b467d8393187e377c53d835880ff058c7668277070605b403e8305073610c40c58359065222648b3807f19710ca624788d327522112182c43102da058c7668ca11b8e1a147258673147e33c4445955f21d2373411d80ff1b96106c53d839905861e7c1aa42c38ee61df40338151065109de16184311d9a09dc230839306b20d946b68d89073629ea13bc1a103163ef211bd1671dae08da0b1c0d90572058c1eb416d870619dc3c185d50f1205b44114163855e339c1578bfb086209dc0b1811d1c060af217ec6770f0653220b1c2af04ee2fec1c184a906b20abc0c5827718ca0e0c0d08d0b05fa19c4a0e8a7b2abe222c1cc8d0d21d21ffc6fe8329000203fc41681631f963edc03883b70fce3f3213bc27705730abc67d4277855e33341578bfb06f609dc6b082b711e622344d48db084ef0ee413b84a9058109de24688f3111a0ae43c4878304ee068418242b991e6223415c43b986ca3372182c18b1f6e3f24182822886f710c4673405f896a43a44c28dfd285e03fc0d493db222a017a1acc1a103163eea0b1d1d91f5e058a0d7cce7073633c20b5c45109321f743f481ae816b02d40b5430987ca262217bc0b121f10b264d48e4b1bd90ae67258d06844f0bd447141f38946122c26388f303160e6c15c4193a87207cc183417182e2064c00141898312089a161cc35183a04b461542b991a6223411483c3078a0c1417b830882c34e7c8e740fbac1608ba03fc48b03160ee2037c431220e0b0202fc4bd01f5014e03e807f059201bc02982c31a55014e0b0805f27260b0c64a811d2bb20dec32880530cc61934411405f87060f7c22b87e912d2017c3be847908fe0e9c033807125ba0d620b0ce4b111643a4a17816119ce33c40c294a682c30b0c1f1406f859201fc254838300fa12240378d350736058463b8ff71faa06a46a987f311f2236446d884513160b541ee92a882c30ebc6a8941d111643a4a1783e3199901be03f82c900fa0f2c254838300de33c41cd84891c96222c63288e309820b54054406fa7261d4422f81610c720ae497486cb0ee601ba0b0c383075e058431f913319650f2e03e807f05920ebc1c1867301ca555c44590e9285e06a41f584290796533c3a883cc87d712a41d78a3f07c633c41cd8a7b1a150f8e0d4838327261d4422f83cd879a18e415c877f0d9609f21e6c1610c7e0f321efd13319290f763c78a38879b37040dd8de8859301fc03e810d097a112c07e82c91a56325407283cd03e90b26225810d097a0b2463b8d51283a0f3644590e9285e37f40d480ff15ae07c61c185cd0f461e7c0f842c98706088408684a9097a0b246328025098a101416342c9844204346328221089612a425e83831c9628fc4458d0b14f643a41cc942f03522b5c8e3829500ce173436e4221870602c43a8940880ff01f411082c9063e358422b87e92882194432a85cd19ba0e4c05887512946205c89891b900fe169a18fcd6d1a3a122c1cd842b1b124d540ca888f11aa0f0c12d939319b90b2616480fd1ac10b261d782af19b9088603e8221059234ac22b87e907bd0b2603e82c9091a19cc252836505ae03941e6845712d21d9418588bd11860e64428831f2bf90f3616b8365094a0f32110c2c900fa0f741f18363199a02c43a8845f294644c46a3822126690f8e6a88d350856065466683932726117c7f1946307bf4cd46a343dd875e0b24252807d06ca0b5c1e642c980fa0b241ee80fd1a550f7616b8365091a0a9412d80fd2726339a164c2c9075e0f5e2e6802b1999088631f822087a70e4c05894a2879b122c51f82a504b60f2e9c994ce82d7171c0b543c1839646921dcc67301ca555c44788d510a210ac1cd83c3289628fa1bdc0b106f6058a09cc5c702710eb60728d3e8757093c12888e286ff2d241b58c0886df400408f8e3f24c24bcc91c435d8e8a1eea067c675019d0d2e25e93d0850b0a1474d42ed8952222c44681231ffd0096725888b0952))))) (q (q (q (ReplayFast.packedGroup 6 0x175441b84a903f61e3c08f804680a320dc04180a300c219b408f90010b9a54640e081c700a2024406a9537111a23cc19d8cc0812337cc23d90011bee045c04840a380c2020c0518029184a20dc831805d17fd03be2d585f92711028e41b84a501460184041811f0d22170c921878f091a19b40fd904d184e188461440a3810619dc347811f0aae170c8ea82250a36028c97540618336020c8a1806101de0a72155c88d054f26244a18e1b2ade35a214ec0610052305c41b8c1b052e38144a1888d0ee20cf2030c061002d0a5e14b86250c4e361a14bcc190c42306a13bce4b1815066e0cd808284c3122c1b2934883f30614077c7e92882115c99a80ee833720dc25287e9288225a4134848d0cda19f43c787a5209a3aac30f81f88273538c08f8691200207040e3813880c318e4030819b00c2072c05282188273170c8ea80a3248604e497941fb8cda19f48268eab07fe07ecaaa41f18c42559a0bec7d702f905163f98e1b125a2a7a041c66d010605140f8877104ae2e8c58c878b0c421f8453f83b10fde1fcc214809d17362da40e4947e83e3051412b81f10ee219b448c8d5d1ab61884516906883e3095c3b88919106e0da4252867b027e077c3108da8828b020c261814503e22e2c07e81850cda0a9c5c680f50fe620dc5ca81f78c4231720f8c145010607c45bd8365094a130c41b93ab29ba23d45d08691010e23bc07a956f174507c6336848d0fd2115c26180fd2286061499a80f5106e129426181f106ca54945be81db0fe62c2a0a2c08303ee051468782498cda09220a2c4c3030a03d43f4845701fa450c99a8d79106e12a433d848d0cda3dac89581451a21092625488371ed507de04181f7106e19b409f848d21c23494151823191e6085e446820b82ea54da0fbc83703ed080e16b83528403199ca2041f78cda04fc87087e908ae450c99a8d40828b386c3f98989053a22340a2953683e319ec266907511e218844c281b79c362eba041c083106e06dc59e8b3f0ee2450c4b48b3b036a2d1c3b28314836f06dc6078369094a07c48568c2483e3246410b8bfe836f1dc48a1944112d253ac33382610b6654ea041c083036d077e3368aa2810712fc261869300521e0c8a186772132208c0d0847327f203d4312883720fe3f444088805101a190482c8421083e174489a81f701061ee491082ab1e1506de0db8029228620dc14c41b7906e06dc01481c31aaa246425182171a1d06de41b81b68387450c01441b786d200a48a181b7129223dc86a833b1232347a0dbc0292286130c7ca80f503423f440ad8020836b0da47eb41078d0a12c416b848f1c96222c874898511c650bc6fe8399073e0e740d484210fde20d43c98791066a041a0b9c5cd02e506b62ec9424834f0ca444c41998bb255020bbc1c32911055607f8340823b19cca4d40f38d0a0812070c33709b5014e029805d871a0172030c2430332044a029c0612286014a048c0a5012102ee24982d7067623c40a98671092623c447990e9111a37f4a179537045a01a407080d70311014e030805303d202ec1f481768177014c05d80611a7e1fa44b480fd0ee61df469a8d51258a222c49380631aa61f8c0a880670e8a205c22a8ccc81770184169805300c203f44b481550176376c6e38ded258a10bc445888d124e23cc03182b71bde36143f1811d052e341a05dc15500a607a403094410ca225a43b2849d0176377c02c8d89034e342a05dc0e5092603cc25780612882199c0c682311116249c031849300c25104328865312d21df43b987e9035a1f8c0a880670e8a205c40a842908aa187c31a937f03521874a9780af19f628fc1b180bb077106b60f48061288219444b48765093a378402c8d8b1a1a069e08e84c108aa106c12482ad074e019a031c68100c50556029806101fa05546ed8cb91b8e37b40b1c3e72589055603080532882195432889690eca03cc164888b21d2459c6558059272a321a079c0612882195432889690eca03f46de8059272a35b2077c5cd06dd014e030807d0fd2115c99a8de500c201f44b687e908ae4cd40298dd4815304840f8407f87061e7c23e406180c201fc3c185d502d2333203fc07f2bca018469f81e900a63532030c061015200b63c1867710461f843c485d525d64e5c04080ef005a1ee2054c07f2bca367c0f480531b59018603080a913a64262054c07f00c2123caf280f31bbe376ca6f8dbd073612bc1d6830d26a6065416a82d7111e35dc46a83830982058c05440f380fe018424795e503d2014c6f681551b8e10ac1cd84a3032a069c0798fd51fee37bc0d487f311f2236444688d3108a52f49a941a789460e6c215848f05ae238c46883c304b64e4c6834155a9be01fa030c07f2bca018433b87830baa05b441187d702aa05a467d81a71ada42746c441a7825a33c20b4c3932609055603086770f06208c3eb909908e211cc2ea807f0056297c2ea8d0b1a1a507433881950bbe223c4918fb1272d0186247807f2bca05540308ddf1bb636f41cd9355032a223c46a8cfb02c757949c9825b078e1f5c7578dd480c30554247807f2bca07a402981691b8e37b4215839b0ce2429c53d806082ab01fcaf282b900fe07a4af28053055e341a08ac11527fd041e16b848f031e0a946fe876904ba042408381de82231a3411280a281e735dc18f8d8480ff) (q (ReplayFast.packedGroup 6 0x1fa40c280fd01da20943f782930ee60b7c30f881f0ea202b48a642df8cda29fa0b8c137094e124c336867f0d46250caea8170859705f416482cb030a03f46ee82dda37e36e2165c66d02fa0b2425a8457030a03b43f78c5d0c42071a076c49d0fd2209c3298825102e3b7c07642c9893a113c84f424f8cda04dc2538055049e054a161c0b305850b1689193948587144c86042b981ba036c63842a79c3636da04ac095178d0a5e2078bb685071ed4412417d8ee205f48a18029002e0a5c1d781b927460a9c41b8282854f20dc61e4213906e2f720e1cc2f1c9630020bec297228600a400b837104260ebc0dc93a30d2613a407e8017056e08e40e18c0b02fa30ca109d143052e19f43518943111a25044c28029075e06e413b829b096a4f8c71081a90fde084c11c8e4b054d070e31081c2856f2f8c3108be4855f070c25a89d8847300a400b8239038909de00b827703890a6e14d8be0855b124c77a9556845719b49f6822a822f045c1a142aba156250a153ce1b18010a76249866d04590a5e1d7913303730b4c0dc42938d9a1b2440042698c42311a0c7c493031d070e1128be283730a4c41b8293038600340308297094a1dc407e82252ade06e4134429780c20a4c0e1800d008e2f8cab7894911ee0cec3b88bd48527070c00680470507450c3b880fd1872300c7098bdd1d3630b2134c67b0cd218849f181bb03be30b211cd1bf185d08968df8c30801b0b4c0064203a8a6005a0fdc7450f5a1ecc0e0c559007d055e0ad8292801b01848a181c1001a07ec0ab8457093a1fa43b88825266a1d9402c8d4482af007424e87e90ee220940ab8c0a83f7011c03091430382003465b81c503d22c843b88d4b1bd620dc05d400d9bb200340e3c4570fd24cd46e9400d801a30f20e2c029189107068a18185002d06e6091894083370b143e0406580ca1ee20c4c02917c905fe0148c3c818b03146e740a38d1a170c9e14061808e021463c867f00c2028c6ab817f1abe57945c581890336356c33585b30d4218846ae419b810a028ca298d56831302140518d5700c257945c5817f1abe011c63c8941128643a44468e9b1aaa03ac9f88d0e82ff018404280a31aae011c63c867f0c7212d4a2995e52a62356c00383bb1a1e555c44590e9047208ec0d480ff1ab205662e2941e814720dc023808518f2028c0bf8d5702b203ac8df8d5482ff02140c4813302b22a440238c7902fe35720c4c047010a31e409b8b8a82b3021405182570f0a0e341898d58814702140ac8d5f0146355c0238c7900c212646ae956f128243a474d93431aa9056604280a31aae343c0ac8b8b071e333a0acc66d008e021463c867f27d60fc49f840a3810a343c0518d5f02b2356c725888d128655bc6ae40a3810a011c63c8137171619b4253867f00c218e40ac8d5b1c96388c4468429199e250c3a886a525d2207c2d880a282b302140238c79026e2e2c3c185d502d2333a01ec06900790216030804702b207140c495e50fd2450c0c280fd2ac612d46bd819b172219b433f8d7908160d0c4a1888d27e202140dd8d10833718846be416b871e05aa0c4c7e92ac631fa0acc77102b105feab781718cda129c33f8941128643a444690d7047605c486c415980c2011c0bf815882e305c4a9b417f88ae1fa40bf9335106e35ba0bfc7e9093a20ac0c280fd2a9605fc8df82a71a22541c6b3417f9b06346c6b5817d81ca051a0accc7d106e1fa424e8c671056061407e8c81190a0aac7254143906e2e3a02ac67f21d250ac86b823b074a3d740dc8054810b0cc46c1403d8926555c06b822d007a062201cc03903a101860a180610109050e0308d57106e011c0308c791aae050c607406185a601840e188371825018602381c3182619b424680612286005c14b406197ae19fc3518283009a304202ac03d0005011e02a804700c205644aa8d5682b3255422b87e9266a35ba08bd12527e1018602a80612be20216607807ba8a600a2030c055008e355c0e18c1280ab015403d95e500c2011c02a807b023e1734a8c8cde80f701546f8805500c2011c610802d0051015602a8061008e1b3c3c28b190f161f8404e808102b2365a02ac05500c2011c03d8955173901ee02a804700c22554690836727e2080c336888b111e22343b28923128619f46cd807b1b3a18842ef834311d216c42d985531b3219dca8e817d104501ee34880871b3216cc56a80ff00d6365a02ac04700c20154367804700c20154a298017005230943368c29167e2ffc61385b30cf64f74310808480130b2c00494d080ab30840148919173a34841b38c2100521a442ab85c104061d9484c867725d65474238817f00aa01ea048c9432add018603081f90121028e1c983d302d210243e0409180c2255403080470cfa1dc422b80910fd24cd45da409188ae061407a849d0fd242644b493350eca02440288d3a812354243108343128622349f88d36810718846e84061808e1a4c03095f1288219dc00b80290cfa30f42748c3b0ee2177c07e8c2d0fe6047c2e6826924721e3c28393d325510186023914300520184af88b4280c3127401487e928821dc44b487650efa1dcc03080511805018625d947308a2572c8a687a90f661ed41d388170e5e00fa028c3670405011e0308051008e020c08f85cd2a32333a023c48d010601440308c0f0052) (ReplayFast.packedGroup 6 0x250c09c90e90756223486b803d0475029633f80a502e104ee3c7813a837f55bc0a9c98500d220cc4188715042a238c0df8153073e25ea10ac2d905b621c20c9c4a70cfe435c0c9823a837f054c471839d037d064e03485b9122e003e434887d001d059e10080870cda059c0c98215010e09946398cb520c612a46418e23085631842098c9c84cb0854043941d0c422234479826d04ca31bc63a82b118d50996a0e888d11e609b44458985032a02b419d85cd04ca17341c1879f1eba560c214813b8fde04ea132cc7b04bf00ac62a4215810e02b46348c8f20c6323403080b30e9e17641c181d3835a097c18941938cda074c13382a082cf021c33680ad0baa085424682c90cfa12a416e8c7302ce320c19d836505ae23c44798a4511c6261445f83b5106609940c941678baa0e0ca11807f0f3e1a342d48e350e9e02cc0d687bd0b12059a16ec4a90cfa1754056941d032a18844458f5d130a10ac419878f143e327c0158c62842b1754043821503a50b2664886211926026c6464201810e02b430f802d0cda0804164867f0d46250c44682a68593187c64581b7111a250c31c8e0519510a9e1498d3b053b507469042939c960a746eb81951b3108061498201094e19b433f861f091227bc8eb86a3129223dc1368943111a23bca0e822d045e0ecc1538d31199208845018d18854f0bd423742018b9a0802149c02d0c3e021c0e9866d0c3e021c14982a18cfa32d43518949112a1062149c61f04cf0a4ca0e4115a7660f6425e8114842b021c056866d1c1a0ec44a1842b111a507464e802b18c1080630f808703a619fc253866d0402077a0e9c0ad0cda31a433e8e0d0952029409c81d320990806351836312862234b07953683ef02c41c9816683a70184644878f27b6315a0dbd41d194d060e33b88050f120854411416ba59e36da085c10b0d4905069f5866d17422e7407293e903e903f67ef8046819702b469c810f1a410296252836503bd021e04380cb1c5644cc0238491014a19f408780fd1a7635cc9f893eb27de12cc44585b10c3e26140a08dd081fb19f433684a9049234646a482a306d217044789075130a187c0a08d42814b44cc0238491019638ac04380a5172a2e145dc84b306760b5c09688f3108a2ebc1cc84bf14bd032e04380cb226603f44aa8047092219b46b98d3b0cfa12cc16b93f10566222c1cc839b130a36e441881c9097e112c9a340fda266011c04380a5172a015c0fb8b84819719b404380a50986123407a867b0196011c07e84a90492051468c8d3105460da40e484bf089623c45229075048226140c1861f024a560c10e8d430fde05dc05040fd8196011c2468087014a2e542548b8506760d9416b81b711e2238c0e484bf27ee112c46281548197021c05680cb0492349c0a28eed1a61032e04380a5015a2e8c0a28eed175d021e0528669019619f407e941d111622344c289432ade3a34352861f0b6244cc0b58e2b0396074c0438513028218643ff8278810f38ac34780872a11074e5c78bb5096605020b5c95501e9032e33480a5098612348998047283a0654445888f111a261446a88f3128609b4ab780f5039619f42548f5d2b06383452283ff08521fbc38a861f23ba1774474875b02d612fc210839911c6032c197879512c6259c170893505e61fd43e283c682d712a433e848d02d609241518d1082d7099c5d54139895212344a089431292261444688f72b0608bc50693ab07de089a089cd191ad2044c6c040a5a9b644cc0528df129c6011c09c816b1b92353c6c3812d1bb905ae0b581451a6235a48318dc2828b386c871826c8227128c2158e22814b19a48998047283a1244445888d130a23cc4a18139028a55bc0238669014a12a410084cb2272072421486790d46187c15040a5a7ea12840e58243099610a433e938f1c1a1fbc30f81d3043e029408942a185ee087c0598cfe840309b46b5833b1a6505ae89994db1ae636e40b591cc828b37c40568145040244cc6f994e329b612846ec8d3d1aea0d346dd4201808e3f546ce41458cf618842ef80fd032a536c80081a9028a36dc69693551116223c44688e91246250c1af869e83ef3ae40dbcbaf061206da0b5cd3b07ca36e207ed133008d02b610080fd075e05f422b80ad001a011c3f482a10c424cd465740fd840205ac3f483af015a02140be8457001a0a9c8a180fd266a17d40fb956f05920b720fbc949071207da164d0631bc50a9e3f483af02fa115c056800d0542188499a8d4285430ebc056808502fa115c07687ef24a505ae0be8457054e187c0b582a0854f25a43f4881f0ea21ecc1e842a1854e450c33689690fd212741d780ad010a12c40be8457001a4f8c0d482c90746530cafb83e105424532164c67b0d46250c44684b127c606eca778e4b17590a9e8a1866d075e02b404284b1001a0a9c31094ef27c606ec07e8b7c854f35240cf8b8484e3541c5d641f79282250c4c2888d1c960a9c6ec40ada26609c40568c730cda05f41648c6d0952115c0c280ed18ea1fbc0fb42cb9a76188469e4271a26602b4336849d02fa0b2c138861f08ae1fa40768825103e1c8c3a887a50f66293c8a6427182fa115c13880ec859705f41648ca7059618840c28ca8859705f4164867d27de1a8c5ac8943111a392c0b68ca4852722344a18f92815b12740be82cb08ae))) (q (ReplayFast.packedGroup 6 0x19a4094941d111a250c705412981f2021c056812704a619ec9f7412796aa035c5d0410babca000a080c67f2ac2507207dc67f05561a8a06bc67f0cd60394410405f86fa017a065c1010206074205dc0b30e9e06b4718939319bd01a60589468802719f40094025894e122c19d8a0300d223c2009c4a913dd000e00180ff004a035c05d8087002619b4801829701964f7414b40bb800603fc01280d7017619fc05682a7111643a425a823a8177009405d40d7800600b402a409f8cd6067a02ac5c12689009600180ff015a19b42468055004a19fc253813704762264874888d11e24364a9b917b099a035c72582f5013e4bb45d040d7804a19fc00180ff094e08ec44c888d026e01540568b7b283a2e1204fc0250cda19fc00180ff094e08ec10b8898804b021c02a800301fe02b4012809f18e231a45a8813f01ba27ec2d98c671122223443b88f3029609b4a7c8c6b088e31ba04fc08700aa00943368003015a035c44688f3013e539c67e409f81fe049c04f40d7a7ba544a04fc09f16aa323c1b585b315a9009602a8003010e0094336823101ae021c0568c6904da31ac637844718a5035e02a866d010e02b406b88f3111a4f741738b5e81af021c02a8003015a035c093809f895209b4246866d1ed613345ab8b4f06c60a2c04f94a281af2d5421984a3191232342238c5680ab1234336800301fe015433f84a727ca53cc11d861f21d2227c478898f22f6133421483630b62397409d93b080ab000c016812100aa021c06b80870b9a03ec479888d283a31ca07dcc67094a1234056826d099a31ac01594ec80ab00b40018121010e173406b805511e62234a0e8e4b19690156056833b04be015206bc0ad18d2323c831806080ab09b419d8c7a804b4cc497540118b8219dc3c1909910461ee43c4923308ea1f840fd4003810e02b401280030cda004402a8c6d16fe34e4690867f013716cc0854055810e0094001801101f2004c33f805501b64fac78695090b66540c05b8cf480ab03e49e68bb6802702b46458b59021e3292008c66d0006021c05685c10cfa004c6368d2100aa0044a498d3a80ab02b469092eb01aa34ec16581950455004e04380030cfa170433680250026026c9ee93ef1116223487489850022015407a409b804a000c0568b9d25d62ee49578035832a3f42009c67d16b24fbc651809b01ea18846534003810e02b4001813700260924638810f18d1004e0018137010e00942ab85c10492003c1b194f529f23b0c783879f0836410405b8f7c801f12a409b80ad18d229140ca8c72800719b401280350cfe04d4056800316f6035c35285b103d2004c00780948007009409a80350cfe19b4056813901ae1a942d880ad02721234336800306c603ec00995371c960d1c5c1812916e104e633f866d1742050472585b1002504d601a866d004a170410580138cfe222c44690e9130a250c00890d72b061a8c2ff80568007129c33f848d0cda475c52284cd0026000a01ac087004a2d4401a810981f24f345ae4035810e12a42e080ad16aa04241b194f529f21e7c50c80350b521e0c1224109948a06545af40d7826e250c446941d012901fe1cd93611d35007e1c185cd00fe1e7c1ec85a9003e15743998f7c815307340de400391e223cc0c8818721d2223486b823b2a6e57540014025815a0804012866d017619fc06b80a91a7600b4149888b111a43a44c289430d4a16c46e88135285e38842ff8ddc8153035c01280bb0cda02b4310802d0152222c44681090cfe250c35285b10022261469e8d751bb2374c16b874f0166048c9d88199031e1e3c28b87650489044e6cb82051b3904263cf83830cfe250c35285b10022119c6e940d7804a02ec33f866d015a1a8c4a1888d01ae366c69d8209052603542ea81f719ed035e01280bb0cfe19b43518943111a02b401680a88177021c0568ca301661d3c0d68e312726316a054c293053902964458069a1d2261402ac15d285d009609981e902ce19b4246802500aa003c0348d1905da08bc2e680d503ee3322034c1e90266003c19580a91a620884664400f891a129c33f941d032a222c44682ed148a43a4127894321ae08ecab7836d00d2003c4654055891a19b425380ad1a4e01540308a030c42173469182c31a51015605683831a4602cc3a785d903a50096336867f015a009402a80a501ae004c05d8d810226392c4468cd9128609fc01540bb802603ec24684a70cfe04cc0f481091c96222c874898521ae08ec05d88308213370c1108d0281af029409c801381f6123433684a70cfe0cec1b282ed11e2291411790e9130a0eac0c8818701ae435c11d88310bfe04240099280827303ec02a816d0baa02b46b4802b19b103ee09680a8817717fc0a940a9891a09b412788f0814b123433684a70cfe077c18886a31282250c446822d045e0ecc1134055891a129c33f813303d250740ca888b111a2914874894306ca435c0df823a807b2b5c05440258cda129c09980ad02e200f45618a131b5207d483194dd111601841b18055004a364201ec1e9015a0294310803d01f6418c55e80ba81f719b433f86a50b6201841c180fb1c960394012888d028e00446c940fb8b621234336813303d2368409c80b3111603ea0b8c48d0cda05b403082ed02ea08ba09cc48d21d2093c0c9403d891a19b4253867f1282) (q (ReplayFast.packedGroup 6 0x1224a104009802a0024af282028013005400495e528a637c406c802905a62f946268c29186612d41cd941d0922222c471805d18160b5c9ae8c1a805b19dc97585570146044200ac837002a0024016816d027600f40c286390092365a01ec1c71b3900b600a800902da04ec00a802d007901261c185d90e9e0ef201ec015001205cc25e810d0896377465484b5020206a401e402d82e618e451483db039e1b8c3ff874f27ce0b1200ac015009200b400b4015906e01740168009001a02ec33e8015191634846cc8e4b11161734089401580120034024863903ba00546698009001a012431c81dd002a330c0348cf4802b0f4c22f93930ea2207440f91b9002a1932034c04903ba18e405883d308be1d440ec8068816309e467482d7016102eea718049805a20dc004800d1aea376425985cd00ba367469e82d7091e392c44588e3073601246dd40b1861a33da015c6210c29002601595e500124e8c042400980ba00ac3ef85cd005657946f880d928a600a400480b100c2052c60f8c27095606ec3f982fa81632f4c5f794e517ed00261ca845b0ea205a43e080090e5a4d0400486f904fa005489f402b805605f401588370ee21fa4026914308ae4cd40628db5111643a40fc8e9b194500ae41b802b0bea1a4c33684e90162176402e80b30cee42643c18487104605a43eb80b5045a223c49180bb1842042c6cd40bb8c2a33da05ac17b03160c6a059c5f50d2613a4336867b005230e46108c3b02f6054c2ef80a59116223c44688e91246250c05240b1805a00ac0148c36805700b401540a586be1a82015c66d005617643a780b300ba509427892d1054e223c49180a50c42177c0bc80ba814b4e4c67b402b8cda0174041867b054e22344a186a10b6233cc058839308be00ac3a8819b2a3100964a0894321d2223474d816a804300b400fc01f0fbe051c0be80ef002e00a40108c1b18520464258802518660174626834d1815009606c801e8043007c1ca94c301de08cc0a38029047219ac1578225037655bc4a1805d111a070a00fc021070603dc090879f0b9a007c05a81148043051c00b8029004a306c61e811920c600846054025828e03bc0148021004a30e46018e4b014a035a012c0ef028e19b401091bf0052057408f8c17004a301a0aec17d00c200945ff411f828e05f400b80290b9a05c40ae40ef81de1f7c0a3811f00522f5c0a38029023e2f84335801717ca03bc06c8bdb056e1fcc929411f9be203be0a3802901de2f7408f8bd7028e00a400b8be50cf605f45ec866d02ce0a6c44688f3128609b43528bdb17a616c4015416785c6051c0be8bd9028a0d2c5ed411f828e00a45f0906317aa00861c6802081df051c014816706c60e341c9838302962fc408f86910912051c2e6866d02fa005c014815d094a133447888f30cfa261444690752b0620cc077827682cf059c0a380170579059e0a38029029600840a3817d002e00a42e6815d02ce30e46018e4b0966222c4c283ff0f1e119c61b4167828e005c0148167028e05f4014814502e230bc0158bf482e3051c0be9063180200ac5f441678232418c605415d82ba00ac5f540ef8f1e03ba0aecc1b1826051460840218f0a051c0be81a1062600847e8415398764d54601414b810a011c5ec414780ba000a018c5e30061050600b81888277005c0bf41398922429a09ac4bd2599049e24982a48247056c11f411b82b60efa03dc1e900f5046600b81c4821719c493f410986e201f2060c499213d028e08d80a28077088c01d409b80c23582042c3af037100361d7800c80f30ebc042401d8ac20072014c1e9005101161118078804f1a34013404383b63502001c043010e0114639810b170a19fc0568d270006514c6a4866b013501160218109021619a408c80430212042c001945301f618840918045170203040934045a83a043c44580451a81049e001845d17022df4a0e93350736222c3eb942b0b15048e02b810f1a9504660019453093202b45bd8d2503c604ea07dc49101f50426021808700064de41c88c528087010c0018087015a1264084945303c6046433f93f127d6222c2d990e912ba360208ccc91021e32d2084c00309321174021810b010e02b45af8ba30cda123ca2981e3012a03e45e38b951116039416b84b11eb6238c34c839b06c6530c5d7404382160424001945300850426084810b0246049c30f862100ae000c22e81192ac61f343fd80672776194c1354127824e123c07d41098216048c084800328a603e409a86210c3e000ca2980f9010e036c0938499015a117408c956303c61f3412980c10ff6019c9dd8f630ca6194417482cf269a3d2462c8c5f05f212bc186413581b618fc7b041098216021c00194530211049e001945301f2021c0568135024e000c24c845d0232078c3f78061020a3972093c127174218840728e4b00ae222c22e80c11eb650ac5cd413581f202b45aa80db191e17142d98f5e81f719a40ca80fa82530b5c4634123800602b4043810b08ba04a4334849928a6427c07c812302720a2433f81351b4204ee0cf8060827318841294123821603e4043800308ba02b41478b5b173e2efc5c8888b1eb60b5c25881230d3104d6211941c8253042c001845d28a603e409486391ec204d406d8902826b0e443a890cf103a4ba418087fb00ce434a094c00328a6) (ReplayFast.packedGroup 6 0x3c8479287b50f623c7c40f84c50c3e00943504095803a20dc33f80838106045a02ec837003a017407b807f0176002404a80f901b63c9433f81170b8a036404180f4812b01c402e407f803a004406b405d8022007405d800900c201fc12b805d0c4220dc6cd407f8022018403f80bb106e025203fc01d0022246403f80d7906e348203fc07f0177007400480cb0ee2450c02683f32a4e00a406280d7021a12b40c280f50c4202ea065c01d0022002441b8b9c812b00740088d99152a3482034c4ad0012025200ec2d300d2514c0148011003a032c00b8c250296309c33e8c290b6603dc310811717fd032e034801112aa4f1462b401d80d2514c0088009003a25545aa406985a601a204ace9b03762264443888d012902ee33f86a10816250c0dd827080d3514c014801100d2007400b8c25185212d42d9866b184e188415d840b00c206ec1c094c3183d01a617f8069002212640f1806128a60024336807f1a4a349c2d9820705760d8c52a861f0c4233042e283191a5101fe4ae8263113101a60088009278a2da200ec01100122cfc00e8ba080bb19b415d404381ee01a2008c04301ee01fc004805d07e61e7c00880f9014620dc07b879f002234e42d983d51a6d028e00483f3106e037469c405d814602ec41b93f1111a250c3368043001203dc07c807f0cfa032c2d986a101b203d402880830e9e01741be8cf681b3036c3cf868d1e5a20b400087ff0ff61fdc03387a106aa05443a487e70f76208c41283630caa11c423a836115a9032e6e7874f00ba0df467a40bb814601fc02180090cda035c0ca941d1116223c4468923128620dc33e8bb701de2ed407a85c5226603cc18740a3808601c601187890fc201c4008408b889601b474a407f8fbe010a02ec79f1d1500ae0158d72808720dc004804304ae017458c87850fae1e2c3f0802b1ba202043a78e80808720dc021406b88560052028c67b0175010e021805d00a2039c06d800900d603e46b885b3062d01ae02e80510012008c3eb8d73005603d40ad8d6e80d320dc601405180ba0ebc004883700a201a460180291192008c44787d71a760684491810b0c220c7407a406985ae010c1b3848f0012017402884b3106e0ebc33693dd01b60acc44886990736230418383b5076e06847e68fbb1f7a0e5c2248811185a18446dc40518cfa20dc02e8043075e0024028866d00d234e42d989fb111a250c350861f00d60d8c5b6875108be028c0ee82ca80d719b42d989fb1116261406e8491040e02c463680ff27ee34b4a508339255203d40358d3680d3017441b8051008600243c184df004611dc69d941d111643a44ae806918d9014616b804306ce123c0f484b3106e0174004866d27ba036c02882b31116224434c876504a20e6c1ce90e9118a21dc460895d060e097403f80f901b2022c6db85b30162032c0a6408b897e112c04540d998b6117c790408b839205549fb407f80ba002426f80230f1211dc3f0806918b61d442e0823c80d319dc3488055011501761d782ff00d2514c014804300fe005c5fe8c171832306c33e805c80ff51cc03f40a3903e2074a27918d231646dca31821c80ff255403494530cda002424c804319ae0eec2d989fb11162234874894301b23464633867d285e37f405186a1035203fc68a807f1a3503664fd888b21d216cc06c82e519a2315466c867d29ca50bc6fe811719b606a407f807f19a903664fd888b21d216cc1b180b101fe315466c867d285e028c08b81a919aa336c03fc61f02b101a6a398499075e01a41c580e080d3514c021866d00fe005c01480691116223c446892312862fd406c8c09181619f40ca80ee81b316cc34984ef0cfa045a03fd4530cda010c4aa936900fe0ae4104888b18a6124416b94a118b101fea29804312ba2264446806993f64fc4034404380fe00a402180d9021a0404004866d0922035ca0e81951116223c4468923128620dc33e8bb701de03d412b81dd07e60314088c2d7294103be31085df041e1a8206cc02900122554052c017168e2d2402b867d0c42177c5a483af0cda0a1c052940480ff010c00494532132008c48c8101090e1f5c1f980d700560b5c07a807f27f2031203fd41d2942222a021c0d90052010c086810100120c3c33e80ef00fe03d2086c009106e2d0a080c009028503be004866d01ae50740ca86210bbe028c4478895124620dc327835f176d010e06c8029001219f41d78043166e2d4c5af84b305ce222c0778b5a80870364014800900862cf400b8b4909624da45a081008087002433e8043172a12d4a0e888b172203be4c281972ac61fbc3eb883500561e3c01380568087002406c804300ae01fe12b81dd0962124403f941d11160434a5082d701de2e02086c0ef175501fe5d78b85116a0252021c009008612440868baf16e601fc14287510f1e430a086d4e502262eaa03fc4b1170a2ebc16b807e8087002406c84992986079c1b1810d01d612dc22e952702222e14051804302270194ab1411185ae041c1258126821b00245b840ef8b8a03ca06cc0090cfa514c011830f0fae1f9c3f084b501ae00aca0e80f5111643a411d80ff01023aea06bc009106e2ee2062c009106e2ea205dc621022d02c686d8208814719ec0f8941c80d350746a440658fae00aa02ec6210b66045a024c76b12a100f62e08064802b)))) (q (q (ReplayFast.packedGroup 6 0xec009800b01ea00a4002800e801719b433e8003001e002402d862500663e549f78d1f12863484634888d091a08b40058348802730841248bfe800f00ec004829880070024009800328a6007a001c0130932000c007801706f2006ca29807b000e2fe200dc0090c4a18845a4810f00a9005e00e80138056004c01d8016802700ec00940178cda002425482350342018401a8b4904923022009c009034202d47e840038056000a002c79f00a1000e002867d0026005c0078009000605145538025005a30c2001c00f001219b455380251c0a25044a18985111a386c1048db9186203540218002802719f4009801784ae006c004866d0d46250c44688c9280a507414393ef1811004e33e80050012004c254891900062a9c012837f03bd004e33e80050012004c5538025169230ec9f78c090932003c171837327165262009c0050012246400140058cda0024014800f0cfa1a8c4a089431292261444688f700ba386c00b8489095229fc00984cd209a1fbc1b1878f000a03dc00181c2800b10a40048029001e03a40028bf5021e2ce2002c135052a12f4004800302ee127c171800522c201dc19280e30641005e33680090cfa1a8c4a089851286223402e8e1b001e01943ef801680cb19b4004867d0d46250c446805d001e018400180b309320672030c0f7001d0176014801b04ae09da00ec499001e12e4004800306e6136a00bc0170039011e3ef800e80871e34890403b801e0024016c0f70005006e0048003028e095a008c02d02dd003e00480210076006c00780090086011c6f8801104ae021ca298078808f006c007805d0266095c03040438086019400480030036003c02380090156043c0128d8080cb006c0078047004a3062030c009010e2ff41248c1280bb006c0048011028e007c0168c1a8023006c00480111679010e00d800f008e002401080251729006e00d80290966003c0238009008607943c783ff06662622021c01b007700a40b7800e803700ec021801b001e011c004810f00ba514c08c405d8012043c0128055a8a6311a021c01b001e011c6f8803b1692009402b9453000d00ee00789550037015400d800f026605ba00dc67d09660024007804700aa00ec02e88f511de032400d8043023100ee02a81330036003c0238009021e05bc61c401b80aa006c00480030156003a00dc0090006003c023803b0cda006a01dc00f008e04cc004867d0cda00ec4a1888d021e50746eb405580aa003c023800900c20194010800f008e12cc004866d01564bac59d81b501aa0b5c34c83a480cb00240108b4280c3002400f80a480ab003c02380090cda000c02a801b8f0a1e2c58c87e1010202743a287b90f7616c400d40558012051c001825717720096004802480870424004848906d2010c02a4025804a507202ac009094a034a007c00f00570024010400f8056003c5a9800900aa000c6338bd700f6092463e40558056003c5a98061001224640878c80801f0154042802b09660194007945300fd003e0158055010a12cc032867d0106539c007814101ea055c00493ef03be31b2007c065001219b404a8f6b001d02560048bdd154e322a048c5c100d1020e2598065123201fe004802917c2043c5ec4065801219b459b8b5500f608d45ac40558012000c48c802b0012000c259825700aa01fc3b8800900060bfc0328c8f027e322a03fc009019255bc65a40659286252444688f7036e0da4a5c405584ae1dc45aa8b5f00ca2c62028c0551d7500ae004802b28a6014448c80ad0006068484c8fd1090e01fc0308195026e35ca03fc009015a000c0d08fd10cfe3bac05a40518056002448c80ad00060a62015c0090052001c015808500a201e404f807f023101e6004802900c2043c60b40519692015c0288b3e805700240018257093e1e14041809100c201e417f88250fae04dc01540918012000c336867f12ba43a44a081370ee20bfc01d40838012000c12b808300c201445ca40838012000c3c2849f04ae19b4003878b104a1f84041861f0c422f0404e85c50e9e0342041c4b1001250b49f18c5d209a41fc300833f0c7e41c471a903c80ff00240148109013e09a4a77405d89120a8a028c0090c4203ea021d0750b6609a201dc00701ea0024ab786a5177216cc6eb4025911a024200bc9fb1b6d001e0048017000e000a00ec28d1771004612b8002801b18fc15f4009906e01440068011004a450c014801d0fd200240218457266a34da004c0510fd2450c04a801d001205f422b8185266a03d433e95090105009658c878500760ddc1e74011906e009400e8051228600a41098095001232946538771030a16cc02e8c6c801b20dc028800d0cf600440239143012a009400e8ca5194e1dc42d98621022e31b2028c8370022028c023801d01ee002405d80291842025403f8d990b663f5407a80511b3502ee00880fd0147009400e8011106e322a04ac01d0196450c3f48029021a115c99a8837003a00245da405d80a203d2012c01d004a16c402e85b3012a05f422b91430fd24cd441b9508812b0074008800900d220dc6cc406992321e0c011878900e21f840408f4680bb009434e801d0012032c3b89143009a05f4062818508ae03d407687ef00d1009633f801d001202ec02e914302fa1dc402687e912d2061422b80f90cda03d499a80950146) (q (ReplayFast.packedGroup 6 0x3cc248891900fa0344089818b1632050c1cd87d700dd03ce48c80ba8187026404480c301b603ca061c099018603ce0088084819b063405640c3801a030c008807c818700442498099011201dc05d818b0452222c44688f3018644cc9fc80d104f200c470c40c38932016c0f3839102260e6c21684af11c604bc16b8052813300342b0807d011201dc04c80c30f024fe404d811509661b3c052848d20d210bc1b49296818701dc06193f90229030e03b800d0ac201f404480c51c96223447984af01864b2c05240c380ee030c1c8807a818701dc006856100fa022409980f901ba030c98a80bc8187031404d83670342502c05640b185aa0b5c89d809a8133026406693f90ac2022409980f9092220ec445867301ba030c07980b101fe44cc092810f0b8a075480382ef1ea5043e01a80330222043a079c49122660d8c4ce81248187022400691330186046c01983670069030e2b08089001a01f4248883b111e2224445818b024a12ec07980ff027a09040d481ff085210b4061839100c1049608680510222020a079c08909761264a3e85b11076222c462867301ba001c03c801b09660b5c1a281610a261e3c3b291b5105103369fc8089001a158403e84911076223c46a8099014e043405cd5c70569029e1c58138813300342b0807d011244cc9fc8143013102861c381388133130c06e812306c604e400940898042022409084bb0932024e51b80048113008403b80b522664fe409a813702164274096801c80ef0084af891330052003402a814f026e048421784a90ee2042c005802c8097026ca0e80f2808b1234834822d01760654084403d828e0012018c0d1017610ac089401dab8e027a006c0b9039618e41218077043e086c02580450cce026404480ff27f2538c7ea8e2b003a04dc0868117091a0da426880db001a025200ec24300ee072c31c821b01320494a71821f0096024c01893c11faa38ac01e8051013603cc00e909c807b01dc0e58639043e086c0258243024a024c01894e30086090c03b81cb0c72087c10d804b024a024c01885e32a0a168c04c94e3278239a43fb80450cce022407f8275014212341b484d101b603743a8800d007a0212050c24300ee072c31c821b01324fd42508e2b014a03ec1cd80a1001a020a050c49105ae036c471888b26a501de0e5863929c63f5471584290896117c22b807704f618cc04ec005001e018403d805d028e507400ad10b0029023e834811280ef4fd423886390486201c40587f708be3f54a7181cb1c5601dc168950480ef09d42cc85a30f721f0403b8396801b1a3c31c81cb04ea023c010824327ea049423c847108f6003410d845f014100360e5863904ea090c09593f5053e11ec238868f011e008400680cd04224f040eb8387014e02743fb8e68819b1a3c31c81cb0199003631c874f0a2617140ad800d04224bf2066c2590781028610c8181014253f4066832682731e143c58b190fc20274040835c824712340a440cf88560e6c09c867114f60ea4035407f8052059a017c02f00fe175c637818b075e07a40d080cf024634c40d88fad26ee0782091d3730d0a12d40c5861f0c62353c0d98f0308624da469d40cf8316175ca0e888b21d2033c7e286310db63512067c61f26e501fe017808700fe00cca0e888b21d207a436d811b01dd00be01780cf00fe07a431180ef024600ca067c68b005e187c9dc402f82d205ac017868b0cea1ac4067863b031612441d781e91a6e10c47de881126d605b479b847112a64e848358fbf1f6e06a49bf8e5082db1a2c33a86b10c6211249b58471048e165453b402f82d605a40c58021013e01e4a39808308623ef44088023010a03e4017416b875e07a40d0416983160ebc0f481a11f89059e010809e82b30e040ac416189264e74185415da266021a0a9c18b2902054a0acc391000d055e258810502c23aa20aad4730009054e1cd818b292d023e047827300ed000e00181ae80fb000c03e40bd800602f20a5c003299d051e0018eb2828b000c766414380063b020a0c0031b9904fe0018c0c8277000c4e5413780062eca09ac0031731049e0018c868243000c5de411f80062f2a08cc0031071045e0018d6c822b000c6ca41138006371a087c0031b8104360018dbc8217000c5e74109800637b2080c003189d03f60018dca81f7000c6ef40f380063622077c0031aa503b60018cb281d3000c65c40e780063282071c003192903860018caa81b3000c5b140d7800630fa069c003160503460018dda8197000c6ea40c980062b3a062c0031a5502ee0018dac816b000c5d340b3800630aa056c0031b6102ae0018db2814b000c6cf40a3800630d204fc003171102560018d34810f000c63b408580063532041c0031a7d01fe0018d5080f7000c673407980063332032c00318c901860018cf080bb000c685405b8006341a02ac0031699014e0018d8480a3000c6bb404780063792021c003178900ee0018da6806b000c6bf40338006351a016c48d252e4b12015c003177a2ecc2158ba68053000c1374025834207b2010c00300a5007e0018d350fe6354a00ec7d70011006e0018d00802f000c769400b8016004e0018eca801f000c67d400b80062ef45c483651731002622f8280800f000c66e400596ee000e00480030ee202b2001c0090042011c03080070006) (ReplayFast.packedGroup 6 0x28400240158656048408f809f0016016416b8765058e25a405a400d801a514c090400d89860242004c0d90012047c02a800d0932450c9b480b5021620ac0638136801b450c090801500a9002606c8055001204840068015816a10c4015802508920012006c6730ee2027c0729557111643a48b3804d026d00263399369026e459c44c888d1c96396c04f92570169001e07c94450009000e0088013000601f48a1807d28a6035c003836b123204fa003c07d28a6035c05180b30856122425184c711e62234a0e81008007004c004800d00064dec0098133001200340148003002a001c07b803c802b124424680a4800f0024009800d0052052c03d806100b6003c00a883a800700a403d80790006016c24780370932117493680c100ca04a4003400d80260024a298029026601c40a5809c80130024a29801302660242004c45f001a004c9cd8008803b04cc02b4009803a1a3409987510142061431c80f900124ba440e87e701021fec0a880670ab648a416687a108ea009c41484fd0ca602a418181310b5e49f400f803101ba3ca47958f1d24223c5a00fcf21209e414c82880412091007609980f50052028407c801f003a015c790401f805204cc0738085020a0df4031401d803a10ac07180c50376022200ec0e1014a539407d400d802600440168029003a00340178671008a028401c8113003e02ea01cc0dd1122230443b888b130a214409980f50bbe19c424684a900521d440508043010e031406481150d024aa4474878f0aaa012c1be809b05ae4f3c1ba826111c6159408183a100720532025c0b10f761d9415640438952007c04a8085058e0b5416b946b022d00be01480ad021203f483480a1003f10ac25481331116223446b88f300d638641b1800b003e101a016c01d01f600740098029014a04341cd80d10266003407a80a71116124425788e3130a4aa43ae8e1b111e248c49387f30d02034c0ca85df0232264c01687d70fb61f640048acd0c3e180a016c75101a219cc06585f30b8a02dc2789424803b12641c8911280270044009802100aa00849e28004802700840088055004204dc01081210042004c05a801d16321f5c84e810a803b008404f84a3019e042a009c0210fd2115c99a8042802300440108013026e0484217801d0ee201fc8a180f900de3c8422a8004803b00840908137094610bc05a839b0216033c00e858a8027004c0108011009600a40168051005e038c0628115085e128c51f816f017500be028802f012a036c2548122805f0144218802903e600ba028c1e90052008404180a5091e030c06d818b0452003c445837d024900b60168051070e003a016c02900ee045421784a3005a02b203bc029086201dc1c383770042027203bc1e906b1004e008804b06c6004c028836900ee02340794077805203dc03b408d89461e1424f808d04b6023a046c39b09461e1424f832105aa51e405c40518f0a127c014810d01c20294248818b085a0e6c04680510956023c12d832106460b5406a9476811f0e6c2168491293e50340a9408d81e2025c068825b0239004e0148013010a021c1cd808d0106123c06d818b01bd02361b5815c810f02941b580c4810b04341b58094802f005c007406381f23c7c02bc0dd00de0212008c04b0042021c014810b026e03640af807f1352222c49380630022015a043c04b010e2c64b0187d70cce023436780e3223a0ad2046c0872c06199c58c87d728a6012c04680e70226045407e89fb0316223c49193d700220502043c04b011a514c24c808f010e038c07380e9092627ec9cc888b0222049a047c08f0976126451b8060811f012c0469453011e031404289fb1116235c008835b01dd023e047807b093212ec51b408f8042514c03780f903d2062c208408d8932008406c84bb0125012e04680210d0a514c3ef808f020a44dc44c82ff0096027c09a83e50169012e0f48685226e226c426804b015a018c055811b0179012e17f8685021e44dc44c888d0095043e342913711322234a2983e513f60212082c1370226045c08a825507f5023e3428029021604dc89b889b109a018c1f48056811b0084015c08f011a03dc082802b005e043c05291670316123c06d9484821f10bc875945a805f00bc062402b895a048404f80b50056459c1cd81f30316069a082c0290242058c085408d895a02343b8802900160484085842f00590236256808d014a02d4056842f00ee00b2046c1e9034206c4119842d03163ef47d6846126b61d447b2868522ce0234abc88990fde187c446881500961f5c08282370241023e0868233026e00a408a8431028a023c1608e1906d200bc079c0f7022d023e34288f111e643a4446954d1d4e0fec047814101fe286408b40df895e054c0d282288187062c06d8fbb25623c7a053c02913f6029204cc6750041022607180bb0356392a01bc05d001e0dac01b405d801e026406f836b005204cc72588911182119444590e910a2123c0a58089097a158417880f9085212a423790ad00ba3bb43cf8065081a3cb4a17934b105a06a478d800115ae0be43fe80671e550266014807a81131584178813301f2037c0a383971e3d01be06d80e5023d014e25484b300a1004606180a701320224899806f0022014a03bc09b06d20292029c0d106d2014a037c00d27f244cc061809900ee))) (q (ReplayFast.packedGroup 5 0xd8c02682831e6e208c002801d0ca21954333801908964cd400b4019834200a200bc005003a121c514844b102e53842d780ff21b9005600380150cea005c32a876305d600241b1804d26d2009200bc007001a3a0200ac00703d620a2006c01300121d243a28751007e4da400640138fc207f43298822801b1e841cb4009809a001ca6187bb0ea204e4006801100420022008c7450e92001c01190990fc211d40e0400d800e1eec3a287490cea3cdc41487e1101a11d401f87630cb61aba004c0f9000a005c00e801108963d3403c805d00b5001e00991db0042000c003874f0ea21e943d694c3001a04e4004400d800e476c00180232132203c006800b901a200c2398471017d00260028017206603e400e8f4f1ea63d5c2b5805a800f476c00193690026002c3e18007070e0df48ed8003001200641b1878f002a008451480f50c7e208c412865108e243dc00f402580a600ec0658033008e068c01a401f800a00cc01a815701d9001e8ed80030012112c00580130f86006401083c9072e00341a8834f0046209423991c7041a001a004c00b0032476c001804d00260684013800901d62c6448c82a91022003e03e8fbd001e10c403d4009a3b6000c026800b004e068400c80090ac21e24011909903061f84408847308e200047e38fc9083e1c3c3728add0e761d5c02440098006013401381a10042001407c80088017007c8ed80030f52530c3be877300da1e143c180210896205c3f0800d000a03e400e80af1612002c7a88f591eaa3d2c7a6807307e9007e8ed80030f52530c3c28783009a00840084019a3b6000c00c8449003d006600c91db0035007e40f92e90fce020200cd1db000601340108013003e153c2a38005004a13ec3c582bf01f20074224844b003200a60138f0e804b476c0108013003e151c2a78025009d009e01380b3032a0402013c18b0199007e8ed80210026007c012d45300d1007e8ed8021000a000c026801f0fce1e2c40a881f01f2007420a844b00fa068478b8f2703de3c3a00fc01f049a004c3e191db0006008458c8815103e559403684490f320e5a00fd1db00061dcc057806d0709004e00980158fce0932009c7a70f5e559458c80231e6e0084002801d01f21e7c0058f1e802303e4002801d00fa068478780630316021a006c7e702c9002600e8f0e800b002402a8011009a00140aa81210012015405a843108920092004c0091d72000a004c00d023e002406c801508ba007c013809f01d6004a013c13b002612dc02681070169007e00a813502b2535a00ac0d9001a047c00a81350d0a000c07b809f1c96222c02f8004802b003406c84b5002a) (q (ReplayFast.packedGroup 3 0x4dbc32a8ea100da002422581a1004e3f440008fca8013001c005800d0f16004c9b786551d4200fc3a2891900da20749c380eb00120e1c026800f0c7e006a007c1a1004e003a005c009000e0e0c01080990bb63cdc41487b9101e002a006c0130012001c00694530f124264008847308e211d43dc85590ba6174400f84490035003600688290cea001400e8015002e1f9c00380f900da00667968f33000320b4000400d802a004c00b87e7007e001c00687b90012013423984710932008c2e48018803f00fc0368075003d006607c8005003a0062011c06d0896022c00fc41f05220e5a00bc007001a1ee42d880f90012) (ReplayFast.packedGroup 1 0x48ed80028003476c01080010f061e143be877300da001c07c8005003a0062000c04d000e002c00693870f16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39781 : (runProg 6 (evenMask 217) (s39781,get4 s39781 0) p39781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h36 h56 h63 h80 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3051 u127 127),Z7308,(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4087,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1381,Z4954,Z1381,Z1381⟩,⟨Z2209,Z5994,Z2209,Z2209⟩⟩,⟨⟨(R u65 Z127 65),Z3427,(R (R Z7477 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z957 u20 20),(R Z4342 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1494 93),Z5226,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6310 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z303,Z3637,Z303,Z303⟩,⟨Z1111,Z4532,Z1111,Z1111⟩,⟨Z1761,(R (R Z5377 u20 20) u36 36),Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R u120 Z1236 120),(R Z4803 u36 36),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1963,(R Z5552 u106 106),Z1963,Z1963⟩,⟨(R u120 Z2773 120),(R (R Z7076 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3202 126),(R (R Z7405 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z617 u80 80),Z4203,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1409,Z4980,Z1409,Z1409⟩,⟨Z2243,Z6066,Z2243,Z2243⟩⟩,⟨⟨Z176,Z3467,Z7506,Z176⟩,⟨Z1016,(R Z4384 u36 36),Z1016,Z1016⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u103 Z336 103),Z3708,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1143,Z4597,Z1143,Z1143⟩,⟨Z1846,Z5432,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z3987 u20 20),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1266 29),Z4829,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2021 103),(R Z5608 u36 36),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),Z7099,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3320,(R (R Z7426 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),Z4231,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1444,(R Z5012 u36 36),Z1444,Z1444⟩,⟨(R Z2290 u106 106),Z6138,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨Z192,Z3531,Z7553,Z192⟩,⟨Z1032,Z4435,Z1032,Z1032⟩,⟨(R u93 Z1593 93),(R Z5314 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z6466,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z365,Z3758,Z365,Z365⟩,⟨Z1169,Z4739,Z1169,Z1169⟩,⟨Z1862,(R Z5464 u36 36),Z1862,Z1862⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z6954,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z539,Z4015,Z539,Z539⟩,⟨Z1327,(R (R Z4861 u36 36) u106 106),Z1327,Z1327⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5667 u36 36),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R (R u120 Z2891 120) u128 128),(R (R Z7193 u16 16) u80 80),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R (R Z7451 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R (R Z4288 u20 20) u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1460,(R (R Z5201 u20 20) u106 106),Z1460,Z1460⟩,⟨(R u109 Z2324 109),Z6210,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3585,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1065,Z4480,Z1065,Z1065⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5342 u20 20) u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z398,Z3818,Z398,Z398⟩,⟨Z1200,Z4778,Z1200,Z1200⟩,⟨Z1924,Z5516,Z1924,Z1924⟩,⟨(R u113 Z2714 113),(R Z7021 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z561,Z4064,Z561,Z561⟩,⟨Z1355,Z4928,Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7213,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3086 124),Z7313,(R u1 Z9 1)⟩,⟨Z595,(R Z4096 u106 106),Z595,Z595⟩,⟨Z1385,(R Z4959 u106 106),Z1385,Z1385⟩,⟨Z2217,Z6018,Z2217,Z2217⟩⟩,⟨⟨Z141,Z3434,(R (R Z7484 u16 16) u80 80),Z141⟩,⟨Z962,Z4349,Z962,Z962⟩,⟨(R u29 Z1501 29),Z5235,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6326 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z317,Z3644,Z317,Z317⟩,⟨Z1117,Z4536,Z1117,Z1117⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z5397 u20 20) u106 106),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3882,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1241,Z4808,Z1241,Z1241⟩,⟨Z1969,(R Z5567 u106 106),Z1969,Z1969⟩,⟨(R u126 Z2777 126),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7409 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4210,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1413,Z4985,Z1413,Z1413⟩,⟨(R (R Z2263 u36 36) u60 60),Z6086,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩⟩,⟨⟨Z180,Z3493,Z7512,Z180⟩,⟨Z1020,Z4400,Z1020,Z1020⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5262,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2472,Z6402,Z2472,Z2472⟩⟩,⟨⟨Z343,Z3718,Z343,Z343⟩,⟨Z1147,Z4604,Z1147,Z1147⟩,⟨Z1850,Z5437,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,⟨(R u93 Z1292 93),Z4838,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2026 103),(R Z5618 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2870 120),(R Z7117 u128 128),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R (R Z7434 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z776,(R Z4254 u20 20),Z776,Z776⟩,⟨(R u124 Z1448 124),Z5023,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2302 45),Z6158,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3542,(R Z7611 u128 128),(R u1 Z207 1)⟩,⟨Z1036,(R Z4444 u106 106),Z1036,Z1036⟩,⟨Z1628,(R (R Z5320 u20 20) u106 106),Z1628,Z1628⟩,⟨(R u113 Z2506 113),Z6486,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3764,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1177,(R Z4744 u106 106),Z1177,Z1177⟩,⟨Z1866,(R Z5474 u106 106),Z1866,Z1866⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6958 u128 128),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z544,Z4027,Z544,Z544⟩,⟨Z1335,Z4870,Z1335,Z1335⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z5687 u106 106),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u49 Z2907 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3382,(R (R Z7456 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z920,Z4314,Z920,Z920⟩,⟨(R u29 Z1473 29),Z5209,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),Z6242,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z276,Z3594,Z276,Z276⟩,⟨(R u93 Z1082 93),Z4490,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5352 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3823,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1209,(R Z4786 u20 20),Z1209,Z1209⟩,⟨Z1935,(R Z5525 u106 106),Z1935,Z1935⟩,⟨Z2753,Z7041,Z2753,Z2753⟩⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨Z1359,(R Z4937 u20 20),Z1359,Z1359⟩,⟨Z2151,(R Z5774 u36 36),Z2151,Z2151⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7276,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z3094 124),(R Z7342 u128 128),(R u1 Z16 1)⟩,⟨Z605,Z4103,Z605,Z605⟩,⟨Z1394,Z4967,Z1394,Z1394⟩,⟨Z2235,Z6034,Z2235,Z2235⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3455,Z7491,(R (R Z164 u20 20) u36 36)⟩,⟨Z971,Z4369,Z971,Z971⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5240 u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3651,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1125,(R (R Z4564 u36 36) u106 106),Z1125,Z1125⟩,⟨(R Z1791 u39 39),Z5419,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6903,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z476 14),Z3886,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u120 Z1245 120),(R Z4816 u36 36),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1974,(R Z5591 u106 106),Z1974,Z1974⟩,⟨(R u63 Z2802 63),Z7085,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 (R Z3234 u61 61) 63),(R (R Z7414 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u14 (R Z696 u13 13) 14),(R Z4214 u36 36),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1425,(R Z4995 u106 106),Z1425,Z1425⟩,⟨(R u124 Z2274 124),Z6106,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z184,Z3500,Z7520,Z184⟩,⟨Z1024,Z4422,Z1024,Z1024⟩,⟨(R u29 Z1567 29),(R Z5271 u36 36),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6422,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z347,Z3729,Z347,Z347⟩,⟨Z1154,(R Z4655 u106 106),Z1154,Z1154⟩,⟨Z1854,(R Z5447 u106 106),Z1854,Z1854⟩,⟨(R u113 Z2616 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z518,Z4002,Z518,Z518⟩,⟨Z1309,Z4843,Z1309,Z1309⟩,⟨Z2030,(R Z5633 u106 106),Z2030,Z2030⟩,⟨(R u120 Z2878 120),Z7178,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3337,(R (R Z7439 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4266 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1452 124),Z5042,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3563,(R Z7684 u128 128),(R u65 Z233 65)⟩,⟨Z1040,Z4450,Z1040,Z1040⟩,⟨(R Z1632 u16 16),(R Z5328 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2510 113),Z6506,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z382,Z3794,Z382,Z382⟩,⟨Z1184,Z4769,Z1184,Z1184⟩,⟨Z1870,(R Z5489 u106 106),Z1870,Z1870⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6973,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z550,Z4032,Z550,Z550⟩,⟨Z1344,Z4889,Z1344,Z1344⟩,⟨(R u120 Z2068 120),(R (R Z5710 u36 36) u106 106),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3390,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u1 Z103 1)⟩,⟨Z926,Z4326,Z926,Z926⟩,⟨(R u93 Z1484 93),Z5213,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6262,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨Z292,Z3614,Z292,Z292⟩,⟨Z1095,(R Z4515 u36 36),Z1095,Z1095⟩,⟨Z1712,(R Z5358 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6606,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3841,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z4790 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7068 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,⟨Z1365,(R Z4941 u20 20),Z1365,Z1365⟩,⟨Z2159,Z5954,Z2159,Z2159⟩,⟨(R u63 Z3017 63),(R (R Z7299 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3101 124) u128 128),(R (R Z7401 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z613 u80 80),Z4194,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,(R Z4972 u106 106),Z1403,Z1403⟩,⟨Z2239,Z6050,Z2239,Z2239⟩⟩,⟨⟨Z172,Z3462,(R Z7500 u128 128),Z172⟩,⟨Z984,Z4378,Z984,Z984⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5248 u36 36),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2446,Z6362,Z2446,Z2446⟩⟩,⟨⟨Z331,Z3690,Z331,Z331⟩,⟨Z1135,(R Z4572 u36 36),Z1135,Z1135⟩,⟨(R u103 Z1808 103),(R Z5424 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z6918,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3976,Z488,Z488⟩,⟨Z1254,Z4821,Z1254,Z1254⟩,⟨(R u103 Z2010 103),Z5599,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2817 120),Z7092,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R Z7418 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4220,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1440,Z5003,Z1440,Z1440⟩,⟨(R u124 Z2278 124),Z6122,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z188,Z3506,Z7532,Z188⟩,⟨Z1028,Z4428,Z1028,Z1028⟩,⟨(R u93 Z1581 93),Z5280,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6442,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z357,Z3738,Z357,Z357⟩,⟨Z1164,(R Z4735 u20 20),Z1164,Z1164⟩,⟨Z1858,Z5455,Z1858,Z1858⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),Z6949,(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z524,(R Z4010 u36 36),Z524,Z524⟩,⟨Z1318,(R Z4852 u106 106),Z1318,Z1318⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),(R Z5656 u106 106),(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7189 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3353,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4275 u20 20) u36 36),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1456,(R Z5196 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2318 109),Z6194,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u14 Z256 14),Z3574,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1050 29),Z4471,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5333 u20 20) u106 106),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2514 113),Z6542,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z389,Z3800,Z389,Z389⟩,⟨Z1196,Z4773,Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z5511 u36 36),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6980,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,(R Z4058 u20 20),Z556,Z556⟩,⟨Z1350,Z4924,Z1350,Z1350⟩,⟨(R u120 Z2075 120),Z5719,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2956,Z7206,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3408,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u65 Z117 65)⟩,⟨Z932,(R Z4332 u36 36),Z932,Z932⟩,⟨(R u93 Z1489 93),Z5222,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R (R Z6294 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R Z297 u78 78),Z3620,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1102,(R Z4526 u106 106),Z1102,Z1102⟩,⟨(R Z1736 u36 36),(R Z5367 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2549 113),Z6638,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,Z4799,Z1232,Z1232⟩,⟨Z1949,(R Z5542 u36 36),Z1949,Z1949⟩,⟨(R u126 Z2768 126),(R (R Z7072 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z580,Z4080,Z580,Z580⟩,⟨Z1374,(R Z4946 u20 20),Z1374,Z1374⟩,⟨Z2192,Z5974,Z2192,Z2192⟩,⟨(R u124 Z3029 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3080 124),Z7309,(R u1 Z4 1)⟩,⟨(R Z591 u16 16),Z4088,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1382,Z4955,Z1382,Z1382⟩,⟨Z2210,Z5998,Z2210,Z2210⟩⟩,⟨⟨(R u65 Z128 65),Z3430,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u65 Z128 65)⟩,⟨(R Z958 u20 20),(R Z4343 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1496 93),(R Z5228 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z306,Z3639,Z306,Z306⟩,⟨Z1113,Z4533,Z1113,Z1113⟩,⟨(R Z1762 u106 106),(R (R Z5383 u20 20) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2555 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨(R u120 Z1237 120),Z4804,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1966,Z5553,Z1966,Z1966⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z7077 u16 16) u80 80),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7406 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4204,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,(R Z4981 u36 36),Z1410,Z1410⟩,⟨Z2246,Z6070,Z2246,Z2246⟩⟩,⟨⟨Z177,Z3488,Z7509,Z177⟩,⟨Z1017,Z4386,Z1017,Z1017⟩,⟨(R u29 Z1554 29),(R Z5258 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2458 u16 16),Z6390,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z340,Z3710,Z340,Z340⟩,⟨Z1144,Z4600,Z1144,Z1144⟩,⟨Z1847,(R Z5433 u36 36),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z509 u106 106),(R Z3988 u20 20),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1281 93),(R Z4831 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2022 103),(R (R Z5610 u36 36) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2832 103),(R Z7106 u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3321,(R (R Z7429 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),Z4232,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1445,(R (R Z5014 u36 36) u106 106),Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z6142,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z193,Z3533,Z7555,Z193⟩,⟨Z1033,(R Z4441 u106 106),Z1033,Z1033⟩,⟨Z1606,(R Z5316 u20 20),Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z366,Z3759,Z366,Z366⟩,⟨Z1170,Z4740,Z1170,Z1170⟩,⟨Z1863,(R (R Z5466 u36 36) u106 106),Z1863,Z1863⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z6955,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,⟨Z1328,(R Z4862 u36 36),Z1328,Z1328⟩,⟨(R u103 Z2060 103),(R Z5673 u106 106),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R u120 Z2892 120) u128 128),(R (R Z7194 u16 16) u80 80),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3373,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z90 1)⟩,⟨(R Z905 u20 20),(R Z4290 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1468 29),(R Z5202 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6218,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3589,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1070 93),(R Z4486 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5343 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6566 u128 128),Z2522,Z2522⟩⟩,⟨⟨(R Z400 u80 80),Z3820,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1201,Z4779,Z1201,Z1201⟩,⟨Z1925,Z5521,Z1925,Z1925⟩,⟨(R Z2731 u125 125),(R Z7030 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z562,Z4065,Z562,Z562⟩,⟨Z1356,(R Z4930 u106 106),Z1356,Z1356⟩,⟨(R u109 Z2122 109),(R (R Z5754 u36 36) u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2976 124),Z7227,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3087 124),Z7314,(R u1 Z10 1)⟩,⟨Z599,Z4099,Z599,Z599⟩,⟨Z1388,Z4960,Z1388,Z1388⟩,⟨Z2220,Z6022,Z2220,Z2220⟩⟩,⟨⟨Z146,Z3451,(R (R Z7486 u16 16) u80 80),Z146⟩,⟨Z967,Z4350,Z967,Z967⟩,⟨(R u29 Z1502 29),Z5236,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z321,Z3645,Z321,Z321⟩,⟨Z1119,(R Z4553 u36 36),Z1119,Z1119⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5398 u20 20) u106 106),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨Z2575,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u14 Z471 14),Z3883,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u120 Z1242 120),Z4813,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1970,Z5572,Z1970,Z1970⟩,⟨(R u126 Z2778 126),Z7082,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 (R Z3209 u125 125) 126),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u65 Z30 65)⟩,⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4211,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1414,Z4986,Z1414,Z1414⟩,⟨(R (R Z2266 u36 36) u60 60),Z6090,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩⟩,⟨⟨Z181,Z3495,Z7513,Z181⟩,⟨Z1021,Z4402,Z1021,Z1021⟩,⟨(R u29 Z1564 29),Z5263,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2482 u128 128),Z6410,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u103 Z344 103),Z3719,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1148,(R Z4651 u106 106),Z1148,Z1148⟩,⟨Z1851,Z5438,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z513,Z3994,Z513,Z513⟩,⟨(R u93 Z1293 93),(R Z4839 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2027 103),Z5619,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2872 120),(R Z7157 u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R (R Z7435 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4256 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1449 124),Z5024,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2303 45),Z6162,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3545,(R Z7617 u128 128),(R u1 Z213 1)⟩,⟨Z1037,Z4447,Z1037,Z1037⟩,⟨(R Z1629 u16 16),(R Z5321 u20 20),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2507 113),Z6494,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3765,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1179,Z4745,Z1179,Z1179⟩,⟨Z1867,Z5475,Z1867,Z1867⟩,⟨(R u120 Z2667 120),Z6959,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z545,Z4029,Z545,Z545⟩,⟨Z1337,Z4871,Z1337,Z1337⟩,⟨(R u103 Z2065 103),(R Z5688 u106 106),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2916 u61 61),(R (R Z7198 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3384,(R (R Z7457 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z921,Z4316,Z921,Z921⟩,⟨(R u29 Z1474 29),Z5210,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),Z6246,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3595,Z277,Z277⟩,⟨(R u93 Z1083 93),Z4492,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5353 u20 20) u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6586,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3824,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1215,(R Z4787 u20 20),Z1215,Z1215⟩,⟨Z1936,Z5526,Z1936,Z1936⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7053 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z567,Z4071,Z567,Z567⟩,⟨Z1360,(R Z4938 u20 20),Z1360,Z1360⟩,⟨Z2156,(R Z5796 u106 106),Z2156,Z2156⟩,⟨(R u124 Z2987 124),(R Z7277 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3098 124),(R (R Z7398 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z606,Z4104,Z606,Z606⟩,⟨Z1395,Z4968,Z1395,Z1395⟩,⟨Z2236,Z6038,Z2236,Z2236⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3456,Z7492,(R (R Z165 u20 20) u36 36)⟩,⟨Z979,Z4370,Z979,Z979⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5241,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2435,Z6350,Z2435,Z2435⟩⟩,⟨⟨Z328,Z3671,Z328,Z328⟩,⟨Z1132,(R Z4567 u36 36),Z1132,Z1132⟩,⟨(R u103 Z1796 103),Z5420,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),Z6905,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z477 14),Z3887,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u120 Z1246 120),Z4817,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1975,Z5592,Z1975,Z1975⟩,⟨(R u63 Z2805 63),Z7086,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 (R Z3235 u61 61) 63),(R (R Z7415 u16 16) u80 80),Z35⟩,⟨Z724,(R Z4215 u36 36),Z724,Z724⟩,⟨(R (R Z1437 u20 20) u60 60),Z4996,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2275,(R (R Z6110 u16 16) u80 80),Z2275,Z2275⟩⟩,⟨⟨Z185,Z3501,Z7522,Z185⟩,⟨Z1025,Z4424,Z1025,Z1025⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5272 u36 36),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6426,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z353,Z3733,Z353,Z353⟩,⟨Z1155,(R Z4656 u106 106),Z1155,Z1155⟩,⟨Z1855,Z5448,Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z519,Z4003,Z519,Z519⟩,⟨Z1310,Z4844,Z1310,Z1310⟩,⟨Z2045,Z5638,Z2045,Z2045⟩,⟨(R u120 Z2879 120),Z7180,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3339,(R (R Z7440 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4270 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1453,(R Z5193 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z244,Z3564,(R Z7826 u128 128),Z244⟩,⟨Z1041,Z4451,Z1041,Z1041⟩,⟨Z1637,(R Z5329 u20 20),Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z383,Z3795,Z383,Z383⟩,⟨Z1186,Z4770,Z1186,Z1186⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u120 Z2673 120),Z6974,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,⟨Z1347,(R Z4921 u20 20),Z1347,Z1347⟩,⟨(R u120 Z2070 120),(R Z5711 u36 36),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2934 113),Z7202,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3392,(R (R Z7462 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z927,Z4327,Z927,Z927⟩,⟨(R u93 Z1485 93),(R Z5215 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6270,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3615,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1096,(R Z4516 u36 36),Z1096,Z1096⟩,⟨(R Z1733 u36 36),(R (R Z5363 u20 20) u36 36),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2530 49),Z6614,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3843,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1229,(R (R Z4792 u20 20) u106 106),Z1229,Z1229⟩,⟨Z1945,(R Z5535 u106 106),Z1945,Z1945⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7069 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z574,Z4076,Z574,Z574⟩,⟨Z1368,(R (R Z4942 u20 20) u36 36),Z1368,Z1368⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R u63 Z3018 63),(R (R Z7300 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3102 124),(R (R Z7402 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z614 u80 80),Z4195,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1406,Z4973,Z1406,Z1406⟩,⟨Z2240,Z6054,Z2240,Z2240⟩⟩,⟨⟨Z173,Z3463,Z7502,Z173⟩,⟨Z985,Z4379,Z985,Z985⟩,⟨(R u93 Z1531 93),Z5249,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2449,Z6366,Z2449,Z2449⟩⟩,⟨⟨(R u103 Z333 103),Z3691,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1137,(R Z4594 u106 106),Z1137,Z1137⟩,⟨(R u103 Z1809 103),Z5425,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z499,Z3983,Z499,Z499⟩,⟨(R u29 Z1255 29),Z4826,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2013 103),(R Z5601 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7093,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3317,(R (R Z7421 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R (R Z748 u13 13) u16 16),(R Z4227 u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1441,(R Z5005 u106 106),Z1441,Z1441⟩,⟨(R u124 Z2285 124),Z6126,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨Z189,Z3519,Z7533,Z189⟩,⟨Z1029,(R Z4430 u36 36),Z1029,Z1029⟩,⟨(R u93 Z1582 93),(R Z5292 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),Z6454,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z359,Z3739,Z359,Z359⟩,⟨Z1165,Z4736,Z1165,Z1165⟩,⟨Z1859,(R Z5457 u106 106),Z1859,Z1859⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6950,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z531,(R Z4012 u36 36),Z531,Z531⟩,⟨Z1321,Z4853,Z1321,Z1321⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),Z5657,(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z7190 u16 16) u80 80),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3355,(R (R Z7445 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z883,(R (R Z4276 u20 20) u36 36),Z883,Z883⟩,⟨(R u124 Z1457 124),(R Z5197 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2319 109),Z6198,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u14 Z261 14),Z3575,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1051 29),(R Z4474 u36 36),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5334 u20 20),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),Z6546,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z391,Z3811,Z391,Z391⟩,⟨Z1197,(R Z4774 u36 36),Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5512,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2693 49),(R Z6991 u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z557,(R Z4060 u20 20),Z557,Z557⟩,⟨Z1352,Z4925,Z1352,Z1352⟩,⟨(R u120 Z2076 120),Z5720,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2966,Z7208,Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3417,(R (R Z7468 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z933,Z4334,Z933,Z933⟩,⟨(R u93 Z1490 93),Z5223,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3632,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1106,(R Z4527 u106 106),Z1106,Z1106⟩,⟨Z1750,(R Z5368 u20 20),Z1750,Z1750⟩,⟨(R u113 Z2551 113),Z6658,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3857,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1233,Z4800,Z1233,Z1233⟩,⟨Z1956,(R (R Z5544 u36 36) u106 106),Z1956,Z1956⟩,⟨Z2770,(R (R Z7073 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z581,(R Z4082 u36 36),Z581,Z581⟩,⟨Z1375,(R Z4947 u20 20),Z1375,Z1375⟩,⟨Z2197,Z5978,Z2197,Z2197⟩,⟨(R u124 Z3033 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3081 124),Z7310,(R u1 Z5 1)⟩,⟨Z593,(R Z4094 u106 106),Z593,Z593⟩,⟨Z1383,(R Z4956 u36 36),Z1383,Z1383⟩,⟨Z2212,Z6006,Z2212,Z2212⟩⟩,⟨⟨(R u65 Z129 65),Z3432,(R (R Z7481 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z959 u20 20),(R Z4344 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5229,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6318 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z308,Z3641,Z308,Z308⟩,⟨Z1114,Z4534,Z1114,Z1114⟩,⟨(R Z1763 u106 106),(R Z5384 u20 20),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2556 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z460 14),Z3880,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1238,(R Z4806 u106 106),Z1238,Z1238⟩,⟨Z1967,Z5554,Z1967,Z1967⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7407 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4207,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,Z4982,Z1411,Z1411⟩,⟨Z2249,Z6074,Z2249,Z2249⟩⟩,⟨⟨Z178,Z3489,Z7510,Z178⟩,⟨Z1018,Z4388,Z1018,Z1018⟩,⟨(R u29 Z1555 29),Z5259,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2459 u16 16),Z6394,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u103 Z341 103),Z3715,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1145,Z4602,Z1145,Z1145⟩,⟨Z1848,Z5434,Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3990,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1286 93),Z4832,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2024 103),(R Z5611 u36 36),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2867 120),Z7115,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3323,(R (R Z7432 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),Z4234,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u124 Z1446 124),(R Z5015 u36 36),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2298 45),Z6146,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z194,Z3536,(R Z7556 u128 128),Z194⟩,⟨Z1034,(R Z4442 u106 106),Z1034,Z1034⟩,⟨Z1624,(R (R Z5317 u20 20) u36 36),Z1624,Z1624⟩,⟨(R u49 Z2502 49),Z6478,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z369,Z3762,Z369,Z369⟩,⟨Z1172,(R Z4741 u36 36),Z1172,Z1172⟩,⟨Z1864,(R Z5467 u36 36),Z1864,Z1864⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6956,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z542,(R Z4023 u106 106),Z542,Z542⟩,⟨Z1330,(R Z4863 u36 36),Z1330,Z1330⟩,⟨(R u120 (R u103 Z2062 103) 120),Z5674,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u49 Z2895 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,(R (R Z7453 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),(R Z4294 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1469 29),(R Z5203 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z6234 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u14 Z267 14),Z3591,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1076 93),(R Z4487 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5345 u20 20) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6570,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3821,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1203,(R Z4784 u20 20),Z1203,Z1203⟩,⟨Z1927,(R Z5522 u36 36),Z1927,Z1927⟩,⟨Z2734,(R (R Z7038 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z563,Z4066,Z563,Z563⟩,⟨Z1357,Z4931,Z1357,Z1357⟩,⟨Z2138,(R Z5756 u36 36),Z2138,Z2138⟩,⟨(R u126 Z2979 126),Z7248,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3092 124),Z7316,(R u1 Z11 1)⟩,⟨Z600,Z4100,Z600,Z600⟩,⟨Z1389,Z4961,Z1389,Z1389⟩,⟨Z2223,(R Z6026 u128 128),Z2223,Z2223⟩⟩,⟨⟨(R Z162 u20 20),Z3452,(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z162 u20 20)⟩,⟨Z968,Z4351,Z968,Z968⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5237 u36 36),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6334 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3647,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1120,(R Z4556 u36 36),Z1120,Z1120⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5403 u20 20),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2576 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z472 14),Z3884,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u120 Z1243 120),Z4814,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1971,(R Z5588 u36 36),Z1971,Z1971⟩,⟨(R u126 Z2780 126),Z7083,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3216 63),(R (R Z7412 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4212,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1416,Z4991,Z1416,Z1416⟩,⟨(R (R Z2267 u36 36) u60 60),Z6094,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩⟩,⟨⟨Z182,Z3496,Z7515,Z182⟩,⟨Z1022,Z4403,Z1022,Z1022⟩,⟨(R u29 Z1565 29),(R Z5268 u36 36),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),Z6414,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u103 Z345 103),Z3722,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1149,(R Z4652 u106 106),Z1149,Z1149⟩,⟨Z1852,Z5443,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z515,Z3996,Z515,Z515⟩,⟨Z1304,Z4840,Z1304,Z1304⟩,⟨(R u103 Z2028 103),Z5620,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2873 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,(R (R Z7436 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4258 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1450,(R Z5036 u106 106),Z1450,Z1450⟩,⟨(R u45 Z2306 45),Z6170,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R Z7666 u128 128),(R u65 Z221 65)⟩,⟨Z1038,Z4448,Z1038,Z1038⟩,⟨(R Z1630 u16 16),(R Z5322 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2508 113),Z6498,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3773,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1180,Z4746,Z1180,Z1180⟩,⟨Z1868,Z5476,Z1868,Z1868⟩,⟨(R u124 Z2668 124),Z6971,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z547,Z4030,Z547,Z547⟩,⟨Z1341,(R Z4883 u106 106),Z1341,Z1341⟩,⟨(R u120 (R u103 Z2066 103) 120),Z5693,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u113 Z2921 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3385,(R (R Z7458 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨(R u29 Z1477 29),Z5211,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6254,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z285,Z3596,Z285,Z285⟩,⟨(R u93 Z1088 93),Z4494,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5354 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2527 49),Z6590,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3825,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4788 u20 20),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R Z2757 u56 56),Z7054,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z568,Z4072,Z568,Z568⟩,⟨Z1362,(R Z4939 u20 20),Z1362,Z1362⟩,⟨Z2157,(R Z5797 u106 106),Z2157,Z2157⟩,⟨(R u126 Z2990 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u124 Z3099 124) u128 128),(R (R Z7399 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z611,(R Z4190 u20 20),Z611,Z611⟩,⟨Z1396,(R Z4969 u36 36),Z1396,Z1396⟩,⟨Z2237,(R (R Z6042 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3458,Z7494,(R (R Z166 u20 20) u36 36)⟩,⟨Z980,Z4374,Z980,Z980⟩,⟨(R u93 Z1527 93),Z5242,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2440,Z6354,Z2440,Z2440⟩⟩,⟨⟨Z329,Z3675,Z329,Z329⟩,⟨Z1133,(R Z4568 u36 36),Z1133,Z1133⟩,⟨(R u103 Z1797 103),(R Z5421 u36 36),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),Z6906,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u14 Z478 14),Z3973,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u120 Z1247 120),(R Z4819 u106 106),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u103 Z2007 103),Z5593,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7088,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R Z3237 u61 61) 63),(R (R Z7416 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R (R Z745 u13 13) u16 16),(R Z4216 u36 36),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4997,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u124 Z2276 124),Z6114,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨Z186,Z3503,Z7524,Z186⟩,⟨Z1026,Z4426,Z1026,Z1026⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5278 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6434,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z354,Z3735,Z354,Z354⟩,⟨Z1158,Z4675,Z1158,Z1158⟩,⟨Z1856,Z5449,Z1856,Z1856⟩,⟨Z2626,Z6946,Z2626,Z2626⟩⟩,⟨⟨Z520,Z4006,Z520,Z520⟩,⟨Z1315,(R Z4849 u36 36),Z1315,Z1315⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),(R Z5653 u36 36),(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,⟨(R u120 Z2882 120),Z7186,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R (R Z7441 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4272 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1454 124),(R Z5194 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2315 109),Z6186,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z247,Z3566,Z247,Z247⟩,⟨Z1042,Z4452,Z1042,Z1042⟩,⟨(R Z1653 u80 80),(R (R Z5330 u20 20) u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2512 113),Z6534,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3797,Z385,Z385⟩,⟨Z1193,Z4771,Z1193,Z1193⟩,⟨(R u45 Z1880 45),Z5509,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2674 124),Z6976,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z554,Z4055,Z554,Z554⟩,⟨Z1348,Z4922,Z1348,Z1348⟩,⟨(R u120 Z2072 120),(R Z5712 u36 36),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2942 u125 125),Z7203,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3393,(R (R Z7464 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6278,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3618,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1098,Z4518,Z1098,Z1098⟩,⟨(R Z1734 u36 36),(R Z5364 u20 20),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2531 49),Z6622,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3847,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1230,(R Z4793 u20 20),Z1230,Z1230⟩,⟨Z1946,Z5536,Z1946,Z1946⟩,⟨(R u120 Z2763 120),(R (R Z7070 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,⟨Z1369,(R Z4943 u20 20),Z1369,Z1369⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u124 Z3103 124) u128 128),(R (R Z7403 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z615,Z4200,Z615,Z615⟩,⟨Z1407,Z4974,Z1407,Z1407⟩,⟨Z2241,Z6058,Z2241,Z2241⟩⟩,⟨⟨Z174,Z3464,Z7503,Z174⟩,⟨Z986,Z4380,Z986,Z986⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5251 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2452,Z6374,Z2452,Z2452⟩⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨Z1140,(R Z4595 u106 106),Z1140,Z1140⟩,⟨Z1815,Z5426,Z1815,Z1815⟩,⟨(R u49 Z2590 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3984,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1260 29),Z4827,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),Z5602,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2820 120),(R Z7094 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3318,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u1 Z40 1)⟩,⟨(R Z749 u16 16),(R Z4228 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1442,Z5006,Z1442,Z1442⟩,⟨(R u124 Z2287 124),Z6130,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z190,Z3527,Z7546,Z190⟩,⟨Z1030,Z4433,Z1030,Z1030⟩,⟨(R u93 Z1590 93),Z5298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2494 49),Z6458,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z360,Z3741,Z360,Z360⟩,⟨Z1166,Z4737,Z1166,Z1166⟩,⟨Z1860,Z5458,Z1860,Z1860⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z6952,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z533,Z4013,Z533,Z533⟩,⟨Z1322,Z4854,Z1322,Z1322⟩,⟨(R u103 Z2057 103),Z5658,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 Z2889 120),(R (R Z7191 u16 16) u80 80),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨Z87,Z3357,(R (R Z7447 u16 16) u80 80),Z87⟩,⟨Z900,(R Z4278 u20 20),Z900,Z900⟩,⟨(R u124 Z1458 124),(R (R Z5198 u20 20) u36 36),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2321 109),Z6202,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u14 Z262 14),Z3581,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1056 29),(R Z4476 u36 36),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5335 u20 20),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),Z6554,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z392,Z3813,Z392,Z392⟩,⟨Z1198,Z4775,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5514 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2694 49),Z7009,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z559,Z4062,Z559,Z559⟩,⟨Z1353,Z4926,Z1353,Z1353⟩,⟨Z2083,(R Z5732 u106 106),Z2083,Z2083⟩,⟨(R (R Z2969 u60 60) u62 62),Z7209,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3422,(R (R Z7472 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z934,Z4335,Z934,Z934⟩,⟨(R u93 Z1491 93),Z5224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6302 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R Z299 u78 78),Z3633,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1107,(R Z4528 u106 106),Z1107,Z1107⟩,⟨(R Z1759 u106 106),(R (R Z5373 u20 20) u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2552 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u120 Z1234 120),Z4801,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1957,(R Z5545 u36 36),Z1957,Z1957⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7074 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨Z585,(R Z4083 u36 36),Z585,Z585⟩,⟨Z1376,Z4952,Z1376,Z1376⟩,⟨Z2198,Z5986,Z2198,Z2198⟩,⟨(R u124 Z3034 124),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3082 124),Z7311,(R u1 Z8 1)⟩,⟨Z594,(R Z4095 u106 106),Z594,Z594⟩,⟨Z1384,Z4957,Z1384,Z1384⟩,⟨Z2214,Z6014,Z2214,Z2214⟩⟩,⟨⟨(R u65 Z130 65),Z3433,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u65 Z130 65)⟩,⟨(R Z960 u20 20),Z4346,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1500,Z5230,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z314,Z3642,Z314,Z314⟩,⟨Z1116,Z4535,Z1116,Z1116⟩,⟨Z1765,(R Z5385 u20 20),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3881,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u120 Z1240 120),Z4807,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1968,(R Z5566 u106 106),Z1968,Z1968⟩,⟨(R u120 Z2776 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7408 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4208,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,(R Z4984 u106 106),Z1412,Z1412⟩,⟨Z2255,Z6078,Z2255,Z2255⟩⟩,⟨⟨Z179,Z3491,(R Z7511 u128 128),Z179⟩,⟨Z1019,(R Z4394 u106 106),Z1019,Z1019⟩,⟨(R u29 Z1556 29),(R Z5261 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2466,(R Z6398 u128 128),Z2466,Z2466⟩⟩,⟨⟨(R u103 Z342 103),Z3716,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1146,Z4603,Z1146,Z1146⟩,⟨Z1849,(R Z5436 u106 106),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z3991,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u93 Z1287 93),Z4833,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2025 103),(R Z5612 u36 36),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2869 120),Z7116,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3325,(R (R (R Z7433 u16 16) u80 80) u128 128),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z4235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1447,(R Z5022 u106 106),Z1447,Z1447⟩,⟨(R u45 Z2299 45),Z6154,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7577 u128 128),(R u1 Z195 1)⟩,⟨Z1035,(R Z4443 u106 106),Z1035,Z1035⟩,⟨(R Z1627 u16 16),(R Z5318 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2505 49),Z6482,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,Z3763,Z372,Z372⟩,⟨Z1175,Z4742,Z1175,Z1175⟩,⟨Z1865,(R Z5468 u36 36),Z1865,Z1865⟩,⟨(R u120 Z2660 120),Z6957,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z543,Z4025,Z543,Z543⟩,⟨Z1332,(R Z4869 u106 106),Z1332,Z1332⟩,⟨(R u103 Z2063 103),Z5675,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u49 Z2902 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3378,(R (R Z7455 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),(R Z4296 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1470 29),Z5208,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6238,Z2329,Z2329⟩⟩,⟨⟨Z270,Z3593,Z270,Z270⟩,⟨(R u93 Z1077 93),(R Z4488 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5347 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6574,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z402,Z3822,Z402,Z402⟩,⟨Z1204,(R Z4785 u20 20),Z1204,Z1204⟩,⟨Z1931,Z5523,Z1931,Z1931⟩,⟨Z2744,Z7039,Z2744,Z2744⟩⟩,⟨⟨Z564,Z4067,Z564,Z564⟩,⟨Z1358,Z4932,Z1358,Z1358⟩,⟨Z2150,(R (R Z5768 u36 36) u106 106),Z2150,Z2150⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7274,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3093 124),Z7318,(R u1 Z12 1)⟩,⟨Z601,Z4102,Z601,Z601⟩,⟨Z1391,Z4966,Z1391,Z1391⟩,⟨Z2224,Z6030,Z2224,Z2224⟩⟩,⟨⟨(R Z163 u36 36),Z3454,Z7490,(R Z163 u36 36)⟩,⟨Z969,Z4352,Z969,Z969⟩,⟨(R u29 Z1505 29),Z5238,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3649,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1122,(R (R Z4563 u36 36) u106 106),Z1122,Z1122⟩,⟨(R Z1789 u36 36),Z5418,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2577 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z475,Z3885,Z475,Z475⟩,⟨Z1244,Z4815,Z1244,Z1244⟩,⟨Z1972,Z5589,Z1972,Z1972⟩,⟨Z2787,Z7084,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 (R Z3233 u61 61) 63),(R (R Z7413 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4213 u36 36),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1419,Z4993,Z1419,Z1419⟩,⟨(R (R Z2268 u36 36) u60 60),Z6102,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩⟩,⟨⟨Z183,Z3498,Z7516,Z183⟩,⟨Z1023,Z4404,Z1023,Z1023⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5270 u36 36) u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6418,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u103 Z346 103),Z3726,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1152,(R Z4654 u106 106),Z1152,Z1152⟩,⟨Z1853,Z5445,Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z516,Z3999,Z516,Z516⟩,⟨Z1307,(R Z4842 u106 106),Z1307,Z1307⟩,⟨(R u103 Z2029 103),(R Z5632 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2876 120),Z7174,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3335,(R (R Z7438 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4262 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1451,(R Z5037 u106 106),Z1451,Z1451⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z6174 u16 16) u80 80),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z3547,(R Z7672 u128 128),(R u65 Z232 65)⟩,⟨Z1039,Z4449,Z1039,Z1039⟩,⟨(R Z1631 u16 16),(R Z5327 u20 20),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2509 113),Z6502,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z3793,Z380,Z380⟩,⟨Z1181,(R Z4768 u20 20),Z1181,Z1181⟩,⟨Z1869,(R Z5488 u106 106),Z1869,Z1869⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6972,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z548,Z4031,Z548,Z548⟩,⟨Z1342,(R Z4884 u106 106),Z1342,Z1342⟩,⟨Z2067,(R Z5708 u36 36),Z2067,Z2067⟩,⟨(R u113 Z2927 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3388,(R (R Z7459 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z923,Z4322,Z923,Z923⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5212 u36 36),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2334 45),Z6258,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z286,Z3613,Z286,Z286⟩,⟨Z1091,Z4495,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5357 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6602,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R Z4789 u20 20) u36 36),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z1940,(R Z5532 u36 36),Z1940,Z1940⟩,⟨(R (R Z2758 u56 56) u62 62),Z7056,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z569,Z4074,Z569,Z569⟩,⟨Z1364,(R Z4940 u20 20),Z1364,Z1364⟩,⟨Z2158,Z5802,Z2158,Z2158⟩,⟨Z2999,(R (R Z7298 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 Z3100 124) u128 128),(R (R Z7400 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z612 u80 80),(R Z4191 u20 20),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1400,Z4970,Z1400,Z1400⟩,⟨Z2238,Z6046,Z2238,Z2238⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3460,Z7495,(R (R Z167 u20 20) u36 36)⟩,⟨Z983,Z4376,Z983,Z983⟩,⟨(R u93 Z1528 93),Z5247,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2443,Z6358,Z2443,Z2443⟩⟩,⟨⟨(R u103 Z330 103),Z3689,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1134,(R Z4571 u36 36),Z1134,Z1134⟩,⟨(R u103 Z1798 103),Z5422,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z483,Z3975,Z483,Z483⟩,⟨Z1248,Z4820,Z1248,Z1248⟩,⟨(R u103 Z2009 103),(R Z5598 u36 36),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7089,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3274 63),(R (R Z7417 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R (R Z746 u13 13) u16 16),Z4218,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5002 u36 36),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2277,Z6118,Z2277,Z2277⟩⟩,⟨⟨Z187,Z3505,Z7525,Z187⟩,⟨Z1027,Z4427,Z1027,Z1027⟩,⟨(R u93 Z1580 93),Z5279,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),Z6438,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z356,Z3737,Z356,Z356⟩,⟨Z1160,Z4734,Z1160,Z1160⟩,⟨Z1857,(R Z5454 u36 36),Z1857,Z1857⟩,⟨Z2628,Z6948,Z2628,Z2628⟩⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,⟨Z1316,Z4850,Z1316,Z1316⟩,⟨(R (R Z2052 u36 36) u39 39),Z5654,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u120 Z2885 120),(R (R Z7188 u16 16) u80 80),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R (R Z7442 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4274 u20 20) u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1455 124),(R Z5195 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6190,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z255 14),Z3572,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u29 Z1044 29),Z4470,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1654 u128 128),(R Z5331 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3799,Z386,Z386⟩,⟨Z1195,Z4772,Z1195,Z1195⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5510,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2681,Z6977,Z2681,Z2681⟩⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,⟨Z1349,Z4923,Z1349,Z1349⟩,⟨(R u120 Z2073 120),(R Z5718 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2946,Z7204,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R (R Z7466 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z931,(R Z4330 u36 36),Z931,Z931⟩,⟨(R u93 Z1487 93),Z5217,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6282,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z296,Z3619,Z296,Z296⟩,⟨Z1101,Z4520,Z1101,Z1101⟩,⟨(R Z1735 u36 36),(R (R Z5366 u20 20) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2532 49),(R Z6626 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 Z1231 120),(R Z4794 u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1948,Z5537,Z1948,Z1948⟩,⟨(R u120 Z2764 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z579,Z4079,Z579,Z579⟩,⟨Z1370,(R (R Z4945 u20 20) u106 106),Z1370,Z1370⟩,⟨Z2191,(R (R Z5970 u16 16) u80 80),Z2191,Z2191⟩,⟨(R u124 Z3028 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 Z3104 124) u128 128),(R (R Z7404 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z616 u80 80),Z4202,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1408,Z4979,Z1408,Z1408⟩,⟨Z2242,Z6062,Z2242,Z2242⟩⟩,⟨⟨Z175,Z3465,Z7505,Z175⟩,⟨Z988,(R Z4382 u36 36),Z988,Z988⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5252,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2456,Z6378,Z2456,Z2456⟩⟩,⟨⟨(R u103 Z335 103),Z3707,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1142,(R Z4596 u106 106),Z1142,Z1142⟩,⟨Z1845,Z5431,Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z3986 u20 20),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1261 29),(R Z4828 u36 36),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2020 103),Z5603,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7095,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3319,(R (R Z7425 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z767,Z4230,Z767,Z767⟩,⟨(R u124 Z1443 124),Z5007,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2288 124),Z6134,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z191,Z3528,Z7547,Z191⟩,⟨Z1031,Z4434,Z1031,Z1031⟩,⟨(R u93 Z1591 93),(R Z5313 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6462,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z363,Z3756,Z363,Z363⟩,⟨Z1167,Z4738,Z1167,Z1167⟩,⟨Z1861,Z5459,Z1861,Z1861⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),Z6953,(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z536,Z4014,Z536,Z536⟩,⟨Z1323,(R Z4859 u36 36),Z1323,Z1323⟩,⟨(R u103 Z2058 103),(R Z5666 u36 36),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u120 Z2890 120) u128 128),(R (R Z7192 u16 16) u80 80),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3359,(R (R Z7448 u16 16) u80 80),Z88⟩,⟨Z901,(R Z4280 u20 20),Z901,Z901⟩,⟨(R u124 Z1459 124),(R Z5199 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2322 109),Z6206,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3582,Z263,Z263⟩,⟨(R u29 Z1057 29),Z4478,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5341 u20 20),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6558,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z395,Z3816,Z395,Z395⟩,⟨Z1199,(R Z4777 u106 106),Z1199,Z1199⟩,⟨(R u109 Z1917 109),Z5515,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R Z7015 u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z560,Z4063,Z560,Z560⟩,⟨Z1354,(R Z4927 u36 36),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R Z5733 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7212,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3424,(R (R (R Z7473 u16 16) u80 80) u128 128),(R u65 Z126 65)⟩,⟨Z936,Z4336,Z936,Z936⟩,⟨(R u93 Z1493 93),(R Z5225 u36 36),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1108,Z4531,Z1108,Z1108⟩,⟨(R Z1760 u106 106),(R (R Z5376 u20 20) u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2553 113),Z6729,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,Z4802,Z1235,Z1235⟩,⟨Z1962,(R Z5546 u36 36),Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4084 u36 36),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1380,Z4953,Z1380,Z1380⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨(R u124 Z3035 124),Z7307,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39781 ok39781)
