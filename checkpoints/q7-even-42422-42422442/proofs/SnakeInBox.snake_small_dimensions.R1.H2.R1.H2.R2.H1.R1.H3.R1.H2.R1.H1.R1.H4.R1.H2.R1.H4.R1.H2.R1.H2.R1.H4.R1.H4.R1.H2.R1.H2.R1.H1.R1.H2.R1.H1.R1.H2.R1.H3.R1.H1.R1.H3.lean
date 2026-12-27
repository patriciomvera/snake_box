import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304157438144) (lf 129751768203276) (lf 57349)) (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575609) (lf 109956397858856) (lf 12953575609) (lf 12953575609)) (node (lf 12765696389844770111562) (lf 123158724870216) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 79791760605869319544422404) (lf 3457327) (lf 140753058840598) (lf 79791760605869319544422404)) (node (lf 8707709974640019669132) (lf 7379472332187444281368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 109962706092076) (lf 128106595147973) (lf 128106595147973)) (node (lf 843877) (lf 1130533257969762312) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3359067) (lf 134156391448686) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 86866653413406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843434569) (lf 11677581358) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726059) (lf 828753601303609382) (lf 15906726059) (lf 15906726059))) (node (node (lf 31337759301653) (lf 918841536971112478) (lf 9076770970644182138950) (lf 31337759301653)) (node (lf 105565532897432) (lf 7822338308443889827870) (lf 105565532897432) (lf 105565532897432)) (node (lf 103367511432038939215151174) (lf 1135007169977630774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676543674628493180980) (lf 17181925608) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1089541) (lf 3293449) (lf 15570419726) (lf 1089541)) (node (lf 100617059360903) (lf 639043) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042054213) (lf 1008922871206674472) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321749) (lf 123158993305676) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3350935) (lf 15570616358) (lf 11476787339)) (node (lf 16040583343) (lf 783709905562746904) (lf 16040583343) (lf 16040583343)) (node (lf 8560226109437932765320) (lf 963864885774172204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925283) (lf 10403037198) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 3342691) (lf 9076680879959936892964) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 8264916051025648255006) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704933395) (lf 7896026217641687826484) (lf 5704933395) (lf 5704933395)) (node (lf 139104127590605) (lf 1130517868027969592) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 101715094462601) (lf 1135001672419213347) (lf 1062977069904658520) (lf 101715094462601)) (node (lf 2056381) (lf 8265105202209998159902) (lf 2056381) (lf 2056381)) (node (lf 8191327264458147414166) (lf 8265042170506912530496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 1044916486537379848) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221601413) (lf 3293463) (lf 114359142055956) (lf 13221601413)) (node (lf 3154468875) (lf 15033172003) (lf 3154468875) (lf 3154468875)) (node (lf 7822338331541218279556) (lf 7527055302971760164908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1135030266232471756) (lf 917582) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 112711552835717) (lf 3227975) (lf 129755526299716) (lf 112711552835717)) (node (lf 16308920467) (lf 7896107267041817853976) (lf 16308920467) (lf 16308920467)) (node (lf 59928551661581) (lf 819750794927980590) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676933) (lf 16845684774) (lf 15906676933) (lf 15906676933))) (node (node (lf 47830433718279) (lf 3424633) (lf 1153052357631524902) (lf 47830433718279)) (node (lf 9076653869361651925158) (lf 7379508364282998194206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632900) (lf 918833285265195060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 61030076637231) (lf 140750642700356) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 156134677839884) (lf 13087703092) (lf 1153055660864077932) (lf 156134677839884)) (node (lf 4094074925) (lf 1135001672419213352) (lf 4094074925) (lf 4094074925)) (node (lf 53332287332425) (lf 12885540928) (lf 53332287332425) (lf 53332287332425)) (node (lf 206716105818168) (lf 6789149491433807593480) (lf 206716105818168) (lf 206716105818168)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 90170020102166) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 711652311524687896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1035945575395639430) (lf 7822239236948668891180) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1585320401457348696) (lf 15033303136) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 783713206178758790) (lf 3490127) (lf 130855843250256) (lf 783713206178758790)) (node (lf 101716973740181) (lf 8265096191712208519192) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898083468) (lf 7896107279136445759534) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577847527) (lf 16846274670) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 878296495538143256) (lf 1044949475913236548) (lf 118209782161559)) (node (lf 35737953542185) (lf 7379562407478526738462) (lf 35737953542185) (lf 35737953542185)) (node (lf 134705007206549) (lf 7527136373262611120182) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395719213236274) (lf 1130534362313244752) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 999903581552459918) (lf 109956397858883) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 864791188308672552) (lf 4228309023) (lf 4228309023)) (node (lf 123709622493337) (lf 918844280381472840) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224719085) (lf 1062977064535949320) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 6789140486433576091660) (lf 1106053)) (node (lf 1026919682631049378) (lf 13691805772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231151800) (lf 109958679560232) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056413) (lf 954875276826361932) (lf 2056413) (lf 2056413))) (node (node (lf 13490004103) (lf 3424565) (lf 108862657576996) (lf 13490004103)) (node (lf 11142112669538808283150) (lf 7895981166252251250712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119310502125705) (lf 112161729380396) (lf 119310502125705) (lf 119310502125705)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1677893651) (lf 3539291) (lf 17181868148) (lf 1677893651)) (node (lf 9002857885867424645268) (lf 86868935114782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62128917192781) (lf 9298113871936450363438) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930667) (lf 972868789379727398) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 48932092846103) (lf 13087522846) (lf 140753059233862) (lf 48932092846103)) (node (lf 499755) (lf 112160789856286) (lf 499755) (lf 499755)) (node (lf 103367511432038939215052822) (lf 116560447045686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 1108016358472204398) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 1044936278149627918) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1008922877850550356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115941660810297348) (lf 1008923970718318632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820749) (lf 963886874261880910) (lf 6241820749) (lf 6241820749))) (node (node (lf 3020005387) (lf 3473729) (lf 107764488110136) (lf 3020005387)) (node (lf 1581231) (lf 7379508360984463310872) (lf 1581231) (lf 1581231)) (node (lf 1663051) (lf 9298167914032467279916) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 10403086356) (lf 1876069) (lf 1876069))) (node (node (lf 810731505810817156) (lf 3375473) (lf 140753058955300) (lf 810731505810817156)) (node (lf 105015777091751) (lf 6641611579735509680158) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 7527136372163099492404) (lf 14295916691) (lf 14295916691)) (node (lf 1135037413930598604) (lf 1130533261190987832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 119307280490633) (lf 13087637548) (lf 140753059381336) (lf 119307280490633)) (node (lf 2056383) (lf 1008893185466564638) (lf 2056383) (lf 2056383)) (node (lf 9076798001593970114710) (lf 918839882334961728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 90169080578056) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 130851816718356) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 917571) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 783720900679024684) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 117661971955796) (lf 6510338079) (lf 6510338079))) (node (node (lf 43432789794827) (lf 3408201) (lf 17181474884) (lf 43432789794827)) (node (lf 64324987412517) (lf 918817892102406168) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724082885) (lf 9297978763947629002798) (lf 114912724082885) (lf 114912724082885)) (node (lf 15369543845) (lf 13288824902) (lf 15369543845) (lf 15369543845))) (node (node (lf 30238650327047) (lf 3187075) (lf 1044953873154506808) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 7896017198347805163550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 954862082686828596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040935598) (lf 127556637646918) (lf 16040935598) (lf 16040935598))) (node (node (lf 1279072875734794252) (lf 12214362166) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8389107757) (lf 95662746484776) (lf 8389107757) (lf 8389107757)) (node (lf 48933972287513) (lf 9298113881832055013440) (lf 48933972287513) (lf 48933972287513)) (node (lf 206715971371064) (lf 7305739390291907379208) (lf 206715971371064) (lf 206715971371064)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 118757322850326) (lf 10134610055)) (node (lf 11611234445) (lf 810731499300388888) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 100067101294636) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025179345) (lf 698140414741495816) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155209) (lf 3244369) (lf 15571026008) (lf 1155209)) (node (lf 134702322573461) (lf 9298122867041077215256) (lf 134702322573461) (lf 134702322573461)) (node (lf 61028197523471) (lf 109962840309806) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577781927) (lf 2097307) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615985488007) (lf 954846689523949592) (lf 1071984267817238596) (lf 100615985488007)) (node (lf 3825639465) (lf 7896071241543333707806) (lf 3825639465) (lf 3825639465)) (node (lf 9003002018649834406036) (lf 864791191529979958) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577880275) (lf 1130533263338471512) (lf 16577880275) (lf 16577880275))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 100063074762792) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627905638552) (lf 109958679609416) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 139104664527037) (lf 9076870015751124008968) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1138823) (lf 3326211) (lf 9076536751577721241612) (lf 1138823)) (node (lf 1368103) (lf 117653516173379) (lf 1368103) (lf 1368103)) (node (lf 614467) (lf 1008918473160097832) (lf 614467) (lf 614467)) (node (lf 2056415) (lf 7896161338824648720460) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370117) (lf 3408183) (lf 130852890460196) (lf 110511187370117)) (node (lf 11142328850567594819598) (lf 94568200896536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668906181) (lf 94565516820524) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876163) (lf 140754333794312) (lf 1876163) (lf 1876163))) (node (node (lf 5704458261) (lf 3440993) (lf 1153012775078117412) (lf 5704458261)) (node (lf 31339772698647) (lf 6641602572536254922782) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396716473473078755400) (lf 9298122879135705120814) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 68727060930637) (lf 1130533259983028262) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 48932092846089) (lf 1597480) (lf 1044953874765119568) (lf 48932092846089)) (node (lf 1007679) (lf 86868935426078) (lf 1007679) (lf 1007679)) (node (lf 122610110881943) (lf 123157516910646) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135041812513980628) (lf 140753864188020) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483200005) (lf 3326223) (lf 7969885230639977381902) (lf 2483200005)) (node (lf 22542605918217) (lf 14227767363) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 15033172008) (lf 112713432342661) (lf 112713432342661)) (node (lf 761933) (lf 14227767374) (lf 761933) (lf 761933))) (node (node (lf 5167751181) (lf 3178821) (lf 15570763832) (lf 5167751181)) (node (lf 3691421747) (lf 100065759117336) (lf 3691421747) (lf 3691421747)) (node (lf 15772262603) (lf 138550008840236) (lf 15772262603) (lf 15772262603)) (node (lf 7852564549) (lf 1130537656821645332) (lf 7852564549) (lf 7852564549))) (node (node (lf 954862087049461892) (lf 3482023) (lf 8781478932684030279718) (lf 954862087049461892)) (node (lf 135802102669479) (lf 783713201815928862) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929188018558074372242) (lf 864790092018352180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298226494919463764140) (lf 1130512371275055172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972861642219094152) (lf 11677491246) (lf 140753327947884) (lf 972861642219094152)) (node (lf 1400987) (lf 10604118046) (lf 1400987) (lf 1400987)) (node (lf 5973401685) (lf 918839884616663104) (lf 5973401685) (lf 5973401685)) (node (lf 135805928128694) (lf 114358336749576) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 1153022669609173012) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 6346391613663047041048) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 7527082324569524437036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321431) (lf 14227996756) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863667727) (lf 3391821) (lf 129755660517446) (lf 43433863667727)) (node (lf 64325255864357) (lf 112160387203096) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 7822284274044454305838) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 14496784472) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 3416479) (lf 1099005864776204344) (lf 87421443301523)) (node (lf 31339772813337) (lf 7084369466302363254814) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 954862084565925940) (lf 134704470319301) (lf 134704470319301)) (node (lf 1657386792662171728) (lf 1130537660177088582) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1288081174635470870) (lf 105558351282211) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12685058221) (lf 1135002771930857512) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 9298122889031309770816) (lf 5973286937) (lf 5973286937)) (node (lf 2056435) (lf 1044942874816839688) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 17181098006) (lf 13355901063)) (node (lf 12684992677) (lf 83568118530072) (lf 12684992677) (lf 12684992677)) (node (lf 48933703852101) (lf 7822284272944942678060) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345474265) (lf 828747552714588168) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1204243) (lf 3490133) (lf 17181638744) (lf 1204243)) (node (lf 101716973625493) (lf 1134990677303492632) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929465358) (lf 918829989012013102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638249700) (lf 828752501791981604) (lf 15638249700) (lf 15638249700))) (node (node (lf 6715326495144419672198) (lf 107212585173016) (lf 1153051260133146692) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 105563719991326) (lf 4362543129) (lf 4362543129)) (node (lf 1761367) (lf 109963377180726) (lf 1761367) (lf 1761367)) (node (lf 8389566579) (lf 140754334449752) (lf 8389566579) (lf 8389566579))) (node (node (lf 1400995) (lf 13422362691) (lf 1400995) (lf 1400995)) (node (lf 864796144030826654) (lf 105558351282216) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 778333) (lf 954873079682203720) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 1044916486805815308) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 90169483231246) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 13087146062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 123151745400872) (lf 1663171) (lf 1663171)) (node (lf 1728667) (lf 9298122895628379537484) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3522871) (lf 101166210285606) (lf 1006739467)) (node (lf 12819226791) (lf 783709903281045528) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035209) (lf 954857686519414828) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892547) (lf 1130517865075179532) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840614172431630340) (lf 3539297) (lf 1044942876695887908) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206729) (lf 123156980039726) (lf 15101206729) (lf 15101206729)) (node (lf 110016382146554406048989228) (lf 1130538757541249062) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10330573028832560971784) (lf 918841537910636588) (lf 140753059315792) (lf 10330573028832560971784)) (node (lf 1564861) (lf 8265096195010743402526) (lf 1564861) (lf 1564861)) (node (lf 118211661586583) (lf 7527172407557188288576) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135041811574325428) (lf 81372987424776) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 1153003977911222292) (lf 11074084997)) (node (lf 1333096278779019272) (lf 14362001475) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 117111747289221) (lf 6641611587432091074604) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980386013) (lf 123152819290190) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552835723) (lf 3293509) (lf 108864805060676) (lf 112711552835723)) (node (lf 12148170899) (lf 864774698855563288) (lf 12148170899) (lf 12148170899)) (node (lf 1679437) (lf 98967723868206) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 138004279771158) (lf 16443580645) (lf 16443580645))) (node (node (lf 47830433718291) (lf 3277173) (lf 1044953871946547238) (lf 47830433718291)) (node (lf 135801968418967) (lf 783713204097630238) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327403610181) (lf 7822320306140008218676) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856929839) (lf 1130533261996294212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 972878684850651272) (lf 954870335466537012) (lf 1108019664321953908) (lf 972878684850651272)) (node (lf 4362575925) (lf 918828887084204072) (lf 4362575925) (lf 4362575925)) (node (lf 53332287348761) (lf 963875879145553984) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986913337) (lf 135249057988616) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 4764852231) (lf 3473695) (lf 7674737328758622568468) (lf 4764852231)) (node (lf 33538124849165) (lf 711652309242986520) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575462789314) (lf 98967589650476) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332690018385) (lf 1135024762163953750) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11745222795) (lf 3539277) (lf 17181491270) (lf 11745222795)) (node (lf 93091568025198314593337380) (lf 83570400542744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 9298023799943902789678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927463) (lf 2056424) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 3539325) (lf 1153052358839484472) (lf 100615985504407)) (node (lf 4362543159) (lf 8264961087021922041886) (lf 4362543159) (lf 4362543159)) (node (lf 119311307415701) (lf 123157382692916) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723697232) (lf 140754334302278) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 122606218043535) (lf 12885450816) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 954862082686615592) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509769) (lf 123158187999296) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 1044949471886704648) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 1044953870872805398) (lf 40134926082057)) (node (lf 15906349229) (lf 83570400231448) (lf 15906349229) (lf 15906349229)) (node (lf 12101460473106039095364) (lf 9298023798844391161900) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153045214564942040) (lf 972862740790706184) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10109185075051545919507) (lf 3424599) (lf 2097384) (lf 10109185075051545919507)) (node (lf 134702859460773) (lf 810734797835272222) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523156041) (lf 963865983540903982) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638233288) (lf 1107975678689460260) (lf 15638233288) (lf 15638233288))) (node (node (lf 7896026205551489900678) (lf 10201096216) (lf 8781587036667273412678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 900806794409476126) (lf 106115288719513) (lf 106115288719513)) (node (lf 65426915254295) (lf 112162400469046) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389566517) (lf 135255500742774) (lf 8389566517) (lf 8389566517))) (node (node (lf 24741763391493) (lf 954875284275494988) (lf 24741763391493) (lf 24741763391493)) (node (lf 1441187619047702584) (lf 105560632983592) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778323) (lf 963880278936961096) (lf 778323) (lf 778323)) (node (lf 17249042624) (lf 107761535320076) (lf 17249042624) (lf 17249042624)))))) (node (node (node (node (node (lf 548871) (lf 3162371) (lf 130851279847436) (lf 548871)) (node (lf 99517413499013) (lf 112163273179212) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559225) (lf 954873077803057192) (lf 12953559225) (lf 12953559225)) (node (lf 1827037) (lf 1135017065582559304) (lf 1827037) (lf 1827037))) (node (node (lf 9740205152083657170950) (lf 3506479) (lf 91270471270436) (lf 9740205152083657170950)) (node (lf 1433647) (lf 7527046284777389129752) (lf 1433647) (lf 1433647)) (node (lf 119311039013063) (lf 918828887218683948) (lf 119311039013063) (lf 119311039013063)) (node (lf 827427) (lf 1071941932593037320) (lf 827427) (lf 827427))) (node (node (lf 14161207443) (lf 3391835) (lf 135255903092846) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 954849988058611742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192783) (lf 7896161322331974303790) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 1130511269750145062) (lf 15772246187) (lf 15772246187))) (node (node (lf 48929945346069) (lf 107212987547678) (lf 1062977068696698950) (lf 48929945346069)) (node (lf 105565532881048) (lf 8265060166213724373022) (lf 105565532881048) (lf 105565532881048)) (node (lf 103366625961301253300994070) (lf 12214452278) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664576213) (lf 1130534364192292972) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 872488965) (lf 3326217) (lf 130851414065166) (lf 872488965)) (node (lf 127005875364007) (lf 1597518) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042086981) (lf 116555749425192) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321741) (lf 1135019264605814860) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3375425) (lf 130853024677926) (lf 13624270987)) (node (lf 16040452239) (lf 9297942723055982067736) (lf 16040452239) (lf 16040452239)) (node (lf 8560262138234951729288) (lf 9298122878036193493036) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1990851) (lf 16845488142) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 3244397) (lf 1044943976207532068) (lf 117108257235077)) (node (lf 101717107957927) (lf 774706004842872862) (lf 101717107957927) (lf 101717107957927)) (node (lf 102158438002440724053245970) (lf 8264961099116549947444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104127590573) (lf 1130522266074546232) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119307280507017) (lf 1135014320024813612) (lf 1071984269159415896) (lf 119307280507017)) (node (lf 1564851) (lf 963857189192777758) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061571222) (lf 900825486107148352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 1153002877594271752) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 118757188632596) (lf 11074183301)) (node (lf 7181033515) (lf 15033172035) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 7822203208151649861676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826911) (lf 16912449614) (lf 1826911) (lf 1826911))) (node (node (lf 918828891447050372) (lf 3293511) (lf 130855037943876) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 900803495874592792) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114947140) (lf 7896026214343152943150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676901) (lf 13154607172) (lf 15906676901) (lf 15906676901))) (node (node (lf 47832447000599) (lf 3449251) (lf 1044942878038065208) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 7527082316872943042590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762089264516544363790356) (lf 8265060178308352278580) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040935654) (lf 140754334285892) (lf 16040935654) (lf 16040935654))) (node (node (lf 156136825323532) (lf 864791188308672547) (lf 1153056760509939822) (lf 156136825323532)) (node (lf 499765) (lf 11543085096) (lf 499765) (lf 499765)) (node (lf 6510288981) (lf 7896161332227578953792) (lf 6510288981) (lf 6510288981)) (node (lf 1693418338862694456) (lf 7674593206973476683784) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 101165136543766) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 9297870665461944008728) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1646665) (lf 7896026213243641315372) (lf 1646665) (lf 1646665)) (node (lf 1585320401457348688) (lf 138553498501216) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1171597) (lf 3539279) (lf 134154378182736) (lf 1171597)) (node (lf 134702591025331) (lf 116558433779736) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028331806791) (lf 8265042160611307880494) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911047) (lf 16510050422) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 900827138058944536) (lf 1044953873959813188) (lf 100615985488019)) (node (lf 35737953542169) (lf 7527136360068471586846) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470204565) (lf 864791189248278582) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 1130537660848177232) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 109964249645128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 900819985864507432) (lf 4228243487) (lf 4228243487)) (node (lf 119311307448473) (lf 918844282663174216) (lf 119311307448473) (lf 119311307448473)) (node (lf 141304224719037) (lf 1071984263790706696) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 7231862344203410636812) (lf 1138821)) (node (lf 1026915284114751620) (lf 116553870327843) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1597507) (lf 1135017065582231592) (lf 1597507) (lf 1597507)) (node (lf 1810587) (lf 112157702864972) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370119) (lf 3506485) (lf 114360215797796) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 8264916047727113371672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128106595147913) (lf 954857684640317484) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892581) (lf 1107970729612066824) (lf 1892581) (lf 1892581))) (node (node (lf 3556941843) (lf 3318163) (lf 17181884534) (lf 3556941843)) (node (lf 1499191) (lf 1134993975837786142) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 116559910174766) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722712109) (lf 1130522264866586662) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 31337759285257) (lf 95660598951971) (lf 1153051260267364422) (lf 31337759285257)) (node (lf 1007677) (lf 954849988058923038) (lf 1007677) (lf 1007677)) (node (lf 119311441748167) (lf 8265105215404137693238) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461493) (lf 1130538762373087342) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 7305793436785970806798) (lf 1409392645)) (node (lf 1035927981061849222) (lf 116555749425187) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115943859833552900) (lf 117655261069352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369941) (lf 1008922871206674510) (lf 8389369941) (lf 8389369941))) (node (node (lf 5167489035) (lf 3506497) (lf 108863999754296) (lf 5167489035)) (node (lf 1581229) (lf 7896017195049270280216) (lf 1581229) (lf 1581229)) (node (lf 5302231115) (lf 123156845821996) (lf 5302231115) (lf 5302231115)) (node (lf 7852630117) (lf 1130512368053829652) (lf 7852630117) (lf 7852630117))) (node (node (lf 954846693886673028) (lf 3408241) (lf 7674674288259443916838) (lf 954846693886673028)) (node (lf 105015777091735) (lf 7084333437505344225310) (lf 105015777091735) (lf 105015777091735)) (node (lf 16309215443) (lf 864790089736650804) (lf 16309215443) (lf 16309215443)) (node (lf 1135037413930598572) (lf 1130534360702631992) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 119309428007061) (lf 918829986595848227) (lf 1153052360986968152) (lf 119309428007061)) (node (lf 1466539) (lf 9298167906335885885470) (lf 1466539) (lf 1466539)) (node (lf 1777753) (lf 7822338327135587500096) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 91268592222216) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3440925) (lf 135249863294996) (lf 1105927)) (node (lf 11745452171) (lf 16912449603) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 9297942734051098345516) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376054863) (lf 1008922872280514644) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863536651) (lf 3424585) (lf 114362497499206) (lf 43433863536651)) (node (lf 64324987412501) (lf 7896125281440327368728) (lf 64324987412501) (lf 64324987412501)) (node (lf 130305886871749) (lf 100067235512366) (lf 130305886871749) (lf 130305886871749)) (node (lf 1892455) (lf 13288562758) (lf 1892455) (lf 1892455))) (node (node (lf 47830836371463) (lf 3219847) (lf 9076770962947600744504) (lf 47830836371463)) (node (lf 1515577) (lf 810734801861902366) (lf 1515577) (lf 1515577)) (node (lf 119311307530437) (lf 963869282075787316) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040902830) (lf 138004280164422) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 1024061) (lf 954858784151683112) (lf 1024061) (lf 1024061)) (node (lf 5973385241) (lf 116561118134336) (lf 5973385241) (lf 5973385241)) (node (lf 1024123) (lf 7674674271766769500168) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 15570485270) (lf 11208351879)) (node (lf 15906218155) (lf 819738698689347608) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 141302345490649) (lf 10402988040) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1712269) (lf 3342675) (lf 130856380121176) (lf 1712269)) (node (lf 103916265447589) (lf 117657945423896) (lf 103916265447589) (lf 103916265447589)) (node (lf 100949364644900102929465414) (lf 918829986730311726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15503777959) (lf 2097275) (lf 15503777959) (lf 15503777959))) (node (node (lf 118208171532423) (lf 954870333587488792) (lf 1099005865581510724) (lf 118208171532423)) (node (lf 3825639449) (lf 8265006123018195828766) (lf 3825639449) (lf 3825639449)) (node (lf 9002984002601856041108) (lf 9298023804341949300790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16309182643) (lf 1130534362850115672) (lf 16309182643) (lf 16309182643))) (node (node (lf 417827) (lf 1008916274136809507) (lf 417827) (lf 417827)) (node (lf 12819292335) (lf 12214255656) (lf 12819292335) (lf 12819292335)) (node (lf 977398781112287384) (lf 1135017065582280776) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 9445872513900345131228) (lf 1153052355618258952) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1044949472155140108) (lf 1204359)) (node (lf 30239724216359) (lf 117660831105102) (lf 30239724216359) (lf 30239724216359)) (node (lf 680003) (lf 1135019264605519912) (lf 680003) (lf 680003)) (node (lf 1826971) (lf 8265096220299510841420) (lf 1826971) (lf 1826971))) (node (node (lf 13490135177) (lf 3424567) (lf 134151425392676) (lf 13490135177)) (node (lf 11745452199) (lf 7084333434206809341976) (lf 11745452199) (lf 11745452199)) (node (lf 119310502109321) (lf 1135001672419491884) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876131) (lf 16845471756) (lf 1876131) (lf 1876131))) (node (node (lf 3556941829) (lf 3473761) (lf 7231952429390097743908) (lf 3556941829)) (node (lf 65424767508519) (lf 6715389548831227346974) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 117659421818926) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727060930605) (lf 1098969578946330662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10330428896601853558792) (lf 810742494416699427) (lf 1062977069367787600) (lf 10330428896601853558792)) (node (lf 417835) (lf 1134993975838097438) (lf 417835) (lf 417835)) (node (lf 135804250415303) (lf 1135007169977909302) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980596) (lf 140754334679156) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630683653) (lf 3490067) (lf 1044953870335934478) (lf 4630683653)) (node (lf 31338833174537) (lf 14228676692) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 138546787516456) (lf 125908377215173) (lf 125908377215173)) (node (lf 1024093) (lf 1008923970718318670) (lf 1024093) (lf 1024093))) (node (node (lf 9887797121270128132100) (lf 3195205) (lf 130854232637496) (lf 9887797121270128132100)) (node (lf 3691405331) (lf 864774696573861912) (lf 3691405331) (lf 3691405331)) (node (lf 13758980235) (lf 7084360467899201519662) (lf 13758980235) (lf 13758980235)) (node (lf 7852564517) (lf 140747421474836) (lf 7852564517) (lf 7852564517))) (node (node (lf 954862087250813060) (lf 3506545) (lf 9076626837863919976486) (lf 954862087250813060)) (node (lf 135802102669463) (lf 7822203200455068467230) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 9298023803242437673012) (lf 1744981) (lf 1744981)) (node (lf 1135037413527748780) (lf 1130517868833275972) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 972878684850667668) (lf 13087653934) (lf 1099009166532313198) (lf 972878684850667668)) (node (lf 2056363) (lf 138549069316126) (lf 2056363) (lf 2056363)) (node (lf 48934106603545) (lf 9298077853035035983936) (lf 48934106603545) (lf 48934106603545)) (node (lf 135805122822326) (lf 118756383326216) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 7305793440084505690132) (lf 4764803079)) (node (lf 1417261) (lf 6420178589958019465240) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 810742496161595436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321375) (lf 138552693194836) (lf 15101321375) (lf 15101321375))) (node (node (lf 9961448981879698046982) (lf 3440973) (lf 130855172161606) (lf 9961448981879698046982)) (node (lf 64325255864341) (lf 954846689524039704) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629957) (lf 7896071250339426730030) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798663) (lf 14496522328) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834835) (lf 3441021) (lf 1108013064030961720) (lf 100615582834835)) (node (lf 3825655861) (lf 7527091324072197799966) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 116560312827956) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723713644) (lf 1107994370387132486) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 1288081174635470862) (lf 963875879145439267) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 16980091061) (lf 11677319208) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 117660629778496) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056427) (lf 8707745983091911983112) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3457321) (lf 1153022669743390742) (lf 13356032135)) (node (lf 11611185293) (lf 954846689523728408) (lf 11611185293) (lf 11611185293)) (node (lf 44535120437257) (lf 7896071249239915102252) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345474257) (lf 891797947497889800) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1543675923) (lf 3539285) (lf 15973810286) (lf 1543675923)) (node (lf 134702591025317) (lf 10201464856) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929432590) (lf 9298077843139431333934) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108541542600) (lf 972867689868099620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7895918115861830975622) (lf 1134990677303123992) (lf 1153052359644790852) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 7527172388865490616350) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587207) (lf 918834384776822838) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679253) (lf 138004548878444) (lf 7852679253) (lf 7852679253))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 954868679756480552) (lf 1581121) (lf 1581121)) (node (lf 761939) (lf 9298113886230101524552) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 9076473701182937939980) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 101164599672846) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 138551552344142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 7516831784) (lf 1728707) (lf 1728707)) (node (lf 2056395) (lf 117661435084876) (lf 2056395) (lf 2056395))) (node (node (lf 5033271307) (lf 3359035) (lf 107763280150566) (lf 5033271307)) (node (lf 11745419407) (lf 7822203197156533583896) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906121) (lf 9298113870836938735660) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892515) (lf 138004279689228) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 3162467) (lf 8707745998485074772004) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 774706002561171486) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159329734856) (lf 1135002771931398190) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104127639757) (lf 140748629696550) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 84122774184073) (lf 954870334929666092) (lf 8781713142954398154832) (lf 84122774184073)) (node (lf 1548467) (lf 954849989938020382) (lf 1548467) (lf 1548467)) (node (lf 135804116164759) (lf 900825483825446976) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023543) (lf 7231790284410349322248) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 101165002326036) (lf 13221568645)) (node (lf 1333096278779002888) (lf 14362894422) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 125907840311429) (lf 6715398563727063498796) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832804045) (lf 1135030259721961550) (lf 14832804045) (lf 14832804045))) (node (node (lf 11610988677) (lf 3342661) (lf 114362363281476) (lf 11610988677)) (node (lf 16308936883) (lf 9298023787849274884120) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162629) (lf 7084369475098456277038) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241477) (lf 140754333909014) (lf 15638241477) (lf 15638241477))) (node (node (lf 17044108140551) (lf 3252619) (lf 1108013062823002150) (lf 17044108140551)) (node (lf 105015642742935) (lf 9297942726354516951070) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 7896107282434980642868) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856897103) (lf 1130534361507938372) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1302683) (lf 963869282075697204) (lf 140753864818804) (lf 1302683)) (node (lf 4362575917) (lf 963864884028997672) (lf 4362575917) (lf 4362575917)) (node (lf 5973401673) (lf 1008911876090347584) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 17180983304) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 1044943975133790228) (lf 2617434119)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 963880284776317062) (lf 7084369473998944649260) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 53332555800657) (lf 14362214486) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 10671480967) (lf 3359055) (lf 118761215164496) (lf 10671480967)) (node (lf 93091568025198314593337364) (lf 1134990677303214104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 105564793733166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577798375) (lf 15838961772) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 3383707) (lf 1044943978355015748) (lf 118208171548823)) (node (lf 31339772715033) (lf 819742001116659742) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704738771093) (lf 12080513076) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 1130522267685158992) (lf 7986913395) (lf 7986913395))) (node (node (lf 855771350710796430) (lf 13087801408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 1008905279020367912) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509721) (lf 1135012667536048192) (lf 123709622509721) (lf 123709622509721)) (node (lf 14020088513050675216444) (lf 8781587002582412951560) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9740061028098481635332) (lf 3522861) (lf 9076770944255903072278) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 10200875032) (lf 15906218125) (lf 15906218125)) (node (lf 12101460473106039095304) (lf 105564659515436) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1153045214564942032) (lf 1130522262853320712) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10134659219) (lf 3473751) (lf 130857722298476) (lf 10134659219)) (node (lf 134702859460757) (lf 864777994169024542) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 1008901980485697582) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 1107975676541976612) (lf 7449976939) (lf 7449976939))) (node (node (lf 7896026205551422750854) (lf 13087473688) (lf 9076734941847163109446) (lf 7896026205551422750854)) (node (lf 106115288703129) (lf 9298059819944828796958) (lf 106115288703129) (lf 106115288703129)) (node (lf 65426781003847) (lf 954863182198456374) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852564533) (lf 138005219967094) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528357437477) (lf 963882476215304259) (lf 55528357437477) (lf 55528357437477)) (node (lf 175926223028284) (lf 1135012667535654952) (lf 175926223028284) (lf 175926223028284)) (node (lf 778315) (lf 9298122893429356281928) (lf 778315) (lf 778315)) (node (lf 141304157438144) (lf 108861046964236) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 135249326424076) (lf 548883)) (node (lf 125906229502117) (lf 1135019269370642508) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559293) (lf 963880277192015912) (lf 17248559293) (lf 17248559293)) (node (lf 1810643) (lf 13422690376) (lf 1810643) (lf 1810643))) (node (node (lf 9740205152083657170948) (lf 3522863) (lf 101166076067876) (lf 9740205152083657170948)) (node (lf 61027123585063) (lf 774702704026288152) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035271) (lf 8265060173910305767468) (lf 128107132035271) (lf 128107132035271)) (node (lf 843843) (lf 1130534357481406472) (lf 843843) (lf 843843))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 17181818990) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 963857187447570462) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 8265096203806836424750) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224444023324234301610) (lf 1130512369261789222) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 31337759301641) (lf 10603487262) (lf 1071984267951456326) (lf 31337759301641)) (node (lf 516157) (lf 918821192918990878) (lf 516157) (lf 516157)) (node (lf 103367511432038939215151126) (lf 7896161326730020814902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 1130537662727225452) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 135249460641806) (lf 1409359877)) (node (lf 819750800901554310) (lf 963886874261880899) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926090784102505085681668) (lf 1135023662652096552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8389402717) (lf 13691125836) (lf 8389402717) (lf 8389402717))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 135251071254566) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 95667712540696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443769480) (lf 117659287601196) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990819) (lf 138004279705614) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 3309933) (lf 1044953871812329508) (lf 117110136316053)) (node (lf 101717107957911) (lf 9297933719155262193694) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 100067638165556) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 127555698122808) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 119309428007063) (lf 11543085091) (lf 1099005866923688024) (lf 119309428007063)) (node (lf 1564843) (lf 9298122870339612098590) (lf 1564843) (lf 1564843)) (node (lf 9076770979996205891734) (lf 9298059838636526469184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 82472499068936) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221666949) (lf 3424537) (lf 15570468884) (lf 13221666949)) (node (lf 11745468587) (lf 15033983072) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7895990184446622285868) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6510338135) (lf 963886876006727764) (lf 6510338135) (lf 6510338135))) (node (node (lf 1171471) (lf 3342663) (lf 134153572876356) (lf 1171471)) (node (lf 1482805) (lf 9298059816646293913624) (lf 1482805) (lf 1482805)) (node (lf 100344237589254090412032012) (lf 8264961095818015064110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547845) (lf 13154345028) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650327059) (lf 3506553) (lf 1044943977549709368) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 810734799580200990) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632852) (lf 918833287546896436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1130517868967493702) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 156136825651220) (lf 100060793061411) (lf 156136825651220) (lf 156136825651220)) (node (lf 8389107765) (lf 864786790262095912) (lf 8389107765) (lf 8389107765)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693418338862694456) (lf 1044926382142177288) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 108861718052886) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 86871619387416) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 44535120453701) (lf 819749697698054188) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457315920) (lf 16912449648) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1171593) (lf 3178833) (lf 135253889826896) (lf 1171593)) (node (lf 99517816152213) (lf 8265105198911463276568) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523106831) (lf 900815590502498350) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911015) (lf 16509788278) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 918841536568459288) (lf 8707836088069808390212) (lf 118208171532435)) (node (lf 4362543157) (lf 864777995108745246) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 7822284278442500816950) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662547) (lf 1130538760359821392) (lf 16443662547) (lf 16443662547))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 12953575607) (lf 100060793061416) (lf 12953575607) (lf 12953575607)) (node (lf 123709622395033) (lf 9298077857433082495048) (lf 123709622395033) (lf 123709622395033)) (node (lf 141304224653533) (lf 1108013060809736200) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 8707601870102859120652) (lf 1204357)) (node (lf 1026919682161262724) (lf 116561319460942) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 565315) (lf 13422362664) (lf 565315) (lf 565315)) (node (lf 1827027) (lf 1135019264605536332) (lf 1827027) (lf 1827027))) (node (node (lf 10268778629) (lf 3522869) (lf 118758262374436) (lf 10268778629)) (node (lf 11142328842320922066958) (lf 774702706307989528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119311039013061) (lf 963864884029276204) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349))) (node (node (lf 5704425491) (lf 3375457) (lf 1044926384021225508) (lf 5704425491)) (node (lf 31339772796967) (lf 10603528222) (lf 31339772796967) (lf 31339772796967)) (node (lf 12396644407632502292552) (lf 8265105211006091182126) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 68726792478765) (lf 127554490163238) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48929945329673) (lf 112163272884264) (lf 9076870049835984470086) (lf 48929945329673)) (node (lf 516147) (lf 963857187447881758) (lf 516147) (lf 516147)) (node (lf 119311441748119) (lf 9298122883533751631926) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 140754334629998) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483134469) (lf 3162383) (lf 7969876223440722624526) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 116561319690324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 14362001448) (lf 117111747322053) (lf 117111747322053)) (node (lf 761941) (lf 116555749425230) (lf 761941) (lf 761941))) (node (node (lf 3020005381) (lf 3522881) (lf 114361557975096) (lf 3020005381)) (node (lf 12886327468) (lf 98966247473176) (lf 12886327468) (lf 12886327468)) (node (lf 7181295691) (lf 1135001672419770412) (lf 7181295691) (lf 7181295691)) (node (lf 7315693637) (lf 138004279754772) (lf 7315693637) (lf 7315693637))) (node (node (lf 954862087250813074) (lf 3441009) (lf 1044936279760240678) (lf 954862087250813074)) (node (lf 135802505339063) (lf 7379481342685233922078) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430134419) (lf 7822284277342989189172) (lf 14430134419) (lf 14430134419)) (node (lf 1067481769849749676) (lf 1130537659237564472) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 119309428007049) (lf 95665028186147) (lf 1071986469256413292) (lf 119309428007049)) (node (lf 1466523) (lf 123155906297886) (lf 1466523) (lf 1466523)) (node (lf 53332287348821) (lf 7896125303430559924288) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805928259798) (lf 101164197019656) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1006706695) (lf 3473693) (lf 17181081620) (lf 1006706695)) (node (lf 15772016811) (lf 16913031292) (lf 15772016811) (lf 15772016811)) (node (lf 47834057990151) (lf 95669054717996) (lf 47834057990151) (lf 47834057990151)) (node (lf 6376054815) (lf 123159530176596) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603750407) (lf 3457353) (lf 118760544075846) (lf 25840603750407)) (node (lf 33538930286629) (lf 918817894384107544) (lf 33538930286629) (lf 33538930286629)) (node (lf 112713566560397) (lf 7379562416274619760686) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986864231) (lf 13959913552) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832447049751) (lf 3375485) (lf 1153040264211398712) (lf 47832447049751)) (node (lf 35737953558581) (lf 9297969747952281223198) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771155) (lf 98963563331636) (lf 134704738771155) (lf 134704738771155)) (node (lf 131407344877742) (lf 1130533262130511942) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1288063580368977934) (lf 900825483422728227) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953559221) (lf 963865983540641832) (lf 12953559221) (lf 12953559221)) (node (lf 6510288969) (lf 8265105220901695832128) (lf 6510288969) (lf 6510288969)) (node (lf 1007731) (lf 1044936277746974728) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 130851950936086) (lf 13355835527)) (node (lf 130303739125925) (lf 864774695634141208) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453641) (lf 7527136367765052981292) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345490641) (lf 738675560167014408) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1712265) (lf 3391829) (lf 134154915053656) (lf 1712265)) (node (lf 103916265447573) (lf 1008889886931681304) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 7822338317239982850094) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9076870068535266164902) (lf 2097403) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 118209782210711) (lf 963853888912908312) (lf 1108013064836268100) (lf 118209782210711)) (node (lf 35737953443865) (lf 864777997390446622) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 105565330604086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1130537661385048152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 109964249923656) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 900825483422728232) (lf 12819292319) (lf 12819292319)) (node (lf 1008925627905540248) (lf 13422411848) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 9445872513900345131196) (lf 1044913188270882828) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1062977064804384780) (lf 1335431)) (node (lf 25841275035655) (lf 123151745400867) (lf 25841275035655) (lf 25841275035655)) (node (lf 1614019) (lf 13690830888) (lf 1614019) (lf 1614019)) (node (lf 1728715) (lf 9298113888429124780108) (lf 1728715) (lf 1728715))) (node (node (lf 900803497552822404) (lf 3473719) (lf 135250937036836) (lf 900803497552822404)) (node (lf 11745452175) (lf 7379481339386699038744) (lf 11745452175) (lf 11745452175)) (node (lf 128106595131529) (lf 11543363628) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925351) (lf 1130511268005314572) (lf 1925351) (lf 1925351))) (node (node (lf 5704425477) (lf 3490145) (lf 1044936279626022948) (lf 5704425477)) (node (lf 65424767508503) (lf 7084324430306089467934) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 1008901981559586862) (lf 14027432137) (lf 14027432137)) (node (lf 62129722466349) (lf 1130537658029604902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10330573028832560988180) (lf 864785690750451747) (lf 1071984268622544976) (lf 10330573028832560988180)) (node (lf 1007667) (lf 10603839518) (lf 1007667) (lf 1007667)) (node (lf 119311441649815) (lf 12214730806) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513849524) (lf 140754334695542) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 4630814725) (lf 3522835) (lf 140753058775054) (lf 4630814725)) (node (lf 31338833158153) (lf 117655261069379) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 917544) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 117655261069390) (lf 15101305045) (lf 15101305045))) (node (node (lf 11610988683) (lf 3227973) (lf 135252279214136) (lf 11610988683)) (node (lf 7717969971) (lf 7822284261949826400280) (lf 7717969971) (lf 7717969971)) (node (lf 15772246155) (lf 7527082325669036064814) (lf 15772246155) (lf 15772246155)) (node (lf 6778560549) (lf 140754333892628) (lf 6778560549) (lf 6778560549))) (node (node (lf 1237015) (lf 3539313) (lf 1153022670817132582) (lf 1237015)) (node (lf 100617327796375) (lf 7895990176750040891422) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 105565196386356) (lf 64327135158341) (lf 64327135158341)) (node (lf 1957999) (lf 1130522266879852612) (lf 1957999) (lf 1957999))) (node (node (lf 7969822186296669536392) (lf 900827139937992756) (lf 1108016365787070574) (lf 7969822186296669536392)) (node (lf 2056347) (lf 819749693805658152) (lf 2056347) (lf 2056347)) (node (lf 53332287348809) (lf 112163071557696) (lf 53332287348809) (lf 53332287348809)) (node (lf 1112522164304265398) (lf 15570370568) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1543626759) (lf 3408159) (lf 7674728321559367811092) (lf 1543626759)) (node (lf 24741897609229) (lf 7084261376612771282968) (lf 24741897609229) (lf 24741897609229)) (node (lf 118210990497927) (lf 7822230229749414133804) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 9298167937122211463254) (lf 14967038111) (lf 14967038111))) (node (node (lf 9961593105863866925062) (lf 3457357) (lf 134153707094086) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 963853888912998424) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 8265006131814288850990) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798631) (lf 1900699) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 3473789) (lf 140753059119160) (lf 118207768879251)) (node (lf 35737953558569) (lf 819741998834958366) (lf 35737953558569) (lf 35737953558569)) (node (lf 134705007239381) (lf 8265105214304626065460) (lf 134705007239381) (lf 134705007239381)) (node (lf 1657386792662171728) (lf 1130538759688732742) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10551960982613777367054) (lf 963875879145463872) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980091053) (lf 819754091852234792) (lf 16980091053) (lf 16980091053)) (node (lf 119311441764553) (lf 1008911877164236864) (lf 119311441764553) (lf 119311441764553)) (node (lf 2072701) (lf 1044943974328483848) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3391789) (lf 1044943975268007958) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 963853888912687128) (lf 15906218149) (lf 15906218149)) (node (lf 48933166948361) (lf 8265006130714777223212) (lf 48933166948361) (lf 48933166948361)) (node (lf 141302345441489) (lf 1130512367248523272) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 5570207763) (lf 3359063) (lf 16376463476) (lf 5570207763)) (node (lf 134702591025301) (lf 138548666662936) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644899552838074382) (lf 112161863598126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108541542600) (lf 127554355945508) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7896026205551489900690) (lf 1135014318682636312) (lf 7969930297422576746566) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 900806792127774750) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426915254343) (lf 7896125297933001785398) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679221) (lf 138004683096174) (lf 7852679221) (lf 7852679221))) (node (node (lf 1351717) (lf 112155421147171) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 963875879145439272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 761931) (lf 116561655005256) (lf 761931) (lf 761931)) (node (lf 141304224555201) (lf 90169349013516) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1597587) (lf 3178761) (lf 107761669537806) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 639011) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 639016) (lf 1613893) (lf 1613893)) (node (lf 1663131) (lf 1008918474234003532) (lf 1663131) (lf 1663131))) (node (node (lf 9597722763) (lf 3391803) (lf 108862791794726) (lf 9597722763)) (node (lf 16040452263) (lf 7895990173451506008088) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443769540) (lf 116559775957036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990891) (lf 1130533258238197772) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3195235) (lf 8781532974780047196196) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7822194193255813709854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167571) (lf 11677859886) (lf 5839167571) (lf 5839167571)) (node (lf 139104127639725) (lf 140754334040102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094462613) (lf 1008900880973791267) (lf 1153051260938453072) (lf 101715094462613)) (node (lf 1548459) (lf 9298113863140357341214) (lf 1548459) (lf 1548459)) (node (lf 135804116066455) (lf 7822320312737077985344) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896983) (lf 7305577260705321746440) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10000375941) (lf 3211543) (lf 107762072190996) (lf 10000375941)) (node (lf 1400875) (lf 123156241973344) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 7084333445201925619756) (lf 125908377182341) (lf 125908377182341)) (node (lf 16980353237) (lf 15033172046) (lf 16980353237) (lf 16980353237))) (node (node (lf 13758472325) (lf 3162439) (lf 118760409858116) (lf 13758472325)) (node (lf 12282388627) (lf 105563317338136) (lf 12282388627) (lf 12282388627)) (node (lf 44535388872717) (lf 7379517380278345973806) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241445) (lf 11141341222) (lf 15638241445) (lf 15638241445))) (node (node (lf 30238650343447) (lf 3309943) (lf 140753058971686) (lf 30238650343447)) (node (lf 135801968320663) (lf 95668115193886) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610133) (lf 9298059832039456702516) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856897071) (lf 1130537660042870852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269907) (lf 12080021539) (lf 140753999036534) (lf 1269907)) (node (lf 532541) (lf 1008900880973791272) (lf 532541) (lf 532541)) (node (lf 48934106505241) (lf 105560633098304) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852466233) (lf 1044925282630533128) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 4764917767) (lf 3522847) (lf 1044949472692011028) (lf 4764917767)) (node (lf 11068316684945203691532) (lf 7895918115857467949080) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1035937878814244998) (lf 7527091331768779194412) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 12986944728738600517712) (lf 138552827412566) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745222791) (lf 3408207) (lf 15570960464) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 10201186328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132620) (lf 7527172397661583638574) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257863) (lf 16846258284) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 112163272884259) (lf 8707755023276515573828) (lf 100615582834823)) (node (lf 3825655849) (lf 9297978755151535980574) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206597) (lf 138550545711156) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679251) (lf 138004280246352) (lf 7852679251) (lf 7852679251))) (node (node (lf 999886538786652302) (lf 918844288233209928) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 1135006070465789992) (lf 4362592287) (lf 4362592287)) (node (lf 119311441666201) (lf 12885819456) (lf 119311441666201) (lf 119311441666201)) (node (lf 14020088513050138345532) (lf 1044953869933281288) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 9740205143286557491204) (lf 3359023) (lf 1062977065475473430) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 6420241640352802766872) (lf 130304812884133) (lf 130304812884133)) (node (lf 12101460473106039078920) (lf 7896107278036934131756) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1153045214564909264) (lf 127553751810056) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 12013707411) (lf 3490135) (lf 135255768875116) (lf 12013707411)) (node (lf 134702322458773) (lf 900806791724859422) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434573) (lf 95665028448302) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040960235) (lf 140748495478820) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253401) (lf 900806791725080606) (lf 1044953874094030918) (lf 1253401)) (node (lf 105565532897460) (lf 109961766567966) (lf 105565532897460) (lf 105565532897460)) (node (lf 65426781003799) (lf 963870381587415094) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852433461) (lf 17181769883) (lf 7852433461) (lf 7852433461))) (node (node (lf 88255274378863047984037892) (lf 963882483530252364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028280) (lf 12885426216) (lf 175926223028280) (lf 175926223028280)) (node (lf 680011) (lf 117661166649416) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 114358605185036) (lf 141304157438144) (lf 141304157438144)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 17181016076) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 13690830915) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17248559289) (lf 1008916274136809512) (lf 17248559289) (lf 17248559289)) (node (lf 1810635) (lf 138551887888456) (lf 1810635) (lf 1810635))) (node (node (lf 10268778631) (lf 3391797) (lf 107763145932836) (lf 10268778631)) (node (lf 61026049777679) (lf 7822194189957278826520) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 9298077842039919706156) (lf 128107668906183) (lf 128107668906183)) (node (lf 942147) (lf 1098963530357309448) (lf 942147) (lf 942147))) (node (node (lf 1220629) (lf 3490139) (lf 135256305746036) (lf 1220629)) (node (lf 9002857884217955877012) (lf 1008893184392364062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 62127843418185) (lf 954858786031042606) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 1130517866820010022) (lf 1941613) (lf 1941613))) (node (node (lf 48929945346057) (lf 10603749406) (lf 1108013064970485830) (lf 48929945346057)) (node (lf 499763) (lf 9298077834343338311710) (lf 499763) (lf 499763)) (node (lf 103367511405016791359471638) (lf 8265096208204882935862) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 17181032462) (lf 2483101701)) (node (lf 1035927981531652258) (lf 963886881576763476) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 14227767336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794717) (lf 138552156323916) (lf 794717) (lf 794717))) (node (node (lf 1155085) (lf 3440961) (lf 17181229094) (lf 1155085)) (node (lf 1433773) (lf 7084360455804573614104) (lf 1433773) (lf 1433773)) (node (lf 8560262142083443753096) (lf 1008900882047959084) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8929278100447367282850) (lf 140754333843470) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283269) (lf 3285391) (lf 1071984265669754916) (lf 117110136283269)) (node (lf 135802102669491) (lf 94568603549726) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 7379562419573154644020) (lf 16309199059) (lf 16309199059)) (node (lf 139104127393965) (lf 138004280049720) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094446217) (lf 11543273516) (lf 1108013066178445400) (lf 101715094446217)) (node (lf 1564827) (lf 117658348077086) (lf 1564827) (lf 1564827)) (node (lf 9076798002144061472918) (lf 109964048269376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13798700558169410289718) (lf 1153003977105915912) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 129752305074196) (lf 13221798021)) (node (lf 11611234443) (lf 917539) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 8264925065921484406828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510338127) (lf 9298122900026426048596) (lf 6510338127) (lf 6510338127))) (node (node (lf 25840603750411) (lf 3375433) (lf 135253084520516) (lf 25840603750411)) (node (lf 31339638579237) (lf 109961363914776) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939109294114947084) (lf 819750797209681966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16443547813) (lf 16845930564) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836371475) (lf 3539321) (lf 9076734934150581715000) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 7822230222052832739358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726246480931749908) (lf 112162266251316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131407344877742) (lf 1130522267014070342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 156136825651212) (lf 963870381587324982) (lf 156136825651212) (lf 156136825651212)) (node (lf 499757) (lf 900815587817930792) (lf 499757) (lf 499757)) (node (lf 5973385289) (lf 954868681635692608) (lf 5973385289) (lf 5973385289)) (node (lf 206716105588792) (lf 1153012773199069192) (lf 206716105588792) (lf 206716105588792)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 114359276273686) (lf 13355786375)) (node (lf 11611234469) (lf 783709901133512728) (lf 11611234469) (lf 11611234469)) (node (lf 48933166964805) (lf 9297978762848117375020) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401323098192) (lf 1130480481410842632) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1712271) (lf 3211601) (lf 17181573200) (lf 1712271)) (node (lf 134702322573477) (lf 963853890657894424) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028331806735) (lf 9298059828740921819182) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577781959) (lf 16846340214) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782145171) (lf 107212584894488) (lf 1062977068562481220) (lf 118209782145171)) (node (lf 31339638497305) (lf 7822284265248361283614) (lf 31339638497305) (lf 31339638497305)) (node (lf 8117540287063797563540) (lf 8265006136212335362102) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662515) (lf 138004280311896) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 963880277192015939) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 1008906378532012072) (lf 12953575599) (lf 12953575599)) (node (lf 1008925627905638600) (lf 112163608428616) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141304224653501) (lf 140753058725896) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 8781388846397831544844) (lf 1597573)) (node (lf 8412526040113556504708) (lf 117653516173347) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581699) (lf 954875276826345512) (lf 581699) (lf 581699)) (node (lf 1827019) (lf 13690847308) (lf 1827019) (lf 1827019))) (node (node (lf 13490004101) (lf 3359031) (lf 15570599972) (lf 13490004101)) (node (lf 11142328850567594852366) (lf 9297933715856727310360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035269) (lf 1008900880974069804) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990885) (lf 140747891343368) (lf 1990885) (lf 1990885))) (node (node (lf 3556974613) (lf 3408225) (lf 8781397866791225835556) (lf 3556974613)) (node (lf 34638441930791) (lf 6420241643651337650206) (lf 34638441930791) (lf 34638441930791)) (node (lf 12396716465226540220488) (lf 963865985285799982) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722662957) (lf 138004279902246) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 48932092846101) (lf 1335336) (lf 1153052359779008582) (lf 48932092846101)) (node (lf 516139) (lf 1008893184392675358) (lf 516139) (lf 516139)) (node (lf 122610110881991) (lf 117659958689846) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705544077493) (lf 1130538762775740532) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 4630618117) (lf 3244303) (lf 1044942875219492878) (lf 4630618117)) (node (lf 31338833174565) (lf 14227767331) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 1135030259721961512) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369933) (lf 1135023662652096590) (lf 8389369933) (lf 8389369933))) (node (node (lf 5167489029) (lf 3547567) (lf 118759604551736) (lf 5167489029)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 5302214667) (lf 11543642156) (lf 5302214667) (lf 5302214667)) (node (lf 7315693605) (lf 1130534358286712852) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 8707691956389057855526) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 7527055295275178770462) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309182611) (lf 8265006135112823734324) (lf 16309182611) (lf 16309182611)) (node (lf 1135037413930401964) (lf 140754334187576) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 828746454143238280) (lf 11677319203) (lf 1099008067020685420) (lf 828746454143238280)) (node (lf 2056371) (lf 1134993975838375966) (lf 2056371) (lf 2056371)) (node (lf 48934106603593) (lf 8265060184905422045248) (lf 48934106603593) (lf 48934106603593)) (node (lf 135805928259766) (lf 108860778528776) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 1044936278552281108) (lf 1543577607)) (node (lf 15771984011) (lf 711652306692849688) (lf 15771984011) (lf 15771984011)) (node (lf 98530627489893313900199942) (lf 7084360466799689891884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6375989279) (lf 1135023662652325972) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789794823) (lf 3490121) (lf 15570878534) (lf 43432789794823)) (node (lf 31339638464533) (lf 9298077831044803428376) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 7527136368864564609070) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 16846028880) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 3391869) (lf 1071984267011932216) (lf 84023517546404981246148614)) (node (lf 31339772813353) (lf 98966650126366) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307530389) (lf 12080234548) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946257) (lf 1130534361642156102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1288081172555022350) (lf 900827140743299136) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 16980123837) (lf 1008901980485435432) (lf 16980123837) (lf 16980123837)) (node (lf 6510288921) (lf 963875880890449984) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 1153022668803866632) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 135249997512726) (lf 11208417415)) (node (lf 130303739125901) (lf 900803493189976088) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 864785691690139692) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890961617) (lf 747682759421771784) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 114358739894408) (lf 3424597) (lf 135254426697816) (lf 114358739894408)) (node (lf 134702859493557) (lf 123155503644696) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364581849158054887438) (lf 7896125293534955274286) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 128108541542600) (lf 747687708499165220) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118209782145159) (lf 1008913529116033048) (lf 140753059217476) (lf 118209782145159)) (node (lf 4362543145) (lf 9298023791147809767454) (lf 4362543145) (lf 4362543145)) (node (lf 9003002018649834291348) (lf 8265042165009354391606) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007157) (lf 1130538760896692312) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 918839882200645672) (lf 12819226783) (lf 12819226783)) (node (lf 1008925627771322520) (lf 8265096218100487585864) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513900345000124) (lf 8707502790911056789516) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1153051256375050252) (lf 1597575)) (node (lf 56628003282983) (lf 123158389325902) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630403) (lf 116553870327848) (lf 1630403) (lf 1630403)) (node (lf 2056403) (lf 116561923440716) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3506487) (lf 17181212708) (lf 1138699)) (node (lf 16040452267) (lf 7527055291976643887128) (lf 16040452267) (lf 16040452267)) (node (lf 128107668971721) (lf 7896161321232462676012) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990887) (lf 1130512367516958732) (lf 1990887) (lf 1990887))) (node (node (lf 5704687637) (lf 3514795) (lf 1153022670682914852) (lf 5704687637)) (node (lf 65424633258007) (lf 7379472335485979164702) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206733) (lf 9298167915131978907694) (lf 15101206733) (lf 15101206733)) (node (lf 68726792233005) (lf 1107976778201088038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10330573028832560988168) (lf 900827139401121836) (lf 1099005866386817104) (lf 10330573028832560988168)) (node (lf 11585104751533025017898) (lf 7896161313535881281566) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 135804250415255) (lf 138550679928886) (lf 135804250415255) (lf 135804250415255)) (node (lf 1103514964915290292) (lf 1044912088490803208) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 82473304375316) (lf 10000343173)) (node (lf 1333096278779019300) (lf 1135024766928781398) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 125908377247941) (lf 16912449576) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 14362001486) (lf 15101305037) (lf 15101305037))) (node (node (lf 13758472331) (lf 3260741) (lf 17181376568) (lf 13758472331)) (node (lf 12282405043) (lf 8265006119719660945432) (lf 12282405043) (lf 12282405043)) (node (lf 1053954476615417994) (lf 8264952088618760306734) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709733) (lf 10403102742) (lf 15906709733) (lf 15906709733))) (node (node (lf 17044108140563) (lf 3391859) (lf 9076689888258703278118) (lf 17044108140563)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 46734814781461) (lf 7527172400960118521908) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856929871) (lf 138004280148036) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972878684850667656) (lf 918833285130780707) (lf 140753462165614) (lf 972878684850667656)) (node (lf 9224227824150015983770) (lf 864785690750451752) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288983) (lf 954868679756595264) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 130851011411976) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 1044942875622146068) (lf 2617368583)) (node (lf 59926403964941) (lf 7379409281792660979736) (lf 59926403964941) (lf 59926403964941)) (node (lf 127007083520135) (lf 7896017206044386557996) (lf 127007083520135) (lf 127007083520135)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297))) (node (node (lf 10671480971) (lf 3490125) (lf 135253218738246) (lf 10671480971)) (node (lf 93089501971846011145191444) (lf 1008889885857792024) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8707854109071898132676) (lf 864786793483468846) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 6912794663) (lf 1900667) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 3506557) (lf 9076870042139403075640) (lf 87421443301511)) (node (lf 35737953558553) (lf 7896026205547059920926) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 117659824472116) (lf 134704738771141) (lf 134704738771141)) (node (lf 202317723713616) (lf 140750776918086) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 105014031999119) (lf 12885426211) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 864790088797028392) (lf 1564735) (lf 1564735)) (node (lf 119311441764505) (lf 9298167925027583557696) (lf 119311441764505) (lf 119311441764505)) (node (lf 14020088513050675347548) (lf 8707754990291166740488) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3457325) (lf 7969930271034297679894) (lf 1122313)) (node (lf 12684992653) (lf 1008889885857480728) (lf 12684992653) (lf 12684992653)) (node (lf 48933703852041) (lf 864785693971841068) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013431976714764496) (lf 936833943771676680) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5570224147) (lf 3408215) (lf 16510681206) (lf 5570224147)) (node (lf 103915996881045) (lf 783713199668396062) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 954858784151945262) (lf 1712209) (lf 1712209)) (node (lf 15638249672) (lf 1098968479434702884) (lf 15638249672) (lf 15638249672))) (node (node (lf 7896026202252887867526) (lf 10200834072) (lf 1044949476047454278) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 8265042151815214858270) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106488855) (lf 9298077847537477845046) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 138005085749364) (lf 8389566549) (lf 8389566549))) (node (node (lf 29140078370853) (lf 112163272900684) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 1008911876090232872) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1007709) (lf 8265105225299742343240) (lf 1007709) (lf 1007709)) (node (lf 17249042656) (lf 101164465455116) (lf 17249042656) (lf 17249042656))))) (node (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 108861181181966) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1335374) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 963886874261880872) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956932425629850) (lf 9298167931624653324364) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476770955) (lf 3506491) (lf 114360350015526) (lf 11476770955)) (node (lf 12819226767) (lf 8264925054926368129048) (lf 12819226767) (lf 12819226767)) (node (lf 7969930299079227113608) (lf 8265105209906579554348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925315) (lf 140754333827084) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283283) (lf 3309923) (lf 9002893903664964468772) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 7895981169550786134046) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 7718215763) (lf 138550143057966) (lf 7718215763) (lf 7718215763)) (node (lf 130307900154029) (lf 1130512370469748792) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119307280507029) (lf 107213927350316) (lf 1153052360450097232) (lf 119307280507029)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571270) (lf 7896107289032050409536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 7674512142180183867400) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074117765) (lf 3277079) (lf 108861583835156) (lf 11074117765)) (node (lf 3154485291) (lf 123158389456992) (lf 3154485291) (lf 3154485291)) (node (lf 8412670172896167502018) (lf 7379481350381815316524) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353229) (lf 138546787516494) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758734477) (lf 3211591) (lf 15570862148) (lf 13758734477)) (node (lf 16308953267) (lf 900803493592891416) (lf 16308953267) (lf 16308953267)) (node (lf 59928820162573) (lf 7527091332868290822190) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443613413) (lf 11141079078) (lf 16443613413) (lf 16443613413))) (node (node (lf 47830836387863) (lf 3408249) (lf 9076870032243798425638) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 7084360459103108497438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 109963242962996) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856700463) (lf 1130538759554515012) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269899) (lf 12080144436) (lf 1153052362329145452) (lf 1269899)) (node (lf 8389140541) (lf 94565516541992) (lf 8389140541) (lf 8389140541)) (node (lf 5973401625) (lf 1135012667535769664) (lf 5973401625) (lf 5973401625)) (node (lf 206716105818200) (lf 1153011673687425032) (lf 206716105818200) (lf 206716105818200)))) (node (node (node (lf 4765048839) (lf 3178789) (lf 1153040261795479572) (lf 4765048839)) (node (lf 11068532865973856059428) (lf 8264852997332330070040) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 819749695416352812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 12986944728738600517712) (lf 1135030259722092640) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 11745353871) (lf 3457359) (lf 129756331606096) (lf 11745353871)) (node (lf 101716973740197) (lf 7896161310237346398232) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 900815588220796974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257831) (lf 15973179502) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 116561319460899) (lf 9076689904751377694788) (lf 118207768879239)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 121510330671253) (lf 7379562420672666271798) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 1130533262801600592) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459926) (lf 109956397858851) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 12080021544) (lf 4228309039) (lf 4228309039)) (node (lf 123709622493385) (lf 138551351017536) (lf 123709622493385) (lf 123709622493385)) (node (lf 114852565098911132447113276) (lf 8707836055084459556872) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9740205152082650513412) (lf 3408175) (lf 1108013061749260310) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 7084324427007554584600) (lf 130303739076749) (lf 130303739076749)) (node (lf 119310502125765) (lf 900814490990870572) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153045214430691536) (lf 138004279656456) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 14161191059) (lf 3539287) (lf 17181802604) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 918821190502776862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 1135002771931119662) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 140754334023716) (lf 15906726091) (lf 15906726091))) (node (node (lf 13745439023113) (lf 900827138461597726) (lf 8707836089169320017990) (lf 13745439023113)) (node (lf 101717040857240) (lf 918821190637289502) (lf 101717040857240) (lf 101717040857240)) (node (lf 65426780905495) (lf 100063074959414) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 17181769851) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88255274414891845003001860) (lf 1008918477656555596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 175926223011896) (lf 918844280247222312) (lf 175926223011896) (lf 175926223011896)) (node (lf 1007691) (lf 9298167929425630068808) (lf 1007691) (lf 1007691)) (node (lf 17248813248) (lf 15570403340) (lf 17248813248) (lf 17248813248)))))))
set_option maxRecDepth 524288 in
private def p36297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16442c6861ea67b1cac99dc69d0f21169e20686b10a7210a22d2c5a50c1a169a928c07324a14ce62eb85250b454cde3628557259d246e20a891aa66b1b4c2bf84529043242c41043478346018c04a4345868a0e8c1a353338f220aec399486d90da20be49d882ea663165422f532f801a00240b8532d801205ca493c1e70466086c97080808d4b1a9434b829b00d608a222cc41708b120fe493883e861301b422e430586120e6c182532b8c6a4ca63288676a45f01cc917532782b619542d153258a261e62991c48f215f1aec377417982f240ec0c690ae82f3062c0c8904282eb05e40098174a6433ed4847823521614c7e0f6803f040d4c761ee8649255d2a9e1b9836f154d4c6e07d81288f3318d43cac5df0ced1cce3cc868f0f291cbe399868d0e5d4c66289863709c14c5e4aa8877926221da98ac7790efa3722989c7f90cf921ee457887aa62308fc147530f8d92083a986c5530c3d07861cf83990ca60782985c6390ff14c261968327076d4c1e1f5833ea60b03ec0b947458d161a343a241fd83ca00b412d81fc8f671f3c3fd47b18f621a5c3d952c9872e4b244a651f7837647dc30f467f882a18d431b84468cfb19fc301867c9127250c44953038f4a2ac2980c6530ced4bfe293876ca5fb0b8409452fb83e2091c00f4e879d0e1edc73c52d780a64b5a97cc6d90e854bde189821ca5eb0a0c3a34015802a1a9a979c6d708a14bc614e86e50e8d11462078450a5df1b8c3a152ed881e017c22952eb85461d2249cc92712714ba615b83b6a2931ee43db9148a5cf011409552e583de1b9435352e3843a4b863a5881ca5bf040c2c68530a5bb01fc430c86125b7252c40f52d9a586239296bc40f08a24b5603f92d3917a252440e52d18a82254c477c94311dd47463e591d0a59f1054249803b08891da635387d10ed2187a966c6d90de14b2e2259176a593256c44d52c78bbe2002962c3db07ed25064a987c3102b20544a0517b8f4a45ea213c40d084d4b0e4a488bca583182c30e84d8a57f07940fe47d98f961f623ebc7cb0fad4af63e583c50fb14aee36c86eea56b1f4495a52b985c60eda95bc26b076d4ad63b2861ea5671e343f752b181f604aa8eec3ed23b94abe9508660a55b18ec21684d8a5570f8409e81d0a5530f8c06881d2a4f30f6c93c52a78f121e0c35352a587921c5c3ee52a38cc64a861fd929f922a245c45541df8376077a94ec6210b82197294dc62f0e22474294cc585252f489c42b52958c16180c0f052938cc214f40e247f18c7e1fc2099c7cf0fde1fc43b186bf0d4d04b6096800d02654a460f680390d8e0bcc106528f808a1102404c81f100f001c404880688c301c4230484592862112230c4170b3a1b9c230528d8d7610fa945c6bd0de54a260f79288a4cb105c9325289865e08aa943c55b0bd14a1624286f68abb15442ae861ea50707bc36f8228a5031ae4378527f857e0eda93ec63b09b949ee15b8340a4f30efc1fd5277803205ca22dc41708b549d620a81ed008e007a939c5250c3d49c62409266a4df1b042698446a4db1b2402384429173242c45c526b9296218222dc5950906116a934c48524cf1b7492d52658b2a120c22f526381fa0eda433c04305fa04ba409c81310cd20ee409883aa4c3007c052c1bf0149497e14c8293076d497620b845aa4b7105c22e5251882e494292cc6490c9e323a924c01902f5214e9248852a4af205c42c52558d861cb2929c6fd0e854946375845ca49f1ba4115422d83de08b2926c0fb02e1492e289867691b7191c31384ed0cc6236c924c95b1219491e08e8123003d491631d8566a487105c2305241a452198a91fc4170dd6118291ec1ef0dd608b291dc6370a26136291cc5250ad920a649d8828a46f1ab43ac523592b6236a41cc9271071248e49d8922911b18dc26c481b90362232919c7cf0fe148c64a588b2a45f1bac115522d921a23d64ad88f491bf21244874817902e237a915c90f10eb254443a5229929e243a47ec91711f9489e40a88f8912f23f448b8896a44b22e44858864a44718fc26f52219112250c425521f8ef20f143ed521d8db61bba90dc6b90f261a5c37752198d161eba37cd0b10f7a43a237bc6f70d161be290bc1f72109485634b869d0e85484e345868d0e85484640c8956a41f1b6437b520da3d61c4c4aa8755125f205c49751eb878e47aa905c94f23ff0f0c8ff52098692481e1d582a4a40b07c40f983b6a4071f3c1ea87270fe547863e591e0a4031edc87451ff8f9618cc3bc87daa3fb0f648f151fb914a21264a88848a3f347941fb51f78206077a8fac8a5110f254444351f38832106c30f51f18b6214742a251ef8a3a16128e7d1cf0eb147b6083876f0ad147ae31987130fb947a615b8245848a0f441db51e78c6607128f2c94f1149478e158831ca3c318cc3ed51df824a06e28eec1bb02b2077a8edc6b90ddd246e362844490bf217c3a5c94910d11d263a486950e9522b640d88ac910b206c4424805900a246c3444881926222028ecc3e70ff121f64ad887ca3af03ec00f51d5837607828e9c5250ad147463aa87dd239f24ac4a7c951129d473645191cb92b6214a42dc91710b547262fa84f0909f0e3c13148199032213a1ffc5030c8e198a1fec3ff070a0ff28e3c627077a07128e2c64907ba0742333c73f0ead199633385f10cc9) (ReplayFast.packedGroup 6 0x4fa645a8683084d4f9e417880aa7cb4cfc22953e38c764f862b393df8c2a13629eec63709b24f6e3078676a77b01948f5538787e60ab29bfc8e9116949860ee860d24c14d2632981dca0c342342bb9060a66b158c48d52fd80ce4972963c067129549860ed81dd07460e94307810524c14ad637b908ea56712cc052520987d64822952c4bd084d1a06213868108a1402688984bd20112b062db85cf15814a6e979859126a14a4e17d8564a43f12f421252158d82110a906d215277947f632991d4a3d70a74372822890db0a1c436821e92b720e400349518dd6117a4a5c6dd08bd25263139292928747cc95a493b8d7e4b1a493c051124d24de3e5929a92631f2c90649218d9e4d2248fc05f26fd1be637c90f489a310542684917881e4cd248ac05f270d242e07e92fc92131f2c95249078f9e4aca3efc7cb0fbd08060f2820083ff07940ff4425881a1092215c40d085524161a691fc843f079c10f421983ce0862229c40f08a5086e0f3821a92071f2c8f548af8f96487a3edc7cb0fb5113e207844e8fbb1f2c3ee40f9915e03e244cc8af11312176457885c90a322bc428489d922e2272406c917101923c648b891491c3245c47848d7922e2382467c91711ad228648b88ce902322844084831914220c2411c8a11045203e485880e9187242c461484192162102415c90b1055235649888d4919b24c44664873926221ca465c943119522264a188888ec325443b0483592a220d2419c951106523464a888d0913f256c44f488f92b6223a474c93b11d1209e4a58826900725244014761926e1d82344c9210d11240648f86888c03242430048eb920a180244fc9010c0122764838600906b240c300452391d6148a1cbc89f072d20ce44e839681f320d407c480d906603e2003c80d000d202e40580069007200c003480f901e001a408c811000d4cf63f086bf26794f6634e872aa7af1b5c02f84e508a14f563718458a71301649c4532b8ba64caa9a8c05f26a11b4e23786d28613105c184530f83da4c3a97fc7d125fd07f635781fca5bf106c96f52f380be4bca3f8c7cf0fe14aa632792a8a51f1054947529587d24a5222dc07108b549be20a926ea51b1054946526580e249923b6c6df251504160de810484a31f443b641f183e20942114c1ef0451089e0f78226896f106425b420f83da083a106c1ed041908260f68208841707b4105422583de0892220c4150881111e20a84468e0b1f4c38247ef8f9e1fba3f6c7cf0fd91fae3e787ea88bf105c22f42c383e60b0a298c41b0a61081e0f6820683bb06ec0ee41e38376078a0edc1bb03b51fce3e787f2a3c30f2c8f04443882a110a21fc415087d0cf6037833ca74f1b9c9d3534f80de4d3a050c1f101414dde0359376a47b01cc91e526d882a49b2901c63f240513462688442a7a7007c34c8228a7a314942cf53cf82a2007a9e6c0d7003d4f2e17483b6a793041c0d953c780ce490a9e1c601072e4f0c48353c58dc6496a9b9c6c126e547a61f591e8a787245c44f412f858a04ba9b2c06526c921c64508870a78312cc26e53bf86460eda9dec6e10f591fa635f87e8a49f00ec2498346867b07bc19e924e917b22f44a4881d00f94d960f79364a777243c476c95111d94ee68fd83f4a763103c9d852b5a56a187c0818530a61b0064098523f80e648fa2afc55f261910a62068428843b079c10e40a18e0202829dbc3d3076d4ed61978380a693079c9c48287269148be0f7922ea76700940c68080a76315dc22953af8b0223e630088f912862412917c32f245d4eb60369242a6cb1ba49b253ab8dfe187a9d4c8b301014e660d39398a66301c499853a7882e01c42ce845ea74b18ec2b453a38dba117620b806708b920b64a4882ca743118c37b539f8132034a9cec01901c14e6e0d49399806e02529cbc5570bd54d3635d934c90d321a44a4881d00f54d362ac934c9137256c44d8396a5c708cc97153958d2a1bc29c9d34101dd4d6636c9358a7231a743d6538f89d24dec9c4538d89361bda9bfc57726fd4e2e35b8082a7131b3c2748450a6ff103c11986d726fe4e1e18893508ec71d8c3d75385882e1b74245845ca70707bc917486d90da03522b7c19b012915ae2b586050add4e0635c92cc888b1054222537f8b22114a9bec45126f7035441788c0a6e71054020937285db0bd42ad879685c30bb417083b6a6f31bec38c53318dba105c2439330a6ef0a6c94153758d321a6c00f45918b22230a9b9c4d50885028614a826b01420942369c0530da51d9e3b383b6a6e31b7437852b784f24ada48ec94b123a1a223f4c7290e5a1fa495b52c78fc24b1c3c8536f8d6e4d82115c1ef04554db636e8481215d4dae2d39369916601f29b3c4910ded4bde35b86f0810b079c02886d525ed020e37e872c8003020c0008084a6cb0cc41155363881a00a421447478db21d1a9a6c41526994d8636d86f0a6774cec394535f8d6e4d4a96dc84910a922ce96d88b2a6bb00a42d3535b83ce1b5418c821ca6b3484c37853578ec61eb29a6c04526994d5635c93538dbe1bc29a8c1e70dae08729a7c6df25114d362488444a5c7079c0c2831125c6020a9a5c6db25014d26461859104351b4e20786d30aea114a9a3c29d25054d161858380a687002400b86c50aae11129a0c27704d20eda99fd231117d1646485886e8b1b)) (q (ReplayFast.packedGroup 6 0x131a7cbc7170c5e12ac7f64f538eee478263fcf53079a145c63f8635120e38947328f971fdf0fa407391fc9f2f039c28b8c7f0c6a3d4c1e689070e5e0aa40758fee98ff145c1548c7f0c72522c7cb80e701d61cbc7f78e649f2f039c94a4c7f8a2e389427b85191f2e145c7a99035291252e431787cb0e5e31fc07594ba98ff319463f8c91194232642d784ab0c961e94225851d275d52ee38b80b1202d52e671f8e031b2632b47278e590956107c2d786290c961e94225851d0b0252ec47b4fef976239046578d1d01a23fbaa44c4f70a32145c7cb8f53206a399472884f70a32145c32886790bb616aca458777291252e2a5dc8d10162131281ac3cd0fde48cc3c2878b0ede1c1c396843f0d2a1ebc81a86510cf216ac2ed94b99c0a39047128e5115e612ac314841f0986234c47781110a9140d622c8e051b2a39047128e511cb6107c3d2844b22bd3d4e7cb8d950a32145c7cb90350c721fd41e787ef24661afc396869d0dfe1a543e787970f5e52a47208e051cb611643d28f52a31b112c8c64f5388963d4ca5c8669230316ec8c054b98cf215362a6861ea06b145c71290351cc952de0a1831ca06b39046578d5b07921c5c31784ab09ee1de481a87dea96b18342b254b38562226aa54c651295152c61e08629016252be08b81c8a95b037c8fe54ab8bc218d433c54a98ba619e2a53d25703a9529636f8226a947221447154a1902a254aa4fc8d510991176373845ca93b233c4ab549b8d8e0822a4cc953102a1f22a4bc4b70c3d525620e84c290872124421548f808a4852a46c043040d522e28b8e24a9131c5c657503592aa23547f6c0b1098d3e5e1f285170a32039c07682ab01d647f47f68b7916121bdc5918b85016252245c28b231f2e01e45309485079e40d2a44cb8516461fd481ac72f29122eba7f6c0eb05520aac07385170a3240d43fa86f70e5e5234a458fed195e02c4712503581d60aa415580e70a2e524ca479034a927146437b54918d7a0822a47d49101a23244a478e0aa92333c4624948f81623ffaa45c0d119e23124a458d1aa91b1cbc6488e0b1c7e522e05894898e2e40527f7c0b10e2e3fbaa43c07124b952161f283790811520e028846f0dae02049698452a903066c982547f8d7a51f601c820aa58f122c96354178316505ca3dc861000151e601a9445244a169a8ebc06923ad51de36b821aa76f1e5c3c882b7276d51d607e82c290cf156c433539d80d24e740bd487f906621fc147547380da4f12a38c029032251be9d485a6a7ef14fc9fb546d8d3a1e5a97ad2f5043551ae012847523d151a636480470415519e01f820a8b1f1b242c754658d7a4b32a31c86103fd512e021944a825f1ad409754618caa475288ec6c9008e447256ccad909f62bb2a2fc8f70b0151760208440a8b71b240238446a8b31a743468796a8af008c03f545580860bf4a08545385e608322c7c0470889162e2c7858b0c3d51460c88000a89f156494744d18d76123c268544d808e447a99ac0452669134602084d0a8471aeca11544b8d7a5126178820ca88b0b44a2254478d6a109aa15c6dd28554b86368802325c1511635981fea54b1ad495254438d7a1bc2a17c6cf004650baa20c4b10e0950fe15b8342a87b22ec411807ea877008c03d54398da2086aa1bc34506222f8aa1ac6dd0902476aa19c6d100a24b86143807f25c2086aa18c6cf285f138c96b542d892e1bdaa15c485061150a636e84870de9509e36e86f2a84b01bc88f54238902110aa10c6eb0451507e13383b6a83b008ca0d44518d9e014c01184e3117a1142a0dc04d117a4e22a0cc803104a02caa0bc033059e07faa0ac05b06220872a09c8ef11d55046363820ca81f0adc1f58342a81b180c2d1540b817e136aa04c12523a54f360aa8104a763018c0d08094a70b00e4032911ea6cb1af410553458c1a19da90fc8bb102607fa8f4c53b0851448635a92bf244a10a288fc6df0d7a44761158229041a47a4105511b8d920832889c2730415424e01c820690db139c368886c89c3019c9c2412f806a10a40ff8533025d136e26d860709c14236019940891cf03ec9e6930491cb01749d8426f84de1c04805450f805e12f428746818cc220d4487450f8a1e239c472923125861a02844c2b705fd421e3748228a0330afc97f5011849a1a9a460c8c1256a40649b29095211e126c84687b72021406646092b5210a423c24d908d0f7a40469aa9092a01f158c223500d8d2a1ca2805c09f03e140262e785b715cd3fd636c92f69183406484192b5211e126c846940b256a118c845908927ae22fc918908f092a03a446085c3210e3fd4017921e91834f5c4628871118220bc36b84e500ae4b6425c9009201612f425d900d0d6e4b34378900f0d2a0a1c396821f05564d12805c0572016026425f80d522360a1c35b92cd223940268899009097a12ec8085113a2261ef43dd911f26964482808d00d0f761adc9b09010a1134ad4847848b21114dfe9bf850ea817024c95a52d9a5e64b6428654098a761092a03c6390fd5501642491c6a8070c940bb540185ea15929ffc89f108d4ff63719242a7f718dc26b53f9823e04129fbc6b108514fd61cc8348a7cf4f9c06a53f380761aec22153f18c1e19ea9f7c065012941861f481da99f341848444cc199f2053466053ed8db64d5a9f5c2bd0209) (q (ReplayFast.packedGroup 6 0x8c478987b71e2d39de77b8ef89ce73c241188ef29cdf1adc13a95b51d1e00fc97b86950e5a4b0428a86f69cd31adc9a995951ce639a47378e711cf21adc30983a7075a18649b085a306923a2c18c85791b1d39ceaca8e771ce639b473ec0432b6939ce73886b7037a184c30c81bb26c206747399401001205cc9b8859e9ce7565435b8e729cef565473886b71cfa39ce9b08e8b1d0e565435b93611d1639e43098619286a1bdc7fa8e730b3e123c74185751cee138c71b4e8f808e56d273ece710c1618642b38e7d2b2a1adc37886970f221f847474e7dab2a39c435b93611d0e3a2a738d5950c3a182c7808f1b1ce21b0cada8275007e011c26c93951cfa56947774e7d9de239f2777cf011ce256d401f959501dd39c6aca8f1b1cda39c49af8f249ce3565478d8e6d26be5702736ceef1cda39bc1178e709e374dd400495b51e025654ae3827b055656dc35b93610dee1bc436f8f1b074e0eb43ff80ef0bca01a4acc55b7ab8e09ec9ba80092b6a3c04aca95b71de9571e76a95c726ea0024ada8f012b2a18741d883a70c161adc7fa86f70de2124436f84d901c60a9415684071e373a3c77ecefd04623c6aae3d375001256d47809595037e030cadb8ef52b8b1adc9ca55b780d603ba9cad3952b6d4dd6ae38f012b2a06fc0dd8ed50dee1bc4248869526ea571439682a704f6572607080eeab8f1adc76a4ef59dea39f2ae2c61d0c1602f426c55c3807a03ba786c7ff0fdd3c06a168ed49de3570c7924eef9de208d41198eee9de33c041188ef09deb3c341188ef4ab8708cc78655c19cfa08d477a55bf82c206caadec6df2b2d56ee361827f0415330614384e919822cc29bec4e926f956e601c95b4ab6f1adc39654278d6e509aacad595011e56daacad5b926ea56543788ed4ab2b06f40df9594ab730224adbc6f71da956d613a952aab6719d491953b391664ecaa29c6c728a55636362958c90bf217c95f55b18aae1e5aad7c6b5006a4b7696e92beab4b0a6cad255ad846201faad5d453041a0bc42b455a98bca176c22c55a780120382ad2c1bf0376568e03580e0ab430ef4313931cab3f18cc1e587dcab3b4aa4acdd1cd07f150860399420a9df18cca77559986920e02a17c46d285d256e4ad8118ab2f1adc379491f88de247aacac6910d26007a3a3c6fd0e8d564e9188807021a1092ac8c8b308495636246958cab1f014c96a8452ab131b04ac4558d8aae10fa9bec05926f9562e022931aab13133c041445380a6114aac3c415082e128aa00c1bd0c1618640959401025156063609580ab0b0cc43d755838d821234ac0c4cf088555f602982352af955fe119957d832202029bac1bd037e4dd2a3dd47b03f955eea1e84269def1edc77b55798c92554aabbc593068555d61ee83f8920f18f41e98906a23b1bac039911caae70bcc10455718162071aab3c4fb0c4602c40e3949f2acd55be36086bf0ac955b631393ae82d705940b5801eaad714942ea8566aad3105420c84d6aacf188ca8755658f0a1e2c353556387da19540b681deaac31a5c3458796aabf129c24f86dd248555761f6815903b5556e32a815b03b923ee276881711f5556632a815b03bd555e1f6816903b555564298664aaa7074c132c8530cc10986132838904c155463248b70aa9f45847ec846922ed55361c18342aa9714742d985449113147444f42d98ef20f2438987d912a62554444887705b1552628b9312aa8f19442ed8676aa8b1de43be8df2aa4f18e4a9355438dd2089aaa0c1f7181954fe31288aeaa7b07dc1b48407222954ee1e787f5290954e61e79232aa6f0f341bd8408aa6b01ac1125533847e1c54a98c0b104c554be11f80d1051d4e9e9d38951068154b631987770a3a541ea83895285bb0f040fb836905b954ae361820aa9130f8c39f864f09560344a4454a3851e528c27854cf820e533aa94c7f50fde48cca36c6bf28da1cb2a93c7f52465549631787dcaa47216c147552180de0892a8fc6c30411216e42d8882aa3b084c1445511aa2248440e454a98c6a52a2a8dc4c70bf6197216cc1f704be0e4c16c551992aa24bc3a9551784121b1c36187f2aa2b1d248db5513847e098aa88c7170c5e1f7a484c62f1211543e25584c6aa1b14742d88584aa17194433d55099036251aa83c8ef0a8908861109306aa0b25647a9550391e22512a80c5170c6e19daa7fc0bb016a007aa7ec2b7060553ee28b80bf0e4e531aa7cc60f09b953de26c94f58d821112a79d1f90fb553c640d88f2a9ab1dfca6a54ef87ee53b68f287dca9d715a430a84dca93b527426154e98956130aa6ac3c529a9539e3628442a9cb247445f54e3a3f252faa70c4fd0ccd238628e862d0efa045c3e4854511c22512a6fc52902095376479881b05b9536e42888f2a9b322b44a354d78c9e03440ea54d585b622244a987daa9a71c448e787d6a9a314942d054cf8ede0c0a18dc2130635533663f867ca99719442ed8678a99312ac27854c7a7b61372a62c1250605530e3bb87791a715306478865ca97f18ac45754bda4ae13c2a5dc65323b952e63898903262f4c5c12f54ad87de52b2a53c5b70cc9522e373845898ff0aac63f5489a94e13c29d7c10f03894a5634a86ee9f2f253c4574c7f8a2e13dc63f87f51cca3e5c71250358c561ddc3ed4f978c5e32bc484895511aa3e5c7204fed8bf6) (ReplayFast.packedGroup 6 0x5b361ec83f4ad97050c09e8ba0ad93211442b56c78baa1494b62c42d24895b0e35f872a913322644a356c185fe5a7c10556bf8d861caab5ec87b12695aee29285d50c7610b42b256b98d6e1bc4b5bc6950e555ad60b48163003d1b96372822aa4e718ec93956b39b2230c41098d18ad631dc440254b78f4a52dab57c52d0c3d5ab61dd83faad57215cb54c845032927fe4ff8a01003d5a9e1b98198ad4b5a7ca3382fead47253c81a56a1929a40d2b4fc2ff0d8e0c0aadbc2b72b6d5a7611f9680acc719342d99662ad3718bc38887deabdb0c0436195ecad330f2481a5697abca0edab4ac03702555a4eb0a8262ac4f041cb1356918caa078ab47c3fb23f6595ab46d1e507f515263168548ad1712eca2345498222172c2a456898c76135ab43c1112a095a1632a816d03c55a0e1ef8d90ad031cfca91567f8f4a14742d8814d0b0920264048080acb359641a1567dacc2421c1a1567b8c2e18242b35655acaa42c2b3cc7ff120d59de3d2851d2483193492056758ffe48ca421c8430331595e31696568a7b1f0429e87c6ac1b58345578bf6ace718b41de965782220712afdc1f52cad08860ae8220956f57ec5fb8373156d59c6088954aacdf1a6434f8742acdb0fa42044aaf86ba0dcc557565d8dbe5972b35c275060159a60088224accf0f2c8f356658426429ab31c51d2481598615b833eabcf0f2caf35623879618ccb11564d814e5932b2fc1df00d24752b2ec6f1040b0f44102565b855e20ca102c2050d720c02b2cc6e900d608a2b2bc10705fd54161e591e710a254127d5c5310c3d3ea67d482350466420a7d4cfab045e3ea2b2ad0a104663ed2b29c7f70811594639f8e3cac9f1fdca9b56478426591a888c2e5076d3f1e89a8fc7046a4442b26c81909a50d6e1ad90989f83084c1ad8fc0ac97018c0bb564980ca08aab23c35d213159161f78244ac8715b42b585250bd947be2d991eeac8304d40ef563f8c5e12fc3ee563d80120892b1dc2af05fd58e6aa1923d044a01bc2d255e7a3ce478408395e6ac67041cb1954eb8c7653aab1bc2b901f60bfab1ac3bf0fb51ece3d98eecac67029c0e05631a7720702b17c125060955f61e8957d05fd56fe1bb95be826747cc099562d8e0e1f8412f81f50601574e3c695d2ac570e941405629834a077ab13c1f5060958961b783fc83e707ccaf556238fba484426954f98c0653e2b10c7d304920eda9e7c157279d587e389823f04bd5876b0491e6ac071934b01561ba39a0742b0bc6330796585c0e256198bba06dab0bd21123c1585643b884cac2710b4ab5561180de08a2b07c791060558361b88359155d582e1b7835917cd58268fd83faabab18ecaea5607a39a0feab02c3dd06e2566c9125603abfa0feab00c42d09b557fe18294690ad557f68e681d2abf70dbc1b88a76abf30f6c1ee8b36abef05ac0ef4a5f95ca053452f55f58236007aaf9c1df23ee05da5accaaf1b1604fc5ac55f18eee4422af7c2bb04a157b618083030086082a51fc92f115128f651e8a3f0d4d32163898c84abd70ae400f55818c7610b4ac08564aa474aa41f19522abd3253c3ef55e78ede0c1aaf2c4b1096607c2af1c24b054940469029011076d57861ee83d916b100fe01f9364998b0f6c66255df929e3c6aaeed1fb07f933161ec8cc4a83f55f418348639246218a16fc3d105be507aaedc041088d4f1e25393c7093957660328224abaf0e4c14555d5885a135aae9c42d0bc615aaae8c2870471573e2938564ab9b0924a2051f987b247e2ae5d1e1020e1dbc2b555c78c9a074aae0c3dd03a556ee45683faab6f0fb41db5113807e444aad2c14d2b3319340e85595915a4a62ac0c61509ad54963889524aaff0db41fe557d87560a02ab9c2e5050152e61e594b88a1f119428745918dae1642ab3c3c72acd55c6028957ea9f711bcabe54038c7253ea9c7c059271d4b8602b92e0a5c7014497142d986d20b629d7c3c3275d11462368450a54b00b49525121806a44828f4c03323d12b0608094028f9b173456045238826148a3b0c7cd0ec1549e1e3939489a70f2c2695447806a511aa3bc05f28ed533e3639572a6bb11d49ae53f780664fdaa40c0632901245e02e8916a86b0fa48fe52bda3f24af2107c6c3041d3c5e3628f16a82f0f3ca9353f3892a4fca4a8c07312a14c3e023930ea8030fa4aac53a38c46142433153958c6255c29bac6530bc219e29b8c63107f247ecab8536f8c4e0f0c2e7866111be55b299dc3cb0c6621244a781c5299e478297ac62b02220f2c0e252d78c8a4b063138660a5330dc41fe5241a53207424adc0990056256a912c64d027e0742807c4ab0c521802792c15907da0cfa78dc3bf2069134e31981c684ff1c9c3f8420f807e09fc10743218996134c30f431f86420e3418f48fb8c96147447d8582825f48c4935812e9e2f01148074f13892a4e8a784c0350d6a10a2472c06301f6066c0bb459191ca1644a0a4f018d7e4cea77ec6750fed3be627192f29def01a40704ef39d863b442338ec89d171ad401a8e8a9243017c4904ef18dae017c3a592f49ddf00d435a92be802b005c00a4e8b884e489495f4e87891e5602741c6b5282d39ce27292d69cdf49043ee4e6d807e56ea734cedb2b2a3b54734935f1cde39b47398efd1cf31f8473bc4070ff139ce9b78e711cd24d7c7378e731cee)))) (q (q (ReplayFast.packedGroup 6 0x5fc6088966711be5f92bf7c65307d2077abf6c0290d5a10a22c8c22f0b2115be03180370add3f1e935944490c32184a224fbf9f8e08cc1178fbeab5b009cad657eb84e651a201fc273007d4bb636b92ecafd3421484c82311f59080601a8200afcf58248e357e58b5a4b5abf1c63b09bd5f8631a85649f8708bc7e157df8c2a181c2b257dd8ca25342bedc06504515b9e00996e6afb31c545e057d78b9e19920e6c3e903994af61dc8713257904f609e83e12bf95f563fa87eea3a718d42e991d2aadf18cc32e922923c14eaeab787290fa64eaa96dd66725b60742a62c2b706ee5312be9c9412c695f461df871329da5ab2be7c7552f9b24bc48957cb87f24a7c33257c9869a0fda4a2c8fd12895f1e32b87feaf8b437486586dd08b1510638d9440af871c843c487f2a97b0344a5e57c18cae5a063ff827eaa0f19142db8660a97f0344b40477fa97e1dfca8357bf87860712bdec06b25055eee103820900121a2c115567f8c9a59faae9c1252ba553ee01394faaf0f0ef4bc3573387c25cca9bac63526e955b61e1956cab271034ac955298c7254a2473c06911cd39be3128e6ea74f01c49d357a9877a5ea2bdcd687173d5ede1ed83d919955ed6180933505fd5ece1e487daaf630f1c0e357af8c922c32bc3c3c72f0d5eb61019758af57004400480c2a7a707bc9e957a9a772071a9e6c11b27995e9e3628446a423484448457a587ba4892982c06f26095e8e23f85ecaf430fc41db579f80e2117a429c8530cc55e7637586a6af370bf4bc855db8b9e173456344d589aa576a19ec33d0b3d093e1278704a28b0efc9515143a28611a48a24c1f983e300c2d68c04983f17042da8c1eaea75d4c2205799ac1e3f72bcbc3bd25455da6bb4856caf2b18543038568af270f1c0e2579187a61fcabc7c6652f1b4a7c1fe4ffd89823ff207fc0ff02555e2e2f184a4af13128420a842f0d4d5e1e1e58c78af0b003415c811f2d814fe629493f88aab0aec2aa55b7837656dabc1c58f04e6136abc0c41b0d461a643d7859eaeff106c35186990f5e16a2bbec3bd038d583e8b1846922f933b6311862119d94f3629693cc8a5f14bcb07577ba4da10fc94786c506095de635c86bd06015dde0228304aeeb1e9483d5753808e5d4a5cbc5b70b862e5abb9c8150f8d4dc61e39370aee316dc2e18e48aedf0f4cab287f29f570ae41d782bb1f555db61de9574aed704d4afe5769a4da0c12bb3c5cd1b3d5d962e68dfaaec702f400f53f985724fe2bb0c6c328f94f3615c93cc84cb192413281ceabd70f741fd52ff85e257aa2aac78725fd15362aa854caebf23b42a0575d9092549abadc6c1087d576e36095daabeb00dcafa8094aeb3048402451158b9e4452429c85303a157f6324826503a144b61ee95fca22b16dc2e18adea21b06c417881b69f8b443488a822f046a3f1288ad12d04623f32886d115221a08cc7de5757a24a3f741189138aeab173c2e68a6eaea70f440208045283d5d461d5839d060d5d3e15c811b02095d360ad85dd0b4157ae93682f30ad5481690295eb076d5d2e8f283fcae931a5c345879094b7173c2e18a5aae8f0efcb46963494e7170c53957458c920f74ba1c66310a6074a55ac5cf15695d06acd81d2ae7f17342e18d9c86370f7c18d4ab58b862ad2aa9c64907ba554ab07d69f2c1d5cf64788664ae77173c3e357398c8a1602b9bcc3d07923362b9ac013001204c2b99c64d029a0752b98d52723f65ab2b97c6a30d221e5ab96c3dd17594e56058871527295cae1f19224ae534214a4890b0ae0b08fc14556cba8d2547c98f84da9a47182cb828e6896b316fc09f96ab24490cde19b925e94bf297c5ac47938d8e1e4a52fd6cb14bd2f6e6918be717b60d345fb56c983ee4452a57c3c30c5a52baaebc21306ba575c18d55f7844a576403781ae839b1954afb419383265b240e657278dee43e2b92d49b2a3e1fb2164c71305915c8e1dc82da920b04d44824e1d87720fea3b4c6e70ed11f6611f83c110650b263bc87d884bf21d441982c904bd32166428e1f19521c5472f4c859c3a1c446424e1d9c3a329a13fc3d504fd5c861b195dd275d5c7e1a6959aae3b0f541db56f987865be2b8dd20b114a5c661b283fcae2f1b0c39457158be20712b89c43900910d461a8831ca9670f7ca5946a18d361a843a15711825a40eab87d6f7242252fab86c36327724eba169c2d311495beeb7d8d18ae170af41a1570987b23642493c46f0dae249ab83d55d14ed5c163839538ae070f3c3f757018eea1dec34456ff822e1df416d56fd8dba1a9ab7dd6511cc15a161f69684a72b544cb0a9394ad535aa442556f9a4162294b2cc36507f10b4e1e582d29e4b042c0898810852355740ac96591e49083635e820c851b0a441c7828ca3cf5b1430a92ac85a721244a791e705a64782b7bc3c30c5a045c0e254d58c66045ca6a55a587c25692b7ac68b0f255bce42481c4a237011c88d4d2f8d721e4a691cd2f1a460d846b34d2f869e0d5469756f19b225bbe3d28e56addb0eec12f56eb8776098ab74c7a52a195b9e004812aadcb0f4caf687f2adc7011417f56e1a5625b02b6fc3d30f1a18f43f956dd8c76137cb6dc6150ad95b6642888feadaf5b0401c82fead9f5b3c81a56d58d2e1bc2b69c72f21fd5b4634c86e12bc6007ab67c5cb0eee526270ec7171c39) (ReplayFast.packedGroup 6 0xea47ba82a5050e139c67543319e6e1ab420684f700da0cc47ba86fb100a1d6c7bd86e730326072198c2a30e9902161988f4b0d9e0cc47988029002a60a435e84831e9a1ab425d8427116a248c04282530dc24b347a746e18e9e4de2042c3311e6200542418f4d09761b3c01498290d5a109c458874b0d7a10343e987d103da52449b2800f0d4e1b6c36f8c031eaa3c147a8808505e63c7a367ced9066255dc73a947f04a63cc435e801509ee6084c1487d303da1db48898f4d1d2e1ab425d88e5116a248c367874f15bd1b3e3e987d126f23d3c36c8a030d4d120e00a84f71cfd005619886cf002a1b84abb80ed1ce900563678be9066260a42418f311e96103435686bd002a512cc0b8eab1ea24fdc45886f118071b2c36c86db0dbe3d3c7aa8f050df61d6c0f38804802b0cc478f982b1e8e005436d87bb1ea900561988f1f0d7a2fa43e987d103da1a9c00a86bd06623cc4c129113131a130474b401583da1f443e986bd0d4e003c9b2801d0036005419882331e0a0a9c9e944838d9e55dc79b8c03181e3c9c1198f0f0dd6120cabb942105363a9402681ed2f3a1b1c7bb8f27005260a40c8936a981f55dc7c087cf1ced300eabb8f370d9e2fa4c148e7b302e3bf47bb8f370c121f3c30b8f670aca14e46018c251f02101c61187fd0e22144c6074e7b80521ab4abb98291e4e3a4c78780511cf63d9cab89471103e3ddc91886c728aa23948f491131fe139eec148e7a9d2755dc793982903da5084375979d05361b1c7528f77009a51c4241cf670906499475c4e7b890630325f4c331123b2474c0a4adfa5f23d3a48ed577301e3dca367c3311e8a55dc7ae4331866224747ae833130421af456f86bd123a2fa419898290fa61f440f68f5f1cf63d8436786fb1d261a9c36d86df1eca3c1c74a803f1d313a560f386ad081e239445892c3100a1e749764e93923a0cc47af8be90d7a60848898e990982282273dc7d325f124763e98e7b25f239ec5f4833130421db47b992eb123a3c3c35698291d4a484c9eb9113117e3a6c91888e49cff60843b64e7b9dc20cc45f4982109c639fc73d876d1ee539fe27187d30fa207b435e8e7f14461a9a73fc6bd09c660a43e987d10f9e1b7c3948e7b1e224bcc45f923122263a7401784bd084a109c29986b10f223e1273dc4bb0e9e382a5f4c33130421f4c3e78f370d7a39ec79b83311e661f4c5f4874f25f23cea5f4c3311e6639fc79d84e317d139fe79b86bd06623cccc1087d30fa207b436c86a71cfe3a5425f8a029cff00fc79b4be99e6e1af41988f3330422fa47054e7b8e523ce25f4c4bf22263a5256fc7d30f9e1ca2472c02f30251db63e987cf2e2d1b4e28e94132a950cc63698f370eda16ac22480ed094660a430487cf0c2e2b7c2b28f772a8a1ef429c87b71a723c9c7bd82f106623ab23a0c30b0ae22392370c0ed1cfd0cc679b86b117d23c3c02f86d703ce103c30487cf0c2e041c29f93f70ada22c43a592c306624bb497986e10ae23dd43d8830b043e1d04b588e5297d31f44374958486631f443d687af0ae20cc49768f0e95bf1b1c75143139e1e1e6c1d483af1e4e0d04119831317d124763e992f090e3010ca24476d8da63bf47b346d38eda125c73d86bd081e18243e78617301e4b3437893530d961b6c7498ea30aca21c437d86d315be247479f8f8f1ede3c6429c935d03ce393cb5888b095bf1ab43558f3c923b1bec30884490c2e1b6c2cf86cb081e1f3c7578f0b1eda079c3ad8f71123a2b7c3fc4eaf8aea396a438cf851ed21edc87e46d38eda125c30b86090d7a3a8c2b28e7b301e4b3437886db1d261b2c9a99825081e1bec4388f3d1e6a3c0c79f86ab03ce1b4c3ad94e490e31bec35e86f10db61b2c9a9840f0f9e1ab44388f6d1ede3dc4785875b0ff2079c48e8adf880e21ac0428f2290e31af437886db26a63abc7c78f1515be1b4ca2588c51e5a21c4042c23301093abe3e785391c2e1c447294adf8c22112430b859f00ee1f3c7c78f931d6215d43fc853b031a2b7c20381b89d471f443e794552cf53a4ec148f3b1ed63e0c7c580290d5a1b4c45f92310b4e47a47c394551d5d1db6073876c9d1b37b439f8e048edb1af495d9829251603ac3b686cb1dc23a8c7498ec101320a1c9be4e7b9cf63a2624c86f69cf71af4c168e890dee1bc424b86db1cf61edc746582d8d7a1f443e79455285a59eeb3d8790b057609c7ac5829a7423b62c13c6753045609630d8609301e00fc26f58238f9e1fdac10c61b0c12136473684d6b03f49b4b7ec61b0c123a3cbf584dc9dfb1f3c77e8f80aaef07b435e96fc9d733c9c1d483af1d7255dc787833f04660c445f55577a70655dc4a8581d894e496abcec7d30fa2105cbce581ba5a6113a107c2fd041d60663e886e70b261eb23a6c7d30e99605e3e887cf05e61e4ab7ec7d30fa2105cb7e53a9a7524d8ac0ad80f1e99604e2608426b023155c3c8580f8fa61f3c13a96beb01b3d0c2348e90b0171654a43474d8dc61d32c04c68b0f59601e3e987d103da105436486a6afab0f3cbea58058d1e14c2737c5090e2239bac01c6bd04ea082238cc74f0df6096c38c53df8c764f7c2b65801880e0ab2ae1c0372b855ffe08896a92cad5ff61c4828eaff70f7432492a2ad3b0344b4e57f987921c4c73757f78c921894ba157f592924782bf9c3592d99)) (q (ReplayFast.packedGroup 6 0x106420d8673130219ac338861e9303105c4af83b48ce7106420d866d0ce6187a4b5c70d082e43644b5846712ba43c2386c70d082e105476390c921723b0c2358e932179102e4c084150816257c85f4981881626044af89fd08d23ed407690dc93fb102c4af8417219d26062058981131b105c20a90bf08ca433a4c0c95f081525ae20b84152192119486c495f88c6190634c86910ddd162690895268af707a40f588328a6f18cca4e959e8817102c04d857b145233ac2c487d50a6e541451486910d4614fc3c890e28a6f026c2bd840b145233ac4f983cb0c661f543e5869f0d321a4400e8017001e1a8c00d851513fe190450b8a3d0e5212aca928711129a255c76d8edd103247ccb3386430a6e227a2bdc5890af6257673d8ecd1d9e3a4c873457b8b1227cc28c90db0af6102c00e800f13e6105c20a8519093e024c0958ceb0b12005c733896b0cee4c048208651030605cc833457b8816007400789f3082e105428c849f012604ac24e8ceb0b1215ec733896b0d32105c82090cb031e060c856906725ee4d3c86f909f0d5a017c36b85bf27ca47a22bdd0db0ce643c2205c9f30816177c740440b948a026e2c489f30c6615ec4ae809b19d6162420a890f122621244a78e8f125e599c26991e12b3e041c053874d0ede1ac438388b12dba28b43848a2d141a257c2058771100a1cec3ab495d99d625744878849129e134c260959e92bb16244f986330af7199433186430c921914323844d882e106c4c18a130b9e3a7204dc58913e618cc4c0895d19d616244f986330f96102c20a890d121e244491a88f51092253c74788152cce134c8f0959f13f200cc3a686b11d2e22c445a85ab0bc61754414877112ca27f4084864513ee1134059809901362634276889f06e615ec3e34ceb8b121c343ea87f719d53a76ba689669303198c32189809cef1ddcab74981882e106c3328663294e173c32489fd12ca5d344c0470d8e1a33ac20a866d0ce63b1c76191f292df041cb33470d882a42ea2c4c9f30b121c34756841512de39dc5148ec721923b0c749c6710cd647ca73bcead0e1a177c522496f8faa1a4435185330f2225ba500c84b11de150a4b7c4150eee4312386cead0b5618cc38684fb1d32243c74e85dd0baa2834b4389668e1b3ab4319870d121e25bc752470d89ee105442484d3014e253cacf870709b628222c4c9f31d5a13dc31984151d263abc73b8a011d4a243c424894f09a6567c053870709b62862226c0a90e1a200c4028141089a1e842c44ea58b56198474e86470baa283273bcead09ee177c75289f8940328a4500863b1ced3abe74989f31d1e243c4b7ceaf1d5a16ac31996871d6217744b786610c8e259a758cead0b5618cc5228e9d9d3a1982757cead09ee1794752968712c93ab627b8415082e1274755c6990d221bc2752c6371ced3a8e25f90c09d3f1ddc4fc4e9d8c8e19145094a278b6e289a74dc5c314653a661e58849129e58fc2694a199d3227dc2848a189d3313ec2818a029d2f21244a795cb2ccd3a562e7896a9d2712f425d96229d1f21244a796670a7e4782740c415083618d474085671d0b1dbc08396169d03105420d97e09cf719d47748e7a9cff191c4f14e7b8cea19a43378eed23e539de20c84152ad213643838e75814e588a733c5390a76585a675c4152191303e19493be98071a2c34a872c97d31b7c8574adf97b20444534492380ca4e62472c04f11c92476029802725b923960138185046a02023e9c099271d1e5632986788edb1e34a62476987921c4c31287dc8e9b1ab447243b5876a43a2367c6cf20ca15e486b46cf8aee15d483746a98ace539c2b446178a12140c6f044298a0a142c27f8e0a876b437423590ce876718d433b4331806a10a2042c6392fa900561d9808506623d6c00a98072236185c79082f31ec61edc1da46178f760ed67b286db1eb90cc61da833130461bdc7c04331802a123c1da83308907243c1ff43b5802a145c936848f1db10ece76c8015092250b4c0f4313879653ba042c3b30626005404284951d1e3dca1d9c3b3062624721d9c313002a601cbf58e8f1d023a741d98f29076a3e0ca1782331ee61b7c78843b58db23dca1d9c313002a3a3c27b96fd28b6607c30b84911ee50c4e18984f7002a601cc0f97eb2dfa0ecc24a95770db239d47338e85097e1d3c2718e0a8767005427b96fd28b6607c30886090f2a0cc63e7848286271aa403b84f7002a601cc0f96fd28b6185c189874f0662129437183b286631b6436d8f8b1ed61eec79543138d52005427b96fd28b6185cbf5981f300e1b2420a86110c1207b418995770db219dc198431380ee1f4c30d83b50c221824252979d0ed20c4c7bd46c790e24e9230bc0150d92011c30486172b551aa627b80150f9e021424896fd28b6177c241c7f71f010ece3a78f7486631f3c3fb8e9f066212fc70543319f1a138c7ac408589ee607c00ad82903da005427b98210d9e01dc042957717d20cc4a1086eb00e65e7435486c723d60a6c9289243094e164c79b8f771eea3a947bd840d005212ec21386fb0d9a139c3ad88b913ea2402198cbe9010a55dc3678077002a13dcc10982903da3cdc78780290d5a12ec0f38051084e22c445d882300fe08cc79398171eee120c7ba83b30da20cc2241c4170fa61f4437192130d4d0ece7528f0f0766) (q (ReplayFast.packedGroup 6 0x243cbeb401baa4e5ec450280a71ecd003e11681f10806003c28a865f00363d0c4f2465f845a07c47a18962803708b45228627080613dc0078e8103e2145400d865f121e21247a18997075f0f1cb2b401b8b56260479a400f83e208b45228731141a003c00d80c3003a04ac34f86910e5a25848239001075e02c44cd496192c217144cd8715145925864b0871512e11cc61168a451d02189c20184f70cbe243c424873093bb0dd4a1f499f9fce08c489e49999d8e425a4c8cac1076d0e862e18a2683e3005c00e800f00360aa49e9840301da1a4410583a10d321bc44c8801d0d463f1477a837906f60b0c0f84403880626a237ac4e520451066b37841721b2138c88244038806106437a80a70d321a4420b8415142e16ac1168a450c4e0f1c0e38849121e25ae74086608deb27cc34c86910de6263220cc419082a13647aa84da8c83173c3304403845a291420189e308061a6434886f50d3e1a44396919312d6100c320496b880625ac7a2899713ba1c544f6496b882a45844b5908b133e2664260897e92d71a44007820a88071a44007840312d6082c845496b882e105475584a1080625ac4d4899f84b625fe074901292d71a7c348872d08063aac8c947319412549c4d44403845a286452243a1845a29141d086090f9e1a7c348872b2ad2100a1d0c73113020e844f980ed2b0d1ed63fb94848743039c32084990f6a4d543e7822d0c2218243fb83a08f6b1f3c116873113021fdc00a966f082e3a9c7488eff1eb23e3478e823112411cc63da80e70e611ed639887b5082e60aa3dac7310f6a609c75347b5944659bc2748731304e3e32398c7cf0d3e1a44304841508321cc439584d68e6308b452284038d3e1f3c34887310c123d2c4cf8f5e845b59bc34f8691082e127411687f50ce219ac33a82ab0e5627f44cf8edb23e63d347c1896b1ebd08b6155822d0c7218d434886a30f2259bc20b849d0c6e1a7c007841500361cc4061899f1ed2462c80b91bf22e2470427184bd1d3e286a0f8c40108060aa40f8422d893a3dcc3288e7b1d5a02145018699003a005c11687b52a760dd40b9972f0bbe476c4c6896312fe27a409f906a8f6b1a6435187ad1ec2442a116cf730ca23ab41e78a030d321a8c20483e707ca1ed47b0801d002e05ec34c822d00360384b37841720de435c8819025198242927b9c67b1cf739ec24e4ec9817e13621d0c3a11d9123e647c91ee9e6b27942e2896293ef037cb4249e39e6a27dc28289e29e6b13ec27f89dc9d03191c511496592ca55b24bdca2312f627043238f3494673a045194f718b5653024ffc0df13fd3dbe25e84bb20013db61ee96ac9ed746ec8de87b922a93d5634f86911eaa1cb27b4c69f0d221cac31b866f133e46727b3c419082a5f8a04dc09b13dd3d9685d8ffd21bd3d8ebe786649ec3272c3d28a3a9ebb0f1c9ca4f5b8e2a559a7aac63f0e55113624e8a451302190c32386490c8a11344f14f51877e4aba7a7d7a5239a55d24c6c98d21b93d2e20c841509ee135c50c41f18d3e006c1db82ab03e13d1e31383bd2ff53d1620b84152a9d210eb2b81111085284e46a891292cf284c09f89669e87118c2f789809e7f4a7c1fc4f3daeba243a79dc4fb0cc53ce632e8f97121d3cde323864913053cd632f88df2ad93cce1ba8408832b043c0ca4f31814e5ec2797d5030f913cb620b865502b6558cbbf4f298c5a1df48f84f27adee536c2a24f23a2863f32790c23f01a2548a78fc4fd2a1d3c6620f90ba9e2b08fca5c4f118f4a44ca787d1e52ae93c2ea6c87c893730f344dc4f0787a60c0a782c41508361e3431e856c9e070dbc8584efd88d23ed2779c7771d753b761ae821322653b3e1e6837b2a6e0e8c15596c09d9b1b5410f4ebb877e53ca75ac3c529c53a5632a974c9453024c0dc49f9882a106c31e856693730adc1ba830292bf257c87c43af875e0444058896092cb237c33243af93f204444b243a187423ba48f943a1875e0e8400a8a291d2a3ae475d80151dfe10547a1841b1d6a15b44dc4ebb802a3bfc0d58f2f05a2270275cc30703560c0274ace950f9e1ddc5264e95945228cc20a8f43002a3bfc01a86b1082e3d641d083af0d32007400b86a3083615b474a82c506023ae423185d506621eb445888bb1f2a4b0c409891703fe3aec7c08177065e126c78e82311d213ae64f984171eb2105400b800f012a603274ac01d001e04a2514c4151e86106c24e85651ee214e45148e951ee21274514841708363ae45134ec98832106c7c88f930c3d3b1e7dd8231214d3b067d497e89d7316840b097809d5b102c5264e9d8c2619e224eceab0939280e31c87cf0832106c0dd8e9c893b105c20a8ead0a3212724cfca4d1d72280c38b899e9d731c4438989989d630ac4a6a4eaf8ca21682756c98113e53a961f49460947b1f3c3fc4981947a260274ec6530c3d3a5e1f79558947b03b451e4e8fa776150a740c9c1022e5efa51ec415082e28f44af8e67ac1e11bc23a915a99d7119c7e84a3d88c61a643488a3d0dde3f724dcc53f05aa26e251ec6910d32118c20b8ceb08ce28f2675c6910d32118c20a86ef1fa128f63778fd490a719241f08852942f1bc424e4a0d93f217144b249ff87de47524fec6372ad125ae2718a228e1b27cc339c417082a1c344b586731de63b24232895c92d7257c76c467392d6) (ReplayFast.packedGroup 6 0x3bd600880091de93d1615b837706053d0e22591809e6f1f2c31588349e6b194c50b4f2d87b65cc2793c24d28813c7609f85b92bf93c161f780df03b53bfe8e692a89deb194c4f780db03b93b662dc86609d8f191450d4ead8b724b5a755c3bf29da0fea526d54b149a4892753c7072dbd3a7e2b4958b0ac93a6e8e591c49427284c2614e93877218ccb864e9187ba3a06b5581d09cff21244a7966723da1f6a73dc3d30fdd34f68e592a8998352f49544c53877a5a3a61cd3b92cad2b7e3168ade980f146433e4adf822e3c9a534c13f2cc52936477885690bf11cc4c4427d865e5762136c0270462014442f821c812309b413e83b681170244045801e948b00a423980512af528ee04e803d001d28de23a9450946751a4bb084da93670c14a3496dc8a77043c1b195dd03810cc635a853b066122ce35a89b311660cc237ec06d24b91b8e37e86e30d4d28b6026943a944f136c987908a94470efcaf54a1b8c4219824add66712b6134a50cc65127a1285e31b85170cf528360a9815d0c2d282602084d5088e281636287f2801f003c8eb41cd801e0732501c00f2edd07ce00781f293fb003c90249f9801e57d24f9c00f2d6927be00793ce93db003c808416b801e05aa4f4c00f248d278e007956492d7003ca7f48e7801e239a438c00f24c121b600792fa8dc3003c95346a7801e1a9a00fc00f003d1b1e239968a8d57013c4b544cda4b61a5425b44cb87b6220445483f68993132c30a926d0b1e446c35584c923be049417993a489931b24370936d219a1aac7d7886d24da133426490cb08ee29bc36380ef26ee4272436c18d032240fc43890aa8dc31aac93684b30b1e446c370811f24ea433c93684c9099a21b2370c6ab0c1e163c93684c90766187430a911b002a4e9417991df219e4474b2a90e92eaa301c2e88a768d57003c93684b30b1e446c02381ed0dee1aac04a801f27f24f34a4390ce8d57019c86744cba4da12cc26484cb099a185425c858f28d2094c88d85570ab227a492793f924ea019c03090cb1ff6434486a903f203e1aac0158099016620ac49286e121a61bdc4f149e98b1e49b425984c9099a446c37b90cf30164fe493a886d80da03ba363c21124da12cc26484cd0c2a011c2c7911b0d9221b4363936d1f5e08cc855944b28a64e92436c1ed13da012c03189e900ce01848658ffb20ca433c80f831101324aec43690d293db003c04a801f27f24f34a4386f7219d1b1eb2a94530d8d27a603390ab25221b1a4f1c9e324da12cc26694690b1e446c927855927f249d4025806700c2433c0f384b904a6103c8359021208a3ffc04c89e5805603cca0c49e3a4da12cc2c7911b13c6493c9fc927500ca42824f1d26d0962163c88d86c913c64cd443886f893c7003c9d2878725ca42824eec043223d276e9d9946a939f01940d189b4939730e462980d116211dfe28e862b0efd270601d8440936b421c1a182249367009c0278080935303ec0cd8037025d117622e85a093471bdc76c49278322249a4cdc6b70e55265eb438df4931b01949cd4989a54a22cca2b498380a256b24c0c559060d25ee3e887cf0d8a60424bace371a261cfc72d49719d1a33a24b5c18500f5259eaa294c31a792586b0481c68e1b14942e98564838704440e146a3879602c4a88465f87560e7417f4617801e02dcbb14609a0c63eb40bf903a893b570c0944429885229b41b28a6888530dac1b88bd68837043c56f44178052564403f4415801a4cb2205c4290c2e378a1d0c4b90a0a13ec30b8de8813706e419281b0802f0ddca07400f9d5a003c04d89890742291479b8609002e105c20a841b0126102c31e85e30ace127c0928627077a14544e083650cbd102e30483bd07422914313809b13120f7479b8e9b255d003e4f9800f07432584386409b802e0e8404d8a450bc2127204dc40b149a0e84304809b0c4e25ac4878849238e041c78283bd123222b4bf980171382272c1b2955d07f2037c1ed89b2813716ac4c083a10376102c2db809b0f9e18f48f986551475026e00b8417083628dc74a809a8d3322b4339c3bd2fe50e863398a450c4e005c79686090d321a8c1d087ad12d6243c48c8849115a28cc1de97f313960fb40ac8377287d19ce4b0840b140619cc4f7496192c2005a4b2c0df2ab9258e47788d292c3179424e495f8c4a3d424aed405121d197eaba929f0cbd1cc61dc836307f11a7e1df931c8d2319544ff465f9432198a00bc01713e6197c522849d0d32005c34886ef1db2263476a866f0cd247ca32fc6570cbe003e00787ff12bd197e0078017139e39fc4b185cf0cbe189c1de936f0cc226d44878849238e595c0838f0513c9197e00786570d321a443778419900243e200bc65f0d3e127424d800f002e1fe43e78ed51d25005e34f8017093a102c4ae84191435005e34f849d0a32176450180168d3f003c3ff86990d221bc487c4609801e276a00ec6090c2219ea00bc01d002e05cc87390710832259c4c1465f882e105434c86910de2128428c90f90ffe003e155800e889b58a4b36440387ca2772116c37524f507c62e789648037429488182872049003e4d4822d148a189c007840309ee07c400d844d121e21241e381c5020e27e478285ab09ee25ea226c40309ee08b452286630cca16ac226401b8c4e1a7c348872b0816268c4ba801b1092))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae00090c709ca113c45f92312d1601869af90fc806301949418ee3225a42544c690ef0002431c15388630892119c2d28c051a7607dc63e4001806243dc9a690ef00023ee40728494804703948124001a1ee0184837800121ae01c49384001806243dc1689095289642d4771804500c241bc8a190a5046601440f380fb269a43bc0c881ed020e3b9c772840f08de01ac81280691476003c80280970146008c0008809124e520c40f881d0ae215cc413874b26a20c2c187830d02f620340ec855f28b612e405983c7047e0e5a035c2d1212a43dc7718031008a01848379143214a1b5c9a690ef08de512c85a82331242440c36c803f2646401487280230e81018601890f7269a43bc1689095289642d4771813509a2435c48f90a513ba01ac03044d1806243dc9a682d1212a512c87790b509024cd4264c7bd220d0b4687b82d126da435a168c027006243dc9a690ef08de0b441188235214a42d49bb86df269e4094991906f21ca061c26488bc85a300c487b934d21de11bc0298449004e134485282d120de1b3c0c38081103a4b0c2279377204a13948b890e485a31344852803121ee4d34877846f004e4d3c03790b503220b448839335091e43949bb88bd2049134601890f7269a43bc23780450d6643942688e87200a43f4357825b12391ace01390f70dae1d044d4902485a31acc01394fb05a208d4a31527d94764012018c03121ed3c4e1298e73a1fa4cf48854be981d64012431d25121ad00c69b380308e8311b47394031806243bc3a08fb9092b03b48128f1321ae1aec24a92bb2206439423580e9200a1f4c5f4801a8e8343bc018904b004a063443190250d761d04268848f25764db4802910321ae11bca0e4741a04a439423b8741117b013403e881d25864f5ca0d90a5268e440a431d04b21de06340128031204a0134431906f00e201bc86b90a508de45c487288bd27ad45c635d84d1091e4aec802941d2205218e82590ef031a00940188077026a06c403b90ef00c2425426490a500ea08c436e848114de4c8c23b90e48993409402686df00e64c8c86b86cf21ca11bc228c4e5303601f2030c00900ee00fc03080750dbe4c8c0774061807e56d422486dd0902508c991858f099249f2018d04b006201a4030806d00d641bc7dc90d7214a05fc012936721de4b24237886325a64bb2018c03126ce43ba018cee71dc600c484a927121ae45c48528047209603947dc8025031a11bcada803f26ca083487e900504a609c41338863103e207441392c325da1b3c96e90e508a212fc88180b30546025c07081d713f94b7624786f690c7014403e4031a09600c49bb90a4806303947dc82310062435c24094732856440c87280e3200a218ca1390fc806300c44d480e721c926a60728fb9046211b407189832862401440f910324d60a8c3a381fd21f91d0693890d680bf1b5c02f89a910d622fc10e874125d94b26034806d0d9d4a9e307860d255a58ccb62529f801249724a0c6250ef2250445752918a265a2293ac6b90d6e1faa932c02927514986014847528dd491e23a9470a4230034004817690c712fc35781fd10c61c62902c3c92e961f728f9d56d11be3ab28f6c41f0a6d478e1de92aea3af1984b51890ea37f024c0db519d86ca3cfa8c9c3bf2c0d462e1de88a3114a472c42491c503060712048c01501213d662eb8f589e9b0f847a6440b8742102a0e1c62d03851a8e31886a293bb00544ee4f29822e3ca28c0c1bb2c8945c600a944ca2870054a124a198ba62862116c3e504591c3631a870c931b126c4c6476d87a61db2899c63f2f85080635a8200a25b00549c2471f8e3e573212fc3c104bd447eb2f95f282671f3c099511d87be575a889c6e92da1438e0199592a1bf0f3ca944fabaeb65d4a1d6c3ad1f55435613a978285930f0416450d186be52da16fc01505bd3a0e1e4961e857f08d47414251857e0942862c625186d43061ed85f10bea13c4a5188e3071256ea79fcf3f0cc134f669e890ca17b0af40a99306a1731f3cb8e50af8a32179498050abac6606c2522c6b51489427631897a8a10f0f74b8f95a49e33141c78c506b869a0ac4b914ebd8c8e4a8a750cebd1d420a1c76f5065877a5f9a82cc36f26e1415629894968a770ef429d50538c4e0ffa823c5031e8d33ae6758fd4a0830ef431881c48b6b16d496b4e9dae96240a305c60b1d3940fe076867ca03f145c7bd5017820e5bca809c65303bd40463fc9374a0031fe4a544ffd87a20a027fdc1ef03da3dda7f8c62b0eee16c4be94f0f877e0d9478788ae9f5f48a4a834fa98bb219f27cfc3b30c6a52d27cec6252c693d360a68f4c98730ef461c4f9b8b86286a7cbc6490b9e3e5631286609d2316fc7484f938b965ffa7c8c5c514351f0e3e194d907f93e3e1fc8f8da9b21f1a7c3c3c91cdd3e1611f92c89f0714643cc4f818cc2237cbd84f7b8c6e531a7bbcfb5214208c48474e918c9a04fc7484f759eea3ddc82c847320a53dde234846d20a93dd67ce8f9b08ca3e7a7b9c3c32e193da6289867c9ecf19243278e3c9ec344b41fe435185620d427afc4fd29913d663c694089eab1b749d64e778b8639da56cc6571eaa2b645664f558a061424564499187d2194cb2f97ef286a06ec3e783cf282e1fd420480a113213d460a683530f4a0f848f14f4d8b6259da7a5d59b03a1) (ReplayFast.packedGroup 6 0x39c812404f806242940288001218e00a44c4943300ba4012025c031214a014400090c7005243bc0259095046250b48728989200a0164027405d81c6409202cd0ef006242940259095285a43941188001218e1b647fa92cd21fa1bdc34686c7090e22c477890d6809743bc35e942921ae003c85a944b20961af401890a500a20004863803f285a401487292cd2206138c979850f117e1d3c91886f70de243f488593f70d2e101c49d9106806750b4872400f806242940288001218e00a4772823300664254025800f10d621bc9188821118655c404090ef02fa062c0c2904b20de03ec998886721ae441c97692f30d62192c2139363095618a429a88f8809700cc84a8001218e118c23490d70dba4a2a007c031214a08cc0288001218e00a4a1e8033212a00048638029001e435c025906f266201c4877926926ba439488380590d5a43f4c0182fd2096423401f84bd2009016600090c7084e47a425d84bd209643f41079004809700cc84a8031214a08cc0288001218e0c44a0a82190da20a0c881874721fa1d3401f9004801f00c4852823300a20004863802925aa00c4852823326a20c34a3b8283122a00cc84a92ed25e6003c87e874722061cfc61a400f8c96014400090c70052079c77286ad2fda109c28e86290956003c475881f244e55c42c2400f8956192c83781ed0002431c2068ee50a3a108c31488eb244e16148f4904b00ba010c40380970196003c81240338062429411980510002431c0148ee50d6a00cc025881f103a48c4935874b2586511c7848eef03fe51143148253058e0b3402c90e500c250ac86b947726a24bb4979823f061e147432584ab2785018688386b904a60004863944709721d2c018801b010643f43a68be880bb148407c900e80374294881801b2871016600090c7288e12e401890a500a200a44c486c7200a43f49c5804f81c6440ca199024809700c485280510002431c0198233005201fa019c031214a08cc00090c70052118c234847521ae43bc36e933120de476c883944510ca20843554031809e01640258fb90002431c018904b00664ddc812804d00c2207c918805c80c34e8403e404f8062412c00090c700963ee48728473009e42d415f909500b200cc9bb803f204a40140268099097a01f440f9231084e1a0c871404f80963ee49a7906f009e0004863847300b200c4825803300fa207c91893f708a101660258fb90062412c0c5817f216a4d3c837404b8002431c018904b00663b8c8968065212a4a0c14180e9200a4ddc81280991d12439425e93bd2206012c059825b21fa56f4231848b0fa6435a025c4bd0d6a20ac4148925116a1c6495290fd08c656f2018c6df03de00047718ee7006215c402580591f7226340329649006e4b1c877928307d61b3c07d819b29020cd400f88e723aa092c3068603076e127494992b080b3012c8728001218e00a4239805920de013c03090952896515485a9107030a1ac403e881f2462109c035c4bb097a43f4736900480c30164837804b21ca01dc36f8ee31dce018485a9377204a0b9411383290646442c9c9980080c3000486386b508e600a40c2823500c223944599107103e14cc918926b0d8e3c4c95f4059806215c436f806f00b2490c86b40599dc601bc4ee9095269e42d436f9611048a03ec00090c700964394239802900ee1124029885f200a00f4035807f093e207c0cf812e809700c436f8001218e012c7dc8059092e121487790d70d9e014c9a79611216a09149239281220d016602c942d21dd0186472823510c101660258fb90002431c018857112a2435c23486df2b2e43f40f78ee30d9e4d3c0379611216a277402c824503224254812947b24f9012e0188571131a126496390ef0ade1b3a018c0312896425402580611f72126449140618002431c01a934f20de013c02e88bb104650b48778475030e01f202ec001218e50b49aa90ef26ba441a025c001218e00c4a25909521ca0174bde928328424094025806521ae13947dc8469089e22fc91886c700c101768728001218e00c4a259095006a4d3c83781d91f72263449190ef08c6122c86b805d26ee4094272844f117e48c42d38451a6aa441a0ecc031289642540ec90e505cb00048638473053a440c273806105a312ecb45874f26fd01ae8728001218e11ccade829d181243f43a79102806300c437b4059a16a091443186df0002431c0148469053a4a2c88186f3212a4e2435c88bf1f8e441a018c0311f7242d4771846300b2435c243848500e6508487789dd048a42549bb8001218e51e488386b51f7206448729025009a28dcad79265103e094c29992310d8e39ca02cc4630002431c0188fb9005242d436f844900a60164bde92832c22089c812906f2aae0614035845121c901ae24b81b70b4a2a7452e80d115a901669bb90b500623ee41228463204a01ac02c42459dc63b9c11a909500864d94106829905ca0912035c0311f72014c23190b50002431c24b90ef00d6113c45f88c52462208c9ae94fb220e515484a406b89d20a748814059a04a3ee40298001218e00a487284e5303601fa018c1ef00ca00dc9418283006215bc07d84630932122c00f80d921ca435c04b902500b213949bd844e8063019494186df2c923b8c896909520de503c01884630932122c87290d700ba01ac0ecd3772049)) (q (ReplayFast.packedGroup 6 0x18ac3e98f1b0eee16ac2d885cb12a628e44bc88ef0126056c3b38546922f5ff496249158efa2b7a47fc40d082618b40888a012ce523e64e4830f8f620c3a459c5bf11651ad621686b50ede5604bef87071cea4ab2475c0a72c011d7e36388f70b051d1e3a385190ebd1d1e4ec85130e8e172c2d88a39280225e23a3c80d13b2144c3a38a4a91cf4b443ef48e58eee4b423afc5130ca61e6451845138a26261a3a3c7f5079e18e41f497ef0ca6102433c81a50bb22642289c7470a261d7c28c89d90fea19f23a3c5190a261d7c31c803714721d1c4bc8a490cee288441183dd01260ef44728a072806269c7b688a3114a472c42488ed03a256949538135139228c40db83771e5226fa472c40d081e13f486590bb09024372462c7f5180d230e20984110c0221740e847478c9a5e942df8857244e1d1a45fc3bf2ae922f64dc89c8917718bc3888eaa90e31ddcba3451394961d7c43888630c1e190c28948b392da16c44b445138a261f2c20984110c66227c4a6959f0e0e57547a98a3090e3208c3e58413082218cc1e5889f129a281ca928a4890cf227cb5048638c6e492a430c093036120ae04981b49047193c51048138e22567a406c40d08261ddc315854111de254c8f048098e2214da3e9c40d08261ddc31592d11e351d9e08381b08ebf17944bc85d90b561d7c4768a390c9a1d1c47f885d2f4a1d9c3e9840d13b202143b785488fa7177c51847678bb2177c3af8a390c9a28c420984111e6e292a3afc5d90ebe193c3268a108ebf23dc2d58a390e8f104c207813f0b051d063b7808484db0c6413647198b9e2aca37dc76f0f911bce2e7978e8dc70adca3383068dc345547f3823322791b668b7846923111b3e15b8f068d8f104420988348d6b18ecb0b91e1020e255cb2693e08d671c6c1a846af877e47e4b1a41ff8c721fca0f6c1ed03fd1aae329849d03bd1a9e267975a867b0eec1fb4035806a0cf2350c649173d1a6e33286630c921a4e2e18b9e8d070564aae81af01ae036c24a46179fd2455c119913e8b4f3c144b84591a4224ec22b9c0e90adf092c052420d808608322b0c3a3240d157e4b89104848b1afc37f835080bb091402e4539848a3bd2045c245011514d61228a0c8a430914371450f848a185a0e6c245039913a61228a0289a30914bc444c9848a27e224ec24513e5126612289ee892f09148894133848a04ca0b5c24502d5125612289e8891709144f14485848a25aa228c24511cd113e1228870884709143704351848a1a9a00fc245003d0cf678486b5243d016e02d935a86631d9c3f74329808e514a191d4f7203d0c4631285cd0c8e13fc79c402788da009ca18430f8f4a0002186c5cf255d0b961e98796859b3bfc93c42858e260a12164c6470a064a8a163c5030e7e03448609744850b140c31291d0848b1a8434d86930de2263c7fd8a1f01da0394879902109ce437210ec5e3235508660fb9126841f0ee484341ff9ede3fe20f7c36126e107b67b28f6f1d4507667df9135222e08c47e7412f845e44f207cc99f2251032e1fe91e50591025e1b78ef2810716b49574081a5be187a035c80121fd019e1b28eba80cb18947554061a8d2017e021856a80bb27a4926404fa7060cf2025c63f0fe500de2ec932880670cec19a83b6806312f42329447267e245a011c05501324f9a000c00121ed006e3f08f00801f1a7439640018002431c01890a5001e3ee49d0801b212a008c825803301ca4094025939901da019c01b404b8062429400d9095001e3ee40729025274200048638499091600de87290d727ae22fc91892a501d24012019c0232096006c84a93a1001e3ee401890a50002431c85a822f006e43bc019848b21ae164402f906e8067006c84a8031214a42d4117802320964e840078fb90ade00ca01bc01b212a00c485290b5045e003c7dc8023209600dc9d0849b068e00cea1b906e804700c4852801b212a4e840078fb90002431c01990ef066222c496186f70932122c87290d727ae008a019c00f271a3ee200dc00f1f72006c9c690ee8037006c825944b0065006e0078fb90036510c36c9103001e3ee427090d7274200c48528001218e138c97988bf246201ac8464033a16a5154264401b9d124392007c001218e003c23a8473006643ba007c031214a0004863804b0036003c825804f28ca4252027c0510d6a08c44ed400f8036012c00790b500624294a25909527020004863910726ba22ec41189828037012c00790b5006242940288001218e013c87e805d00c2512c34986b9212a441c118853926ba498489088b1030e096c3a5906f200a28ec00d4061a206013c87e86fb0002431c3568031214a1b44025800f216a014401481e7081a3b9402e944b212a08c403091070a724d749309121116222ec0c3874b100a204c10d821d0ebe07fc14287d911220d42030c031214a003c85a805d28964254118804f21fa000486386ad00a25b5417a8d2f0f2e14cc2b0926502fa0e0c203953880bb012c00090c7009e43f4356904b28d622ec4118031214a014400090c70052012c0c6807c809f012c00790b5006242940288001218e00a40278231212a512cc01904b05e60634883936927ed013e025800f216a00c485280510002431c02790952896412c4ed86b1220e01661799802809f00c48529103009e4394075900525c2) (q (ReplayFast.packedGroup 6 0x1631e83430786173c4bc8f59137d000e00183430c4e0e4440689688007203428983430c4e0a1c206840f12d257f47698ec51d96164c23f85ef0ae23b942078ecb000a000c0be8685029e0c649288ebe8d0b103c76586870d0a210449e87a706160c649c18ebe901b26241a145139142203428946cf8ede1b3a289c34312fa27642898a38901b0d0c32488a10c4e25f44b483912bfa04d4330890d11ea104c2078a39101a5ce43cd8a31139227e420189be91430d0c31388a112da25a4143840d081e3b4c76297a31d9525b61a185cf0b6e25b2450c3430c92189c4508a0313aa0ef41ee89bb07f25ea42d788a51156029c2d585cd109223c44f381c50cc6041c27b91e713f64e8c51a49bb86b20d944e3876d1375280e45083430c9216dc406862712d20e441c59507123222b4500482b8bc620aa500c9d91392596450048a18686192451c85b7101a27244508a018eda26fa450c3c3068619243138413081e28e42db950712d224344878391239623d442488a103a65ce4bdf81c7018a1e6c08380a7026a0de41a28a0101da06ba500c40f1d9603bc0d9848912a124ee49d834291430d0c3248413081e228247cc413082223e24fcc413122927ce1de814d0c9a3d2a4f7c52b2bdd27a637f923293c71cfc1f1952e93c314548f341e38caa05ac0f149dda3ea41aa4edc3b92fe526c620684110c46142450993a2935310b428a97df09b1267e2e78978931f1c4c90249898b8628c24bec5b712f924ee322893a92fb170c5124973881a104c3108e8f143525ae2eb90f092d3104c20886490d01258e2ea85689277191c50849278c8e288247dc5030cb9230e06d88c2918f55743ca88c381ae007a459c8ad2d5913b691a80c509d92036209840f1165144e5188645081a104c3108f9b0a2616bc48787b92ebd1e5606d95568b5f104c20886610b5e24341c5889e8ecf11fc37e475f8c4a3ebc45747418ede480a2d7c41308223cfc1c886808a27104c2079739245a3b1a18fc213063d130e2818a208687290c143c80d0a2619342d78741050e04fc4bc4287918e144c2d7864d0e8205344e483e5026a0a1c31684c306f25214a9d839b14961d9c1a14741850e18b4463840d0826103c2c1875f11ee1f2c4768a4b0e8215022d7c5b1050d144e14385130b5e25f42d887948b5f0a1c2d789870f2b230c4638287081e1044a1a97ef018a04d447d8a208987230c46387f5050e130c2898a3913e2292c2d78f530f2a24ea461c51313e228842808a488ecf1f2c3cd87668f2b253c4644287850e2764518840d0f2a230c2f08979124e292c3fa8085120e156c2ab89bf021e40f2493c795118616ac28989f10986258c51c48c38a2627c42618a390cfa1fd45248a21149616ec3e58633124d1e5628989f1098628e431a88c312f217842dd896914961fd4a9d87950f6227244c38a210f4a05347a1948720f525a62618a390a2627c42dd89638f9618cc52489271441230e28989f1098628e42de84f70a2e31fc4b18a070fea230a4b1c51313e2130c51c851718fe281c510863112c6249a3b3c413081e1d9a406c4c314711d1e28b93008d47041c4dc44c38e8e174c51888c70e8e0aac4b585db0b56130c40681111496269c3bb86a2901b20344b944c392d225ac3288639098613dc33d496b8ca225ac50b8a0692d71d1c2e98a3112d31d1c46387f50b562034525493b881a103c23c44c38c52231c3a385ab081a104c2089417010a1c1c3b784c2924b1a9cac687ea9187230c52548f9acce18cc9ff4747850e276432888f91492281c3a388ff14951d1e289874713e123fe31c87f50cf123e63289500918f0a1c4ec475f8826103c3af4287850e29222ccc8f914710a1e510893b0c72166446389251462171c47f8979050e551a492c2872655231e2cc85010a26104c2078411147216ec3258925118e232c91a88f5125a13b427585830b02199c0628735026a1e6c3d289b11392482437b8951219d258e206840f1eae3d049b68f7e927716644b1893b1495258e1f987f90b32292c4b194a91461258e3e58a21147218cc2dd89269277171c3e948a19142074249bc5172655249e2098411124a192c44f88c6924b1034207850108f1248e24a801f0872159a490c78d240522ce0a695a511434a5c2c14287850e145c503482388b24974345800908850c262d086e706111d9e363945e850f0a1c52444c38986258c2a045998a2627c2143c51313e2141c14384b90ece16ac289840d081e27c423c859911650a1e2898823050e261a2ccc8a111550a1e4618a4b081e52b4490874913620a1c869873f14410a1e289925113460ef431884b9081a10441ed83fb114a234426185992186426c07382872039166638380e70c72194c0dd81dd03c201c4a4385990fe6187c36284cd0016110a490c40d081e42ec865936d21b9208e28388229187103420888088e8f1c443a3482389fa27823b3ca07081a103c41187671d8a3b2c9b68ed691670ef4af547678c620ef41ee84130822227444f88c31156211c09a9575038a0d2c0838181036625e23a3c40d0822141c29b4547877e13f43b345138a321d1c1f9891f1472146428986530f321d1c2a385190a26194c3cc874707e6247c31c90af116628c447f8978923f176401b891da61619f247ec8fd11551d9e39f89368a8f10342098a4b1462) (ReplayFast.packedGroup 6 0x494b634f958dce1b6c2524f7f887e1b147d54f6f8e0a13a27b2c11f2d893d5e2e78ad09e830f645af4f398bf23e6a79bc3db1a013c9670b811115a117be2f790da93d318fc27446819ea6170c340413393d204ca742d6bb1d0a5b1a789d1cd1c393c262e68b749e0f168c2cf815f2789030621c80c109b53bfe48788491b965bdc69a4efd9aba5bdc729430982b6195418493269deb0f8c75f4ef1a17e3bf48674eef837a5aba773c03b008a06c2772c04502613b8e69f81171be939d61de8540817339d405c801e9da7163ca7a82809d8f1aec2234ec587ba3872357c3590d5d3afe32497429d7b028c25b416f8b8633420b3c16f02ce007a699d3151a661ddc6964be186be2f8275dc60528193ace1d595729d470adc1a44e759cea007a74ac203060d1ca6b1087289d1f00548884e8986ae0d8c6924e87a23650442b246d98db23f9a73ac86d256539ce12482809a77058400b4a3782be28da5f4c5c31b6d2b7e2e78adc95ab170c2e78ae295a7173c2e18ad29497170c704431b86ba0c6a524c6250c8e290e39f8a3b8cba28e6be68756946f055400f4a358e7e2b72518c35d0426267a007c68f001d28960bf90509443445472b4a1f86c6043cb184a1386e22846aee9672941b10b42ef849e940f171c3be87c88f3f09ec8034685a22a1a123b9c5c3192d1d861de89608a3f043440886890ee6147c3cf8760907f053c41f8006849b0a94126872c94071cfc9884a018ffe439a4fdc919115a5c624fcc2d50f9127c6391871d06a1279e39f8f5e93cb0f0c0e349d98d1e4f624eac5e510c527262f083b2938f18ac3178e10898b107c26249bf86b24b124ddc43109b525261ed89489363203c48049a786d21f224cfd099294a42c24c8c26704e20eda4c7c3d91b1d26263e8927e930f041400f48bd87ba2e9a011c3dd1179000e001802292b7000c4ad497d80065c024bcc0031e49202e001880a800f000c003481180062042401c0031005240600189008d13000c344480580062012407c003101d201e001880683db07b47b24973830e41c24b6c3bf07b60fd445287cb0e2608fc12f92bc92d30f6c75e494987b2330a49ec3db1a2524ee158831a924f5bbc00048f98c8e2b52142c3c90509236e3238e369143228484b48bd87b22d5a450c407210922762e7813c9083173cabc480d80f23f323e9c5cb0eee52647a940678ef2019a3d3c2b705211d9ea9a822500de4182379c403260a08b2367c90323ca0cf204ec3ed0d5602748fe46c78c9e1cfc06892a924ae3d7a34cc5f10bf61e34b6f856b0e0e5252343d7310e2a02c4a93838f2c2a5baa342c5e921e11a06b9e8956889b194c1f483cf0fea264422688fe8c030dc44c745af86e21bca2ccc3711e7d164e81a92291f3515061ed92a28a27140cbfc44c380aa031c206c849129e1032209c3e30a060344bfb4411914624344a683f9081f3e543de8f9c881b000c1e586332cce071ca9289e4872b081ca4d806087173cf49d143438a02199a18cc4312abd001631d850f08724f82001c343124e000c406800513b228c43e98a4b13f226fc1a18627081a104c7cd89730b5e243c083834b06b223b44e486cf0a81000e00181bb06860e543e7863d0632281c2618a390caa149430f84b1071616ac2e785cd12f227c499396bb1d2a1b9c211438b898628e429280030caa144c1ca800513b20ef41a186270826104434086610b5e0e2c1c8840f1231130e2898395000a27641de83430c4e104c20885b72a0e1a042d7891907220dc4207c359115a28044bc43198686249c1ca800513b2000c1a18627081e104418c96df137e4dbc1b289790b5e16dc51c8a2109f6236c062955a872b00144ec83bd0686189c209841114961f2c1ca8a070986144e4938342872b292c1a189270f960d0c313841308221a042d583948987227c423890d129a134cb1f8662872b0f2c3e583430c4e104c208889f11f2211c486894d020e134c33191e10fba029c27b876f0e0e53aa001c003130d0a1e34c8918800b00140018987280228e449d83430c4e1034209840f082216dc2cc86812aba3b4c76287671d9500161a1899f0686189c2098411000a292c3e589270d010016002834312f20a1c5188111124e25ca143c003130e0d0c14386550a4a249c1c5c63d0006261c0dd87cf0686189c20984110cc21a049b7890f071626fc42481c52dbe1e3408383190ada0c8450342878686189c2098411127628e4330868126de2434487839107160e544df888f109207143c690d1020e22f2002c99f0685000e00183430c92189c209841114961f2c1e588f90c0222743638969020e21444ab890f0b56071c8f087dd0cc6029cb1f876f12921c1c27b8a0729d628c2001c3430c92189c2898003000a25a433083910716243448795fd239621240e28107050e175c4bc93af255606044df89c90b5e1e344dc89d8850f0d0c31380051da625a2002c003000a241c31e8513068619244df85cd13e20a1c0839613140e0c64a9c923313b20f541b289a707ba4dc218cc3430e0e26c45244287920e26fc1e1863d0686189c2068413082207144238849113e22941c88f411d6659642b1970313b1001600283f3050e1ffa002c513000600141a186490b9a18f41a1862713b227c452483190cc6243c42481c5020e584c50395270556269a18cc4c30685)))) (q (q (ReplayFast.packedGroup 6 0x233c43c9512a40f1cfc5c9520587be084cb8248cf8c4623c4467951aa3f3173432e51f586be5ffa8f4c7171cc93ec6a9380b12d25330609a92da950f0f1c42148dfa8d252342b3481791be0eba010c02119ea00840f88a871c4a330475280c50be217d470785030e7e13c440b89131eae1992660c5f10bea383c281873f19822e22543c0211c1e2a1c2818e24950f07c40108a871f62383c7528e250e921cfc883c0e721c13ec60108b889b0322e44804adb8e921fdc8824a8787c62a1c56c8fc715912a1e1f188411c1d00868838020915f173c2e18a868387191c07ac8df1d1d0086457802103e2360407a8ea5018a173c0e140f58ae2173c53180f523d122be56d86230c92198c487894f004236042e788ae9b03008432b87f721ce43c4a1690f895b72b6c31186490cc624348e592a915bd2b6e32486230cc624348e592a9121e253c01081f1055636043118adb121247d26c0c6490c46198c48691cb2552195c1f28d81079a0dd4b294d81921e253c7d84adb9b0204f456d51f598be04f454251e98b9e29628e8c2ab189945c62e685cf14ad3ec66a7953f1c851c0e38184b6951f01d424245ef8e221c5454740a38e221c5459240218042576c05143a1aa4e31a2051c0210742195c28d87cf03e217bc31e852501460e84332890f1092244c497890d239645c41558fb1200a474436385231929028e0dd86550c3e3a9405184b721ba1a3494a45ef8742195c2f751db95e61714728516f86d60652802d527164d3ec668e8b3d189a3bd6324838a8043441c0f8802122de3bd480290e6804307c40108fb11dea40168ed8d1d0b9e199448691cb2009476e2e78749055603ac8c591d11a023d6c62651d18e7e3d7464a518ba1d63d8c801848d0982430a7d8c021228a07c2381c703076d070e31181c3121a198c3238adc838748d456e864715e63d7c39f8aa4804300840e185cf1deb00f456e890d0d9b191c74741c38386175486d41c380421994486803d121e1d2487081c3018a462c42486231dea2cf475f8d0b070a595a0e1d18b0e924384332890f10921b3407780a71f62070a77ac73f1dea2e528c5c665121a472c8b8cd1d200b2ec49548e408387070c6854fb18e7e070c71846cd8cca244442280771f62342c3668bd29f631cfc7188c1d0d9b0444b53403da3962a9456e92a914c900860f8874908c61f3c0dd83e90caa438475281df2ac6035c0b58021011e3ec480286cd21b62b5431e8525086a187cab584b70dfe00f40f646cd8ae2165c2ca800121961b34ac75005aa6a101c802516fa28a439a8abc5c3153545160738ea496e72e142858b7292bb06044ae4fcb808a3f2a4f9c3e113e526a631d89a88b2306842c84a458462291279dc62723153a3e3118f3a97ab0dcc5ea42f785ee3a3a759c3d11d65144e32385128d570fb43555143885a4a427a0c3dd1e813d2e1ee8f4a939f06b44e7441b82fa106a597c3db07ba2cba89ec3db07ba2cf2896c3db07ba2ce2895c3d91b29445e3129116a24319248855117877e0c3287bc3bd0619166646f8f9083e307c470790f715a21664889c3db19e9166632383bd0c4e3d5c2cc51118c4e442e1de8f3e83e3441c0f8477186ae1dc2883c50909f63902420c0d1108143de87b8db4a2070f4c24587eea1ef07c4877c4fb0a1236f2872d0e51b6213ec6de50e58a0614246d450e3aa4e2a4286bc647172943461de91c7030255d2863c0f30005426e3238b9090731c440324249848e092425b40079072001a73ac3e31f8d017e936805e99ff549c63d41f183e21a0467f8cf507b62b4484d8e751c19426e32386270cc63cde48c88ad2afe305267fc1f119fe1a0241dc90f109220ea67fd09b154a431c79b8e7519fd431e32383bd1a3e39bc68e509ba13643061ed83bd12d1426e56e83db0c46191c8a28af49ceb0efc4b4c5cf06e25f2a457caa310262a8244fc3db2d5907c634081f119ea383c1de862712d120eea938c4c83e31a0484d86810c46191c79d86570ffe20ec552890f109207c4b398cb9120e342a41dc6230c8e39d23b8c3bd2d991a0666d87490cae1ffc8828dc10e7e3772291c7150ea903d63e584ab0c8e188c3408f3b121a243c44f8849129e134cb3388af23c202bc07a81190ee220ec29150bb87764b1285ac2251f89429665787111961428671287691c4d427e2d78ac8a13716bc56e424f896a093a0f1d53503c542560d08f769e670f9479950738076111a0f1d6852cd2078a136c6d504d9289651290728b4b10c4250452b8a5616924c4c3e5131142360d0819d009228da843c619076d414611190508fcb1f9438e949694e7173c539507b894a127c35d92cca0df1a3c90c41e3ad0a58f40f14bd586be0dac5ea50518f560d12295c52b0f5d1e263c485668ec71b9c3b1504b8ace15a43c4c789088540f612380a49f97485499a87f28e0b18f44f887f30e0a108a128c52b0f5209427e1d08b1f863f2c118912a9f8708d47e1422fa162423c11790a0a04b00ecbd3412fa2aa04bc894501d830a3e620bcc1791f323eb40c78fb2a01b1a2c806500f90aa472c424894f121a5fd2802d0ad1f6208cc84f4ffb837a498a7fcc6250c462b3a7fac2d7103624627f4c5cf15793f1e0688ebe9f7f170c6e547bf9f22237c97a43158f7e0c543e44d3d9a7a0ffa7acc63d1eb13ee6aca89189f57) (ReplayFast.packedGroup 6 0x1cfc27e84ab0e2218bc3e5864f07c63d7ca5188dd11c60e24120824311a2253c41a885d110a3c7ca74969b03aa0a3401786b10eba03dc10a82171361225e3d2835d029a59fc44b831ea6470f0cb7f5315aac24a02957d52512aa21dc0589512a33f021c00f511d9cc222ec95782a7077a4c545d68d190ffe4c8c6c889bf114621f4447911d233e556a88ecd912dde30c4b28911ca6473464aae919f9c7a1d2427e873f01ce467a98acd190d8e38f2982c5e7036541ae08b906aa5f703444f352af9cc238f49578caaa5f322b419ec36506794bce09a81b6a5e30d9496252ed8236048400f506b8efa41aa975d2db12fb1d5c39bc73b0e6e25f2974c5d727a14b9618287e12af94b861ac89f2a5bb14742d88914a5b71f242bc87c083d7001c08c41e983d207ac44d52d59e52536ca5852d38c721fd433d48678a3a219a968c203003d4b261b783f69113192c44444c58c5212ac27c84c4a58f0e041174e7f879639fa95fc23d24954af6b7b836127714abe31887150162549ca4f8f1e917722ec5775293856e0c1a45dc8bb25264aba95dc40125720dfa949caf305521fd494952afa55e2bcc55e8ad10d0e2a42957caf3157a0a9c5688aa514f65894454892f29c22b7225fc753097e1d5a900c519123d43d6000920121e94a96a2d8280a5470f5439186b90fe545868b0919108ea3f6294ac72303fd4a4e3a49105146a2a92948c4b712854a2e1b78a7aa4ab129c36e849ea43f192c4f348bb95a222ec57a82ab0b122a42860c0f312b522ee5778abd15a22bcc57a83bf2a4a25644569279154a22ec1ee94ad14c942866788cf30ed2310279bd0c1275d3c9690f93ae92831e944a048cf87723e3a1c2c5cf119d024634080211c3602446da8f371d5902460108681012235e41878e1a81231a0401090a1070a2e240dd83cf0f9e0f9470d86271d5a243c42488ed275e351c1ba82b72b6e024470b8f25075e552c644876f04ce0c021c2c3851c353c761548cf4870b189c7568f1d121e0e144249657275e071470b928b1a8d428601086811c36389c3128ed9121e253c85082ab19110246b6f878d0e020c040489254a4e318f4926c78d2dc949061f087a52481442e8858846a45b008470d521f821e0dacb5451ef87da36528e6d527192946068e690ba832b0d8c0ca510b91ea47ba860c10f2d513b663228ed89eaf14247ab838aa13f0f44adb473187b61cc27f6c37521113ee663c8e6f18ed1a1632b86849eaf1c547f6465f84ce197a73ac4fb1ce93a664a788492bcd3a26125924a8f6731a444f8cca8d333a3c71b468180421a0434c86230f6619142dc88cf9f7219823d9cca511b6549c424890f243d1a6631187b30d3219142dc83bd255e0a9cbdb46998c46233c4c78d8f077a0d5cb668c39114a22ac724884911a223c48e381070d323a2472e46999cb614249d186650b561a62744c357077a5b344528e9912d1233e7448f570c8a16e4330890f1092442c1ec88ce9eaf263c7ab47b3a13e1ecc86050f7854e2cf23d9c6230c8a16e4330890d23965e9487b82b707e6195c9168b0d17a61ecc8c0522d8c4619142dc8661123222b4abf50f787b643da860d0c123a30a9c68950c1a182462e27d8e36a13f188c84f918b0c8a16e4330890f10920a9cab68cb8a317188c6ab93af1092243c3668e36a13f188c1ed8f570c8a43da7abcf731aad38263d28bea82e7100c116806f02e516160a187a50b09350691689128d0335043228e091bba0e2c63d82a70d01382631186450b72198448788491eae19142dc838b213e0a0c704509f8a12195c8e887491eb61cfc870851b01d6462a7adc2ab19293d5ea9382ab195d35060108e5b1ba638dc7ad8d409c1b0c3c5af4e0987160aa48e84d4185563292643c64511b531761f18f1c804340140108ad096a7228cb56496387b235e24aec6252fa119061ec83dd16a5063e1de86270c920f740c786611e7e2574afe40218c4e008480292471eae037cb428641249a31741b883bd07fa22ac47888a51092321c1ff8d7307b2314c9d791c7020e008406f9685200a321c1ff8e09213e3504292863d08161e344b14c879c1644ac323830c98bb1f3c1f79691026a5a1432a81bb18da35842e783c70c4e0d7cbff8dab0a4a18f430f8c5d1092243c872866498bb18f463683c7275e071469481070f1a5b7c938856c8c833d5c01080df2d0a40149238627054e44841b88c5d07fa22ac47886410c8e382c74e8e0c98bb320c6438c5d0c8e0f6488b51219b6631b46d885131b513d5e92390051b6a2e247ab83dd06e2189c89052299f2e48a43b4528b820e1e344dc527f8e2a376a93ec6471b814016802865513fe0082938c6c10dfe1cb21d0c3d9074149961df8e6ea00b49948028a64a4d30aa455e5265a48e19248028021157a2bcc9d18919115a3db41538a90a4c7549c546526196461c5c5d7524b87d64ba279dc0d901ba007a0c7c3bd031e3cecaba884703123a6a0c7d1c7077a3cec0c79574a00b4934925900517621424beb5005921e2124802524ba49a491c925524d854e0082925c6490c461904486890f1232472c42488ad19fe43448e24aa7870642dc1b3c42906ce2a9a923c2a9004148b64978758a44f1c543ac43a1921e21241d0521f8c46190290cc90f1d1e3902467d3af1a490a1639f828490f30f1c05887150a12)) (q (ReplayFast.packedGroup 6 0x3f422d4c06924ee3bda0ead043206e061c7cc413b80160024ae4413999525c6c63a40898016569a02dc08f0112007a02bc0570556016a09bc0fb25cd016e02b968100b503fea9a95d901dd016e02b82a700ae0aac52087ff120e07540be8ab700b604e41c08137027626d489a8655247a550c11295d900de16a40048fcf01fe289209cca410ffe241c02d81d51442558c0be8ab70bd204e4726914d02220bd482f4a2180b61ffc02b8a4107aa1f3cadb826b0fd926d60be87b12dde17a409c914a8f3f26d419f413b82fa2adc09d813704262fdc5098c20827733546828cc5187104de6b38cc5026d016e02b82ab03aa05f402d960d07021ffc85b41379872361a02dc057054e0aac0ea817d0ffe29044838ab7216e2b84510805b047a241c0ea805707aa09ac3f682f5209a044456b405ba16e3ba45208057056e07541ea87cf21724c24607832b000241c409d8137058a0f5402d87ed05ea0bcc826828102fe03a47dd405ba14e079c12982750f3e425c05780ab100e203c435886500b6080487c899927e64322570cb6b17325cb461c4ad79a0a392ca5f8e2a944336bc5978a20827305f409c4a4194820aac02b4a4180ae0a9c5204a9faeb64a92124c2490c3d29066ec8e211a3235641ed88dd03a9288661c8e12836706cc0d780930bcd27be0db82f5036126c60ae81530909249ea848a0683ab015c0ea82ab1bb1075649381d4933f556c9e688c2924f015c13f83f30ffd237eb12836f1e15233eb0392a883ab0fcc0ea4891adae06ba419c3d32c5920be15e811d29bd1e9e06680c713610c6e419889106351c6e28788de80af015c73046db8f560d2226fc0930bc606e2007c00f0f5d0b5e1b9914e845b0dd415b97790de24d4c36d822c84c7045c3be94dd1e5105061e3953280af32ac16b814100ae0fa4131940106f60aa43d3892684c7015c16b83e904c6249c34881e30e920b6cb5990a285b7594468c426385ae050402b83e907a61f3cadb9563056e0dd43ca8409055249c412187490bd2098c31f95e505b6137c0b1967c89bf143c26e84df01da4b9c0bc42db8bd22b5c54f8ae515c21cfc2d890ea82830b5c16d805728020fa4493955d02b247741bc80e701ca038c0d786030c1e1a0c4b281410522136415e8ee485b7015c1548057105e18fc16b874905b60dfc38d42dbaac6356416d83cf1a3238f472b836b021e1cfc2df90b3209243ac20392870fdd0b6e56b8a9f0e7e441420382db14ed20be02b82a904c5202e0b481630a1d1c6e68c8c31146236422fac3c7056e0714bd88107014e4224b6b81b928d2179c28a84da8be314542f19580841f1df408b96f724420b720a0c20f02820b6e0fb83692e510b5e6558bad00ae0aa44f742639a323d74710425f880e267a107cd431eba32da02bc0571bb105065e78f5d182104e62df8a2080af398465583bd041e015c09c97092d5a2294424967307e6050209cd7092d5a22946ac8363021e097c1588d9082131e34b5d4057841e0fcc02b87ff120e284c7264057877a083c02b810901be5a140e58e57148235641b181391c79042610783f31a320f6cb5688a510920424b398141acf23932084c20f1ab234643a48e3d0e7e0d8c0be83f30ffe0e0c8ac4057841e015caf096ad1146472c5d68f671e3d015e9aa8283041e05f41f983bd1ebe1f3c185972d02820f4c15b8e210c7e5ab49a888a50e0e1c6c43a87ff1dd23bac3f791032496497c2bd80a10d9608f48538ab7204e098cb768057043e42dc04c802d10d60bd44038109209905060be83f30ffe2a9a09cc3fd114e21144528887114648d4b9085f10bea14ec05680a9021e0a0c0be85bf032a066409a81410272200c408880b103a20bc06988cf071a0b6c16b873703ee13c4280807e919f0ff445283eb07e6097c15788cf0f3655329aac9ef17594d461e99674a69b4c3ca8f84dea68f024c28a80eea67f0ddc3d35335a58a3462996cf2929e24c8a28fc1150a3d4ca62dd87c6841f083c9c38bad07de4ca4aac8aeea653037c493955d15dd249e3d889271b214af615a851e9f1f16ec7c748df89b6137421c84b3003d083e7b383dd11be5ab445191cb03a607444528849041e27bc14183bd15de29047ac8e4d0c5a07140e380f3022a000c1ee83f303aa18fcb5688a32396074c454892f07a61ffc91992978e0e0d3246fc20f07e607545778d590c7e4a5c7268c310bae14940fb88df07e61ffc84b420f93de0f741f981d50c7e38cc10796ad1146472c0e8813515de395cad28d9107d60ddc15b80172cc25b948c0c22326ad083e4f783f303aa35641de820f07d60f741f996ad06ca22a44538f4b10e620548c0529787ba085c61851818ffe4602107ce571ab2083c6c85181826a18fc72b8c3125b607dc3b7823704761fac3f7821100ee1c84a8f839b06924d8407c49efa302346241fc78513dd17de086883e84bf221c42481c503820b5c16d85f704b6095412f485b81a21cfcb99885b262138ce326864f1c6533ee06480c719f53a461b88e90a3035a7471e49e98e4227a288ec5010eb13dce2d997fe9ebf39843438caa9e3f4aac6c848dd8c623dca42ed67f252e5cca3b0c0932c310c26184955a8ebb4bb40d74389a3024aa20eac1d51c410d363ac84e70ea5090e3f095ec848318c43b04217877a4af210ac34d26e1075688e8dd881ef) (q (ReplayFast.packedGroup 6 0x267e7b68a7c8b5f16bc52942e199a23364b9b85928593173c8ab4061859201841708cb9061a336ca00837b0f62344c2db8bd31a3a332c680835d0f4a140c8a59153285a451a170c061059232e45ed8cdb144a2a941f486570fee0aac1e6840906ea06ec7768c4d1e1619544cf82e1228a077cb2f863b24e60594258872b0e35289655282ab159a28946264acd879a5b7c4838acd1e160adc1ba8242959b1f3c0dd8cb6944b0f3432b85cf133e3c2c2f4822d21d1267e2e783c707d21954ab181df026a332c8fa8d0a91330adc1ba88328d032a4c3408cce90ff1a5cb7a406180c221fc44c899f055631624cfcd4f1ab61cfc28186472802355c2db8bdf0eae24a4499887d11ae4814062955d1a49226643f874900c22ab46a78d5b0e7e441420390b306e62f7a43fc061059234d23c7ca250316061481c475d9f4e3f3c0c08fa28bff140c7af456d8f4a0d7418f88990f8d133e1ae87c6886f528c2ff887e85c318ec93985250f1e10dcaf282e10ad90a269318acc80c30b2432b84cf061a0a241f483cd28020dec20482ab0ece1d7409a87b10fee267c322862700c22b266c18d950b6e1cfc2818a3a80c3191461b8ac90e7e140c65381250f1a5b7c18287072a561d540308f711265329e32297710cba2434489887d11ea24bc7ad92052dd2309a564cac9186930de5648c1c933f1d246c78975185a0d74109913091071cfc1429205186d1d761bd906101ae036c072875c85130c346b686571b820a243d88dd30f4a1ffc6ee87491c410a266e0927d07be195c608899f1c96556c2ee808d1b9603146d384ff17fa39dc1098ddf051231ec57080bb0406329a144c627047e0a2444188f11ecd3ab62db976691af23c446b91c90cb92b261ae82131e212a16baf88f68f7f2b244848a848ccf1cfc6e044cf8c4e0b2475687bf099e2af43238af3146a140c3ab893311e23d9c32e8ac715aa16dc3c68aeb2d76491a267c0910c8e189c32b84cf2cf22ad4330890f1092372c1d78ae118f5133e15583e9012218fc3238627099e13dc28184ff186a32bc70285cf06e60f1c3308f91121e3944424878d085a5ec40e280a7020e5b6c95644cf8122191c31386570cc6243c4898849125e3d6c1e383af038a041c26786671ca1133e3a4863f0f1a5b7c48389b90ece3e648708515099e590a7ccc73f186a36541b98213080e42627adc667195d1efe75682c90f7e3d6c55e4f678c8e13fc8fc461b8c365a5a7adcaf515e60aac1428a909367253c42483cb09a6599c3ee80a7020e1c1c4d947bf9eb6024432386271bbe3fa41e587bf0cc2372c48789131092253c49784d32cce1f743ed80a7020e1c1c3b796dd085a369c27f86671bb93d6e32b83cd07d21fdc3a48409220a0dd439f8767186a59946ca4ead85923d9c56e8dc101220fa456f8c1d06e63ab47188f5b1f230f1c1d797ff109204d448781df0c863e42756cc1d06e61f3c0dd878d240632541e38ead1c6e32de32a8cb71d4a049c08f88c29d5b189c756890f1222212440a81c52e76041c3d289b91b053d9e16486570fee37041f483cd081230741ba8d830ece59927b1c3df2cb53d7e39f8f6285933d7c1648cb89ebf0b246a78aed1ab52cbe1ac8b2e9e3f170c6a94aed8c8e0ef43138aec870b041c07281b085930b241c2830d2f6e3c2c0ad8c11133e16ac04681211a0206bc323834b22213c2e3d8800119961e946894e4b8bae304267bca9b1a0e2b9467b4385954a189c1c28d0086af0d5c6654cb78c7e32da71ec5ab15a62afc3c689a89c431cfc8e14e138dee46da653cf7f2eb10b26164830d0c4e329c6c38e5b1b1e19cc45588f107fe38da6c3c3db1a8719142db8a26994f0fcc32b87ff18221774b934969994a1e9463448db9c361e946bc430d87da4cfa164cca705920ef431383db06e2314c4b4830d07f2191432388a51092471c0838e3111b63904b63850b1bd9236e46d862707b60c345754cb78f1a5b7c2928321247132a628a86b49377145406d88c30a1e26ea47cc64511f1329e1ed809100422b445758af30c46142432297969843024457a42c9877a189c1ed8af305922b72608c99f0242267c0ad808d03612f6e0488aa4965f1e947f84aed8a061502572c5030b5d2b8631f872726a12ade2e685c31be90e1632383848f9b195c3e685ed21e1289e31391e2930f0f8ca6b49238c76248a4b6c535105e143a10bc3dd042d15ee04681a7130d032e6ac805701960aa4730857b156d1b3e98f934c8af7398c68c8c31078608fc48181f70e264c5a261d08b2a3e289a065c0cb1bb10d8e0a9970a827310b409c92ac85a70f7493c88a3114a472c0e984c303a10b2e1ee82578c665f42065cd5900ae032c73141398962136cb6189a88197032c15380570ffa1d24b7d910481970b4c065836106c64e1c06f970717b5032e169857b07fa22944a788491146015c12b80cb0271095e3e583b9194e18ccacf91e109a6599cb90825705962bb444d8965225515ee7308d1912da32aa169d72d0af60b4c1dc82a7266a482c452457b8af65cb4169457b9cc20ee4b9687cb07f622942bd8ae10d9e2c82570c3b907f6229445191cb0d9e2b82169c3b905a52b86647925903a2074c56bc0c900aa1032169c2d307f5219e3158866956f0aac6554a4188e23f72510c39b27e926d6006800902f511c68b0847108ee) (ReplayFast.packedGroup 6 0x164c6e388390b9a368c74290e51f8e36f241cc6251071257632485f512ba189c69e8dbf0796170c2e68e6f1b6e366c7428da892bb17d41f186490d3e189cafe95790cc20154063890f129e36fc4e888bf9206103238cc6810bea1c6445f895d0b8626b47288f59004126b60c785c30b9a39447ac810915852576313955301a2390245fc5f5058e22fc43880211eb23d1c2848a4a917f17d443882c707c61924313818f077a3d1c83283fb0a16228c45291cb1092074c8e2977d018e033407980a7005638f47ac85c303d7282c0f5487187c6257238cc6810bea1c6443885cf0b862ae47ac8dc690e3189c41cc3e32af203446de47198bea1c64340482b9a7a370238cc627105634f438c8f5917d120ae6e0869fa552140caaa468180c217d43408ba316d22bb45c6468180c217d43408b7117620f6c34f882b15da2dfc41c8b92905716ac1ed89ad0a4a2bb48328f09020e5b1234fc3db0cae200434f8021077a0fec45588f10cca14245b985dd21e11a7e1ed862715da0ef45c983fb2e8e21c4455876f117e23c4b5d89ab0cc91a0603085f50d3e0f6c3408f5910562e6c2e1909b144d20ae3408f59105626b62e188bf95da2e2a415c3db0e77435c513469f80c22dc2340c0210d02248452d869f07b61cec5308c5317351cee576882a8d3f2db4313955116ca1a7c521468180421cec34088ab11e222fc08491710cca26ac5bc84ff172126ae281850b16e922fe52d8665117e29845098b9a917f140c415cb8b1426296239dca5516da2c542e783c70e76595c5b396df0e0e17fc5b2473b9092243c34f97d68d5f2b9c88b8e588d3f2db42818b648d030f6cb5683fd06e229422fbc63b1cfd090e1de862707ba19242e18f9b0486554c79f95fd121e033c0648359109217dc0e345f5817232e2207ca290126041c66081b685c3041c53e42c987c2192431286612bfa55e448781491092103404c84d28487189c1ee8649121a243c8e58849238a074c8e3977d022a043400140b9859202e41218061167a192417082ab081d17c6b6b91de881f0f2c1bd812509be18942f88c49187e39bc28585cd1882198cab7840f121d17c61bd812509be18942f8890f0cc21734672851319bd17c62c486250faa253cbd990a1081f1dbc4d942e18c920f2c2c98d0a8407177451440b980c20b241218b3d0c9218940be80b9135a335c1ee83bf0822164c8e591c503a605bc4248851114a243c4ac840f117d05be02a90c1038902e603082c904862cf432486250be216ac2db85cd0b860b841e8816f07ba0efc8c981d103a639bc09a80c51a1604949fc85f506ee422441581b50406337404380b88beb05f434085f519523382340c055077e32fc4d597f3028a2294424895a8beb14940928fab274a32f43b786ae82df05bc5298ccd07963a147378cce85c3192431287d505c20f741df97d11cde311461f8c431f563102170c68105c2294c7d58ccc8be319243128661121e253c34f87d50cae20044098f532b3e47846678cd10e0e1dbc2f897268b5f02642064243859201842d78b3d1a3e090c2db85c30e76340c3b68f0a84872a5c324837b079a195c7859485056e1db415582430c4e19844878849189a549c2fa8cf4952f189c15586490cc2243c424890d23960dec1e68c4d078e549cbd881c519ea029c0838a7d07c2332c549c2b702c2224253ec37b079a07440e98135018a06bc4488087011a0eac95981f28e773d6439d4a25805607aa4c5c3c72f6202a42fbc1c5005617da2d7c2c900c216bc4c58a25152629f42db8d10952716dc6874a7d8c9216dc52985cd0b86338468195d30eda33bc66182872745294e2db8cd2944b01842d7898b0c92336c3138661123222b4b128bd2933f0534920498b96562cd42db92d7123222b4b128af68b5f0b240308b3d0c9216bc66c8d1b133e17342e18ce71a123eac4c5499fab4233624c5ccf327462464456962517a125763248a268b5f0b247ac85af0e77170c68545af859216bc3248f5919da198448c88ad121e212448691cb0ae205f466d9553238a589402a91c72efa19cc079802b0132053c41e898b100d1a06667838b187916be32b8ae119b619249608919115a3db46264599a23a1d5c385870f0e764af448042c9997201841648aa5167a16bc15585991a3d16be15586490b9e1a043c685af1372041c3138661121e2124bc98c4c8b5f173c31385ae8d0319242e786270cc2243c4248c4d075e342a2cccf97121e173c312813d079a1664300c2b706ea4cea2d7c13d199516666648c3b2452331a164c06105921664010868101222a745508aa3152e19149324599859216645528b3d0c920f7488b8d1e8b33166405f83d10cae0b244008b2b152633642e786251f2e04f44878cbb129e0adc2d791e126763a64acf876f05e21c1cb6e842d2e4d16be1648cd919a21ddc2d74599859225742cc83dd031e18024aecb2b1526335c61e922919b118065508aa312ba29f22cccb3b14a62ce458786250c010b265ed85991242480c164876f0b5e267cad08a52933f063c5098b328b5f0b245498cd1178a554450d83731e5d166632b96790b5e16641648a2519ee192450d8919115a063c4cf459996562a4c6688acd0c9216622d7c2c90cca24344878919239621244568acd0b5e4714868899e959b2a4c61e83af19a1289659c85031661)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195cb298375056e0f342b8803d0f1a5b7c4dc83010d861bcc15585f10e5a300c9c8403d8ae2445401e890d25ad1a6e209813d0bea018453286270b6e0f8cafe814d156117fead2814d23962434a5395070be6196c92045f7879a3cca209c13d080617d40308412872f0abc1cb45b996b61da458944138826189c62e4413882602441e686570b720f941ba85f71242594a2fbc5b906ea0f942098091079a195cb2985f186ea0adc31d924c8b7315c40ba8b5f028616161af847da0e2101c83144138ae2195c2f485b908260dd423e87d50fee45341b98b0c88fb02443138ed91766243c42488ed173e0ebcb388741164d104e5cf85b90c8a5f9428e890d11ea16145af4403827a17d4030840308fa361c55c8a551576104c559447d88fa16e432283db144d11f62dc80910c4e317476c8b6f16da243c48997f1079621244a788cd16ce07140e387dd0fb6041c05387070ede5b7457d841d085a2d84285807908f9103e6d2850b1bb5100e09e857105c3195c3ff85f084bf0244575413d83d60aac030825f174e04f472d86490716329209ec0610bea07ac12f8ba7027a386c1bd83e30c92100c31385f71942396417086610b56103c2e68df88bef189c69e8c8d0806189c1bd83e30c920f3417085f70cc216acbb285c30126477c72344038bfe328431384028bff0f8c32485ff0c4e0b843308f9b0b9a3914ae98df88bff0f8c324862705c21984331850b2ee2574c6fe413d80c217d40f5825f027a2e9a2fbc3c7047e0f8c3e58903129a25544ab889b10ee20641578e832bf6071209ec627027a3284201cd3d191904f6313813d06ea2bac44e8d8e827b0f1c1f186270c922bac2e786612bfa04f448781351b1e21241f282b7067e100c0e286e926ae1a8a2f8c9070d0914162fb8cb084bf17d42ff81eb04be0184155869b097240141bd88990c4639d41f183cd0cae1fdca9b9485074618042f895f70a0a25bc71f469b855612e48028f5907c60dec44c85052a4e32ba282c6490c46211c42491cb121e074434d8661026a14142d581b70126170c6f848998c4639d432493a3121e21248e646018c0222642c48c652c8e2efa44ccd932c8e30ca300c6492746243c424894f2a4e204c6339647178117fe0f5825f0bea01841558b271eba2ec22fbcac31939097e0f585f704be17d430089ab0cae17fc29285d7024a1fdc92284391d9d17fe1bd862707c617fc72889c51c7e28c41558898946319242d585c1081e37a24e2c64925522a8c73245ff879a195c3fb9485055617fa300c6011357189c7128d3d1c1d18061558f590c4e180472885c311330f8c32495790cc203441708c908c033d643138d3d14ba34f41f186490cc20b8464a45ff8c4e34f41bd85ff1af628c460b45ff9a7a0f8c3248f9b121e253c1708f5319250b864878849121a472c1e397b1038a029c17045f783d6097c2fa85ff0c022b7c2d5862500424aa4209885523b614942fb46018c4a0f8c32495790cc203444878601149226aa300c3cd0c0117fe15589c50bfe034472186271472241cb6f8899149304f456e48998c9219844878875192a360c11f83c7113128e632486270cc2283e487884915ba38c41d78c948bff17fc4e2c9c50b9e2bd24e2c02115aa0424aed45ff87c617fa4d5cd7f138a1c622ffc6272af1097e0f585f500c2097c2ff45f18bae04942f84817811a467a12fcb890cae097c3ea8adb09072e5439f8bb084bf195c12f8baf240e2b6a12fc2ab1eb2189c31f837b079a26ac2d58a0f078e2adc101809304be04840db94852a725484ada89991619097e1018093020e06dc0e281612a42212412f8483102d26ae31390d70cc2243c4248b2706f60f1c0e2810704065c9c1e6837b1526080c37b874904be57dc40b873f21e5205e5ad96471611097e5aa8b0106ba084c12f45ff83d617d403088170bfe0aac59145ff902e17fc1558a508bff17fc0108a3917663a148b889ab14922e5240bc5ff102e2ec251cd7b91765205e313802114b2205c51c8b930ed23a142e7895713565cf251cc73f0a0628e41ff4a5994b2144c5314817902e2e4cb438b8a902f144c1ff8817173917fe2ff82ab164d17fe5d8802115c20424b6f91710e0e17fc5ca4ae1a1ae296c31383c70cc22e7c48788492cae2992566c5cd1b4d2b0e1e5859295470f2c8074aa1847e547254bc1250bae56fa530c0d1192929762e18e3094a755e4525c0d11b81290e2e68da493a3189c1f186492af21984afe80d1121e36fc4e888492f0e05ba507c5c3163925761e495510b2521c620e9222907302445734681812229722e2c08d003d0b1e72785c515e103de06880f683d707ac72d85f50d0207ac41c82c707c619244388627031e0ef483283fb114622948e5884903a64714bbe80c7019a03cc01588bf0a66046441b8a0f100522fe2e18e2890e321c441ccdcf0c4e34f46dc47198c4e0f8c32495fd2af2198402a80c7121e253c45f41eb8bea1a0438c883903d621c472083bd0c4e0f8c32492a901a221548e59745109213ec27f91c7020e10444ae89ad9c065b1c711495d8b8639420f5c3e30c920b1c4388627031e0ef47a3906507f6142428588a3114a472c42481d3238a5df406380cd01e600ac45281070c4e16ac2e1811903d620dc40189f50a4a18ecb638e7f1bd520e62fa83e30c9225746ed86250796) (ReplayFast.packedGroup 6 0x13466d895271092243c87786628293170c0a482a3855237720a4c6270c9219844878849122624bc10f83d30cae0aa43ff82eb0fe21c1c3ac85031b81043648788492f6202b4bc9810d015205244078913125e166210fc0250546134458e8025164a087c56144d189a20a8e2f38593004a17bc1518b9f2bbe243c86b8a1a85470aa42f785e7004a0a8a2f7c5e7004a2eca2f3c5e70b26189c1548ddf0bd30f1c98e45e78b26189c3248661121e253c1e48769263a179c1548dc68bcf0f2432491d68b27164c01286928a272e8c2898b8c81eb03d4a9345938552179c15483c70c92164c2f482cb1ca117a66e385131b6d179e2e18e2f1b92411c72745739e820fea290c94f13661dbc8f04505804a2c9a273c301002a0be2268c6490a0910963b795fe882f170c61343efa70608ac36f84a4846b3f9c8aa823522510be615b8221052e4bb2177cf59024a5b7c3c681af060a26d4a9542bf8c92435a14bc1bf1d110096013802500f73c144ff860f01be02342b98498804b009c782815702a227fc308860307de556406f82a90376195c03d81a5004a0f4c3ff9351120e43c43f786bf0f0a0b8c17989ed24be300c4cc850f268e307a012c0271e0a01ec0ce81a512ca0fbcaac87b1000227fc30880df055206ec141817d0cae1fec7dd9027209a0134012829705c60bcc177925f214e266436a886904350a5e32b87fb21e21edc884407b80f60f4c0138f0502ae27fc308860305520fbc0dd8657052e06e4976824b05f63c3214bc07b07a6009c4ff86110c063c141f7955901be0aa40dd8657033e1ffc9a889071f7642dc3f7904d052e179c84b8463057e432424684d501dd01ee01382a90cae1fec85b896507de55643d8800100f61eec878407b804e0aa432b87fb1f76037c813804d216e25941f795590f6200044ff8611190e3c140e581bb050605f42d5819f209a009420b8297212e08d48628bc300f6198440e890f105a2124798872a852f409c14182f905ce51a41db96a501de401c14b942d08b602648828ef1271e436220bd0b70f72442217dc2fb27950bae67f8db485c32edc3398bb4804f0b1401e82a7004d0b462738f60858f088c75142a3962a25745b34289973e5a64593425b87c22ac210fc647163501ae8298d62806b047c62d4027804e087c0488ff9006a096ca83890f129e2124397865705121a142f785e900d5096e04880210d022b2c41c8a8915d219247c3421f804e00842f482e0817b22ac478950680cb0f1cb4997b0804f1abcb9386af1dd23bb4162803d101600d428a90e70552009c2d580bd00b603a40728899200e28cc8138a5b115e2ad484b83dd04b62b4c87f806509ce140c2729105058e4364150829707a618fc3e683310a4102f6357851521ce009c32c85ab058a00f415480351f7602f406280e30536429c10f89070271087e52d8ab514e608cc7b040bd8d5e3eec01385ab058a00f4154851508c6202c25c8035204e03bc02680a7017a087c299842d11324324253849f003e105c01f80731331087e28a90e70cb6296c4578ab507ba0eec4b040278d5e43c4013849b21f1009e35790f10a2a439c23184b9058a00f47dd80270a66241c21685d5219200a421288b12586087c06e80e305360a8c26890a7220a3be486c421f9f7600a423184b9084a22c49618515204e03bc026841721f200fc243899921b20a749c49104804f1abc7dd82c5007a0aa428a90e708c63ba477680350506009c071829b052a0a8c80390a7220a014436882d10616492c10f886f1042260ca2b909704660bac85b42d18702217497190b6804f3eec878851521ce118c81380ef004e43e401f8491090e4d6484b899921924364882935f09ca0b4487f4027a1f200fc2439359212e43640139104913314a47b246b9a4aa129c37886b90d6e560242ec62710ba1924afe866107c2283c2818d9490bb435c5d886610a06283a405c24b01b212cc05b80a48f9b1a2c34689e88f7f5aec17a96c68f1f5bcc487475daf32399c67547418d0e2a22379d25305491a165418903159d17b6a2d977689af11b48be425f8f1e1d720b4c181203900d6162803d01be1abc3428907006a097c32282c5007a0a9c37941278dc24d940ec4035858a00f41f7803503b5047e1e38627038900d6357825f0ae20b1401e86570d0a241c01a816902c60a9c287869b093a049c21c811f0a2a1f3208fc11f0bda4f8a01ac6850c7614cc357825f0ae20b1401e83ef24220aa41c091d50f9a42dc3078463085a145495684d7219203a4ada8fbb212e08d401a411f823e01c4268472ba04e3eec026939f200d1a16357825f0ae21a12379c6f307963082379c0911ff22b64331890f1092253c1448c210f7e54942898a828d871cb4c02861e8d5f195c2f487fe84bf097c2f4c2c5055200f2295c52b0b41097e379825f0d861bcc32b88010bd21f348788e370a2a402428190e68bd30b1401e86c30de6195c40085e90bda18ec28a842d13fe3c148738e370c1e1abc40584d889a310b495684db248612c4345872a823f10b434d92ad09b612c44ec96c30e564f7c34586b7024e047c268849d2c951bce162869100791abe32385031b9e44ac35746c3858a00f434882e08d472bcc2818adc8d37092c95945f1829a5dd2209c0d110b9100e1e38fb0807b104c201813d00c21a6c1ba83e5079a)) (q (ReplayFast.packedGroup 6 0x5c0308025004e01ac3b6813d0ae23832012c2c5002e04f42db8627058a005c09e86450cc22464456890f109202e41f195fd028e2434abc80cd018e00d4012806b0a66009c0be80bd07c60b14013817d2f0e05bc0e281c71342289205ec89f13a100d61628017027a16dc31382c5004e0dec1e6806b004a005c05c83e3024a04f432295790cc257f4068890d026a05348e5824311220adcafb80e90c0229f46b94025858a005c09e86270b6e0b14013806b017a1db400b80b907c614cc09e86450ae205f4abc86612bfa031c486890f123205348e58849115a009444f80352f6202b42074025804e01ac3b68024817b0b14013806b0eda5b7c3c6801700c20decb1795b905dd01ae1628017027a15c4030806b172e4b5c487894f017a0a245d940bd858a005c09e857100c201ac5cb92d7123222b405c8149113e2dc41628017027a15c4030806b172e4b5c48788490c4e0524bc981072f62029ca9383c7017208fc1e98875121a23d432280270cae0dec05e8135173e2e24a8687a516be0adca4283e5211220cca3492230367187430d4149858a005c0308b2680d70b1400b813d0b6e0b14013806b0c4e005c09e92d7121e2124bc981070cae15c405c83e32bfa04d405e8919115a227c52940bd86f606ca035c2c5002e04f42b8814901720f8c3138a612af100961628017027a02e41f186272bfa0534abc80d118bd005e0138017067e2a5c1bb821f0bd2189c170806b004a02f42c484250a42243ca838512884b2e1457f841186de3a7205ecba5017a2c2a19fc21f0bd20b840358025067e189c2088b5d16ae3ebc2dc44118c4e19cc45588f12a0e144c5d2433f802e149401385d7043e17a4170862700d600945af83d90ce60d649b888a5176639fc31d8b8885c301ac19f421f80d614120a2c94d12ae472c40c86ae80d7005c162802700d6087c0a2876d06ee0b841de86490a660a0c0be862701aa104433085ab0df6541c72c4411877a243c48c8849115a1b54bb6836f186502f605e962485c3189c1de83dd0c920b1401381250a6605f417086610b5657fc3b784110fb6109432d894c8823541c65142e18c4e0ef4486890f1232472c42488ad238a1044bb6836f1781051610f83dd00d60b1401380170a660a0c0be85e9077a0514b5688a51092035436a8d9325c239620a2c21f058a009c00b85e9077a0f7415486490a660a0c0be8627028a1a0417091c50b561094208c3dd0c9205bc20845e9802e0aa42f442e18c924b0448c88ad2c4a0b8210fc06b004e005c15486490bde1db4313821f0cc6198434985ab1d5a13dc35a90e4843f005c01382a90bde1db463d890f129e087a2f7c06b002e0aa432486850c4e19642f786630cc21a4c27b85ab1d5a162435a95071b59196601382a9002e01ac34286490cb2198c3308ead2ba6439232cc913125e243c424890d23965b7c38386490a660b14013817d078e549c0e381c5015a02a420783e11ad235843ac95d30a16357a207c1d303a201540798119106e200c4e1814d13a501ae1628027002e0494299828302fa175c7ac8a9700d60ef420786590df7109436ac62507ba19245a9865b82de3a6a212c027024a212442888a512b25db47ce834b084919661ee96ad115623c431383dd0c9214cc3308659186641642e689ac8cb305f406a440f877a0f7432486270d0247140a2864907ba14cc51182c991462294424816e828b19241ee868103a647143138c670cb632b44d08bc106aa051445597a911e2419401583ff000501ae1628027002e0aa47ac86270a4a175c32481250a6605f4164840f079219644a6895723962064478806b1ad20f84357406b858a009c15486270c92472c0be806b0d5f05bc0e8406b87c201aa0b7d1cb0f96074c0f4816e8cb35ecc48487690ede4e946d8440f8c4e14942eb8ddb1ad6103c5fd838b0cc60d746d989112d8e4e9440a8a430df50b263248c5b18ee31e44ca83cb05923ee42e686588b270f742c94693aa0e37422f7c90d121e17bc8e5894f0d261da46b495a51b9d1a4e6e8814d1ad51a1662d85ff18e51a068e588a3077a104432dc67318cd103e2078ddb2d8e0e2c890465998d65b1c63645ef8c92243448791cb129e47140e883e11ad235ac4818c5a843f0aa410f45e9af8e241a2f3c3d916b9164e4598918850f021c0f996d6848706e40d785ab2ed5088e8528c88843f37743b48dde802f00941118017164d05262db8772802f088c00b85b70506009c0be8149193a269412140178446087c1e98593077a19243138661123222b4aba834b121e21248e3977d0056554c04c890d239647140798107026a0154013817d050e179c2b8801718d1179e0a7883d134a201a2c9c223055231ea111c0250b261a4c2f383f3004a164c10f83d30f9e009c32b87ff0bd22d7c15b837707d60be47a2829721125a7c3c285ef0cb2088c77489ec8cb3009c15b837704420fac1a090bd27da007c01c86e1161917be01383d306ee1f3c17c8f450f0a0adcb4f83eb02c234ec9a590511efa27b22f4c3d90e75179e2c9833f804a0aa45b84017856e0fac7a2801723020cfa2ccd527109248622c9c14905060b14013817d0b26394406ac62707ba1924b56904720ca228c45291cb109247140e997b100aa03cc05680a90232035441688368b2705242e186270bd105260a482a91b95) (q (ReplayFast.packedGroup 6 0xbba187c3b926390bbe04180f5173d056600b815905de34c42818d2a85df16ac0418627077a4c7410f428598e22fcc0fb84c2843f005c5a7415982b2195c50041598cae1ffc28a9726829310d42b5949b0091050600b8c5882670d4c3d293288107020c10a8141029204cc6c782ef1ba504ce0998083042a05243138141077a087caae89650f2a056464380d7127a20bc24a801f011a1a0c0d8834b0b563cfa10fc0171aea3484631898f06ca4dc20a4c1410266020c0a4821f050a0bbc6bc8c69199616dc43c8d9485df55743ca815906f2035c41785c50d050a160a08149043e01841e186270c8a04cc63d8db519b616dc058823f1b822ff427d81f70cba48ac12e421f92ca0aa46b641498c8a05040998083029255744b2879502b2035c4178495003e023434181b1069616ac88892d707b620ec88941498c4e35e46348f3d2a0d050610f8133010608540a48ca51c36374c15489751cb6462c21285232d7a050210ad55b01b6035c24a82148293087c0998083002e05244ed88a51156212447891c7020e0a12170cca526e2386a142c215190e1a6470d421582b6175c4308214843f0c2c2b8830e829301843488d568267020c00b814900c20b8409982ef050a344c1e287cb1b1e329410f953e850b020c00b814900c20b84099831b067e360c63482851b290c6e19f8cca85c318ec8ee955d0f2a056430780d712da20bc367801f092a0234b894133810604cc1708e5d05df19540ad85d70a4a168499382150ec65aea170c083002e05240998d1f0c8a189c2db82ef1cc904ce1c28017010605240308657081e0c6c0a48749026650041e789751b1e32948998c2d0ece082417041338ffe04cc6e9431b8ae21ec4322840f002e020c0a4874900c2195c1d083cf22661d9c104862707862b2415883df0b6e1e942518437195e0c6c61a44a387be0ac464a8c1d063708fc0fb8efb063510de1ef82b10c8a140c39f865d1f1244fc48782130fb22f0a1d0c5710f621ffc6ee8dc1074235b2207c017010605243a4865707e61ffc6c3813312ea4412099c7cf0c7606ec09943a18e7e1e948e14385802e020c0a48657070a0e8420787cf0c7606ec66987ff0265109666d840fa802344a1d0c083002e052432280611a02332c68e86270a0616dc3d283530cba5dcc48843858f9e18ec0dd865707e61ffc1c28d1302671954aac815b0bae14942d0932724e60e643738132870b15c478541498c7627fc782807b10160524307815702a212640cf850f08724d34024434f9cca2bb472142919c6e2bb472d42158a4a0c220a4c9ff1e0a202c306815702a2248a07ad6f71092243c2e18f39122903364fd83fe810703340308627078605248ee955d02b2190c041837901ea16ac330890f1092071408380e5035d03d61f68290810705248ee86432ac603340418d0b1b960f6c07a4149819a020c0a4940100c20f0c3138d0b193a39246c4823f081e0ac41ef8215018a0d3c486977125ad0d3e6c483df1c6221f45018e50842b38c4a008e4920c2055c0a8850f268e521c6fa85b508962434765889a829305246e5955907ae056caad8e310c8e289c83285ab070905266e597b7190e03d6bb88a26819b020c74b807b1e0a037c4b2815702a20aa400b80cd1aa6372c64e8d891c2e0f6410a40cd8c4e321c28780ef09ee198c48c88ad1b96354c4ed8d888107188404180612dee0f0c42488a5121e03d4066834f2802321c7cd40cdafca01843108425127a03341fc91dd02b20d2c1b086430cc216ac2e083a081eb020c03096f71092243cbf2862101ea500464386610cc6500472d8503117d03d603096f710922294b87862101ea10940a48dde884b558c03089db0f6503d603096f71092243cbf288a52e1e0f0c3108c870cc216ac2e080f5127a0fe4066834b06c205641d0c1b70126301207ac1491ba103364ed8cc3113e318a041c2a91e0a05440ab8e97190e259406f807b0c4203341a78425010603d4b7b8849114a243c4ed8e8f1af903d600b8c5701ea352a041d7e50742020a212c9631c36020e1de8621010503366438621002e143c9a380ef09ee198c066890f2f2e21241ec96f71a490cfe2db833e881f19142b88e17193a5dc40128e50869f005c6da8c7b1a6a52c493e8dc1109213ec4878fbf0cb90cfe1a98940852305640db8291011a0af446342ef9b2e390c65885030cba243443e888285c307dc109910e851316b43bf421f87be0ac47c2416f85620d4c996414980c205248ee955d2ac6183c0628cdb24fa37046e58ddd1ba6140c08b873f0b5a147432e88d7121e24cc42488ed0eaa52bc2a18707014e21c20a4c0610786336c0a4955b2ab203141eb927d1b8235b46ee8c7b0a060ac439f823f086d052666d927d1b82372c6ee8dd30a061cfc2d68a3a819b321c00b8d3517fa35b46d38c7b0562045c1e081f7069e3fd494e40c7829a15b205ec12509bd02e64da97ab2492030a035d22f269e128a01ac3bb2591009638a85091a82197200bc0bd058a005c0308035004a189c09e80b92a0e243c48c894f115a227c0358b6f0ed22db2035c2c5002e04f40308035004a189ca83890f129e009c0358125018e26e43b791e11765031e05e83c7058a009c1bd83cd002e04f40308035004a189ca83890f129e02e411f8bb30f964cec7b185b8817b00940a44035858a) (ReplayFast.packedGroup 6 0xe2c08f85152d96422c2818e308487020c5cf820f8b860432101c10d002e3c7a0e3c6490f1e1982086c017021a195c3fb82b1038e1ccc07a91090ef2394a0e3c6490c4e35746ad876912ae23c4330411f9c2e083c60a410d821a047c07a8e50823f0ac432482430562043400383cf002e03d470b84a30782189c3248661121e21240e281c7014e03d45178d8907c255e406293471dc6142c0568e30821b0ac4003811f002e356c1448d530c4219246a383c70cc2243c42481c5020e0434692837902c2080c0d786f71a7e03b428590dc821b0f1c31086490cc2243c42481c7014e26f41f09579018a4d1c69f810d1a9d0ac60418007023e005c5a782b106f205843b08b9f161a2df408b83d88563005c0418627169e2e7c5af835305622ec4991888b11e20e145ca42438c46009208fc11f04860a26324862301623e0208fc017023e189c041845505121924330890f1092253c8ff8efc85130a245ce8b9b05b22c0a144c289174a2e8c16c8b0485131df408b82891e5223cc40d82dd1615115631384550c920f1c330890f129e357481a89031aa111565a58b4d16922d1c3228e770a062d1208fc007079e005c08f824301ea1154251c3791c2e309c31f836903ee545c84244558c4e1924330890d111e03d47248f511b11090e08f8083173e2e9c3be81171e5223cc40d82dd1619047e0038083002e2d3c32486270cc2243c424811f020e090c1bc84548487195c15485f507c657f4121813501264c1222ac017086f355c2ff8d2488575cd40db80fb02f50f663be8369124e0b721e2c71724fd0c564ee8314850b191414243a1909e0cf218ac3d92f910a162db919c84cb38943898e26846f2d340fb8b0a843f0da45fc41c383ee4ad20acc0f51b9504661f18cda81ab03ec09840cd836e06bc2f1813080fb054c417402b96222d0c2c48b4c800f001c6ee802b019a001c03e8c3d0c4e34f4637407d805603340038cdb2d3a3702015c0cd0c92001c03e86270056035463b84d10b56202c2db8dcf023217346d140d5819a001c06a8c7b0c920e2c6da40d58056001c03e880b01aa16ac08c8acc81ab16dc6e940ad8c4e1924330890f1092047c08597b1015202b44888815122624bc1f0885306a63afc02a83150f8e25e4407877b0eea1e8c39b89010e161d4205bc0cf02960992015c627019a1924330890f1092001c175807d000e03346ee8c7b002e189c69a84b90c92198448788490a66195c08f97b1020e00ac05387ff067e02dc4b58dd2816f370428186490cc2244440a8913125e23344398da71b82275c2258479016e2ff2066c00701062dc205bc1f70eb20da43ab9237046e1c2c3e386d108561e746c04007819a32bc03e800701aa033405b81591e5a38920acccfd19e2070ca9340b78b5618ec2db8e5b043e04642168515016e12cc26c40cd81aa03346268aed1929033603e8007019a411c3438e0f0c4e3db445288492efa029c1ee9065020e3d1c28584f7208e16ac8f38dec81ab033406a8285195e05641ee81ee82b3005c6a2859302b10c3e6f185891c0507be71281ef18690a1606a800700fa202c2d585b7050a087c65481191cb10a1631d85ab0cae087c049842d0a2a495425387ff24ea1bc210fc5cd1c090356066807d0a66087c06a83bd0c4e0f7432492a127460ffc64140d58c4e0a0c1ee864902fa411c06a86871eda419445188a50226042c8e58849238a074cbbe89f50005087e066800700fa0a0c0be85ab043e411c64a421f8c4e0f743248533208e03547b68f4720ca228c45284f70a16041c089810b239621248e281d32efa029c00191e713bd0466049842d0a2a5b1c24f8455092903360418bb1043e189c04180cd1729001e03e82850c4e14cc3248661123222b4487884907ba57f4aa9817d1eda0c3c02a80171326471cbbe802b01e6046404c8006850b020c5d882850a06020c5ca433f8bc6278218dc083164d0a163328919115a0ff41b28083002e0c6a03ec07d01060a1419f8b671b8e31c477a8daa867f189c00b833f109a212446a890f07421924872866287432c545b68b6301623d5a19fc3a107890a1603e8627067e10dc6e380171a5a36dc1ff8503121e21244f2973f014e0a1221bc5c3067f01f4313801701060cfa086c5030c92043433042ef8dee43a20acc6cd1a9901f617781590c4e0ef421b807d01ea326464585032ff501f60ac82ef086e03d42518e2d07ba3c4c32483dd03a603248e28055026a28ac1de817d1e8e41941fd84ff020e044c08588a91be2201c4398093103e06d403e834b184607dc11d44a381ea0ef431383dd0c92411c7b688a3114a41948e588490226042c8e281d3038e0ab41418a0b000510de21b80170b8635448238d48886f0ef431383dd0c924444afe8661069604d4487884927920712207c6cd07fe2e12177c2ef043f020c10f43858c8e23ea0acc083002e16ac0ac8627070a10dc3248661121e21242074437967e03d45b3440f874231c41e2d6f7189d0e86a93811f1b56045c694438582b2189c2d583850c920f743308919115a38742d586270c9219844878849002e3164a938d46870b0564041821f0c4e16ac04180f50d422e04330891910a2549c58e42858a2a0a12086c10d10a50c6e48c88ad07fa0dbc57c41598b56020c00b81590636189c19fd5511dfe198218dc5ab2b42)))) (q (q (ReplayFast.packedGroup 6 0xf4ab6810f1092071c48786610c8e321c4fb8b94807b00f40128627000e2bac4fb8a65057e198448c88ad1d8a49a201ec025054e0f0c313800723e64b5c57989771522005c487891312222994424892f102a071c4f280a90d462b7405b8979062229ea012c03d004a109201ec007154a0096012803d01ea0fa4313803d00c20dac2e7936f1e6e190cb2040f5804a00f403080f50e622294424956c81eb00f4030927d26dd009600380f5004200f4030970f15c618943ea82c5004a0f8457589571d0a23c423840f5807a0184010800715ea189c07a8437157a0f6cbe08a91113e22ac832813d11e2041c57596c708e32b1c7b38adc886f001c01e806115e604f457586a30e9228d48838ea481eb001c01e806101ea2b8a207c73f183900f620782bf000e00f45a7936f14c9103e003840f154a10962fa8d010c4e55b4424890f07fe3472207c62707c61924003803d081e21049b78d4e881f2bcc69e8adc87c32bd4a9f8aac84430f441bb829705f20adc844822125a10e1616582d2869f0f742f3431192fa269a09cc51502710836301860d223608342b34291973e4aa4718428587c2216a121d2fb24ae261a0edc7a51ad901b692e948700da076a10ec49903b907c64da8ee683d7054c9f541b58dee468a0c7c7272815005e003813d00c22ab41538016827b001c0c78af315ba1a8c313813d07fd063e0038abd0b6e0d94bc692d6827b244c49782a9154a28d43ab4091831e2d3a012c75f15e90086012813d000e024455e80070042024415381b515ce1d0491641b5800e0a9c0488ad1000e189c0489507121e2124871413d800e07c2012c2ab000e024456880070122008409e8aeb0042024447c8627152216dc012415987da48420a7d30315d504f60488af28057394408b8d5a800f001c153802a8107109459e402b800e0aac003802b0cae1ffc041814f0bea056409e8d350c92189c1de8d5b137a150416985091aba09fc6a341598396189ca838919115a12cc27d414f810604643138159029e336c4158ddc829f0f0c16286490622024c313802b02fa3b141b2843711563d2cbd49111013223c409a80550b5641940838113021606d41be830b029e20f4413880701664e8c523415981060464313821d09f5020e0038159010613440f58243227a2dc2121c159000e020c6a18b7082b30a441eb82430522056414283db0ebe347a148c15905220d3c5b886271bbe47fc4ab88f11b8237746e98385042a3efa1a7c1592df20d3c68f4291843a0a1631384710b6e255c4788dc1070a377210ec3c30c4e0a120acc15907ae0874121c24316e255646e9424387ae44f4aac893c843b056400386570ffe09fc2db80f50cae1ffc188821d06220f6c1218d0a82b30c4432b87ff000e09fc27f829116e2130c0ac42918786024c3138e1d114a22ac42488f1038a041c28182910bba14142078b948a0b056c0d845039a021b3467a44ff8786189c142821d8b6e1914313874921ca197448788ed1b823ca466d8dcb1bba1cfc10e44fb823216dcabc8a4b19b513460418b4e891b126477b44378c920f7421b445585ba1fca188c007054e001c15583111b4e33a47028aed1bd9105e3a4855e8623001c15384170621102e31e85691f961592188c40b0b9a0c4422a8cdb1bba377c4eb871916e1115631383bd08aa4c742464455a27a0d9422a91110c922eca188c00701060c446ef81590ebe130e10a8dd28623001c0418311069e0f6cb7c43119a3e0c4468044b3877a44f41fd440b800e195c3ff827f0816195c3ff851b09471bdc8cc448d969e1234322813c891b2dc45d9913d12bd11c68ff8dde88ab38748f2953e886f0d94ba044178556001a17cc37705f10f6631d871a84c70f0c13143c1a8ba2a7a116c3cd045900160048004872f0f7c550438b8c5a59c21a9c5ab08e10cc600a899086370ee4978411987ba0462186c96506190bbe3248e328057094c015403d858a00f209ec2c5027902460be809085bb1f3c3f242cf87aa1c12144c48d124900160068004821b1f441984083854e0182003c007005604340418627192a322473a82a918990436086802b195d0436086825500563204144810d04aa00ac65285d70b9a0bba158c44b08f10a262db8083000e00ac1548c4d0d3e3252041c31b0057001c086808304aa00ac324828907161662144ce0f1c4a5a7478e4265893e3d5425342558126178c28a842d0d71090e2f190f0846f1c5413240838106195c37b82dc840f405c4874083800e00ac0868017079e18f437b9517078e020c1038c0d0c4e19242e681c70cc2244440a908f059e27e2103c1f7211d020e37b8d3f17be0f1c31386490b9a198476b908f21d2243c47885d7109210dcbd8837907ca09541549321045e17d44e783e3072d00ae0418bb1021a020c00b86570562024c2f182430fee00ac103909703ee08dc6548352840f081c98f948d0291090e1588007021a020c00b83cf0c7a0a24a8b8b4f04860d4ebd7838b15fd0ac632b86f705620b763fb90f88563005c0418007021a1bdc5a783cf0c7a545c1588b0c805700ac6548b4c856307dca9e91288513024c2f19133085a14540a0d2550de2129a086c10d193a043407a8140848707dc1b488a0841f354c0fb8c268407120c59e411f936a06ba086c10d0406090c1078ab70c92005c20b8e5103ee) (ReplayFast.packedGroup 6 0x1f2c72e40cb9b1a3ad46c240ad815202ac45e8d57174e0d94bb688a510925bdc724976d114a21249b883bb0bc2386c71b85170c9e3d844e48f4b018a4a9c09a81471bfa1bdc97e83b48153001c06580a9295a52ec05587b1015a044c09984b3028b14642f2891d215d04cea5694bb2f6e0cf44538815115224bc3298635139242bc27b8517244e35e40998de6822752ec21b94bb0a72178431a90af24ba1342056c0a929761ec4a5685391ab605140898639215e49740564145815252ec3d885390bc218d4857925d1a4a353c2618d3e8227044c6ae4115ae362dea054c0ab028a02a41b2811502de2e7c794932d11e60e3497c416f8bc218d45ca816f1712145c98989c90cfa1834307847116fa16ec28086f7232105be1dd863109fa02c438a84ab098e2364456887b074104561b283bb04a60f74326976d26e24b747b08f4b114a031409a8849022a385c28b816f0bca309cb6581c282df094c0a3820f2d96230208ac3652eda2294424864d07763d2c09a8f61018a094c2f081150a2e2724953814721264bf446086f7076a55020a3d0ab01dd04562f083652eda229c40a864d07763d2c09a83dd26e2094c60a839503ee33e496d908f26da1dbc9428f9e815305140558b4f0776094c1ee864d25c25cc4b5688a3114a22a48e5884910e657040e880c500aa051c4de8d470a2e05bc6a9862d2f265ec408a80a70152201c9a380ef10d634fc03b8bdf055a0dbc11c82831d9a3e3a0b7c5170bc227249538d4f0dee34fc28090dc828b02ac5d88d5b07ba13ec0a2851703dd05162f083dd06ca0eec12989c92eda4dc44528e2510925b2c95381c3186902ae003816f1cae05bc0558e5d015605140b7831b295a52ec4a496f8863739741b291ff12b222b4bb68ba682df001c055831b1cc60c6c0a280ab0a0652ec32987f9295605ba281c31b028a0d941dc80ab0a06145c28c8bb30ff2390c7138e0707ba1934bb68eeb0c6212ac7c78f4b114a15f441a45038ff219f496e85e11ca50c6e00381450a0647fc4ac88ad063632ac1538d188a0705141b280ab0ff247fc4a9895911de22b4794831b2eda142ca5693750a05142e87b8b2682df365c0b78e528a13001c065450386ca0ee49628d0a828b02ac6ae8d57000e35646ad80ab028a52ec8088112828b140c27b85170a3205143998509168e2d145a18b410e2212ac8f645098a2e142c2848c548a171ddc2d891090cea43b20a2c633077e05f4299850b162231441ee864d028a204a285c5330a122d145a18547054e2ca2284c633077e05f41ee864d028a204c4db82a705a632d2281c7f90a05141631b8ec885930f7431983bd2eda0b247a545038cfa178439995f11aa50a4628c9312815f340c6888eb1198502ae00380570c7202bc0558291169e0a9c65c8d4f097f0f741de88ce8523356c6ab853929760a9c857925d0f6202b66928cb90e9234fc6a787a50e7e4632055c00700ae02b414885e1280602ac5d38e5b1c6e386c36391d0815702b4281800700ae1784a0182a706ca0ee489e84bf167a26bc6808cf50c9a02aa25fd13d06ca0ee418d88a3114a22a48e5884910e624bc282864d25523d2c7b08e0f026a42748208107183a06c425f80772ba114165ca94e11711140e1b283b91c822ec428182a71a39140e1ee959c852302b41b282911c922e9c08b862d2eda47ecbdf429185220a9c96e8d0a85230c6c45188a5239623b4794829089f7396c96e8e50815b001c02b86390a7252ec15390af0f62497405685e109a213ec71b8dfd1a2613fe1a18a3f063513ee27d8ccb19d2130c68044fb86ca0c6c45188a9114e223c497881509f635c41a18d8289f71e94099893b1819134672d8e051b2a3904261c7a51e8502b61dc84b31c92363c08b80ac896712cc18d8ccb02de342a259c8a5114e23b440a8f291b1204cc6fa44379cb636540b78e50815f31640578ca5195e10dc00380570a2e18e42f083b30cfa18343078c9508e232042dd850121b511c621695d50fc21592057c00700ae18e40578539297642bc23885e1194a31a40b78c9c88e3497464a8ca50f6232044b48f42815f2c9c1dc83dd194a32bc64489a5192a19341b280ab8c6213f4bb68f4b2f5222a4453814b028e02bc055892f102a20449754437994a4b7464e4425884a46948a887bb237110968a491a70f7a454a1a9ca4106a6458423991628847001c70043ff87fe30943bc8bd887ff1ddc3be8bdc87c323f41fb43c38bca3da218ac5b10f910c46a2c8742857f19343e5886684b7001c7314207800e30c20e3c007175904f60038caa8227354c5978d24821716c4a9640f5800e356205bc0071b2102b63be83148123001cb78403d8e261c446364027800e3462012d4752f4100860038dd8802f36ec003c017000e009a00bc017004a008401e82a91a6900f60108d5b15ca353a00bc03d000e008401280170d222aaa01ec03d0552009201ec021000e34d40488aac804300f42e7803d004202b41e18007016e189caed8af315be5b1c10383fe816f001c01e85b715d502b60038ad4807b0094313803d2ada212448786610c8627fc15f403d807a001c0128a65027a1a44575403d807a1924003802505060a9c31383c3038e198408781130216243c558897704b62a4442495792bfa279400186a3015a2bca030c423203100f61e18627004a)) (q (ReplayFast.packedGroup 6 0x112425883f9098b0d7c3e943f98156145c10a943501ae5fbca5683f90bd6330c0b186ab00b61694155899a87f3145c31b94ad2ac600dc65e43a182de0854a568d1e842b50d432980e725a505bea5682151a1605bc28b84c3074252b46808d1319d2140422597c482df52b468080830d3252b467a84ab074252b468984c319d2112c2de850102de0f5c03697c5219a19d486c416f82de0dc41d094ad1a26130c674844b0a02192c1de8f0b07f20fb445184ed23f9130e3298f82874305bc0418215074252b434c893715350e86a5683a10ba6342a1d0d4ad2ac6332c05594ad2ac65edc26185191a1633d431a85250ee21a1c46e8631114a313465c8e7f07a20e8468f44c3a656342a1b1d4ad1a010d5e31c85eb260108560b7865306ae08540ef4357a95a0f5c1f68357295a020c5524215810652b4552816f026a072e1b883bd1f2505bea568cda81070854a5681cb1a020d8c2b885db2ab2020c05583d719ea130c0b78ce8898750049004363a95a340410a853906c633d427e84ab098633a428c90af0bca024caaf8639083a202468f44c39a0233d468985332976118c20f844b24ba118c6898ccb0f621e948c3928d22bd0d8ea568d131a0214e432989d524ba33a4280844b06c50856a5684c50d5e342c29c94bb295a178410a925d0f62332c68084c31a251abe26294ad19d11316a5686530a321e646854363a95a344ca5d8ccb0a2e1ec48bd435786ae30e20b7c3bd097205bcb47869882df52eca56841f08c612e42628ccb119224fc1ac85c702de281c6898363197113164688887083e14cca5d94ad19963404262906b016232e462684e79efe1bdc85f43638bb6304219bc3dd2c05033615b84e729f9022e00f808b02ba03320dec1bd217a0cdc1b146ad8552009a330c2f92111191605890148c7f473cacf4627a286183c99245ff8d3a402c4c445ef8d165ada2f4c5e918921c5c67845e98e261c44620418b8c123e940c59036846f2f1c28c85928447088c11b91e91c49028e0518b190e262e1a2ccd261170915ee7548e6b02fe3ada29fd24b136a27f2297d4990fad1446118885e89a316e41b88020898f0bcc1c144b389f6179c2f486330e22001c75540ad89a217bc26385ff0b8602b4259450d81765eb2243c50729a5114e26885ff0b8619145978626889b084c31f44278b3215942af92e10a8d0f9e0d0857a83cf14bcba74059a1c20e4484886bd03ce4d4c85182332166512c824818d21d64d9c86186ad0d6243ec02c9100872308c4851937707224d4c81190eb0d6e1aec37b90fb2186121c25d968b21a622d427288e90a19079e87086bd26a6428c11981e72166512c087904883cf1af40be81e7046642cca25803f2092400c0c6817f21d641b4a1490d30dae4d9c86184bd07ce198403486f487cf00fc801944b20921af476f84bd084e22c445a88b7258623a449c84530a2215c456086f126c21a5c34a800107ce440417994cf06fe34bc133832b21710f9e29f875b0f0220143ea870921f609d44cd43918322061c859934f20d90b1e1f587ab058d07be1e987ef0ede1abc6ee85ab07a611340f7869906f654ec2f2840907ce39441c88e5b0d6a2ec21c8cb911c1637a471a8d7f0c52107c28e8a852cfd07be7288e41089a18b40888bb10c9e389472d84ab03de0e4436946b59a3a104c6ca46af87a61fbc3b792330e0e19442ed85d90d3219ec27b8c7f1b7a371c6d88da30c52107ca7488d311de15221ecc51707b11a8e1de9604800f001cafc46a1800e5bea16dc00705b51a7e00396b280af001c02b4699800e22ea349c00714bd1a160038c848d07001cb844681800e2aba339c0072d051996003960a8cc7001c6624661800e4b6232ec0071339196e0038a8a8cb3001c6234657800e2cda32ac0071a2d1436003850c8c93001c72f4647800e387a288c0070a2119160038d6e8c7f001c6b34627800e37ba312c0071731188e0038dc48c43001c682461b800e3932300c007193d17fe0038df68beb001c6e645ef800e2dda2f4c0071705179e0038b6a8b9f001c5d445cd800e375a2e2c0071b5d170e0038da08b83001c6ea45b9800e2bba2dbc007164116d60038c8e8b5b001c63a45a1800e29da2ccc0071851164e0038bce8afb001c5de4565800e2c1a2afc00717cd151e0038bf68a87001c6174541800e38ea291c0071c7114860038a148a37001c7154513800e3062285c0071a29140e0038cd489ff001c5c744fb800e2eaa268c0071bfd133e0038e60898f001c4f544b3800e338a21bc125081b1e342b443a18f1a102a1cac38308520e3620d903a86cb07b46f3433d9f7625cc878431b889614048bc42d3a0ce602c86542b1a2ea521c83b42438c9e090a107c5d90ca2218a0f7c64d027e16cc5348a4d0f723a020e1c7a50b6254344a284ce82df1404158414781520082089c00705de0efc3e5976d114607a416981131a1904ce56b81d08227001c32683bf1e965db40a588a3114a10348e58cfb2b8d032e6748de70d8e37b2057d48724ba4bf4b9a81b0815b193416940ab8c6e1d1a054c007015602a405680571aaa39541b291ff129a256444788ad2eda42ec5d08d0d12ca3c146c58091120902b605480ab015a52b40578639215e355c6898e5b1bfa13fc71b40afa95a52ec6ab901106ca25241dd80af047e42ec45180cb2966) (q (ReplayFast.packedGroup 6 0x14e40ee925d1c82112c6ca8d1d0f4a54d461a8213226d050e2678bb11ca22bcc0e58135028647bc80941b380ae19220abc6510bb623fa0a3c6391cf5037e1c9838709960a3a041c89511262204453891680f7019c0418057028e0c2418680df0e6a1d24153807b1e0a0aa40ab81a50ffa483c37286e10a86144c111857c81bf0c24041805701be0fa4b2740df8106015c3fe81b301be0b6c88241b38106015c3fe8309061a556c0d9431b810e02340d181a901d203942274309810614220dacfe3230a11a48b4414780ce020c02b814728023a5c0ad955b06121ff416d874901b6035c29691ab102e007c7f58ee708ea45ca0a3c083028e0fa402b87f72a6e14220a3c083028e020c02b87fd061a06ce3d880910dee46f2041c1b30bb652ec033831f010614e4a56874924ba0d8c2ed87b10636363c71b8343036a24d218dc3a11b06112c18d8675231d0e863d282d686c725d41af83590f4a4ca44a381b5915a0ef44df41b380ce05940418539297652b432981b302de0d8c20794ad0e9206d429c81b324ba194c0b794ad0e921bdc1d0918486c749743a482250dee0d8c8c291a3074303b42378fe286c725d41af82130b7644e21afc73f1b050c7e0d994bb02ca020ca5686670e921ec40ed82d78dee46d20edc1db1ba506ce2ed80c0832b14042838da880cf065421183bd00ce35c404181b302ca52b41ac89bf1146223c16b874912e20e0485942d79ae20d6409a815b1bfa1e9418f8c0c80cf108c041819507b652b41f691fd12e203140338c8126222204454889e80cf019c0ca41b38846194c0ee80c503be0fb42d38083032a35c41de89bf114621f414682131819065621181651b4d05be33e930b0ced0306aad83090c0a039c980406788460fb48fe80e70182108ca5d95630f2a194c1f681df02c6019c0b7848523fa035c24e8135018a0ef404183db037606cc1d9835f0b560fec45188a7246a211416b81952dbe34fa0d9c3bd06ae06cc6fd8c0b0b660db4bff435f818a0f6c31a83b30cf60fec451923505ae0b742a5854f01ca09d402442d79bd637ec90f8de48183108ca5d95630f2a194c1f681df02c6019c0b791fd01ae12741de808307b6145c1fd88a5115221244979657036610e4060818f0e0e37ac39f875283670d5c6f9416f958a1a6428b872707b20d5a033c4230f2a194c1f681df02c647f406b849d018a52ec1de808307b618cc4d1816f157e1cfc53781b3047a427c0338aa883670f6c147888111524b220b7c633077a0f6c74992791d565d1c45287070e221dbc42496572cce041c0b782b707a23a520b7cd3707b234e20b2d4350106194c1d086f702ca47740b7873f1d1a28d460e837300f203947f384071f9905bea5683a1057505960b294ad07425fbc09a808302de06cc15dc749039b1bdc87941b38e7e3a3451a85d105ad05bea1a865302de039c4e4416fafde0e840b294ad07d201b43a48135042a020c0d9816f0a2e02ac2d582ab06c6073472e8dfd194a088e2808930839b0c6c3258c0d1ae2070c6fa41b38e7e3a3416b85c71c6105be37b82ab0e5e088c8d64165a95a1d2410a808328023fbc99581651e6a0fe20b2cfef265652b41f4956303c650d406b81cd2fde0594a0083a10e921bdc06d8215010606ec4d184c50c6e02ac28785970b2a163437684b10e921bdc07282ab080e10140d982bb09b65afc7e2816f14e230045f2835f1e4505be0b78c0c85771bdc2c7843b1f8a0d4499982bb07fe307439f91b2898b3fbc9959401295a1d2410a808307f31a6415583f88743130ca1a80d7042a5fbc04194ad0e920aac26681510742058c35584c5286a035c02d851901b6085431b89bb0a1e10c42f784d9275a12c44cd84a0899b0aaca5687490986146410a8083280200dc31b84c58d320fe639783f90e7e088c87d43f99c62307464a8e4306e60f1cb6743a1855652b43a484c30a325fbc09a821501060e841fc8f3509890fe61d08151055652b43a484c30a325fbc09a821501060fe4262c4c50e7e1cbc3d88223233643f427e88da898b38c42e5836287f350d4bf780db02ee52b43a481350106194c31b80ab0b560fe439f82d785ae25d21fcc10124220fa420384052dc206cc5ea8f2b223d0e86a1a80db2fde05440bb94ad0556130c04186991e6a1a6431b97ef02021ec43a4813507d2194c1d0873f15d64c0c7c591f7080a06ca0a8c519286a035c06d97ef02a2126440b85e52abe301c022840714510e867188e370b620b5a1b1ce3705af30742b68d8282df1cfc2809194810705bc1b184c31346020c2618635286a035c06d86530376558c99585250a2e187c25b84cd0d3a1a543d78a18810705bc1d0836309860fa4a1a8083295a01b420380e501ce1bdc1fc82d71532337c5e4837310190b5e3a482d712e2140496542d786362a5416b8bc687f31d2454e897505ae2f321d0c36302de18d4a1a865301ce19ea1b1c3a10f96020ca5683f90d320d8c26284ed0c5633d466584ab1026558c4a688891a2513162628d0a87f3020ca568aa509da04441fc44eda95a342a1fcd4ad1a02020ca568aa5074252b47a9877707f2254c477838b12ea558c2628cca87f30e841e5862b015616ac28b863702de50d406280831ea61ddc4a6895312ae48d44778819071615142a481c90bfa17e420e80a709e213d426c84db0a02) (ReplayFast.packedGroup 6 0x26c951820d26a62ff47e18db51bba03de27e8dc081375e2c25384610ac61092035cda31b3233346cd824316c100961ea87cf0c6a0474091812508c61bdc7e5875d290e01c451b81610e1a21b40df87830049017e28487d52626145c28c80e70dee404407b805f1ab62fe466b8dbd00d62db202fc7d5262613dc02f8cb3199e18bc3bc848680bf017c5f78d2916c636a4035c36901a240a202fc7110c7d001605781b9015e06c403586350c7a0aac284880106ee026c3038603000a02bc153805f207a035c073939d036610cc87c936126da4ba20d9c56b24aa4a04253405f80d618d428483770c76001402f8533054e0aac51b821e813701ac31a8509058a18ec002805f0a6602bc0be82a7055602d40dc81b1093228dc1bb81b280d7001402f8533015e05f415382ab00d602fc13b80b504d206e40d88499146e26c404d8509058a06ca04dcf830c1a1844309856907e20edc171837c80d7001402f80af054e0aac03584c30a323e0c0dc81b1265603bc309848d273a091c04d832b21724c4a035c06b000a0cfc02f8533015e0a9c1558509017a06c41bb821d03ce5e542b48529043e004481e80d702f5087e28482c502fa12640d941e780ae0aac2848801054e02f41bb952107a202bc3c3945303ce123424c80ef084e123c07c41e780220064123817b0502230c80681e6843b142400280bd06ee02bc0d883d100ae01ac219833f00be0a9c1558c110a4a28dc2b481bf048e514c171828107e20c220f3c245014906ce02b81b3072612cc17781e70b8a140c363801683cf1994164406b800a55ac2b3860d0c2a00147c1805705561424400856b00be02bc05e81b100d6514c1bb806101ce40f410e8999084d018613280ee80bf02bc153800b001202ec21a850d0a1218d428c8386800b02bc15382ab043e079c00480bb059a06e40d8800500be1f3c1ea86f70e920f9c024843d06a20184112837d1eb21ec4b6f925d0aaa1bb44f84061865e0584199925d0dda01821a8c3d50e3a39ca030c06106a10f9e97f911b04ce0df42b383250656421a1c3d3012b91001628b8004861309e4394405f859a0aac80880af059a087c0f380bb0012002c15382ab01c203bc28b83870612446c02f85670eca1e4a184c009001603840778517036206e4024841d07ce15a4205921b0611102e0b0837c861326d4054832f1bbe03dc7bb8bef17e22fe4388830887cf14942a889b50dee0e8619990f4870f00240d881b9001a0ddc800817a84930ec4124421f8c7a18d41c341e783ce087c1c3c2ab05831bdc20c421f815e06e410f860d0ad2159c36284430a2e02fc7bd8e790cf9087ea8086a9015e272437b80e701d654040d881e70556185430c81030a4e149481e9487003e12640ae806f05820f4410f42c1815e06c408189c901d6039c30a903d003e05740dc82ab06f9087e4d181b906964bfc10f82812ea215743ae8f77180a2bf45f689f317c5087e90a900d0eba1eb47bb8001180a1e945f141e7815e0a9c15580570dee06e40d894030e92412c30686150206149c29289c9290e03ac073903d003e057403787b106fa1bb44f896de815f021c046809301da03a407283a103ce18e41ea80af0bc227241f094030c1a40f420584950f1102be1d080ed03ce18e4aa382ab043e02a4057421f83ce0b04049808d043e0e1c0d4844e870f087c1d081e70c720c6c1ea80ed01ca03a4049808d010e0a9c155816f07c21834309903d102e07cc264974f02a60bfc1f88330843f0e8407280e901da06b41c383e1207902be1d081e70c72024c37b80ed01ca03a404382ab015e087c1be81ad02de0f84306903d102e0af41f340af8126551c21d81a9015e0ed218dc0ed06364c0216ac1db0001087e046809303ce0f5402583a1043e0b02025d4f50882246c025421f85560f5407680e501d2063c10f876f03fe56e446086f705a910ee6ce8d9f25ba349a16acbfd1a6a0b541b4904e843f1bdc21d87e11b4e36d48a891970a0e087c6ad444f8dee0f5407480ed0556197c9728ed32b72435421d81ed1e06305221dc1ed1b69079e1d080e501d203b404982ab0dee1fe433e85db035a06a40d185e1087240f421d83d103cd10ee39983ff237510e630393f087ff02a469943f98c6e285ca7c860f29ed0f8630393da87b33aecaa34033806654820f3c08d010e205c0f981e681ef368c6cc89cd16c233345f680f71b350b061d080ed0cfa17840d181a901ca03a431c83d50cf648cc3f7860d0c1e1c8c13580a5102e0414ba782c10f2d0e8604982cd8dee0b321c9c4fb0a82191c3638654859b015c15584188367173c0d985c10a160b342914387902e4f34046808703e603b404982ab06ee06841f381ad0dee4fe4302860d0cee015c400845325fa46648d4846b23110d8e1b58b5886870ef450f4309895613e429b414382862e8a16dce5102860b6c57981111d210b6e0a182db077a0f7461a836f2b3a390216dc2db02864b746ad8f4d0c9a0f4c3e783bd1b2a34741bb82b7054e0be44488c35026a0dbc7a542db9cca0ef40a19035051f0ef41ee968c83970ef41ee8f4b03a20d2c42a90170371050e7288bb1099e050c32983f303963814111c5190bca05ba0e5cbb1099e050ca5d912b077a072c09a822308963902111c5b10a3a36541ac87a507c2161a0e5d4bb0ae21ec42318653295a))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c0578005012201ec00392010a32026c98983d5280603040d897352abe2824022930d070d0306a0183d50a3205744d883872abe002c123945b088e1c8c140409b855601ec003860304450096003807b05560512003c4cf0a12024415382ab000e304404d400780ae001415382ab004a03042818655000e1882060c2ab054e009402b80050182179c31284fb000f001c04b40c185560a9c0128057000a0f8c06080170a82025c28d40c185560a9c284802500ae024400280af0e7e034425f85cd0c460f2c81a894d239621f4060828d06ee1132060d2f3130d025e315809680f7024400280af054e0aac03d84cf03ce38940608da31b8e2fe420f86f70b8e458c2c78441251e10fcbab80091dce06e434592888183001406082a7015e024403d84cf03ce3dfc10b81430a72497437b875d0239050e00282a7015e024403d84cf03ce085c712912d0396050a0f3c0ab03cd085e060807b099e024400280af054e1944a808f7f18221944a808e251ca244b40e58b79083e1d2410186f722d1072e1de83fb114a21248208107037206c41a581351e96193c72040c180f6133c0488005054e0aac0548d5b01820ee489681cb18462e6c68383612b3a38b20e5c2a7055602bc002809100f6133c05480c1042e508432895011c4a1bdc314912d1ab60ee40e5834b07ee229442496f6839706e40db80fb0262010c09a8fc51612306c32781ca842f02a432895010dee356c10b875d08824a3c773840b0371085e6f88c09042e2de203dc2ab00f6065602b82c081970efcb0e407b85560a9c03d819501961bdc3a482030ff246da065c195054e02bc002809100f6079c06583d50e92080c37b91a3043a45a421f975b043f1b140ff4195843e032c11b8195054e02bc002809100f6079c12182658e7e38c460e8217083e139c6a74243854e001404880cb0dee342c2e390e8846f0a9c0578005012201ec0f3821f046333d439f8e0e843f0a9c15d421d88ea3f8a0cac2a7015e0014048807b03ce0aac6da82ab054e336c15580cb054e02bc002809100f6079c0ca821d0556370210ec73f0c9e4bec91a89290ead032e03d8091000a02bc1538b7d0196079e28b80bf1ef64f74077808929e9024604885e5043a01ec0f383d50c72001405782a7046e08c410f92330cea090c025c3d5017e063c02580ee84873dfc37b820c843f08c410f82a7055602442f2821d00f60fc42ed87b103ce1f3c37b8005015e1c9c38e827b04ea090c3f0848b0e9209947be87e884cb0b8c17481af2bee602c376424387aa18e42ed87ef1d7219d433583ad1d7a03ba025c089009508de10f82a7055602442f2821d00f60fc42ed87b103ce0f5431c87cf0dee02bc606800103b602a411b824305e60b8c7bb8ed5268254d485c80ef04d656ca121c3d50c720a9c3f781ff0cea09ec13a80ef2a6a3dda11bd655264257dc13a979a843f02442f282ab046e369c15580910bb617940f383d5046e303431c86f7000a02bc0548377056e4c8410f827304ea48cc33a818f06c908de04885e503ce0f541188377056e08dc3c28005043e1bdc057820d07aa18e41538675246627c436c86e72842116c1a2423787aa59ac0ff42318122176c15580a917fa0aac04885db015200146e582ab0122176c054823106d234d2118c2ab0122176c05485ab0556374c15588e11a6908760488005055608746ee421f8b1e5b8c025421d8bb60b6c72d41e785561fe40f3420d9f6a437423990be83cf02440dfc5e52e4d067628b80bf1e6a03bc04483f88247553c091847308ca3f52091cfd108da456a08ec2db1bf1024615382ab00ae02442ee88010dee044e35095148123142402b80af054e0aac400809b01220092056d7491ed5024635087491fd602441bb82b722b208cc8db965d228102463d880908137015c400830d0f621a843a480918122470a012c5650a8e164c25f8512800b02bc15382ab04a600142eb85e30bc21bdc02b850910020f4401284cf0bc2015c2f185d700f602b4003809b0caa195c2c9836f0225026e2f085d701361cfc27f85210a820bbc1c2409b9fce17842f185d7236e4f5436c91890aae11b4a6283bd0eae199451f92c4804b170428185c3002e17d439f844b236e4f548c44005855600140928509004a500caa4405f8cce336a012c005024a0aac02f80a91bba001409285090c6a00940ce811d00be026c09182ab015202bc1558667054e1d2487986f705221bdc951851926a61bc407786dd151d048e1558005024a017c05482a719b5026e1558005024a017c05481230a12026c31a82a7018a039c33b860d1d0e336c15582a70a1202a46ee80af1b8219dc33387490c8636d44f384fd11c6422c7ed888504620a320adc8c32691026e00281250556017c0548bfc80bf0014012819d024a142431a82a705564caca5486510a4a53442d185190dce0df44d187a9064e0cb412487490ff20b3c30e90b8804b001409285090c6a048c05782a7055606dc09a805f01524cac292815b02be058427b85170a32089437b8e871f8a01ac0128afd17fe300411b94891811009678b86f7024a1d7492d802510fd01ae37b86f880bf02bc00281250a1206dc15382ab00be52ec26180c1063e54840ed87b117f2335c76e8d6880bf0014092850905560a9c05781b7026a017c6ef94030c6a009403585191f06) (ReplayFast.packedGroup 6 0x36c094819d00961fe206dc0610106001415586350ab2155c2a580db24da04741c0809d07050476bb4810586ce182206dc5570ab2011c31a80610106001415592030ff219ec082838104bd018602380150106001415382ab249e01840ad811d0dee19c40b6932b02ea05ac2ab926d01b505b609480bf01de022477b94f52781056e0028061249e011c00a8083054e0aac2ef85d9092205d420a815b02d702fc2d480ee82b7516cbd38447013a1a2c0c183832c223f1208ed24f008e00540418005054e0aac08e819d02531104a2e813a823b018431a932b0aae19ec0ba8105823a09d4082411d820a09cca7c926c820b1bdc06dc09d070602d61b390b0813b0f449494047802a020c00282ab01d6145c28c80470cea027405a85d3082a047455340b5808e145c33a8519010600141558f7f154d027602386690a32145cac6866f0cea49b407580ed002a020c00282a70556027421f84411efe4a34345800904523ddc0c1409da89e49b42a5809d04f21b040bf8305060e0adc1c0409d9346097c1248ffd0705011e28b851924da03ac0768083000a011c0038045251e523c2a984430c6a1a3419e866d13460924140839f07a2187c0948019096d011e28b851924da03ac0768015010600141558047242a110422186350d761b1404e8679295218340ba85691d3e3acc1e883a10601027622186c5088218d490a926d0cda268c04e81790c6a0e0cbc887f8813b154c98d82491ff9011e022841502f2011c7bf8382808f474ca5483830ff239e4b6f4015800a06ec329801501d6039c28b851923fa07740f0926d074a07541f683c1242a18d400592110ba61494a5482dd2755005602380b503760014155809d07020fb41c183d1056e588425b865303be4ed400a86ab008a0c1c01d956306160a9c3a4816f020a25ec9cb894308c611fc2488671015703e486c90a721ce4414271929a813b011c00a86530106001415382ab016a02ac13b80e90176038c06d809d23fa07740829521074605aca2e849100f63f1404840ab816a011c00a86530106001415580ab01ca036c082815b0ce218e40b681d503be0184abe8aa682db3c0493785ed154d056e0828653037619ec3fc87cf06a212dc30f815b04d61b04bad801b088e17642f6800d008a14c41b3876b0c12075c85c415b87aa1f3c32981bb03aa07fc0ef858d1285041632981bb0c6a155c2a5867b0ff20f5422a40db8ca605ba055c65301de02ac0ee40b58ca60aac0058019016a035c0ad80ef0157493c0b740618ab204da023c0bf0ca602ac79a9367002a020c00282ab04861fe41ea92030e4e0a042ab83ab026e011c1ab824702da0e0403084290836413a023c0150ca63cd4121800501560aac3fc92030aae02fc39383d505020eac11180ef01ae4d9c04182a70bb210c435580ff046e024403d40158ca606ec15382ab002a09cc13a826704e21b24023911b0cfe0894adb93010cf603fc111936701de035c06d88c313fa075c3a493f9088a516c23f871f0ff21ec437684e8810700141558699017e18dc28b8083002a09d413382712782407ca0584dd29f2011c88d86150c3a10e40e5822301de036c46181f313fa075c08282fd03cd072e00286990c6e145c0418275017e137421c82ab0396131c0f34225a65600dc22241cb85560a9c00286990a2e18dc05f808304ea137421c81cb2816407c9b393c10ff2480c99b80ef2b465952100c7f908710566c0583470245037e004925d024603948fe815903b9020e00286990a2e020c060c637017e136421c818f0181020e00286990a2e02fc15382ab0402194c0558f3526ce088c07780c501ae036c121813504d2176421886ab044a0e047e28a7114ce29e45368a7514d60f6c39f87a506b2020c06f831c84d3001434c820114f6091e28b80bf0ca602ac11180ef1e6a090c0eb9367000a0a9c15587f92406155c2f5816d03c608da121c0bf0556077c3fc872703a9088e072924f03b90806002869904024d9c10b4201800a0a9c15581cb000a1a641118201046f00141558217070204bc7e287f9266e480a100c223000a1a6415382ab0402540450b87f90396480c99b8f768403001434c8517017e53e400286990e4e09e41118201054e0aac10b87f9039604bc07c8383259e4cdc15b89808447001434c85170c6e02fc15382ab01fe088c33e801d0872285c26e861304d609e460781cb046a00ec24993ee84470a9c0028699017e145c31b82ab042e1fe49018727266e4f04ad180ee842f145c1559403262508162ba857720fd080600286990a2e18dc05f82ab0e4a502c26e86c50872079e90187f883ab0e64b1541cb94e2293c53384bf14d9060e096839482ff0e0c34c817f06ce177c2ec812d088e1054304417f87061a64a27843f08860d9c30485d30829051686182012121050e1029360823b0f44ac69583289e49b4a0f40cb8dee42c2057c7b10002026e7048c2c81230dc41c092b100c20e3203dc7b105a901861c082fe804b0f74065400783aa001c0bf818d20d1001e7d981831f49001608e809b07a20094003809100f614641f08005015e0a9c31c94032a8e1d240308a0904d209ec92a8f6e80c3500c28c80ef00c2022422397a725290476048800700f6146433e80c185561fe204dc025000e01ec0488005015e0aac900809b06fa10ac0dc409b8556)) (q (ReplayFast.packedGroup 6 0x4212018c2ab000a00c4038803307060e041e88163090a014c135805880670a9c01482ab0ca605bc0188083266200cc02f40318556194c0b782a70052017c0028083002a00c44b886f702b2037cab18049870200ce1b890b0806300c41558653054e00a402f81bb000a020c00a8f830092128407480e5011e014c0f091fd04d609d41d183a907da00cc963809080930aac3298f8302de0a9c014805f03760014041849b009207848fe80ef07460e941d483ed017609cc01983811d820242024c2ab0ca605bc24d891f1f060a9c002808301c601a40eb97bd00a609ac13a827900920e0c1c08059ab6e28f400e405380520054153940b03da012e1188e2480933b04024836708365c42024c3d12c6e49ec0bb40318556194c0b781bb0052005400282a70b2e1ec40b183ed0f2a0ccc19c91fd090a0cc407288c3009200c47c184a1028604b2018c9710dee048a014c01501060a9c3a480310c1e014c02d806100fe00a487085190cd204a40258de680530054018807f00a6016c1538749010619447db802904a613dc2398099212209cc07790f3220a01647aa866b093e303204cc4731d160e44879407f80a60a9c3a4807f21c212ec25e90fb04f6400a03fc08300621944329805b00a6184c30882a70e9200140758669200604a405f84c102ea0c9487d832b256d018628b850480b7014c018860f054e1d2412980e901ca40f403f846300b603c407280e901da4384801902300c200bc25e809920da02cc02a882510524fa4401407f802a00c430780ed0a0a039407480530ca20a9c3a492fd21c2400c81190d3097a11942728de080a70a9c3a480152185014625e8a4480971bdc10e81b508b6468a018c2a70e920054041825321863b7c018804b2166014c87080ed01ce146405f8fb72046602c02690d308d20144851952100de0cd419d928306624c8403f4053a1663b7c153825300c23edc239805121465084a90806f066a0cec94190d306624c84029807fab5e4242028c02904a60144119807f2b5e207c848923104e609d4801874d21f5018607480e500c6400c811802f097a02640598825258643cc27092830139012e0188015054e1d248618083000a0aac129804b21c203f407480e504fa400c81190a3005e12f404c80b3104a4b0c87984e100c103f615387490556001404180150062012c8708ee11dbe430c7db838307024ed4192832b21460b7c9a0805121221444801404b8e9203b428c8fb7009643ac0c6904907060e0437b82f5074100c600a82a70e92430c041825320da03f401890b281fb06240c0818521d641247db80ed01d203948709003204600bc25e80990166209496190f3131a138404ed0a300c3434c23293d680630a9c3a48083006203b4094804b8cea4412018c2a70e9241b4155816f220a0a9c3a490e1002a0014155867107021fe41c1818f006200dc0e64031858a430c129803105e61e3400d9091028a17ac87d886508c622e4b45403187aa3b8476f8253220207fc358827b04d609d48019309181e424400090a3006209b48698fb7008f122497e40158556011c025816f00c20114023804b002a020c00282a70556184430986510e92027407e834b12160414094820312ea046491291cb11460ff402fc05f1bb904a68758fb7030e41b2082c00502ea1144195939281fb027415387490ca201840258047002a020c07e80bf040625d409f8fa520d2064483140fd808a00140ba813708a24c6c2b180ef07a20adc1398300817f43ac85981911f6d0276025821700c23c5c9f980e9008e012c1f080e5207a194400a94810c060014155931307aa07fc7e586c100b641cc9fc83830df101860258083000a0aac030809d042e0e0c1b393f3216102d63029344815753d480f409d813a0f4403080e9008e012c1f080e5207a0aac10b80b5060a0c0c93682b900b502760308047009600141558217070202ac04e80b5a04a1e3498940ab8156516a030c2ab002a011c025808302f20a9c00280610156085c1c0945b016a027407780892f4d02ae31a83b30c1a10349894061870605e2025c083000a0aac030804b0bbe124c055812d07060412055c04b0926177c0238015000a0a9c07e80ab25ce5b9c78b8019017e5722055c0ab0096124c0308083055618241b9811d86e22ff207ec0ab07a2012c24985d90bbe01840238015010603f430494fd06e602ba07ec3d1000a0a9c97396e7003203f4070830104e603ba055c3d100961244249847f0bbe118c0238015000a0a9c155838106160474178804525ce0bd4b73801901c203bc05f827b088e07fc34587450ff208a4055411d823a0ca402585df054e00540238493000a0aac1c080b501de0224bd386c50616124423f84630e9204a413f87910d4a02aa094c04b0bbe0a9c00a8047092600141558381016a03bc044811d2f4e1d2438f86c50cfe0ca43b7834b092211fc2d587f91cf213a49e095a30dda1e6c7bb87c317f9047602585df000a0aac1c080b507a2011c04e827528b653e40ff80db8ff2285a05ac0bf017609ccbd3809c8097011c04180050556012c074933701b618d42ac80b507020e0c04e827524da1374bc88200816b1bdc2ac9337016a0f44a7e811d06e642c208ec0cb06e22f8205ac6f70169036e025803b266e03a402382ab0882480c3fc83f88097011c00a82a70556) (q (ReplayFast.packedGroup 6 0x183428b9313044a143cba793eb06f9089628b867d2a02183431b81e9203e1f842b494f4832b06541bd8508832b024c0ca404b88f6012a111c4790095088623a804a843f1084025421d8a02012a10bc473009508362dd804a840b11bc025420188da012a0ffc469009507ce233804a836b11940254191836a06420f6c5db07b107a628b93dc83cf0ddc330419d89220672066c37701990546a00815083c318f421b41878c7a061a048c09109d105960b28026828f051c02b41df81225e420eec62d1315075e004831883ab06a40d68286839b13cc2fd84ee8267095c09985b482570f2c3e58f851205038604480e10255072e00282ac837b172402541bba4660b943f541b5840a41e42bf91a6833b1a642f0928c832341d48be8579230d063e381861e8147028c2cc40d3809a034a08bc83f00a501ce37580730ca2490a040c69d0dfe0202047cbf3022e2f5a031c063011d05e60dc81790d310636025859f243a1d720c5c04b0dde11643ae418981261bdc1da804a812b003400980948207177c99b855b00964bf408141878f06573a024c04902fd060e101813f12e9038600c801301c10606462805682ff0d4c253804a82ef012c37b835282e3141c025416d86e60dc45fc4137809604dc4a58f7482d7485410f844282d3112c0254163a8d2048a0a1c6532c524c02016d4692f69000e079802d000501e603c804a802b129400a804a82471284091804a81eb1d7402540a9883e012a035c5d10097050c0258da680cf442cb2b404b884603d402580a900ce4caa025c0f50846012c10a806a82b7043c1b1406b80d6381c97a8df480d70aa403584230fea105a035c85112b2108c703806b0152381440989371bcd01ae02589971c0d019e0338c7e80972b1c211815b015252a40ab94cb0bb618dc0b1837b00d61dbc6f38e071c0a1c4402541638152108c0ab815b29521ccc4b3910882b7056c21187f51bce058c1558c8082c70c3c2c48f5d0552339a0adc4230c6e145caa380a882b30dccb67413387ba095c45188a5239604ca0a1ce0502b233a40338b7d1bda3a34790814282b305641ee814302b65cc46f3415b8846056c7038639015205641ee81430a2e551c56396ad114a21240b183af1be9058e21189370151056e0ac83dd0286095c7024159884652b45be414ba6e20e3c20141338c9e0f7409995c0818319442ed816e815337f40548ac70182369c351814b16f903066fe80a9158e16fc21180c1055233a40a58b7d027e5cac42a8857108a45bc69f85f7079a0adc1ba87f52676381a054c0a908460304a5d80f596fa381415582a9190233a4b4e8dec815303d47038da7084637f406094bb16fa02a415b837707a61db46fa862d000a0f741de8c811eda228c45291cb109256640e28135020e224207acda70faa03d20a5c0671c0903d60608e07061603d470241458706485a0a1c005190104de7d0905708e6417208cd25d0022004c82a4007800e1a6208ac60902d2062a081c10320b9041630786788207416c232905681eb35c4033800501ea04141658102820b0b2c63e41038c9a0f741df87cb066e0fec45188a5239607a442481d109a6052c2d740f5820603d43ea8105022a2d02082c9a3077e0ddc15b83d12676229493c83fb165a0f5c0de822082072c5c2088afc81fb0fcc05440f581ea295c07e8005162d03f648191e5253103d61ee825701ea001454040f587ba095c1df83711e9e001463e40df81be03d49a7832f00de48bc1f780150846194405a804e81eb037c19781a104fa03d4027865107020a0c35640f5865e01bc06f827d0342040c348817081bf48fc06f40c18f62030206fc32f0f62037c9a780f5094a0306060800081eb0cbc0d0827d02ea03c6a568027099d037e9a7832f08c6164400a40c19bfa1e946b840bf826206c2010c6ad004100ce1e68fec80530efc1e485ac802b0054014803281771a3cc0440b38bca46fa04ecd5b161207dc59140998b5614ba048c63900ad023e20a80948107020c04797d91825023e38987111771020e7128bbf0e2e30ca03fc70d008a474a030c10f1ab5017e21f975b1409016e8db91990e9e46c202cc66f0b19014e39086b2804f0164029802707b6095c02f402780b6001432c805304ae014c02d80050cb214240138663061a134474e405b80b6017e002813c80b7014c01380590c663a74be8868312ca134202cc0270041014e02b825a804f015c12d80270a120b14029402785520aac09e86a11206253443e8027047e19cc34f828a80a71f5407a80518fee17da025d0ff1e024422024c6f124aa1bda019cfdd002a00a42358fd4805311dc26b40159fb246442379176800b0a9c155800500ae1a843a487fd2209001602586f70066001415582a701060054014805f040644f4024891f00a60142025c033000a0aac1538083002a00a402f8203227a0124028804b12e2247c029c975244a472c45196248097012c86e90bf041a12f40748ffe80a3012c101805f186a0dc41fe88a323965e944ba932b123e25c41328f19179501260198015018100ce15380830052146437b89710ba243a4018c67521f1001615582a7000a020c014803101ce14648fe86f700be0fb402440318ca60aac153800501060054014805f006207740ef80e301ca0fb4029838101fe0dc413a8ff7215242b47d6909900a2) (ReplayFast.packedGroup 6 0xaa4002872f0bd243fa00ec00d0faa001c1548005002e19442ec8a170dee06f2006c01705520034a0b8d1e801b001c00b82a9000a003437b95c525ee14647d485df142e17bc30983cf010a0754785400d855234740038017055200140b2801d079e021400685191f5217942ef92d30c2600b40e481d5154a060c08a41d5802e10e435f82a9000a17dc3cb85ff1312223405092cf01dd072634c90df030617dc08ac175210100b61549514803b0aa468f400d802e0aa4006801d0872059400380050c720214969950b0e921afc3098bd3005a03a4072947d266e22343968701014a04542f081c78d32018c09dd081030643ca08ac017010a0f3c154800521be17ac2fb81b300420752016c2a902ca005c0068bd3010a001c002802d2842048c9b985570276246a016c02d2a3e03e2016c6392a160f3c21c89070bd60deca9b83a3005a048cad48c03022e3f145e9400d800e005c154800501da145c334866f0e5e300c3e783cf010a1afc396869d0e021bfc00685f7120e089c5e98e710c3e4b7c0d98fc51cfa0b9c08a88910d3106ce20092b880b319bc76a80590b1601d2006c005002e145c39780850d7e1cb437f80070f9e19a4a368ed50a99001e00b82a9000a533433e8c070c1603ac07685170dee071c0d9872f18061f3c1e7808511fe1afc328872d03161a743809215291e10fc0068179120e10041db82c3290a0c9400341b3a82e06ca0e3c7d5037b17a411b41b3989633cc38a864482cf005c0028e41192a059c6a78e41183a1bdc16c8e43030202142ef931482cf005c1548c1d02ca080c002822d1b06529410986f706ba069c3fa840702ce5ae489741a78a32301c7d485df1c6e225c71841679c861c4c64a413d80f23f9a08bd46927f639b4446410b837a01e442141098dee08740b4917680a70aa40788005157a2994548802905962bd2014c7d5002e042c00280cd01e20f4c3e682b70f9e0ef4014810914ca29ecaf5836f115224bc0298ae32dbe1c1c3a9875915ba193c1684053877a03c453295eb114e2054452884914f60dbc4bb83eb061618b4bc9853d0f362b743278f4b1ec204d402a834903ba497c9a985710afe48fc7a44029800a005c07880cd02120f4c3e78053161a55fc50988a511522e7c43a892f2dbe1e343838e69249608f4b758b95014e00a403fc5df1351014e1de801707ba57ac45188a51152229c8e58849125e20549129673022e1f3c1e982971c6e38c4029878d00fe059a08bc3dd0c9e0744ae0813500a6392494b96de80a70fac163813d184e0dbc02981df01221dbc79387c1053a1e6c7514053822e1ea4029413dadbe1e34128805282130ef45488bc3164e55fc509960511523274652892f2dbe042438380291929042e05e82a9002e0014712813d195a31dc1de810a827b02f471280170552001415183bb1cca042e07880cd02162bca066c3d30f9e18dc28b82b706ee033417c81e72d4a51a426c84db0fc210e2085c7cf02da28445d88c351ca23d3cb6f878d1cb61c1c38686510a4a39a419040bd855202f46ee800501e202f46578bb107ba5cc205ec2a9000a02f46ef8c7b07a61f3c1548715021624ac43a8bfd026639a495f4133878e54c2085c715055203dc3ac40bd817a1a1c00280f117862c9c1ee9625048222a4497810b0eb2044e27e8c948217589445288492082041c476836f09721c1c26081df2dbe1dbc64e88df0a9216ac2d886992b7e0b8205ec0050d0e32c202bc39705660ad43d3401780ae096c00b84ce816f08fc456885110f64b140e4825d0696589a04cc10700a3042c81a4027a8425294aec81228043002404690b4802f001400b87130279005e1e58021002e18ac3ee82830d425462010c027038e00141e580170c5600841ee95eb2fa219740994039835e06c41a58098805308743ac40178c36142402b8005099e009c01c86ad002e00a4092803b00ae2004b9382070bc610b428a81b28053200412d9727040e1efc01490ff0bde4bdc87c40298052133c38985ad0c02196cb0285b6802f015c01c86ad1002005c26890b6802f001428480390d5a02f402b84cf004e014440086f722aa0dbc6ef85ad0e2618fc10e801680a315f42a185470596159201cc50900ae0a0c0e583cd00a21ed414181cb0a1201441bd812509be1bdc00283cd099e015cafb80b70fee00e205bc57d0a86157c0d383df03ea58ec095403986f63b3c09780390dc1014614181cb099e009c284800500a202dc1a5840702261a4c0ba847c82270a0c02b8231022508de39791b084631bdc3df82078d0a5b4a05bc28300a2072c2678027040e02dc14180570fee044a05bc1cb00a21bdc2ea80b6840f1a4c0ba82070d0211f2103c1750d26157c2c285a0834f15f478a854280a3072c284805700a102de1549639040e16e405b869f06b506864728f1a832b176c07e403b835a065401d8407207d00ee0d08093032a06b40d380ed016a08c401d41a18342024c37b41a18342024c0d692fd03db433c87481f3217d00ee01d84410c6a1aa20c8c0fd000a1bdc84992fd03da064405d8443046e31ec5fe81f71a6908de892912303e644620f6c6f71b5a373c6398171016203b44bf41a1835a0684049819501da194405a845d03d90416303810484673cec2b74231832a06b4043808d012606840d38230815702ac0f44231aa02)))) (q (q (ReplayFast.packedGroup 6 0x1d241e787cf003a05940028037004e14647d4818100b6177c0ba826f07ca17fc9db4037804205f400b87f5001a348ca0b8085079e00740b280070552001439f8167006e14647d481810bbe05d40ea81c8806f003400e8007002e1cfc0b380210fea04f2010c00d002e0aa43a4801d000e00dc01080590dee009c51a953b02ae1ec41af952112ea084c3d2913a80b3008400b87f5001a348ca0b8085079e00740b285191f5206042f285df0d3207540ba4027810a1bdc7f1802711fe468c3288205290e4612013d80b230a08040ff919522d2145cac64021806e003400e80070552005c0138020806f003400b82a90fea505c042800501da03a4adc867d08724cdc44695c518061a64bed803b025d009e3fa81650e7e080c51a953b02ae1ec41af8975034e225c10685f10bc238c2010c0170fea003469182a90e92505c04283cf0c721f3c010950b0cfa00dc02d85e50bbe09bc26a869903aa009c3d8814f2576185a01bc6f71fc6465410b820122d246149a1925c8043005c15487490fea1464709400d802e505c04286bf05521d243fa83cf003a05940038005001a1464076851701ce300c39686ff081e0084a5480370d3254ec2f0818b03e2485201bc7cf00b204a401b855b0af501660be87cf082a58440b5818b1d4200da010c007003a005c2079417000a021435f800d0a2e1cb437f80e701d61c04052869d1806146437b80ed05521d243fa83cf0c721f3c0b290df0bee089c0108699013a05d499786511dde007c02c88fe813b04a401582ed0af606ca015d0b31f6e06148364021802e001428b90df282e146435380850d7e1cb437f869d180603b43fa83cf0c721f3c0ab953706f6062c1d183a70cd2187c4a1853102362242006c021002e1fd431c801d02ca001c002950b013a003486f85f70055003600b9417000a0274ae287f50cfa18e4a8582a90e92021400e81650bbe155c2f081c70019027600b87f50cfa18e4a85801d02ca001c04e89070bc229ec5868c2d02b62f7a04ec01725a6184c3fa867d0c72542c0038021282e02141e7801d02ca0754015406d843a4652015cb0d17d630741428c2c804300145e18017282e021435f82a90fea0f3c31c87cf003a05940028d23004200ac07680e52b72542c33e8439266e2234ae28c030e5a5f6c380812f007606cc34c90df0206043c4e590208057005c15487f5282e0f3c00e8165000a00ac20483e500b61bdc03685171806089cb2a406d81de03fc044952b1f89016e1e780170fea00ac20483e50746505c042801d02ca0aa40028519030203bc07f85e50bbe0224070952b05fe4c547e2402b802e1fd46919417010a1afc1e786390f9e10040158519030203bc2ef80a100a306cc08687968057005c0428005299e1fd469194170d7e0f3c3e782a90dee00ac28b8c030e5a1c0437f81b321be52a401b818b242a00241148f76806f19a42a6402b8dee100400b9417010a1afc3fa83cf0c721f3ca85867d01de028437e81b3021a56c40914021802e1fd46919417010a1afc15483cf0c721f3c07480eb04de39b433e8021080206cc08687970bbe178437b837f181e3dda010ce6d08120f9401086f726e6009c7e240219cda177c26a802703b100760158e65003a005c63f8007055200143fa821500425332015c01d1c4a001c015823f0e2e24244aa8877026500ae0028cae804300842f08639079e542c01085df120e5c9404e40218c720fcc0f790de803b005c31b8c7f006e551c003800500422ec472d8caf078e00741e185e501261fd42038e650372095408380511ca1007665783c70c6e551c72d8c350dee083406390e91b2a1784a9d8e511cca0afc02884a9020e00740154021802e18dc63f80372a8e0aa40028653286a5fbc0a883e90286035c8ee831b091a1bdc0368c3502c6008201bc05b15e6005ca1a8f35186a101c07283e9042a00dc2b88e411cca0f2c1b980d11ca2130c0b4806d00f23f22068c11100a100de1548007002e50d479a8c35080e03941f4863718fe396c01b956303c601e47e08d9480b7005c63f805b01a22bcc3fa8e651cb64cacb438e5081a32bcc003805b0552101c5d88571027e390461a80d106e6406c2d4906280b7005c31b8c7f000e0aa400294cd0872542c08b874900b6177c37b809d0bee1ec40ba8d951cb61e9416b8203029a41fa04ec6f70e92356c0b9809d032630ac4ba8218813b1bdc241809d224d064e579815b87c6056a0b9cc9119422a345918bbf01a201e41b583e3027e043c0c9405b80b617dc6578d5b186a394472d8af306d604560fb826280b736547208e511762104c72d402daf5603ba006cc032b2e116409140078552347400b80070fea0aa468f8165002e001c2038405055200146268bd30e260b6465c959f0c7e254c27b8815005a342c99597851a26003455283730b7e1f1c785879b02e50036154802d1a1600340028c4d0e2618fc12a821d1a0100b600b800d0c6e0aa40028c4d0e262f4c1e482d91972567c4a988ef129a23d431f84f70c66059459e81590eee2a94aa38d1323e20afcb3f81070952332c00ec117006500361548005189a1c4c67a80b12c45001e154801d001a1f54002800713b217bc97b87ad1a3a46f46268bd31a260b643d28cb90bee332a003c02d002e145c21c82a90e92001c9fd936700b63472016c00d0faa) (q (ReplayFast.packedGroup 6 0x1cbc076800706fa1bdc04d808303da2544a43910d1eed016634c8001015a005c00580ed0056001c002805900ba0df41e981f102d502e68ad917d04423f5200ec01d230d0166a4384590362300c02c837c80773f848d08205230500b692e86fd0059002e003802b0076002c05c844102ed02b600080170d32001428c8093018e1a2c06480ad093d0326063868b002e146404980050d7602b400a40c7800e00ac00b85190126002c0a084470173005c05a800706fa0784989400b801600244da81b125da0df2057c68b015b490c9d6802c80df01bc22c409b9fc2459c11091a080874a3c0214071ac3615ca034c02b000a00f405183bd07ba0fec45188a523962124b8a81d08087010c7eb8fdf03e63f4a021c04322ca08148ae4043844207fc8bf4013873a484c15240018d3200040218012808f011c02840438126021c076804324ba0622021c01701da024c37b8087000a17844e080af00a2254422f822f0d1651f2009c001002e1a640158007000a01a42f285e100e21bdc05c81230cea19bc0098009136a06bc090804301fa01d4037822b1f8a02065fa8bef17e62edc96a8bd680eb03f400380050e5e0ffc399803d235d004e03480170d32179437b802b0002178403880b9024619bc33a801300ea020411586e90159020600286990002005c03485e50bc202e437b802b00e2048c33a866f002601d439787b1024e020203ac6f7005601c409180e7000e072c002806f045601d4ada8fc50f62026c8c3916d03fe3f9203ad2330fd60e641ce83d306220a92037c6970d16300c0dd4013802e179437b802b0bc201c4091866f0cea001c4d181cb00260a640378293035e1ec403a973507a6051c91982fb1ce2026c7bc40758f621bdc002872f00ea08d4040c083013643f203ac00703960a4c14c86f7000a5eec7be82f68027005c2f286f70056178403881230cde19d433480e7000e268c0e5800500ea004c37080c6802700440648c0300260e9c1d886f2802702040098011096e1b0a064d2330fd60e7c1e994592521031e3978083236102e600b869900d2179437b89a30bc200040028951017219a433a866f24ba116400486970d161a54601820b037604647e280831db502e600b869900d21794000929f0d32000403480170bca001492e86fd0022030c077407188824a3c08f40698d3200043d88017036e00ac0bc80fb02f601c40348005017203bc28c86f700ba031c0bc405d8dee0032000c0170d3200ac00386510bb6072c060851901da03ac07381b702be055402e800b049608cc30a8105096a013c06482a5073247640b580cf000101760af85db02f2194402e928f019e176c00040cfa0de166c2ce818c80031bdc00040c985423c1c24b87428183001c0608016818f3c5c21240b3836e05e40bf80fb1dc90276a43812281330db40854085800e3772036cddb1b8e03446e74063800e2ff201ac03506de3e3202dc0070395016617a81de80af05a46e0405598e229fc0688c72807b001c0028ddf007a31dc38983c51c49014e86490f104423eea028d0dd217e06d486740378bc60522019c377056e22441cc879e804b0094532802b800e03c40e54025804a0014548402595ba193c0038abd00562bd431983bb07ba25dc5a980252bd60a3c8e588a503a2074c424805501e63c6c787895a80572bcc00386990b72145c129803300562ab453d96cb028900ae0158aa5000e2af41ee8add0c9e5ab445191cb03a200ccae080c9019e229c40a88a9125e229401b8ab107a621240038abd07761a642dc863712ee0d34383870f0e161fccb6f876f15c61f0431687a3062e147c0e2403780a61a62019c00725162af2015caf32d3a2b72013c027044208148159267205d009e81681ff2066499c8184001800242c43dd90e8804319d47f3400d801a3ed200ed1a703e645b2006d0bf03fe433a003c02b004200740138007001a00cc707402b80420074013871307924abc0034027801a00146448021003a1c4400281130c7d0036002800d17860034010801d02ca001c5868903129a21f44f18c1c801b008400e80270e2600141e580170c6e145c0068165000e0aa416c802b00662e541f18d4f1c62240c78a812b079a0564a8c81f5055e28d4aa3837b1c6e026417f40338e261cfc3a9892b129e240a015c749265600ac39f80370c4e10b42ef85ef25ee4f1a015c2d90e262e541f18d4f1c6e28744818f1502562534a8c81f503f207ec8e5887d0e721cf402b922506be28d40928032804f001464a8005003a05945938017000a001c00e8021004e1cfc15487490a2e00ac01bc6f700d900ae09a8017000a083c652813f029a2a4463483790165009e39f898710aa21644a7892f1ea6567c3ab8c9d0e0e189c10e4021801a00740b28007000a32c45d9969d1c85003600b82a90f9e18e41e78085282e1fd43a486bf001a348c0108027006e01640c0805b0bbe09bc031802b08020142031c01700b214643fa8fa9004e0084154801d02ca001c39f818302ce420202cc0370042003437b80791f6900de0138021002e1fd4a0b808505521d2431c801d02ca001407680e92a1619f421c9337111a571409d4027804205f400b87f5010a18e400e8165000a009c07680e92a1619f421c817500c64cdc2fb85df111a437a013c02102fa005c3fa800d1a46505c04286bf0552) (ReplayFast.packedGroup 6 0x6428c80ed01ce072c00880fd0012004c00f92510039007e07a92150075004e00381cb002e00f4009895101ea110c36280bb21e9004e1f5801d01ea110c009816a803b522c9ea9487241100261f5800924ba03d49878ee7008a05e419780230076007400f40238d825624126401f98e62edc1069756803b00b400e975703ee448c1028fbc803b2fe438a8bee802305840d880110012011407a925124b64f143d59208802305840d883eb003a03d4928801102625cd415e86db24b5004607a8161036e268c32886352952149438693390f560c9c3fc925b0fc600440c78ed11d8608847da401d82c20fac221928f0d1a52a4bee92ef24a21fe4152839d02d500660068017000a0074074817f0082030c00c801f02c24cac05f401f803a001400680e902fe0104061809f002a5eac071805b07d64ff491f82a4803b001c0e5801707c2001c00e80ef0ade024c04688170182054c0c8401d801a005c003800501ca036406e817f002a00741a5801f004606c4773928f088e247c0574023800a001c0b080fd0045007e06e80d901ca005c002932b00fa125441180371e750076059849502f10036006801d000a5eac07480e3000e005c0e583eb0dee007c48f955e803f1bdc24086bb008241ec9a995e3018500760038017001a072c37b809301de036406e891f2abe007435d801f00fa111a00ec01d0696001c00681cb0dee024c07780dd000a03f4aaf84350047020469a8dd318f604546e5401d800e00340e586f7012603bc06e80d926ee03040bc90bd01160114aaf400da926005a005c699001e002c00e80170bca1bdc337867501da176c2f08005004601bc006402d9ab61c54694402786d25b2200ec0170bca1bdc33786750bc20a24016400b802e1a642f085e5001e00040058027003a067421f975b0d8a501c016401d8d32002c00b85db003a179404e80170bca1bda013c0170bb603f40d2819f02ba00742f085e5000e001437b8027024604dc4a8979f011e1a2c1048fc4804f007400b85e10bca10fca2e975b0d8a03bc01180170ce2176c00387f301760e6c1cc81cb05360d02011c0170bca1bdc016400b8d320004007801d002e17842f2800b004619c437b8123087e5174bad86c501de009c016c0170bc2176c03a4027802e176c00387f30176072c14d8a2080471a64000800f0016007400b85e500461bdc0914023802e176c2f085e50056001c220843f28ba5d6c07e86c501de022414d80bb14421fb41ff803d2381002e00b85e50bb6002c00ec0170bb617842f289c10dee011a007c001002e1a6400282b706ee00740768093010e008c2f085db034606a44e08033001e1bdc0284023810e03b407480e5002e001405a83e10046205c97681ea80470ddc15b80a50ade0e941ce96d7033659f200ec69900020ddc00e81b702f2477c09a816102ba008c013923f23d64bb40908107000a0054ae286df049e024403480431d8e557a013c0170a325deca4386f701e9008e1bb81b702ba05e4976812102a6058400381cb07d63cec125927b241a0a9200ec69900020ddc00b85e50bc2176cbbd82b7000e1bdc0e5800d001f0fac4a893a7260d002e002802c80031a64000800b001e007400b85db000e01ea00ec0170bb617840d285e5069600ac00280fd1e820b8401583d31e821ec400b80050dee18e402f834b003a008c6bc937118d1008e0a687a520fd00765cf8b8916be02a43d2916c801f1a64000800b002e176c2f085e50b560d2c0158005001e00f400e80270e2e008c0158005009a2e7c9708c60809b18bc054851d0341008e0118bbb012e325a013c03d005600141a7804f004e0132027c00526e2326a013c02b176600ac1a780051e9a009a00ec699002e002c2f085db005600745c38e151c323d346bb401d800a1a6400b800b0bc2176c000800f007a3224015864101fa0b141de834b003a271c7798e10803b190400e8b9f012e2bfa00ec64d07ee22944a796990591003e0d581ad002e176c2f081a50bca16ac0078007009e377c1e580071bbe18cc00e80531ac236acb3f87772bd223da029c0071bbe18cc00280531aca053439786f720f9014e28e80a90eee239a00ec633000e00746e1404f869600141de83dd07ea228c8e5831307ba009cad2804d9c324dc4651402798ce4dc46bb400f835606b400b85db0bc206942d5834b00562e7c007802b000a009c1a78ba516162c945ae80398f4a00d2013c62d003b1ddc01c400f8056001c6ef8b6916a20f2c31987a50eee1f14a5087de8017002c007801b802e1464003891e801f002c00b8699009e18e4a65954701d603b43288001000e00140e5837d0dee4f347ac83d300be003c00d81df0f160bd4179818d03625d6484686150465006e601801b0a56033c00e80b9004e45ac3db9162804f07cc0ff8fdc801f013c34c800b002e0004003837d0c72072caa380e701d603b4002802703620bd40ef8c03001e1bdc87a4027a7061a641be8f5907a6017c14186f702be496c3658c0303be026c1798fb51ffe42540138a2d009a207c40e926b0e9607f410d9082809f005c0058651000e05bc0038017000a03b400586990ff21bdc39794cb0c0a013c0298f77010643fa029d46900a5013e3289383009e3aba005c0010d32001c056800b01da016402e88230dee1fe48788fe7040a436202ec0050016))) (q (ReplayFast.packedGroup 6 0x5403c86f70006001c0028fb521ba03a4519821d1ffe423c6378db704b2042a001c0170bb21bdc00a800100f20a0c2e985ab02fa00141b68019003a0ff47da90dd114e0394074809514665a5410e884520423ffc8479045032e0794001401d800200541b680170bb21bdc03c82830ba616ac00c83fd1f6a437445488a701ca03a44e0821d10e621148108fff217e08ec0cc8197005e07948634019802e03b40104015802e176437b803100c6005c2ec86f721ba005c2ec821d001e005c2e9800107fa22944249673182d004661180111611004e63b8bf91b8e05b41e3810a80230f7461c400f8002001c08e400d86e20002005c37300210026015800700122dc4004800b000200ac0028371001a028c1fe88a5129e567c592814b170d003600b8009001a00140008371001616fc0158a1307fa2e7c45288a9114e21244a788cd102a004c2ef87c90ede2ecc74e966709a6567c58d8107014e1c1c10e8169001e5b72009c0170a2e002c0039312801f1074111400d80562ec2004c0010d46001c6ee8001001a002c0038ddf027e16fc002800f18f62ff4389890306e6588c4a980a7108a0024008c079032d003e0038ddf000a00f4acf895710320baa006c0050016001c6ef83cb000204fc326857102fa034403680550e26240c4a68955239624bc0e7834d1b6d002e000802b000e0014007800b16e231ec6e5864d027e0f1c1d78f9300ce212c3dc88ef0715002e003802b0002003c005857102fa0014006813f0022004c6da81db0f6205d463d80b11fe5004e0038001001e37743ea85bf000a31ec0088db50c623d747928cdb017a34d2008c001000e003c6ee800b002e16fc28b80110ae237040b4821d05a60ac2008c42d0bbe07a2006c00d001f00041b88005077a3d3c0158b2700020dc41fe88a9125e229442483bd1e9e00ac5098b9f0016005ca93800f0f1a5b7c3838bb1171201fc3ac821d1729003e00583bd00020dc41fe88a51092549c45388451e9e00ac5098b9f0b7e15c400b800f033201dc5c485170022177c506842d247626a40c3955f08ae091498c4011800200ac03c8b0c801f0004015810f169d002e000817d0056001c00280a700160dc41de8f4f164e2ec429d868714262d3c1fe8b89173e0f4c3c687cd114a5b7c42488750e0e0704130810703ea1b8c1c08304801700ac0038b71014e00042df8007000a193409f8c7b078e002c0078dcb00220bac0e097b1020e043c2f98d35133e0f4c3c687cd0dc635b2008c5bf0c9a04fc1e3800f1b96211c42591cb11ea2114912858322de0e3c2f98d351d4e0192007c51d2cae5b642c1400b800a001c63d83c7000204fc6ee80e901d616fc00b844917fa0dcc7b98dcb00ae177c50690db01ee36d2004c005002e177c09c4001804a003c00580170012178416d800b002e009400086370a2e551c72d400f810a002e005802b172a005c00480250022003c00580010c6e145caa385ab0056001c0028b71174e261459381950026080c0148b0d16be3d0401c40138056005c00480250bc2002c5cf862d0a3a17940b4864b000a0ef40ca821d0b56000428b8757125224b449a923511ea232c27581cd0b02012c11184a9095a12bc06287a10f3a01dc20e821f0d1203bc9fd8831014e4cf405b80d28023002c0158b95002e002401285e50002145c10e84a2801f002c0158bb3000a00ac0048017004a179400585e1173e001c00087f90a2e10e406d86372a8e16ac58686f7022e003c97e807301f1003e316800f16ca2c6c58087130eee0dbc297400f843a042431f8713163d002e00b80010a2e009400485e50016087437b90dc8017002c1de8009002e00940ca800f2bd6228c47a80070002005c01280090cd6036c2f086370a2e551c00281cb019a38c471b967f1b05003e00b8009037e0092005c0071b81002601280010012016c00b85172a02003c33e80b50022004c00586430c6e551c0158007000a4c4c06681df13de04d400c83dd0029006609a86431ada372c6e981c317f900561de8070801f003c00b85170cfa02d4008801309aa05fc35b8048801f005c28b867d016a00440098007001d004e00b851707c218dc0748093011a0c8a008c00703c21fe2005c0070016003e0e580170a2e3dec07780a12a02184c30886372a8e00ac003880b01ba0a7c97681b10a7e0f4c989400b8056005c5cf800b014e00341de86370a2e551c5868ba7001e041c0e0802b1092229400881b70a6a3d041fb835516bd00461a583771e820fda007c007039600fc07180170a2e00ac0d881b90a6a0d2c06f8f4107ee4c4c9ac8561114e0f4c40a83070ede0c52006c02b000e2dc2005c02b002e145c0028b9f07c218dcaa38b0d002a48fc08b97570b622e9a004c001000e072c00480170a2e0f84989800b001a10bc39093fa8017024c00b86370a2e551c0eb95010c26184433e93471ef61f9c005400d802e18dc28b867d001202d41f08007262611c40e580932a8e075c071800d036e06c41be9735001e005491f93fd24863e54904400fa6c24d4c9669208801b14d41be80d50371002e14a829f1e760edc7fd81010361002637b80170a2e19f4003800901ca03a40468087039602ac34d8495044a1fe2004c0170c6e145caa38007002a4944a4386fd036e072c00e837c8003001c00280170d320004007800b001a) (q (ReplayFast.packedGroup 3 0xac0068b9f160a0db4508400d80160f7400080090006003461c8e488017000c00480071ba5000e00d800300021bdc03590e8800700040078003002e174c2ec800102fa00ac0038005003200740e58013070200441de82b707d6026400b85d9000201e400185d30b5600ac0028b9f193255d41ee88a9114e21cc42282390016084409a83490f3600d200ec0170bb2032a00cc003002e174c000817d025a0184000817d000e0e0c81d40158002003e1b9800e8007001c0e5801500020dcc00b85d90dee000400a80790032000c2e9801d0dee000403c80190b56001c00290dd02e231b45438daa803b005c2ec85d30002) (ReplayFast.packedGroup 2 0x90006396c01580010012000c003800b000a0ef445e801507ea22a449788a32396003c006817d002e00445d382e10a2e38dc32783892556074c6898d8f005230b41c196cb1aae0d3401383430e0e23ac37b4011974e0b2c72e400f800600240028ca4801b002c00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36297 : (runProg 6 (evenMask 217) (s36297,get4 s36297 0) p36297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h60 h63 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3316 u120 120) u124 124),(R (R Z6941 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z908,Z4604,Z908,Z908⟩,⟨(R u88 Z1637 88),(R (R Z5374 u84 84) u103 103),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5782 u63 63) u127 127),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z165,Z3540,(R (R Z7387 u52 52) u64 64),Z165⟩,⟨Z1146,Z4956,Z1146,Z1146⟩,⟨Z1847,(R (R Z5472 u63 63) u127 127),Z1847,Z1847⟩,⟨(R u49 Z2490 49),Z6012,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R (R Z7483 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1355,(R (R Z5200 u84 84) u103 103),Z1355,Z1355⟩,⟨Z2036,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2036,Z2036⟩,⟨(R u113 Z2714 113),Z6406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z568,Z4220,Z7780,Z568⟩,⟨(R (R Z1464 u84 84) u124 124),Z5278,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2210,(R Z5685 u103 103),Z2210,Z2210⟩,⟨Z2971,(R (R Z6672 u52 52) u64 64),Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R (R Z7076 u16 16) u52 52) u80 80),Z35⟩,⟨Z979,(R (R (R Z4647 u63 63) u103 103) u127 127),Z979,Z979⟩,⟨Z1726,(R Z5398 u84 84),Z1726,Z1726⟩,⟨(R u45 Z2330 45),(R (R Z5810 u63 63) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,(R (R (R Z7417 u16 16) u52 52) u80 80),(R u65 Z232 65)⟩,⟨(R u88 Z1183 88),(R Z4975 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1867,(R Z5495 u120 120),Z1867,Z1867⟩,⟨(R u113 Z2517 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z3774,Z7529,Z499⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨(R u45 Z2090 45),Z5592,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2777,Z6504,Z2777,Z2777⟩⟩,⟨⟨Z599,Z4361,(R Z7818 u52 52),Z599⟩,⟨(R u93 Z1488 93),Z5298,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2237,Z5712,Z2237,Z2237⟩,⟨(R u60 Z3007 60),(R Z6758 u52 52),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3428,(R (R Z7194 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u29 Z1056 29),(R (R Z4705 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1760,Z5422,Z1760,Z1760⟩,⟨(R Z2381 u78 78),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z292,Z3645,(R (R Z7448 u16 16) u80 80),Z292⟩,⟨(R u93 Z1299 93),Z5015,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1943,(R Z5524 u103 103),Z1943,Z1943⟩,⟨(R u113 Z2554 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z521,Z3860,(R Z7629 u64 64),Z521⟩,⟨Z1408,Z5237,Z1408,Z1408⟩,⟨Z2157,(R Z5617 u103 103),Z2157,Z2157⟩,⟨Z2803,(R Z6567 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4468 u63 63) u127 127),(R Z7847 u64 64),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R Z5325 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2253,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2253,Z2253⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),Z6807,(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,(R (R Z7293 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1118 u24 24),(R Z4933 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1817 u103 103),Z5447,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5865 u63 63) u120 120) u127 127),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z352 u103 103),Z3686,(R (R Z7464 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1336,Z5037,Z1336,Z1336⟩,⟨Z1976,Z5545,Z1976,Z1976⟩,⟨(R u113 Z2612 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,Z4064,(R Z7742 u52 52),Z548⟩,⟨Z1424,Z5258,Z1424,Z1424⟩,⟨Z2181,Z5654,Z2181,Z2181⟩,⟨Z2916,Z6616,Z2916,Z2916⟩⟩,⟨⟨(R Z774 u80 80),(R Z4559 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5352 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2281,(R Z5753 u103 103),Z2281,Z2281⟩,⟨Z3195,(R Z6869 u52 52),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z6948,(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R Z4620 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1655 u80 80),(R (R Z5378 u84 84) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2316 109),(R Z5789 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3566,(R (R Z7402 u16 16) u80 80),(R u72 Z174 72)⟩,⟨(R Z1169 u24 24),Z4960,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1853,(R (R Z5480 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3741,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u14 Z460 14)⟩,⟨Z1359,(R (R Z5204 u84 84) u120 120),Z1359,Z1359⟩,⟨Z2044,Z5570,Z2044,Z2044⟩,⟨Z2736,Z6422,Z2736,Z2736⟩⟩,⟨⟨Z575,(R (R Z4252 u63 63) u127 127),(R (R Z7786 u52 52) u64 64),Z575⟩,⟨(R u29 Z1470 29),(R (R Z5284 u63 63) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2214,(R (R Z5692 u63 63) u127 127),Z2214,Z2214⟩,⟨Z2989,Z6695,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R Z7122 u52 52),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4656,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1736,(R Z5403 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2334 45),(R Z5817 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3617,(R (R Z7434 u16 16) u80 80),(R u14 Z255 14)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4981,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1871,Z5501,Z1871,Z1871⟩,⟨Z2522,(R (R Z6174 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z506 u78 78),Z3826,(R (R Z7556 u52 52) u64 64),(R Z506 u78 78)⟩,⟨Z1391,Z5222,Z1391,Z1391⟩,⟨(R u109 Z2116 109),Z5599,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2781 u120 120),Z6516,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z606,(R (R Z4368 u63 63) u127 127),(R (R Z7822 u52 52) u64 64),Z606⟩,⟨(R u93 Z1492 93),(R Z5303 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2241,(R Z5717 u103 103),Z2241,Z2241⟩,⟨Z3041,(R (R Z6779 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z87,Z3452,(R (R Z7198 u16 16) u80 80),Z87⟩,⟨(R u93 Z1077 93),(R (R (R Z4719 u63 63) u120 120) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,(R Z5427 u120 120),Z1765,Z1765⟩,⟨(R u45 Z2386 45),(R (R Z5842 u63 63) u127 127),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z315,Z3653,(R (R (R Z7452 u16 16) u64 64) u80 80),Z315⟩,⟨Z1316,(R Z5021 u103 103),Z1316,Z1316⟩,⟨Z1951,Z5530,Z1951,Z1951⟩,⟨(R u113 Z2558 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z529,Z3866,(R Z7712 u52 52),Z529⟩,⟨Z1412,Z5241,Z1412,Z1412⟩,⟨Z2162,(R Z5625 u103 103),Z2162,Z2162⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R Z6578 u52 52),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4511 u63 63) u127 127),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1509 29),(R (R Z5332 u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2257,Z5736,Z2257,Z2257⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),Z6830,(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R (R Z7300 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u88 Z1124 88),(R Z4939 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1822,(R (R Z5453 u63 63) u127 127),Z1822,Z1822⟩,⟨Z2466,Z5966,Z2466,Z2466⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3691,(R (R (R Z7468 u16 16) u52 52) u80 80),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1343,Z5045,Z1343,Z1343⟩,⟨Z1996,(R (R Z5550 u63 63) u127 127),Z1996,Z1996⟩,⟨(R u113 Z2616 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z555,Z4095,(R Z7755 u52 52),Z555⟩,⟨(R u60 Z1428 60),Z5262,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2185,(R Z5659 u120 120),Z2185,Z2185⟩,⟨(R u113 Z2933 113),Z6636,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5359 u84 84) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2291 u124 124),(R (R Z5764 u103 103) u120 120),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3202,Z6879,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3327,Z6957,(R u65 Z24 65)⟩,⟨Z936,(R Z4627 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2320 109),Z5796,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z182,Z3574,(R (R Z7407 u16 16) u80 80),Z182⟩,⟨(R Z1173 u24 24),(R (R Z4965 u63 63) u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1858,(R (R Z5484 u103 103) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2509 113),(R Z6028 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3760,(R Z7500 u64 64),(R u14 Z472 14)⟩,⟨Z1368,Z5209,Z1368,Z1368⟩,⟨(R Z2056 u8 8),Z5575,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2748,Z6432,Z2748,Z2748⟩⟩,⟨⟨Z585,(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7797 u52 52),Z585⟩,⟨(R u29 Z1476 29),(R (R Z5288 u103 103) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2222,(R (R Z5701 u63 63) u127 127),Z2222,Z2222⟩,⟨(R Z2993 u124 124),(R Z6706 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3390,Z7138,(R u1 Z43 1)⟩,⟨Z992,(R (R Z4671 u63 63) u127 127),Z992,Z992⟩,⟨Z1751,(R (R (R Z5411 u63 63) u84 84) u127 127),Z1751,Z1751⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩⟩,⟨⟨(R u14 Z267 14),Z3632,(R (R (R Z7438 u16 16) u52 52) u80 80),(R u14 Z267 14)⟩,⟨(R u29 Z1255 29),(R (R Z5001 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z1905 109),(R (R Z5508 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2530 49),Z6224,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3830,Z7584,(R Z510 u78 78)⟩,⟨Z1395,(R Z5227 u103 103),Z1395,Z1395⟩,⟨Z2133,(R Z5604 u120 120),Z2133,Z2133⟩,⟨Z2785,Z6536,Z2785,Z2785⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4419 u63 63) u127 127),(R (R Z7836 u52 52) u64 64),(R Z613 u80 80)⟩,⟨(R u93 Z1496 93),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2245 60),(R Z5721 u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6785 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z7247 u64 64),(R u1 Z91 1)⟩,⟨Z1091,Z4922,Z1091,Z1091⟩,⟨Z1788,Z5434,Z1788,Z1788⟩,⟨(R u109 Z2409 109),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z320,Z3672,(R (R Z7456 u16 16) u80 80),Z320⟩,⟨Z1322,(R (R Z5028 u63 63) u127 127),Z1322,Z1322⟩,⟨Z1963,Z5535,Z1963,Z1963⟩,⟨(R u49 Z2588 49),(R (R Z6322 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,Z3875,(R Z7720 u52 52),Z539⟩,⟨Z1416,Z5247,Z1416,Z1416⟩,⟨Z2170,(R Z5634 u120 120),Z2170,Z2170⟩,⟨(R (R Z2861 u52 52) u64 64),Z6592,(R (R Z2861 u52 52) u64 64),(R (R Z2861 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4521 u103 103),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5338 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2262 60),Z5741,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6842 u52 52),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨(R u88 Z1132 88),(R (R Z4944 u84 84) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1829,Z5457,Z1829,Z1829⟩,⟨Z2473,Z5986,Z2473,Z2473⟩⟩,⟨⟨Z406,Z3713,(R (R (R Z7473 u16 16) u64 64) u80 80),Z406⟩,⟨Z1347,(R Z5052 u120 120),Z1347,Z1347⟩,⟨Z2001,(R Z5555 u120 120),Z2001,Z2001⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6358,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z559,(R Z4108 u120 120),(R Z7762 u64 64),Z559⟩,⟨(R u60 Z1432 60),(R (R Z5267 u63 63) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2189,(R (R Z5671 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u60 Z2947 60),(R Z6652 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4587 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1604 u127 127),(R (R Z5365 u84 84) u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2297 45),(R Z5770 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,(R Z6911 u52 52),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3337,(R (R Z7068 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z957,(R (R Z4636 u103 103) u120 120),Z957,Z957⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5392 u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2324 109),Z5805,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R (R Z7412 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),(R Z4971 u103 103),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1863,(R Z5490 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2513 113),Z6072,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z483,Z3764,(R Z7525 u52 52),Z483⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨(R u72 Z2074 72),(R (R Z5580 u63 63) u127 127),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2757,Z6444,Z2757,Z2757⟩⟩,⟨⟨(R Z591 u16 16),Z4336,(R (R Z7807 u52 52) u64 64),(R Z591 u16 16)⟩,⟨(R u93 Z1484 93),Z5293,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2230,Z5708,Z2230,Z2230⟩,⟨(R Z2998 u124 124),(R (R Z6749 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z7187 u64 64),(R u65 Z64 65)⟩,⟨(R (R Z1014 u24 24) u52 52),(R (R Z4691 u63 63) u127 127),(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1756,Z5418,Z1756,Z1756⟩,⟨(R u109 Z2358 109),(R (R Z5828 u103 103) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z283,Z3639,(R (R Z7444 u16 16) u80 80),Z283⟩,⟨(R u93 Z1286 93),(R Z5008 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1924,(R (R Z5520 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u113 Z2550 113),(R Z6272 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z516,Z3847,(R Z7612 u52 52),Z516⟩,⟨Z1402,(R Z5231 u120 120),Z1402,Z1402⟩,⟨Z2150,Z5610,Z2150,Z2150⟩,⟨Z2791,Z6552,Z2791,Z2791⟩⟩,⟨⟨(R Z617 u80 80),Z4444,(R Z7840 u52 52),(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5318 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2249,(R Z5726 u103 103),Z2249,Z2249⟩,⟨(R u60 Z3056 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3464,Z7257,(R u1 Z101 1)⟩,⟨Z1112,(R Z4929 u103 103),Z1112,Z1112⟩,⟨(R Z1812 u103 103),(R (R Z5442 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2440,(R Z5858 u120 120),Z2440,Z2440⟩⟩,⟨⟨(R u72 Z329 72),Z3679,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u72 Z329 72)⟩,⟨Z1329,(R (R Z5032 u103 103) u120 120),Z1329,Z1329⟩,⟨Z1972,Z5540,Z1972,Z1972⟩,⟨(R u113 Z2602 113),(R (R (R Z6328 u16 16) u52 52) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,Z3879,(R Z7729 u64 64),Z544⟩,⟨(R u60 Z1420 60),Z5253,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2177,(R (R Z5646 u63 63) u127 127),Z2177,Z2177⟩,⟨(R (R (R Z2866 u24 24) u52 52) u64 64),(R Z6600 u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64),(R (R (R Z2866 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4551 u63 63) u127 127),Z768,Z768⟩,⟨(R u29 Z1554 29),(R Z5345 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2273,(R (R Z5746 u63 63) u127 127),Z2273,Z2273⟩,⟨(R Z3180 u64 64),(R Z6857 u52 52),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3533,(R Z7377 u52 52),Z161⟩,⟨(R u88 Z1136 88),(R (R Z4948 u84 84) u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1839 u52 52),Z5462,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2484 u80 80),Z6002,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z429 u13 13),Z3719,(R (R (R (R Z7478 u16 16) u52 52) u64 64) u80 80),(R Z429 u13 13)⟩,⟨Z1351,(R Z5195 u84 84),Z1351,Z1351⟩,⟨Z2031,(R Z5560 u103 103),Z2031,Z2031⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6394,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z563,(R (R Z4119 u63 63) u127 127),Z7772,Z563⟩,⟨Z1445,(R Z5273 u120 120),Z1445,Z1445⟩,⟨Z2199,(R (R Z5679 u63 63) u127 127),Z2199,Z2199⟩,⟨(R u60 Z2959 60),(R Z6666 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z895,Z4596,Z895,Z895⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5369 u84 84) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2302 45),(R Z5775 u120 120),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6936 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R (R Z6942 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z926,(R Z4608 u120 120),Z926,Z926⟩,⟨(R u88 Z1643 88),(R Z5375 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u109 Z2313 109),(R Z5784 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3542,(R (R Z7398 u16 16) u80 80),(R Z166 u8 8)⟩,⟨Z1148,Z4957,Z1148,Z1148⟩,⟨Z1849,(R Z5473 u103 103),Z1849,Z1849⟩,⟨(R u49 Z2494 49),Z6014,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R (R Z7484 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1356,(R Z5201 u84 84),Z1356,Z1356⟩,⟨Z2038,Z5566,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z6412,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z569,(R Z4224 u103 103),(R Z7782 u52 52),Z569⟩,⟨(R (R Z1465 u84 84) u124 124),Z5280,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2211,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2211,Z2211⟩,⟨Z2978,Z6676,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R (R Z7078 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z980,(R (R (R Z4648 u63 63) u103 103) u127 127),Z980,Z980⟩,⟨Z1729,(R (R Z5399 u84 84) u120 120),Z1729,Z1729⟩,⟨(R u45 Z2331 45),(R Z5812 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,(R (R Z7419 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1184 88),Z4977,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1868,Z5497,Z1868,Z1868⟩,⟨(R u113 Z2518 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z3813,(R Z7533 u52 52),Z500⟩,⟨Z1388,(R Z5218 u120 120),Z1388,Z1388⟩,⟨Z2107,Z5593,Z2107,Z2107⟩,⟨Z2778,Z6508,Z2778,Z2778⟩⟩,⟨⟨Z600,Z4364,(R Z7819 u52 52),Z600⟩,⟨(R u93 Z1489 93),(R Z5299 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2238,(R Z5713 u120 120),Z2238,Z2238⟩,⟨(R u60 Z3008 60),(R Z6763 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z7195 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u29 Z1057 29),(R (R Z4707 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5424,Z1761,Z1761⟩,⟨Z2382,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2382,Z2382⟩⟩,⟨⟨(R Z298 u78 78),Z3649,(R (R Z7449 u16 16) u80 80),(R Z298 u78 78)⟩,⟨Z1304,(R Z5017 u120 120),Z1304,Z1304⟩,⟨Z1945,Z5526,Z1945,Z1945⟩,⟨(R u113 Z2555 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z522,Z3861,(R Z7691 u52 52),Z522⟩,⟨Z1409,Z5238,Z1409,Z1409⟩,⟨Z2158,Z5620,Z2158,Z2158⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z6568 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4469,(R Z7851 u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u60 Z2254 60),Z5732,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6810,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R (R Z7296 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1119 u24 24),Z4935,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5868 u63 63) u127 127),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3688,(R (R Z7465 u16 16) u80 80),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1337,(R (R Z5041 u63 63) u127 127),Z1337,Z1337⟩,⟨Z1983,Z5546,Z1983,Z1983⟩,⟨(R u113 Z2613 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,Z4084,(R Z7748 u52 52),Z550⟩,⟨Z1425,Z5259,Z1425,Z1425⟩,⟨Z2182,(R Z5655 u103 103),Z2182,Z2182⟩,⟨(R u113 Z2921 113),Z6620,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R Z4560 u103 103),Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z5353 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2283,(R Z5757 u120 120),Z2283,Z2283⟩,⟨Z3197,(R Z6870 u52 52),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,Z6949,(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R Z4621 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1659,(R Z5380 u84 84),Z1659,Z1659⟩,⟨(R u109 Z2317 109),(R (R Z5792 u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z176,Z3569,(R (R Z7403 u16 16) u80 80),Z176⟩,⟨(R Z1170 u24 24),Z4961,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1854,(R Z5481 u103 103),Z1854,Z1854⟩,⟨(R u113 Z2506 113),Z6022,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z465 14),Z3756,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u14 Z465 14)⟩,⟨Z1360,(R Z5206 u84 84),Z1360,Z1360⟩,⟨Z2047,(R (R Z5571 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2738,Z6424,Z2738,Z2738⟩⟩,⟨⟨Z579,(R Z4257 u84 84),(R Z7790 u64 64),Z579⟩,⟨(R u29 Z1472 29),(R Z5285 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2217,Z5693,Z2217,Z2217⟩,⟨Z2990,Z6696,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z7128,(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R Z4657 u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1737,(R (R Z5404 u84 84) u120 120),Z1737,Z1737⟩,⟨(R u45 Z2335 45),(R Z5818 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3618,(R (R Z7435 u16 16) u80 80),(R u14 Z256 14)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4985,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u45 Z1873 45),(R (R Z5502 u63 63) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2527 49),Z6200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3827,Z7580,(R Z507 u78 78)⟩,⟨Z1392,Z5224,Z1392,Z1392⟩,⟨(R u109 Z2121 109),(R Z5600 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2782 u120 120),Z6520,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z607,Z4385,(R Z7829 u64 64),Z607⟩,⟨(R u93 Z1493 93),Z5305,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2242,Z5718,Z2242,Z2242⟩,⟨Z3045,(R (R Z6780 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R (R Z7200 u16 16) u80 80),Z88⟩,⟨(R u93 Z1082 93),(R (R Z4731 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5429,Z1770,Z1770⟩,⟨(R u45 Z2393 45),(R Z5843 u120 120),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z316,Z3654,(R (R Z7453 u16 16) u80 80),Z316⟩,⟨Z1317,Z5023,Z1317,Z1317⟩,⟨Z1956,(R (R Z5531 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2575,(R (R Z6315 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z530,Z3868,Z7716,Z530⟩,⟨Z1413,(R Z5243 u120 120),Z1413,Z1413⟩,⟨Z2164,(R Z5626 u103 103),Z2164,Z2164⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z6580 u52 52),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4512 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5333 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u60 Z2258 60),(R (R Z5737 u63 63) u127 127),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6831,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R (R (R Z7301 u16 16) u52 52) u80 80),(R u65 Z126 65)⟩,⟨(R u88 Z1125 88),(R Z4940 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨Z2467,(R (R Z5970 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3706,(R (R Z7470 u16 16) u80 80),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1344,(R (R Z5046 u63 63) u127 127),Z1344,Z1344⟩,⟨Z1998,(R Z5551 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2617 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z556,Z4096,(R Z7756 u52 52),Z556⟩,⟨(R u60 Z1429 60),Z5263,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2186,Z5661,Z2186,Z2186⟩,⟨(R u113 Z2939 113),Z6640,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4569,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2292 u124 124),(R Z5766 u103 103),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3205,(R Z6880 u64 64),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R Z7010 u52 52),(R u65 Z25 65)⟩,⟨Z941,(R Z4628 u103 103),Z941,Z941⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5388 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2321 109),Z5797,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u72 Z185 72),Z3575,(R (R Z7408 u16 16) u80 80),(R u72 Z185 72)⟩,⟨(R u88 Z1175 88),Z4968,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1859,(R Z5486 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2510 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3761,Z7512,(R u14 Z476 14)⟩,⟨Z1369,Z5210,Z1369,Z1369⟩,⟨Z2067,(R (R Z5576 u63 63) u127 127),Z2067,Z2067⟩,⟨Z2749,Z6438,Z2749,Z2749⟩⟩,⟨⟨(R Z586 u16 16),Z4317,(R Z7803 u52 52),(R Z586 u16 16)⟩,⟨(R u29 Z1477 29),(R Z5290 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2223,(R Z5703 u120 120),Z2223,Z2223⟩,⟨(R Z2994 u124 124),(R Z6708 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3408,(R Z7152 u52 52),(R u1 Z44 1)⟩,⟨Z997,(R (R Z4672 u63 63) u127 127),Z997,Z997⟩,⟨Z1752,(R (R Z5413 u84 84) u120 120),Z1752,Z1752⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5823 u103 103),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3633,(R (R Z7440 u16 16) u80 80),(R Z270 u8 8)⟩,⟨(R u29 Z1266 29),(R Z5004 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z1906 109),Z5510,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2531 49),(R Z6231 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3831,Z7586,(R Z511 u78 78)⟩,⟨Z1396,Z5228,Z1396,Z1396⟩,⟨Z2136,Z5606,Z2136,Z2136⟩,⟨(R Z2786 u120 120),Z6540,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4420 u63 63) u127 127),(R Z7837 u52 52),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z5312 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2246,Z5723,Z2246,Z2246⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6786 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z7248,(R u1 Z92 1)⟩,⟨Z1095,Z4923,Z1095,Z1095⟩,⟨Z1789,(R Z5435 u103 103),Z1789,Z1789⟩,⟨(R u109 Z2412 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3674,(R (R Z7457 u16 16) u80 80),(R Z321 u8 8)⟩,⟨Z1323,(R Z5029 u103 103),Z1323,Z1323⟩,⟨Z1967,Z5536,Z1967,Z1967⟩,⟨(R u49 Z2589 49),(R (R Z6323 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z541,Z3876,(R Z7721 u52 52),Z541⟩,⟨(R u60 Z1417 60),Z5249,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2171,(R (R Z5637 u63 63) u127 127),Z2171,Z2171⟩,⟨(R (R (R Z2862 u24 24) u52 52) u64 64),Z6594,(R (R (R Z2862 u24 24) u52 52) u64 64),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4529,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2269,(R (R Z5742 u63 63) u127 127),Z2269,Z2269⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6843,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3512,(R Z7352 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),(R Z4945 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1831,Z5458,Z1831,Z1831⟩,⟨Z2475,Z5994,Z2475,Z2475⟩⟩,⟨⟨(R u1 Z408 1),Z3715,(R (R (R Z7475 u16 16) u52 52) u80 80),(R u1 Z408 1)⟩,⟨Z1348,(R (R (R Z5053 u63 63) u120 120) u127 127),Z1348,Z1348⟩,⟨Z2002,Z5557,Z2002,Z2002⟩,⟨(R (R Z2677 u84 84) u120 120),Z6374,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z560,Z4115,(R Z7765 u64 64),Z560⟩,⟨(R u60 Z1433 60),Z5268,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2191,(R Z5672 u103 103),Z2191,Z2191⟩,⟨(R u60 Z2949 60),(R Z6656 u52 52),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4588 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R Z5366 u84 84),Z1606,Z1606⟩,⟨(R u45 Z2298 45),Z5772,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,Z6930,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R (R Z7071 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z959,(R Z4644 u103 103),Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5393 u84 84) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2325 109),(R (R Z5806 u63 63) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R (R Z7413 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u88 Z1180 88),Z4972,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1864,Z5492,Z1864,Z1864⟩,⟨(R u113 Z2514 113),(R Z6080 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z3765,Z7526,Z488⟩,⟨Z1382,(R Z5214 u103 103),Z1382,Z1382⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5582 u120 120),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z2768,(R Z6446 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z593,Z4344,Z7808,Z593⟩,⟨(R u93 Z1485 93),(R Z5294 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2231,(R Z5709 u103 103),Z2231,Z2231⟩,⟨Z2999,Z6754,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,(R (R Z7191 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R (R Z1015 u24 24) u52 52),(R (R Z4692 u63 63) u127 127),(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1757,Z5419,Z1757,Z1757⟩,⟨(R u109 Z2360 109),(R Z5830 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3641,(R (R Z7445 u16 16) u80 80),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),Z5010,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1936,Z5521,Z1936,Z1936⟩,⟨(R u113 Z2551 113),(R Z6292 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z517,Z3854,(R Z7621 u52 52),Z517⟩,⟨Z1403,Z5233,Z1403,Z1403⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨Z2793,Z6556,Z2793,Z2793⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4447,(R (R Z7841 u52 52) u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5321 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 Z2250 60),(R Z5727 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z7259 u52 52),(R u1 Z102 1)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R Z1813 u103 103),Z5443,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2446,(R (R (R Z5859 u63 63) u120 120) u127 127),Z2446,Z2446⟩⟩,⟨⟨(R u72 Z331 72),Z3680,(R (R Z7461 u16 16) u80 80),(R u72 Z331 72)⟩,⟨Z1330,(R Z5034 u103 103),Z1330,Z1330⟩,⟨Z1973,(R (R Z5541 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u113 Z2603 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,Z3881,(R Z7735 u52 52),Z545⟩,⟨Z1421,(R Z5254 u120 120),Z1421,Z1421⟩,⟨Z2178,(R (R (R Z5649 u63 63) u120 120) u127 127),Z2178,Z2178⟩,⟨(R u49 Z2895 49),Z6604,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4552 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R Z5347 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2275,(R Z5748 u120 120),Z2275,Z2275⟩,⟨(R Z3181 u64 64),Z6859,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3534,Z7381,(R Z162 u8 8)⟩,⟨(R u88 Z1137 88),(R (R (R Z4951 u63 63) u84 84) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1843 u52 52),(R (R Z5463 u63 63) u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R Z2485 u80 80),Z6004,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R (R Z7479 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1352,(R Z5197 u84 84),Z1352,Z1352⟩,⟨Z2032,(R Z5561 u103 103),Z2032,Z2032⟩,⟨(R u49 Z2682 49),Z6395,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z564,(R (R Z4120 u63 63) u127 127),Z7774,Z564⟩,⟨Z1451,Z5275,Z1451,Z1451⟩,⟨Z2203,(R Z5680 u103 103),Z2203,Z2203⟩,⟨(R u60 Z2961 60),(R Z6668 u52 52),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z896,Z4599,Z896,Z896⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5371 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2303 45),Z5777,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6937 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3318,(R (R Z6944 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z927,Z4616,Z927,Z927⟩,⟨(R u88 Z1647 88),(R Z5376 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2314 109),(R (R (R Z5785 u63 63) u120 120) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3543,(R (R Z7400 u16 16) u80 80),(R Z167 u8 8)⟩,⟨Z1166,(R Z4958 u103 103),Z1166,Z1166⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R u49 Z2497 49),Z6016,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z455,Z3737,(R (R (R Z7485 u16 16) u64 64) u80 80),Z455⟩,⟨Z1357,(R Z5202 u84 84),Z1357,Z1357⟩,⟨Z2041,Z5567,Z2041,Z2041⟩,⟨Z2731,Z6416,Z2731,Z2731⟩⟩,⟨⟨Z573,(R (R Z4249 u63 63) u127 127),(R Z7783 u52 52),Z573⟩,⟨(R u29 Z1468 29),(R Z5281 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2212,Z5687,Z2212,Z2212⟩,⟨Z2979,Z6680,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R (R Z7080 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z983 u84 84),Z4651,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1734,(R Z5401 u84 84),Z1734,Z1734⟩,⟨(R u45 Z2332 45),(R (R (R Z5813 u63 63) u120 120) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z244,Z3615,(R (R Z7421 u16 16) u80 80),Z244⟩,⟨Z1200,(R (R Z4978 u63 63) u127 127),Z1200,Z1200⟩,⟨Z1869,(R (R Z5498 u63 63) u127 127),Z1869,Z1869⟩,⟨(R u113 Z2519 113),(R Z6148 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,Z3816,(R Z7546 u52 52),Z501⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨(R u109 Z2110 109),(R (R Z5597 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2779,(R Z6510 u52 52),Z2779,Z2779⟩⟩,⟨⟨Z601,(R (R Z4365 u63 63) u127 127),(R Z7820 u52 52),Z601⟩,⟨(R u93 Z1490 93),Z5301,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨(R u60 Z3009 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3434,(R (R (R Z7196 u16 16) u52 52) u80 80),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R (R Z4708 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5425,Z1762,Z1762⟩,⟨(R u45 Z2383 45),(R Z5839 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z300,Z3651,(R (R Z7450 u16 16) u80 80),Z300⟩,⟨Z1307,Z5019,Z1307,Z1307⟩,⟨Z1946,Z5527,Z1946,Z1946⟩,⟨(R u113 Z2556 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z524,Z3863,(R Z7699 u52 52),Z524⟩,⟨Z1410,(R Z5239 u103 103),Z1410,Z1410⟩,⟨Z2159,(R Z5621 u120 120),Z2159,Z2159⟩,⟨(R (R Z2835 u120 120) u127 127),Z6572,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4481 u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1507 29),(R Z5329 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2255,Z5733,Z2255,Z2255⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z6812 u52 52),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R (R Z7298 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1121 u24 24),(R (R Z4936 u63 63) u127 127),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1819,(R Z5450 u120 120),Z1819,Z1819⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z5871 u63 63) u120 120) u127 127),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3689,(R (R Z7466 u16 16) u80 80),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1341,Z5042,Z1341,Z1341⟩,⟨Z1984,(R Z5547 u120 120),Z1984,Z1984⟩,⟨(R u113 Z2614 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,Z4088,Z7749,Z551⟩,⟨(R u60 Z1426 60),(R Z5260 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2183,Z5656,Z2183,Z2183⟩,⟨(R u113 Z2927 113),Z6624,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4564,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5355 u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2286,Z5759,Z2286,Z2286⟩,⟨Z3198,(R Z6872 u52 52),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z6954,(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R Z4624 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5381 u63 63) u84 84) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2318 109),(R Z5794 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u72 Z178 72),Z3570,(R (R Z7404 u16 16) u80 80),(R u72 Z178 72)⟩,⟨(R Z1171 u24 24),(R Z4962 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1855,(R Z5482 u103 103),Z1855,Z1855⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z466 14),Z3758,(R Z7495 u52 52),(R u14 Z466 14)⟩,⟨Z1362,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1362,Z1362⟩,⟨(R Z2052 u8 8),Z5572,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2743,(R Z6426 u52 52),Z2743,Z2743⟩⟩,⟨⟨Z580,(R Z4280 u84 84),Z7792,Z580⟩,⟨(R u29 Z1473 29),(R Z5286 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2219,Z5696,Z2219,Z2219⟩,⟨Z2991,(R Z6700 u64 64),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3382,Z7130,(R u1 Z41 1)⟩,⟨Z988,(R Z4660 u120 120),Z988,Z988⟩,⟨Z1749,(R (R (R Z5407 u63 63) u84 84) u127 127),Z1749,Z1749⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5819 u103 103) u120 120),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩⟩,⟨⟨(R u14 Z264 14),Z3619,(R (R Z7436 u16 16) u80 80),(R u14 Z264 14)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R Z4990 u63 63) u127 127),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨(R u45 Z1885 45),(R Z5504 u120 120),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2528 49),(R Z6212 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3828,(R Z7582 u52 52),(R Z508 u78 78)⟩,⟨Z1393,Z5225,Z1393,Z1393⟩,⟨(R u109 Z2122 109),Z5601,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2783 u120 120),Z6524,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z611,(R Z4405 u120 120),(R Z7833 u52 52),Z611⟩,⟨(R u93 Z1494 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2243,Z5719,Z2243,Z2243⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6782 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3455,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1083 93),(R (R Z4732 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1783,(R (R Z5430 u63 63) u127 127),Z1783,Z1783⟩,⟨(R u45 Z2395 45),(R (R Z5846 u63 63) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z317,Z3656,(R (R Z7454 u16 16) u80 80),Z317⟩,⟨Z1318,(R Z5025 u120 120),Z1318,Z1318⟩,⟨Z1957,Z5532,Z1957,Z1957⟩,⟨(R u49 Z2586 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z531,Z3873,(R Z7717 u64 64),Z531⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨Z2165,(R (R Z5628 u103 103) u120 120),Z2165,Z2165⟩,⟨(R (R Z2839 u103 103) u127 127),Z6584,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4513,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R Z5334 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2259 60),Z5738,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6833 u52 52),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R (R Z7303 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1128,(R Z4941 u84 84),Z1128,Z1128⟩,⟨Z1825,Z5455,Z1825,Z1825⟩,⟨Z2469,Z5974,Z2469,Z2469⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3708,(R (R Z7471 u16 16) u80 80),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1345,(R Z5047 u120 120),Z1345,Z1345⟩,⟨Z1999,Z5552,Z1999,Z1999⟩,⟨Z2626,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z557,Z4099,(R Z7757 u52 52),Z557⟩,⟨Z1430,(R Z5264 u120 120),Z1430,Z1430⟩,⟨Z2187,(R (R Z5662 u63 63) u127 127),Z2187,Z2187⟩,⟨Z2942,Z6644,Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4576 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5363 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2293 u124 124),(R (R (R Z5767 u63 63) u103 103) u127 127),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3206,(R Z6895 u52 52),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R Z7022 u52 52),(R u65 Z26 65)⟩,⟨Z942,(R Z4629 u103 103),Z942,Z942⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2322 109),Z5800,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3577,(R (R Z7409 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R u88 Z1177 88),Z4969,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1860,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1860,Z1860⟩,⟨(R u113 Z2511 113),Z6064,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3762,(R Z7516 u52 52),(R u14 Z477 14)⟩,⟨Z1370,Z5211,Z1370,Z1370⟩,⟨(R u72 Z2069 72),(R Z5577 u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2750,Z6440,Z2750,Z2750⟩⟩,⟨⟨(R Z588 u16 16),Z4325,(R Z7804 u52 52),(R Z588 u16 16)⟩,⟨(R u29 Z1479 29),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2224,(R (R (R Z5704 u63 63) u120 120) u127 127),Z2224,Z2224⟩,⟨(R Z2995 u124 124),(R Z6712 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3410,(R (R Z7162 u52 52) u64 64),(R u1 Z45 1)⟩,⟨Z1003,(R Z4679 u120 120),Z1003,Z1003⟩,⟨Z1753,(R (R (R (R Z5414 u63 63) u84 84) u120 120) u127 127),Z1753,Z1753⟩,⟨(R u109 Z2356 109),(R (R Z5824 u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u72 Z276 72),Z3635,(R (R Z7442 u16 16) u80 80),(R u72 Z276 72)⟩,⟨(R u29 Z1267 29),Z5005,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1917 109),Z5512,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2532 49),(R Z6232 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z512,Z3832,(R Z7587 u64 64),Z512⟩,⟨Z1400,Z5229,Z1400,Z1400⟩,⟨Z2144,(R (R Z5607 u63 63) u127 127),Z2144,Z2144⟩,⟨Z2787,Z6544,Z2787,Z2787⟩⟩,⟨⟨Z615,Z4432,(R Z7838 u52 52),Z615⟩,⟨(R u93 Z1498 93),(R Z5315 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2247,(R (R Z5724 u63 63) u127 127),Z2247,Z2247⟩,⟨(R Z3051 u127 127),(R (R (R Z6787 u16 16) u52 52) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3462,Z7249,(R u1 Z99 1)⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨Z1800,Z5436,Z1800,Z1800⟩,⟨(R u109 Z2421 109),Z5855,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z323 u8 8),Z3675,(R (R Z7458 u16 16) u80 80),(R Z323 u8 8)⟩,⟨Z1327,(R Z5030 u103 103),Z1327,Z1327⟩,⟨Z1969,Z5537,Z1969,Z1969⟩,⟨(R u49 Z2590 49),(R (R (R Z6326 u16 16) u52 52) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,Z3877,(R (R Z7722 u52 52) u64 64),Z542⟩,⟨Z1418,(R Z5250 u103 103),Z1418,Z1418⟩,⟨Z2174,Z5638,Z2174,Z2174⟩,⟨(R (R Z2864 u24 24) u64 64),Z6596,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z750 u13 13),Z4531,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1535 93),(R Z5340 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2270,(R Z5743 u120 120),Z2270,Z2270⟩,⟨Z3158,(R Z6850 u52 52),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3528,(R Z7364 u52 52),Z139⟩,⟨(R u88 Z1134 88),(R Z4946 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1833,Z5459,Z1833,Z1833⟩,⟨Z2478,Z5996,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z415 1),Z3716,(R (R (R Z7476 u16 16) u52 52) u80 80),(R u1 Z415 1)⟩,⟨Z1349,(R (R Z5056 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2003,(R (R Z5558 u63 63) u127 127),Z2003,Z2003⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6378 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z561,Z4116,Z7769,Z561⟩,⟨Z1440,(R Z5269 u103 103),Z1440,Z1440⟩,⟨Z2197,Z5674,Z2197,Z2197⟩,⟨(R u60 Z2950 60),(R Z6660 u52 52),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z883,(R Z4589 u103 103),Z883,Z883⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5367 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2299 45),(R (R Z5773 u63 63) u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3306,(R (R Z6932 u16 16) u80 80),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7072 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z960,(R (R (R Z4645 u63 63) u103 103) u127 127),Z960,Z960⟩,⟨Z1712,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1712,Z1712⟩,⟨(R u109 Z2326 109),(R Z5807 u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R (R Z7414 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u88 Z1181 88),Z4973,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1865,(R (R Z5493 u63 63) u127 127),Z1865,Z1865⟩,⟨(R u113 Z2515 113),Z6084,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3767,Z7527,Z489⟩,⟨Z1383,Z5215,Z1383,Z1383⟩,⟨(R u45 Z2084 45),(R (R (R Z5583 u63 63) u120 120) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2769,(R Z6448 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z594,Z4349,(R Z7811 u64 64),Z594⟩,⟨(R u93 Z1486 93),Z5296,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2235,Z5710,Z2235,Z2235⟩,⟨(R u60 Z3002 60),Z6755,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3424,(R (R Z7192 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1042,(R Z4694 u120 120),Z1042,Z1042⟩,⟨Z1758,Z5420,Z1758,Z1758⟩,⟨(R u109 Z2361 109),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3642,(R (R Z7446 u16 16) u80 80),(R u72 Z286 72)⟩,⟨(R u93 Z1292 93),(R (R Z5011 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1937,Z5522,Z1937,Z1937⟩,⟨(R u113 Z2552 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z518,Z3856,(R (R Z7622 u52 52) u64 64),Z518⟩,⟨Z1406,(R (R Z5234 u63 63) u127 127),Z1406,Z1406⟩,⟨Z2152,Z5615,Z2152,Z2152⟩,⟨Z2794,Z6560,Z2794,Z2794⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4465 u63 63) u127 127),(R (R Z7842 u52 52) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5322 u84 84),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2251,(R (R Z5728 u103 103) u120 120),Z2251,Z2251⟩,⟨(R u60 Z3068 60),(R Z6800 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3467,(R Z7266 u52 52),(R u1 Z103 1)⟩,⟨(R Z1116 u24 24),Z4931,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1814 u103 103),Z5445,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2456 u64 64),(R (R Z5862 u63 63) u127 127),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),Z3682,(R (R (R Z7462 u16 16) u52 52) u80 80),(R u72 Z332 72)⟩,⟨Z1333,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1333,Z1333⟩,⟨Z1974,Z5542,Z1974,Z1974⟩,⟨(R u113 Z2604 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,Z3938,Z7736,Z546⟩,⟨(R u60 Z1422 60),Z5256,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2179,(R (R Z5652 u63 63) u127 127),Z2179,Z2179⟩,⟨(R u49 Z2901 49),(R Z6608 u52 52),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4556,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5350 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2277,(R (R (R Z5749 u63 63) u120 120) u127 127),Z2277,Z2277⟩,⟨(R Z3182 u64 64),(R Z6863 u52 52),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3536,(R Z7383 u52 52),(R Z163 u8 8)⟩,⟨Z1139,Z4952,Z1139,Z1139⟩,⟨(R Z1844 u52 52),Z5467,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2486 u80 80),(R Z6006 u52 52),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3722,(R (R Z7481 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1353,(R Z5198 u84 84),Z1353,Z1353⟩,⟨Z2033,(R (R Z5562 u103 103) u120 120),Z2033,Z2033⟩,⟨(R u113 Z2708 113),(R Z6398 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z565,Z4215,(R Z7776 u52 52),Z565⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5276 u63 63) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2205,(R Z5681 u103 103),Z2205,Z2205⟩,⟨(R u60 Z2962 60),(R (R Z6670 u52 52) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z906,Z4600,Z906,Z906⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2306 45),(R (R Z5778 u63 63) u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z6938 u16 16) u80 80),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R (R Z4619 u63 63) u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u88 Z1650 88),(R Z5377 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 Z2315 109),(R (R Z5788 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3564,(R (R Z7401 u16 16) u80 80),(R u72 Z172 72)⟩,⟨Z1167,Z4959,Z1167,Z1167⟩,⟨Z1852,Z5479,Z1852,Z1852⟩,⟨(R u49 Z2502 49),Z6018,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z459,Z3739,(R (R Z7486 u16 16) u80 80),Z459⟩,⟨Z1358,(R Z5203 u84 84),Z1358,Z1358⟩,⟨Z2042,(R Z5568 u120 120),Z2042,Z2042⟩,⟨Z2734,Z6420,Z2734,Z2734⟩⟩,⟨⟨Z574,(R (R Z4251 u63 63) u127 127),(R Z7785 u52 52),Z574⟩,⟨(R u29 Z1469 29),Z5283,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2213,Z5688,Z2213,Z2213⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨(R Z984 u84 84),Z4652,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1735,Z1735⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z5816 u63 63) u127 127),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩⟩,⟨⟨Z247,Z3616,(R (R (R Z7422 u16 16) u64 64) u80 80),Z247⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4980,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1870,(R Z5499 u120 120),Z1870,Z1870⟩,⟨(R u113 Z2521 113),(R Z6168 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z505,Z3823,(R Z7553 u52 52),Z505⟩,⟨Z1390,(R (R Z5221 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z5598,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2780,(R Z6512 u52 52),Z2780,Z2780⟩⟩,⟨⟨Z605,(R (R Z4367 u63 63) u127 127),(R Z7821 u52 52),Z605⟩,⟨(R u93 Z1491 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2240,(R (R Z5716 u63 63) u127 127),Z2240,Z2240⟩,⟨(R Z3025 u63 63),(R Z6778 u64 64),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R (R Z7197 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4717 u63 63) u120 120) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5426,Z1763,Z1763⟩,⟨(R u45 Z2384 45),Z5841,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z314,Z3652,(R (R Z7451 u16 16) u80 80),Z314⟩,⟨Z1309,(R (R Z5020 u63 63) u127 127),Z1309,Z1309⟩,⟨Z1948,(R Z5528 u120 120),Z1948,Z1948⟩,⟨(R u113 Z2557 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z525,Z3864,Z7710,Z525⟩,⟨Z1411,Z5240,Z1411,Z1411⟩,⟨Z2161,(R (R Z5624 u63 63) u127 127),Z2161,Z2161⟩,⟨(R (R Z2836 u103 103) u120 120),Z6576,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4491,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5330 u84 84),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u60 Z2256 60),(R Z5734 u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z6817 u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R (R Z7299 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u88 Z1122 88),(R Z4938 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1820,Z5452,Z1820,Z1820⟩,⟨(R (R Z2461 u16 16) u64 64),Z5956,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3690,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1342,(R Z5043 u120 120),Z1342,Z1342⟩,⟨Z1987,Z5549,Z1987,Z1987⟩,⟨(R u113 Z2615 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z554,(R Z4092 u103 103),(R Z7754 u52 52),Z554⟩,⟨Z1427,Z5261,Z1427,Z1427⟩,⟨Z2184,Z5658,Z2184,Z2184⟩,⟨(R u113 Z2928 113),(R Z6632 u52 52),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4567,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5358 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2289 u124 124),(R (R Z5760 u63 63) u127 127),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3199,(R (R Z6873 u52 52) u64 64),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,Z6955,(R u65 Z23 65)⟩,⟨Z934,(R Z4625 u103 103),Z934,Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5383 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2319 109),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u72 Z180 72),Z3572,(R (R (R Z7405 u16 16) u52 52) u80 80),(R u72 Z180 72)⟩,⟨(R Z1172 u24 24),Z4964,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1856,(R Z5483 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2508 113),(R Z6026 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3759,Z7497,(R u14 Z471 14)⟩,⟨Z1365,Z5208,Z1365,Z1365⟩,⟨(R Z2053 u8 8),(R Z5573 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2747,(R Z6428 u52 52),Z2747,Z2747⟩⟩,⟨⟨Z581,(R (R (R Z4310 u63 63) u84 84) u127 127),(R Z7793 u64 64),Z581⟩,⟨(R u29 Z1474 29),(R Z5287 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2220,(R (R Z5697 u63 63) u127 127),Z2220,Z2220⟩,⟨Z2992,Z6704,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3385,(R Z7131 u52 52),(R u1 Z42 1)⟩,⟨Z991,(R (R Z4669 u63 63) u127 127),Z991,Z991⟩,⟨Z1750,(R Z5410 u84 84),Z1750,Z1750⟩,⟨(R u45 Z2337 45),(R Z5821 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u14 Z265 14),Z3620,(R (R Z7437 u16 16) u80 80),(R u14 Z265 14)⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨(R u45 Z1886 45),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2529 49),Z6220,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z509,Z3829,Z7583,Z509⟩,⟨Z1394,Z5226,Z1394,Z1394⟩,⟨(R u109 Z2128 109),Z5603,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2784 u120 120),(R Z6532 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4417 u63 63) u127 127),(R Z7834 u52 52),(R Z612 u80 80)⟩,⟨(R u93 Z1495 93),(R Z5308 u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2244,Z5720,Z2244,Z2244⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R Z7242 u52 52),(R u1 Z90 1)⟩,⟨(R u93 Z1088 93),(R Z4921 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1787,Z5432,Z1787,Z1787⟩,⟨(R u45 Z2397 45),(R Z5848 u120 120),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z318,Z3658,(R (R (R Z7455 u16 16) u52 52) u80 80),Z318⟩,⟨Z1321,Z5027,Z1321,Z1321⟩,⟨Z1962,Z5533,Z1962,Z1962⟩,⟨(R u49 Z2587 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,Z3874,(R Z7719 u52 52),Z536⟩,⟨Z1415,(R (R Z5246 u63 63) u127 127),Z1415,Z1415⟩,⟨Z2166,(R (R (R Z5631 u63 63) u103 103) u127 127),Z2166,Z2166⟩,⟨Z2843,Z6588,Z2843,Z2843⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4516,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5335 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2261 60),(R Z5739 u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6838 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R (R Z7305 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1131,(R Z4942 u84 84),Z1131,Z1131⟩,⟨Z1827,(R Z5456 u103 103),Z1827,Z1827⟩,⟨Z2472,Z5978,Z2472,Z2472⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3710,(R (R Z7472 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1346,(R (R Z5050 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2000,Z5553,Z2000,Z2000⟩,⟨(R (R Z2675 u120 120) u124 124),Z6350,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z558,Z4104,(R (R Z7758 u52 52) u64 64),Z558⟩,⟨(R u60 Z1431 60),Z5266,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2188,Z5667,Z2188,Z2188⟩,⟨Z2946,Z6648,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5364 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2294 u124 124),Z5769,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3207,Z6896,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3335,(R Z7030 u64 64),(R u65 Z27 65)⟩,⟨Z943,(R Z4632 u103 103),Z943,Z943⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5390 u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2323 109),(R (R Z5801 u63 63) u127 127),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3578,(R (R (R Z7410 u16 16) u64 64) u80 80),Z194⟩,⟨(R u88 Z1178 88),Z4970,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1861,Z5488,Z1861,Z1861⟩,⟨(R u113 Z2512 113),Z6068,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3763,(R Z7521 u64 64),(R u14 Z478 14)⟩,⟨Z1376,Z5212,Z1376,Z1376⟩,⟨(R u72 Z2071 72),Z5579,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2754,Z6442,Z2754,Z2754⟩⟩,⟨⟨(R Z590 u16 16),Z4332,(R Z7805 u52 52),(R Z590 u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5292,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2225,(R (R Z5707 u63 63) u127 127),Z2225,Z2225⟩,⟨(R Z2996 u124 124),(R Z6725 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,(R (R Z7173 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z4688,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1755,(R (R (R Z5417 u63 63) u84 84) u127 127),Z1755,Z1755⟩,⟨(R u109 Z2357 109),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u72 Z277 72),Z3637,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u72 Z277 72)⟩,⟨(R u93 Z1281 93),Z5007,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z1920 u103 103),Z5516,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2549 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z513,Z3835,Z7603,Z513⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨Z2145,Z5608,Z2145,Z2145⟩,⟨Z2790,(R Z6548 u52 52),Z2790,Z2790⟩⟩,⟨⟨(R Z616 u80 80),Z4433,(R (R Z7839 u52 52) u64 64),(R Z616 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5316 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u60 Z2248 60),(R Z5725 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R (R Z6789 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z7251 u52 52),(R u1 Z100 1)⟩,⟨Z1105,Z4927,Z1105,Z1105⟩,⟨Z1801,Z5437,Z1801,Z1801⟩,⟨Z2435,(R (R Z5856 u63 63) u127 127),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z328 72),Z3677,(R (R Z7459 u16 16) u80 80),(R u72 Z328 72)⟩,⟨Z1328,(R Z5031 u103 103),Z1328,Z1328⟩,⟨Z1971,(R Z5538 u120 120),Z1971,Z1971⟩,⟨(R u49 Z2591 49),(R (R (R Z6327 u16 16) u52 52) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,Z3878,Z7728,Z543⟩,⟨Z1419,Z5252,Z1419,Z1419⟩,⟨Z2176,(R (R Z5642 u63 63) u127 127),Z2176,Z2176⟩,⟨(R (R (R Z2865 u24 24) u52 52) u64 64),(R Z6599 u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64),(R (R (R Z2865 u24 24) u52 52) u64 64)⟩⟩,⟨⟨Z767,(R (R Z4549 u63 63) u127 127),Z767,Z767⟩,⟨Z1553,(R Z5341 u84 84),Z1553,Z1553⟩,⟨Z2272,Z5745,Z2272,Z2272⟩,⟨(R Z3179 u64 64),Z6851,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3531,Z7370,Z141⟩,⟨(R u88 Z1135 88),(R Z4947 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1836,(R Z5460 u120 120),Z1836,Z1836⟩,⟨(R Z2483 u80 80),Z5998,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u1 Z421 1),Z3718,(R (R (R Z7477 u16 16) u52 52) u80 80),(R u1 Z421 1)⟩,⟨Z1350,(R Z5194 u84 84),Z1350,Z1350⟩,⟨Z2030,(R Z5559 u103 103),Z2030,Z2030⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6390,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z562,(R (R Z4117 u63 63) u127 127),(R Z7770 u52 52),Z562⟩,⟨Z1442,Z5272,Z1442,Z1442⟩,⟨Z2198,Z5678,Z2198,Z2198⟩,⟨(R u60 Z2958 60),(R Z6664 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z894,(R Z4592 u103 103),Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5368 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2300 45),Z5774,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6935 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3352,(R (R Z7073 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z962,(R (R (R Z4646 u63 63) u103 103) u127 127),Z962,Z962⟩,⟨Z1723,(R Z5397 u84 84),Z1723,Z1723⟩,⟨(R u109 Z2328 109),Z5809,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3595,(R (R Z7415 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u88 Z1182 88),Z4974,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1866,Z5494,Z1866,Z1866⟩,⟨(R u113 Z2516 113),(R Z6100 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z495,Z3773,Z7528,Z495⟩,⟨Z1384,Z5216,Z1384,Z1384⟩,⟨(R u45 Z2089 45),(R (R Z5586 u63 63) u127 127),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2770,Z6500,Z2770,Z2770⟩⟩,⟨⟨Z595,(R Z4356 u120 120),(R Z7814 u64 64),Z595⟩,⟨(R u93 Z1487 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2236,Z5711,Z2236,Z2236⟩,⟨(R u60 Z3003 60),Z6756,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3427,(R (R Z7193 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R Z4696 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1759,Z5421,Z1759,Z1759⟩,⟨(R u109 Z2363 109),(R (R Z5833 u103 103) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z289 72),Z3644,(R (R (R Z7447 u16 16) u52 52) u80 80),(R u72 Z289 72)⟩,⟨(R u93 Z1293 93),(R Z5013 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1940,Z5523,Z1940,Z1940⟩,⟨(R u113 Z2553 113),(R (R Z6299 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z519,Z3859,Z7628,Z519⟩,⟨Z1407,Z5236,Z1407,Z1407⟩,⟨Z2156,(R (R Z5616 u63 63) u127 127),Z2156,Z2156⟩,⟨Z2797,Z6564,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4467 u63 63) u127 127),(R Z7845 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R (R Z5323 u84 84) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 Z2252 60),(R Z5730 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z6805 u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3488,(R Z7277 u64 64),(R u1 Z104 1)⟩,⟨(R Z1117 u24 24),Z4932,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,(R Z5446 u103 103),Z1815,Z1815⟩,⟨(R Z2457 u16 16),(R Z5864 u120 120),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u72 Z334 72),Z3684,(R (R Z7463 u16 16) u80 80),(R u72 Z334 72)⟩,⟨Z1335,Z5036,Z1335,Z1335⟩,⟨Z1975,(R Z5543 u103 103),Z1975,Z1975⟩,⟨(R u113 Z2605 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,Z3946,Z7739,Z547⟩,⟨(R u60 Z1423 60),(R (R Z5257 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2180,Z5653,Z2180,Z2180⟩,⟨(R u49 Z2902 49),Z6612,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4557 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2279,(R (R Z5752 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3183,Z6864,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3538,(R Z7386 u52 52),(R Z164 u8 8)⟩,⟨Z1140,Z4955,Z1140,Z1140⟩,⟨Z1846,(R Z5469 u120 120),Z1846,Z1846⟩,⟨(R Z2487 u80 80),(R Z6008 u52 52),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z441 65)⟩,⟨Z1354,(R Z5199 u84 84),Z1354,Z1354⟩,⟨Z2035,(R Z5564 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2713 113),(R Z6400 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z567,Z4216,Z7777,Z567⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5277 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2209,(R (R Z5683 u103 103) u120 120),Z2209,Z2209⟩,⟨Z2965,(R (R Z6671 u52 52) u64 64),Z2965,Z2965⟩⟩,⟨⟨Z907,Z4602,Z907,Z907⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5373 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2309 45),Z5781,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z6940 u16 16) u52 52) u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36297 ok36297)
