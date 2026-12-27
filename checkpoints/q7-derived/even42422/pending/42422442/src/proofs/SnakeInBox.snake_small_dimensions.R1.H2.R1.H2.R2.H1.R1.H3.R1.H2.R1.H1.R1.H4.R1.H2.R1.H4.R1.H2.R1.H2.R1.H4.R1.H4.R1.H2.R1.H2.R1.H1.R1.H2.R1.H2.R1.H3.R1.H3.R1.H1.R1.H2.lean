import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31114 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 878297596391964716) (lf 1351717) (lf 1351717)) (node (lf 11584834534455200006170) (lf 918844286421270600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778323) (lf 82473304375316) (lf 778323) (lf 778323))) (node (node (lf 9740205143286557491204) (lf 3440955) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8560118009301034123400) (lf 11275567132) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1597507) (lf 1107970729880502284) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 135253084520516) (lf 843843) (lf 843843))) (node (node (lf 95667109314694) (lf 3342703) (lf 95667109314694) (lf 95667109314694)) (node (lf 131404458746023) (lf 12885540928) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912455598217) (lf 882796796832153638) (lf 114912455598217) (lf 114912455598217)) (lf 15638257833)) (node (node (lf 7896026202252887867526) (lf 711652308504789016) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 918826693429919772) (lf 1499191) (lf 1499191)) (node (lf 1513254010252525640) (lf 101164197019656) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 16577896691))) (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 918829986596020270) (lf 125906229436549) (lf 125906229436549)) (node (lf 532541) (lf 810743595673223214) (lf 532541) (lf 532541)) (node (lf 794717) (lf 135249997512726) (lf 794717) (lf 794717))) (node (node (lf 900812294652502150) (lf 3342661) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403964941) (lf 105563719991326) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907840344261) (lf 1098963530759962638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 15571026024) (lf 1597603) (lf 1597603))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 6715317487938654404632) (lf 12953460911) (lf 12953460911)) (node (lf 7181295691) (lf 1107982275759226928) (lf 7181295691) (lf 7181295691)) (lf 7315497005)) (node (node (lf 101715094446217) (lf 878288799225069596) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 918820091125661724) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443400389) (lf 972891877848776712) (lf 16443400389) (lf 16443400389)) (lf 7986667575))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 100060793167926) (lf 100616656707719) (lf 100616656707719)) (node (lf 4362592303) (lf 8265006136212335362102) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 107763280150566) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957888517) (lf 3244369) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577765) (lf 95669054717996) (lf 130304007577765) (lf 130304007577765)) (node (lf 118210990497927) (lf 891797948437413910) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 17181884534) (lf 15638241445) (lf 15638241445))) (node (node (lf 12147990677) (lf 11544059948) (lf 12147990677) (lf 12147990677)) (node (lf 16308953267) (lf 6715389545532692463640) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 140750642962500) (lf 114912724082829) (lf 114912724082829)) (lf 1958119)) (node (node (lf 1286173) (lf 918841536836894748) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 7379481342685233922078) (lf 1515577) (lf 1515577)) (node (lf 1098999269854576788) (lf 129751768203276) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 208914457788476))) (node (node (node (lf 2617434119) (lf 3506479) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 117653516173379) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208975238779568176) (lf 698136016963354636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490649) (lf 107764488110136) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 918828892453707914) (lf 3162467) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941189316623) (lf 123156980039726) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 15973179502) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 972891881875308612) (lf 7986798663) (lf 7986798663))) (node (node (lf 100615582834835) (lf 13691543628) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 900803493592891416) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898083468) (lf 130856380489838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906709713)) (node (node (lf 86441664369572064459407374) (lf 864780749256523806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 783720904437121068) (lf 101717107875993) (lf 101717107875993)) (node (lf 8191327264458147414166) (lf 972891878117212172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195139)))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 1106053) (lf 1106053)) (node (lf 10773348927599370608674) (lf 918828892922937388) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1548443) (lf 783720898397323308) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 108861583835156) (lf 1827037) (lf 1827037))) (node (node (lf 1188989885655097348) (lf 3350935) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 90068884478223274941366282) (lf 100066027552796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 680003) (lf 10403037198) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 127556637229126) (lf 1925349) (lf 1925349))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 8781442908838841073806) (lf 13422411848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 1044926383417786406) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368)) (node (node (lf 13745439023113) (lf 819738698689306648) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159329734856) (lf 127552476479496) (lf 123159329734856) (lf 123159329734856)) (lf 2007157))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 963865988708352046) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 918829986730311726) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 96768029491236) (lf 761885) (lf 761885))) (node (node (lf 5033271307) (lf 3293511) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 117658348077086) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369609413) (lf 9932333076) (lf 15369609413) (lf 15369609413)) (node (lf 7852597349) (lf 2097368) (lf 7852597349) (lf 7852597349))) (node (node (lf 10268876947) (lf 112163272884259) (lf 10268876947) (lf 10268876947)) (node (lf 12953460905) (lf 6346391613663047041048) (lf 12953460905) (lf 12953460905)) (node (lf 15772246155) (lf 936849887965347896) (lf 15772246155) (lf 15772246155)) (lf 130307900154029)) (node (node (lf 828746454143238280) (lf 783715955829489692) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802102669479) (lf 900812295054622750) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832836757) (lf 1153049057083326472) (lf 14832836757) (lf 14832836757)) (lf 16577781943))) (node (node (node (lf 11074183301) (lf 3162407) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 105564055650368) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228243487) (lf 963882476215320652) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 135251071254566) (lf 15101321375) (lf 15101321375))) (node (node (lf 9887797121270128132100) (lf 3473751) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 1035937878814244998) (lf 1071941933532561430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1153030367264423972) (lf 16443547845) (lf 16443547845))) (node (node (lf 17044108140563) (lf 13087653934) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638579221) (lf 7895981166252251250712) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510062301381) (lf 1062958374113345606) (lf 121510062301381) (lf 121510062301381)) (lf 16040911023)) (node (node (lf 85837127663780156267462668) (lf 963856087936163868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35737953558553) (lf 8264925058224903012382) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672326) (lf 7674584201973245181964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249001663))) (node (node (node (lf 10134560903) (lf 3309873) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289445) (lf 11275534360) (lf 128104984289445) (lf 128104984289445)) (node (lf 1441187619047669808) (lf 738675560435449868) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474257) (lf 127555697705016) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 43432789794827) (lf 3211625) (lf 43432789794827) (lf 43432789794827)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 747687708499165220) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 1153049061109858372) (lf 16577798375) (lf 16577798375))) (node (node (lf 118208171548823) (lf 639043) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 756691609286066204) (lf 103916265447589) (lf 103916265447589)) (node (lf 61028197523471) (lf 1099005862830047336) (lf 61028197523471) (lf 61028197523471)) (lf 15906513073)) (node (node (lf 999903581552459926) (lf 86866653634590) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115288604825) (lf 900814494748966956) (lf 106115288604825) (lf 106115288604825)) (node (lf 14564384969) (lf 140751985016844) (lf 14564384969) (lf 14564384969)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1008900885470511148) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 864785691690139692) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 17181081620) (lf 1827027) (lf 1827027))) (node (node (lf 92919001325701) (lf 3506497) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 10469621788) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 828747553117241358) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 135253218738246) (lf 1925351) (lf 1925351))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 117661435084876) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769540) (lf 1107976778201088038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943819)) (node (node (lf 1261038683667218452) (lf 878307490654584856) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 65424633159703) (lf 6715398554930970476572) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761491) (lf 7674728314962298044424) (lf 1761491) (lf 1761491)) (lf 958517))) (node (node (node (lf 2483134469) (lf 3522845) (lf 2483134469) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 878307492533633076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953559213) (lf 7896071253637961613364) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 114360215797796) (lf 1810637) (lf 1810637))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 12080971828) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 47834058006599) (lf 936833944576983060) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 17181769832) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321931657349) (lf 10940022812) (lf 86321931657349) (lf 86321931657349)) (node (lf 7717953587) (lf 7379409281792660979736) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162629) (lf 891820488761327684) (lf 59928820162629) (lf 59928820162629)) (lf 1067481769849749676)) (node (node (lf 972878684850651272) (lf 878300893853155356) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135802505322663) (lf 7084324430306089467934) (lf 135802505322663) (lf 135802505322663)) (node (lf 16443482309) (lf 90169349013516) (lf 16443482309) (lf 16443482309)) (lf 7986815033))) (node (node (node (lf 1105927) (lf 3309863) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 109962102161480) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581247) (lf 738675560167014408) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 108863462883376) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3318163) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535120453701) (lf 13153894427) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 1153051258790969392) (lf 1892455) (lf 1892455))) (node (node (lf 47832447000599) (lf 12214255651) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339638464533) (lf 7527055291976643887128) (lf 31339638464533) (lf 31339638464533)) (node (lf 121509793800333) (lf 140750777180230) (lf 121509793800333) (lf 121509793800333)) (lf 16040960177)) (node (node (lf 990895282651873428) (lf 107213659291678) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543157) (lf 7896017198347805163550) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248573974) (lf 8707610877302113878028) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140753462083774))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 100065759117336) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728441) (lf 882790748511567884) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564942040) (lf 135252279214136) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 43433863536647) (lf 3195245) (lf 43433863536647) (lf 43433863536647)) (node (lf 97318524510375) (lf 105565330604086) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013063) (lf 118758262923300) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911047) (lf 140751985492038) (lf 16040911047) (lf 16040911047))) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 6715326497336932417564) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 1108015261108060268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17248690353)) (node (node (lf 303139) (lf 98967322124340) (lf 303139) (lf 303139)) (node (lf 864792845495894168) (lf 900815594260594734) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 101164599672846) (lf 15101272265) (lf 15101272265)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 864786796906020910) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 918828887218683948) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 101165136543766) (lf 1728667) (lf 1728667))) (node (node (lf 756688309476966532) (lf 3195205) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 118757658837006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 129756331606096) (lf 1925315) (lf 1925315))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 123159664394326) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560262142083443769480) (lf 118759068229680) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742797)) (node (node (lf 119307280507029) (lf 963853888912646168) (lf 119307280507029) (lf 119307280507029)) (node (lf 93696104703966975552176150) (lf 7527136358968959959068) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (lf 2023543))) (node (node (node (lf 4630814725) (lf 3473695) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 963869287243235380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 7896125296833490157620) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 135250937036836) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3408207) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292621) (lf 13691584588) (lf 97318390292621) (lf 97318390292621)) (node (lf 98531217785703672605851654) (lf 738675561106538518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778560549) (lf 135255903092846) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876933) (lf 13087522846) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 810740302104395800) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 1062957274601717828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1648378493627318318)) (node (node (lf 1286299) (lf 864780749122306076) (lf 1286299) (lf 1286299)) (node (lf 9076653869361651925142) (lf 7895981169550786134046) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990910679371776148) (lf 108861046964236) (lf 990910679371776148) (lf 990910679371776148)) (lf 206715971502136))) (node (node (node (lf 4764803079) (lf 3457325) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222823) (lf 112163272900684) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819226783) (lf 1044920334828765192) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 130853695766576) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189349415) (lf 109962840309806) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120453641) (lf 1769499) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047274535) (lf 7674737355146901635140) (lf 7047274535) (lf 7047274535))) (node (node (lf 47830836371463) (lf 12885450816) (lf 47830836371463) (lf 47830836371463)) (node (lf 93091568025198314593337380) (lf 7084369463003828371480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117504253868195217548) (lf 1098992668690514000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17248936145)) (node (node (lf 10551816850382935736334) (lf 810734797835231262) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107974313) (lf 864777995108745246) (lf 101717107974313) (lf 101717107974313)) (node (lf 119311441649815) (lf 972885281047347212) (lf 119311441649815) (lf 119311441649815)) (lf 17248821441))) (node (node (node (lf 13356032135) (lf 3424567) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 10201186328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620231151800) (lf 1044920335097200652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 14497120324) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3211631) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 117659958689846) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502125705) (lf 1098968479434702884) (lf 119310502125705) (lf 119310502125705)) (node (lf 15503777959) (lf 1108004269548552272) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782210711) (lf 15033983072) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 774711505353801756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523156041) (lf 76974940848136) (lf 44535523156041) (lf 44535523156041)) (lf 1153051262549885104)) (node (node (lf 1351843) (lf 112163273637964) (lf 1351843) (lf 1351843)) (node (lf 499739) (lf 918833291304992820) (lf 499739) (lf 499739)) (node (lf 778333) (lf 17181032462) (lf 778333) (lf 778333)) (lf 3178761))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 810742501865848876) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564861) (lf 963880282695057480) (lf 1564861) (lf 1564861)) (node (lf 778315) (lf 91269397528596) (lf 778315) (lf 778315))) (node (node (lf 1188989884648439812) (lf 3473723) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8560118009301034107016) (lf 94568469331996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 140747891376140) (lf 565315) (lf 565315)) (node (lf 876611) (lf 17181474884) (lf 876611) (lf 876611))) (node (node (lf 95668115988618) (lf 3482023) (lf 95668115988618) (lf 95668115988618)) (node (lf 131403384938639) (lf 117660629778496) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 891803996086911014) (lf 128107668906181) (lf 128107668906181)) (lf 15638241481)) (node (node (lf 7896026205551489900678) (lf 774708756306296856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772796967) (lf 6420241642551826022428) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027432137) (lf 107761266884616) (lf 14027432137) (lf 14027432137)) (lf 16577880275))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 918841538044854318) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 7896017207143898185774) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 17181098006) (lf 6510321693) (lf 6510321693))) (node (node (lf 900812294652502148) (lf 3162439) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350181) (lf 109961766567966) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713432342661) (lf 1107970730014720014) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 15839461484) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 29139004465157) (lf 3383707) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751766697) (lf 7084252369413516525592) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302214667) (lf 140749300785200) (lf 5302214667) (lf 5302214667)) (lf 13429720636300764741676)) (node (node (lf 119307280490633) (lf 92369916755996) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015777091735) (lf 7896125283639350624284) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161584277) (lf 8560226073697495678984) (lf 14161584277) (lf 14161584277)) (lf 16577880279))) (node (node (node (lf 10000375941) (lf 3260709) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774343) (lf 107214598160438) (lf 127004935774343) (lf 127004935774343)) (node (lf 4362592287) (lf 918834384776822838) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 108862791794726) (lf 6375989279) (lf 6375989279))) (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 103915728511117) (lf 98967589650476) (lf 103915728511117) (lf 103915728511117)) (node (lf 127008023044231) (lf 936833944711200790) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 6494001601647080685604) (lf 16443613413) (lf 16443613413))) (node (node (lf 12147925125) (lf 11543273516) (lf 12147925125) (lf 12147925125)) (node (lf 16308920467) (lf 7084324427007554584600) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 936857584546742342) (lf 130305886871749) (lf 130305886871749)) (lf 16040911023)) (node (node (lf 10478020865789331144716) (lf 89620667285532) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 130851279847436) (lf 1761367) (lf 1761367)) (lf 1711431637323710524))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 117660831105102) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806208975238779568176) (lf 698139315498287116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 141302345490641) (lf 108863999754296) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046286980775231620) (lf 3309923) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 100067638165556) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874249) (lf 16509747227) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 8560226106682844512324) (lf 7986798631) (lf 7986798631))) (node (node (lf 118207768879251) (lf 13690830915) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025331) (lf 918817892102406168) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028331806791) (lf 17181638811) (lf 61028331806791) (lf 61028331806791)) (lf 15906709681)) (node (node (lf 105014031999119) (lf 864777994370547742) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288703145) (lf 810742502201393196) (lf 106115288703145) (lf 106115288703145)) (node (lf 9076798002144061571222) (lf 8707800028486463782924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 918841537910636588) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1564851) (lf 7084360466799689891884) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 127553281785876) (lf 1810643) (lf 1810643))) (node (node (lf 92919001325703) (lf 3375425) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745468587) (lf 105563585773596) (lf 11745468587) (lf 11745468587)) (node (lf 1614019) (lf 738675560569667598) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 129755660517446) (lf 1990885) (lf 1990885))) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 117661166649416) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013001) (lf 1062940781927301158) (lf 119311039013001) (lf 119311039013001)) (lf 7449976939)) (node (node (lf 31337759301653) (lf 819744752580083736) (lf 31337759301653) (lf 31337759301653)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 135249057988616) (lf 1728595) (lf 1728595)) (lf 958579))) (node (node (node (lf 2483101701) (lf 3440925) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1008901984982138926) (lf 1368103) (lf 1368103)) (node (lf 499757) (lf 7084369478396991160372) (lf 499757) (lf 499757)) (node (lf 1843421) (lf 101166076067876) (lf 1843421) (lf 1843421))) (node (node (lf 80396297311661228071944203) (lf 3342663) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 123155906297886) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758931077) (lf 738675560972320788) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 129757942218856) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339626131) (lf 10939990040) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 6420178589958019465240) (lf 1466419) (lf 1466419)) (node (lf 1053954476615417994) (lf 1062950677531951160) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906676941)) (node (node (lf 972861642219094152) (lf 878297595318222876) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669463) (lf 6420241643651337650206) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449541) (lf 7305550241306580729868) (lf 16443449541) (lf 16443449541)) (lf 16577650871))) (node (node (node (lf 13221666949) (lf 3211559) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 105558351306816) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575607) (lf 698134917183275016) (lf 12953575607) (lf 12953575607)) (node (lf 1827031) (lf 17181229094) (lf 1827031) (lf 1827031))) (node (node (lf 9887797121271134789636) (lf 3539287) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8486466154191170060422) (lf 11007123492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 140751985213476) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 12080021539) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864371) (lf 6641611576436974796824) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 1071965573368102982) (lf 130306155323589) (lf 130306155323589)) (lf 16040960233)) (node (node (lf 103914386137229) (lf 963877533110681628) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543159) (lf 7379508364282998194206) (lf 4362543159) (lf 4362543159)) (node (lf 12617996332616565440534) (lf 8707601870102859120652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140753999085790))) (node (node (node (lf 11208302727) (lf 3195187) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 94568200896536) (lf 101716168319113) (lf 101716168319113)) (node (lf 1441187618913452080) (lf 747682759690207244) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345441489) (lf 129754720993336) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 43433863536651) (lf 3228009) (lf 43433863536651) (lf 43433863536651)) (node (lf 91276186993368266130636814) (lf 12080234548) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119310502125765) (lf 792723704772952100) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257863) (lf 972891882009526342) (lf 15638257863) (lf 15638257863))) (node (node (lf 100615582834823) (lf 1597518) (lf 100615582834823) (lf 100615582834823)) (node (lf 103916265447573) (lf 6346391615862070296604) (lf 103916265447573) (lf 103916265447573)) (node (lf 100949364644900102929465414) (lf 1108013062084804712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248886993)) (node (node (lf 999903581552459918) (lf 107212987547678) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845495992488) (lf 918828893258481708) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14564384921) (lf 1153049057351761932) (lf 14564384921) (lf 14564384921)) (lf 3326211)))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 810743593928343587) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466523) (lf 7896071249239915102252) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 140751985082388) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370117) (lf 3522881) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 17181491270) (lf 1892547) (lf 1892547))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 7969930299079227113608) (lf 882802294390292528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15772246187)) (node (node (lf 1261038683667218440) (lf 918841536568459288) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 93694038668630720082395158) (lf 7527055294175667142684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1990867) (lf 972885280778911752) (lf 1990867) (lf 1990867)) (lf 16443662517))) (node (node (node (lf 4630618117) (lf 3359007) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 918841538447507508) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953559197) (lf 8265006135112823734324) (lf 12953559197) (lf 12953559197)) (node (lf 1810589) (lf 14496858148) (lf 1810589) (lf 1810589))) (node (node (lf 11476787339) (lf 3490125) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 12215189558) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 56630687948871) (lf 1044920335634071572) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 134156257230956) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 7526983234382605828120) (lf 3691405331) (lf 3691405331)) (node (lf 44535388872717) (lf 936856485035114564) (lf 44535388872717) (lf 44535388872717)) (lf 1957999)) (node (node (lf 237595) (lf 819744752848519196) (lf 237595) (lf 237595)) (node (lf 135801968320663) (lf 7379472335485979164702) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832672917) (lf 96766418878476) (lf 14832672917) (lf 14832672917)) (lf 7852597305))) (node (node (node (lf 1006706695) (lf 3326247) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 109964249645128) (lf 101716168335525) (lf 101716168335525)) (node (lf 12819292335) (lf 882790748243132424) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 114361021104176) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 95118293049477) (lf 3375457) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729259987013) (lf 13154607172) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1153055656837546032) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (node (lf 64325255864357) (lf 783709903281045528) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886822541) (lf 118761215713360) (lf 130305886822541) (lf 130305886822541)) (lf 17248936169)) (node (node (lf 990895282651873420) (lf 774708756708950046) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 3825639449) (lf 7527091324072197799966) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 1153012773467504652) (lf 119311441748167) (lf 119311441748167)) (lf 135255903944894))) (node (node (node (lf 13355835527) (lf 3424565) (lf 13355835527) (lf 13355835527)) (node (lf 128105521225897) (lf 105563317338136) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197695665) (lf 891797947766325260) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 17181376568) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015240155303) (lf 109963377180726) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035271) (lf 1044925283906158628) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 1153049061244076102) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 15033172003) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702322458773) (lf 7526983236581629083676) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644900102929432590) (lf 140753327317100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153052362330144944)) (node (node (lf 319523) (lf 100066832859171) (lf 319523) (lf 319523)) (node (lf 864792845361676440) (lf 95668786544686) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101272217) (lf 108861181181966) (lf 15101272217) (lf 15101272217)) (lf 3482023)))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 125905424130181) (lf 900827139535339566) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 963864884029276204) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 108861718052886) (lf 1663131) (lf 1663131))) (node (node (lf 900803497552822404) (lf 3227973) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055131685) (lf 95668115193886) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940559313576148996) (lf 1044920335231418382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 130855843250256) (lf 1925283) (lf 1925283))) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783085) (lf 5829873772398985314328) (lf 106114751783085) (lf 106114751783085)) (node (lf 8560262142083443753096) (lf 1044931880975925296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742765)) (node (node (lf 101715094462601) (lf 963859940656201752) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407757334) (lf 864776895597117468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564352197) (lf 972886380290555912) (lf 14564352197) (lf 14564352197)) (lf 7986896983))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 100617059377319) (lf 1008905283517022260) (lf 100617059377319) (lf 100617059377319)) (node (lf 864795044384964764) (lf 963869282075787316) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338127) (lf 17181212708) (lf 6510338127) (lf 6510338127))) (node (node (lf 1155085) (lf 3457359) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1376334) (lf 95119232770189) (lf 95119232770189)) (node (lf 98531217821732469624815622) (lf 747682760361295894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 17181818990) (lf 15906709733) (lf 15906709733))) (node (node (lf 12147957909) (lf 1376419) (lf 12147957909) (lf 12147957909)) (node (lf 12148170899) (lf 864783497632940056) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1071964473856475204) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503516619794991923246)) (node (node (lf 1302683) (lf 864776894858919964) (lf 1302683) (lf 1302683)) (node (lf 9076626847213796245654) (lf 6641611579735509680158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854691476) (lf 114358605185036) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 208914994790492))) (node (node (node (lf 1543626759) (lf 3506477) (lf 1543626759) (lf 1543626759)) (node (lf 97318121824393) (lf 963882483530252364) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564847) (lf 1062934733338279944) (lf 1564847) (lf 1564847)) (node (lf 193520556818512) (lf 134152230699056) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 774704907278172292) (lf 3490145) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189349391) (lf 112161863598126) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 1769627) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 972886384317087812) (lf 7986864231) (lf 7986864231))) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 7527091320773662916632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707800064226900869260) (lf 1107999867945271376) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248936113)) (node (node (lf 10551960965571011592206) (lf 810737553727979550) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974297) (lf 918821190637289502) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415255) (lf 8707745985290935238668) (lf 135804250415255) (lf 135804250415255)) (lf 17248821441))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123428) (lf 117657945423896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1153027620231151792) (lf 1062934733606715404) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 876645) (lf 127556503011396) (lf 876645) (lf 876645))) (node (node (lf 96217938911367) (lf 3244399) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 123157516910646) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 1107975678689460260) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 140751985573968) (lf 1908841) (lf 1908841))) (node (node (lf 6715326495144419672198) (lf 702645109250031640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 783718704608559132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750412365) (lf 1152998479547695112) (lf 53331750412365) (lf 53331750412365)) (lf 1990771)) (node (node (lf 1368227) (lf 783720896249823267) (lf 1368227) (lf 1368227)) (node (lf 516147) (lf 900819992307105846) (lf 516147) (lf 516147)) (node (lf 761939) (lf 6125057700878335901710) (lf 761939) (lf 761939)) (lf 3211529))))) (node (node (node (node (node (lf 90119) (lf 3391755) (lf 90119) (lf 90119)) (node (lf 55528894341157) (lf 810742495423397932) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548467) (lf 6641611587432091074604) (lf 1548467) (lf 1548467)) (node (lf 680011) (lf 96766955749396) (lf 680011) (lf 680011))) (node (node (lf 9740205143286557491204) (lf 3506491) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 581699) (lf 698139315632504846) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 114362497499206) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95668115988614) (lf 3252619) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010555477762724118670) (lf 123158187999296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 936839992360697894) (lf 119310502109321) (lf 119310502109321)) (lf 15638241449)) (node (node (lf 7896026205551422750854) (lf 783715955561054232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 31339772796951) (lf 6641602571436743295004) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101206733) (lf 108860778528776) (lf 15101206733) (lf 15101206733)) (lf 16577880243))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 95668451000366) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094074909) (lf 819750794927980590) (lf 4094074909) (lf 4094074909)) (node (lf 761933) (lf 6493992586751244533782) (lf 761933) (lf 761933))) (node (node (lf 1138699) (lf 3211591) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 112160789856286) (lf 26941055082509) (lf 26941055082509)) (node (lf 15369576645) (lf 140747018035214) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 15973679214) (lf 1876069) (lf 1876069))) (node (node (lf 10182836929063844724740) (lf 89620398759960) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 7895909108658213191704) (lf 11879686313) (lf 11879686313)) (node (lf 15772262603) (lf 882806692436803640) (lf 15772262603) (lf 15772262603)) (lf 15906726093)) (node (node (lf 119309428007061) (lf 774708756574732316) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802505339063) (lf 963856087936253980) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832836805) (lf 1044953869933412360) (lf 14832836805) (lf 14832836805)) (lf 16577880247))) (node (node (node (lf 11074117765) (lf 3309861) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 900825489529700416) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309039) (lf 963875879145553984) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 114360350015526) (lf 15101321431) (lf 15101321431))) (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 1035945575462789314) (lf 118757658902550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 8781397866791225835556) (lf 15906676933) (lf 15906676933))) (node (node (lf 6641530511650192507012) (lf 13087637548) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 7527046284777389129752) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 112713566560397) (lf 118760544624710) (lf 112713566560397) (lf 112713566560397)) (lf 1958063)) (node (node (lf 10478164998020038606868) (lf 85767142006812) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 31339772813337) (lf 783713201815928862) (lf 31339772813337) (lf 31339772813337)) (node (lf 47834326425623) (lf 135249326424076) (lf 47834326425623) (lf 47834326425623)) (lf 17249001711))) (node (node (node (lf 4765048839) (lf 3211569) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222821) (lf 85772107743256) (lf 101716705222821) (lf 101716705222821)) (node (lf 1441187619047702584) (lf 698140415009931276) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709890961617) (lf 114361557975096) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 918828892453707908) (lf 3342691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 61026184060943) (lf 105565196386356) (lf 61026184060943) (lf 61026184060943)) (node (lf 12101532530700077023300) (lf 16510050422) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6912794663) (lf 1044953873959944260) (lf 6912794663) (lf 6912794663))) (node (node (lf 87421443301511) (lf 13691805772) (lf 87421443301511) (lf 87421443301511)) (node (lf 99517816152213) (lf 7896125281440327368728) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523106831) (lf 1062977065811017832) (lf 44535523106831) (lf 44535523106831)) (lf 17248919761)) (node (node (lf 855771350710796430) (lf 918821190502735902) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115288703129) (lf 819749701456150572) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798001593970114710) (lf 1044953870201847820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 10773348927598900822020) (lf 94568939372588) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1564843) (lf 7527082324569524437036) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 134150351650836) (lf 1810635) (lf 1810635))) (node (node (lf 110511187370119) (lf 3408193) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234443) (lf 109961632350236) (lf 11611234443) (lf 11611234443)) (node (lf 1630403) (lf 747682759824424974) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 130855172161606) (lf 1876163) (lf 1876163))) (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715618958) (lf 123158724870216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 1071947981182058534) (lf 128107132035209) (lf 128107132035209)) (lf 16040960235)) (node (node (lf 31337759301641) (lf 819738699561877528) (lf 31337759301641) (lf 31337759301641)) (node (lf 30239992635415) (lf 774704903049543708) (lf 30239992635415) (lf 30239992635415)) (node (lf 7718232147) (lf 17180983304) (lf 7718232147) (lf 7718232147)) (lf 7852679221))) (node (node (node (lf 4630585349) (lf 3473693) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 819754099167117364) (lf 30239724199943) (lf 30239724199943)) (node (lf 499741) (lf 8264961099116549947444) (lf 499741) (lf 499741)) (node (lf 15101305037) (lf 107763145932836) (lf 15101305037) (lf 15101305037))) (node (node (lf 9597722763) (lf 3457353) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 11544100908) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412634141899923931268) (lf 882790749048438804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 130857453863016) (lf 7047258149) (lf 7047258149))) (node (node (lf 10537312403) (lf 10201096216) (lf 10537312403) (lf 10537312403)) (node (lf 3691421747) (lf 6715326495137909162008) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 1071957876786708536) (lf 1679437) (lf 1679437)) (lf 15906676909)) (node (node (lf 972878684850667668) (lf 810737553593761820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135801968418983) (lf 6641602572536254922782) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564237461) (lf 8707502790911056789516) (lf 14564237461) (lf 14564237461)) (lf 1112522164304265398))) (node (node (node (lf 13221798021) (lf 3227943) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 963875884313002048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575599) (lf 698136016694919176) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 101166881374256) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049483) (lf 3359067) (lf 95118293049483) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 11543363628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1035945575395639430) (lf 11141341222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1153055656032239652) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 12080930868) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412517) (lf 6715398552731947221016) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912724033677) (lf 1098987171132375110) (lf 114912724033677) (lf 114912724033677)) (lf 17248936173)) (node (node (lf 846763051944411276) (lf 1008895937198424092) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 3825655833) (lf 7527082316872943042590) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856248672278) (lf 1153011673955860492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140753999085758))) (node (node (node (lf 13355786375) (lf 3309875) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 95667712540696) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 792718755963994124) (lf 106115691389105) (lf 106115691389105)) (node (lf 9445746397716005191888) (lf 130854232637496) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 25840603750407) (lf 3309929) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128106595147973) (lf 882795697320525860) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8560226107782356140102) (lf 15638257831) (lf 15638257831))) (node (node (lf 118207768879239) (lf 14362001443) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973625493) (lf 6420178592157042720796) (lf 101716973625493) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 140753058881640) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17248886961)) (node (node (lf 8191210140077751713934) (lf 94569275613228) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864792845495992472) (lf 94569274916908) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509721) (lf 1153051256375050252) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 810743601377476654) (lf 125905692598437) (lf 125905692598437)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1153055654958497812) (lf 1826971) (lf 1826971))) (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 15771984011) (lf 123155772080156) (lf 15771984011) (lf 15771984011)) (node (lf 11953940561512800755778) (lf 891797947900542990) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892515) (lf 14497218640) (lf 1892515) (lf 1892515))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 167129056133164) (lf 14362001486) (lf 167129056133164) (lf 167129056133164)) (node (lf 8560226109437932765320) (lf 891809493645049904) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 83568118751256) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123407855654) (lf 7895990175650529263644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728659) (lf 8560172030501967134728) (lf 1728659) (lf 1728659)) (lf 16443547829))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 98966985883700) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12685058221) (lf 7527172400960118521908) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 129753378816036) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624270987) (lf 3539277) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 12886278208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 47834057990151) (lf 1071941933398343700) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564549) (lf 135255768875116) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537345173) (lf 10940039198) (lf 10537345173) (lf 10537345173)) (node (lf 7717969971) (lf 711652309242986520) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162573) (lf 118760410406980) (lf 59928820162573) (lf 59928820162573)) (lf 61029808201775)) (node (node (lf 253979) (lf 819740898585133084) (lf 253979) (lf 253979)) (node (lf 7010591510958326464662) (lf 7527046288075924013086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443285653) (lf 101164465455116) (lf 16443285653) (lf 16443285653)) (lf 206716105818168))) (node (node (node (lf 1543577607) (lf 3195179) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 112155421147171) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292319) (lf 891797947497889800) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348688) (lf 14496956464) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488437388) (lf 100067235512366) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 40136939708425) (lf 13288824902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 1153030368606601272) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836371475) (lf 12885426211) (lf 47830836371475) (lf 47830836371475)) (node (lf 64325255864341) (lf 6715425574329711493144) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306960629901) (lf 1044949473161969744) (lf 130306960629901) (lf 130306960629901)) (lf 16040927441)) (node (node (lf 8117414155484147122316) (lf 878296495940796446) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362543129) (lf 819741998834958366) (lf 4362543129) (lf 4362543129)) (node (lf 122610110881991) (lf 7674638245168773726220) (lf 122610110881991) (lf 122610110881991)) (lf 2105569))) (node (node (node (lf 11208417415) (lf 3359031) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289417) (lf 109961363914776) (lf 128104984289417) (lf 128104984289417)) (node (lf 869299194305118384) (lf 936833944040112140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 108864805060676) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 9961448981879698046982) (lf 3309933) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318524477583) (lf 112162400469046) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455614601) (lf 1062939682415673380) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781959) (lf 1044953874765250640) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488007) (lf 15033720928) (lf 100615985488007) (lf 100615985488007)) (node (lf 6936804533563976614036) (lf 711654508266242076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 100949364644899552838074382) (lf 1099009161364930670) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1071986469257216176)) (node (node (lf 352291) (lf 107214598897718) (lf 352291) (lf 352291)) (node (lf 516157) (lf 864790095776448564) (lf 516157) (lf 516157)) (node (lf 14564270233) (lf 14496677902) (lf 14564270233) (lf 14564270233)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 918829986595848227) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 7379508373079091216430) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 114359276273686) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 900812293645844612) (lf 3260741) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926672416811) (lf 98966650126366) (lf 59926672416811) (lf 59926672416811)) (node (lf 11953940561512599404548) (lf 1062934733740933134) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 135253889826896) (lf 1990851) (lf 1990851))) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 756690509505986584) (lf 11879702701) (lf 11879702701)) (node (lf 1663051) (lf 1062946279485440048) (lf 1663051) (lf 1663051)) (lf 7315693645)) (node (node (lf 119307280507017) (lf 1008889885857701912) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449555) (lf 8560181037701221892104) (lf 16443449555) (lf 16443449555)) (lf 7986798679))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 864791194952532022) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 96768163708966) (lf 6510338079) (lf 6510338079))) (node (node (lf 24740957888523) (lf 3178833) (lf 24740957888523) (lf 24740957888523)) (node (lf 103915728511141) (lf 14362673238) (lf 103915728511141) (lf 103915728511141)) (node (lf 98531217821735768159698950) (lf 792718756635082774) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 135256305746036) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 1597608) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308936883) (lf 918826693161484312) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 1098986071620747332) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958123)) (node (node (lf 1269907) (lf 878307490923020316) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 6715398556030482104350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070428668052) (lf 14496661516) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 208914994790460))) (node (node (node (lf 2617368583) (lf 3359023) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289447) (lf 1008918473160097859) (lf 128104984289447) (lf 128104984289447)) (node (lf 1564831) (lf 1071941932593037320) (lf 1564831) (lf 1564831)) (node (lf 193520556802128) (lf 135251742343216) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 918820095354028164) (lf 3514795) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 61026184060971) (lf 11677581358) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874309) (lf 15570526312) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 8560181070686570725444) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 13423370312) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93091568025198314593222676) (lf 7527136356769936703512) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132620) (lf 140751448268880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040730801)) (node (node (lf 10551960982613777399830) (lf 878300893987373086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719529) (lf 7896125284738862252062) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116066455) (lf 1153029266142167052) (lf 135804116066455) (lf 135804116066455)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 123155503644696) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1153027620231119024) (lf 1071941932861472780) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 827459) (lf 129755526299716) (lf 827459) (lf 827459))) (node (node (lf 783713206178758790) (lf 3285391) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384971431) (lf 109964048269376) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013061) (lf 140748495478820) (lf 119311039013061) (lf 119311039013061)) (lf 1621353597059760200)) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 819747501627588636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750412361) (lf 81372987424776) (lf 53331750412361) (lf 53331750412361)) (lf 7986913395)) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 516123) (lf 100066833055798) (lf 516123) (lf 516123)) (node (lf 761931) (lf 8781388847497343172622) (lf 761931) (lf 761931)) (lf 3227913))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 819749701120606252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548459) (lf 7527055302971760164908) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 101165002326036) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 1188989885655097350) (lf 3522875) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 614467) (lf 698140415144149006) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 14497136710) (lf 1892581) (lf 1892581))) (node (node (lf 783713206178758790) (lf 3375481) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 118758397141030) (lf 128106595131529) (lf 128106595131529)) (lf 15638012073)) (node (node (lf 1253401) (lf 810737553325326360) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 6715389547731715719196) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206729) (lf 114358336749576) (lf 15101206729) (lf 15101206729)) (lf 1108019665060905138))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 107214061289518) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499765) (lf 7527136368864564609070) (lf 499765) (lf 499765)) (node (lf 6241755165) (lf 140751985098774) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739467) (lf 3227975) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 10603839518) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495621) (lf 140747891392526) (lf 13490495621) (lf 13490495621)) (node (lf 7315726437) (lf 16510550134) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516071190675) (lf 89620801413150) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 756691609017630744) (lf 12953460909) (lf 12953460909)) (node (lf 13758980235) (lf 891813891691561016) (lf 13758980235) (lf 13758980235)) (lf 15906726061)) (node (node (lf 119309428007049) (lf 878296495806578716) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 774711505488019486) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482329) (lf 140751984984072) (lf 16443482329) (lf 16443482329)) (lf 16577781975))) (node (node (node (lf 13221601413) (lf 3326245) (lf 13221601413) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 105558351282211) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228309023) (lf 963880277192065096) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 14496874534) (lf 1843423) (lf 1843423))) (node (node (lf 9887652997285959254020) (lf 3424599) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 105564659515436) (lf 103915460010125) (lf 103915460010125)) (node (lf 963880284776317062) (lf 1044920335768289302) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 1153012775078117412) (lf 15906676901) (lf 15906676901))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 774702704026288152) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 1044943975603830854) (lf 130305886871693) (lf 130305886871693)) (lf 16040943791)) (node (node (lf 10478164998020038606860) (lf 107212853329948) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 3825655861) (lf 7895990176750040891422) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 17181016076) (lf 65426780905495) (lf 65426780905495)) (lf 17249001695))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 86871619387416) (lf 97318121808009) (lf 97318121808009)) (node (lf 1441187619047702576) (lf 10403020812) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474265) (lf 14497022008) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 109963242962996) (lf 25841409253391) (lf 25841409253391)) (node (lf 12101424440460528091144) (lf 2097307) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040927463) (lf 1062968272469459012) (lf 16040927463) (lf 16040927463))) (node (node (lf 100615985504407) (lf 1335374) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702322573477) (lf 963853888912998424) (lf 134702322573477) (lf 134702322573477)) (node (lf 61028331806735) (lf 1071984265065775208) (lf 61028331806735) (lf 61028331806735)) (lf 17248919729)) (node (node (lf 999886538786652302) (lf 918841536971112478) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 101716973658265) (lf 864785697729937452) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272279) (lf 1062968268711362572) (lf 15101272279) (lf 15101272279)) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 107213927071788) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564827) (lf 7527136367765052981292) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 135249863294996) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111943) (lf 3440961) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772000427) (lf 112160655638556) (lf 15772000427) (lf 15772000427)) (node (lf 1663171) (lf 792718756098211854) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 134153707094086) (lf 1876131) (lf 1876131))) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959233624260750) (lf 13690847308) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 1098969578946330662) (lf 128107668906121) (lf 128107668906121)) (lf 15906726091)) (node (node (lf 31337759285257) (lf 864780748853870616) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307581975) (lf 6641611578635998052380) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151123) (lf 7305793433487435923464) (lf 5839151123) (lf 5839151123)) (lf 958565))) (node (node (node (lf 1409392645) (lf 3490077) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 864790095440904244) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559221) (lf 7527136372163099492404) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 108862657576996) (lf 15101304989) (lf 15101304989))) (node (node (lf 11476770955) (lf 3391821) (lf 11476770955) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 11678318638) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 891797948303196180) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 135255500439656) (lf 7852630117) (lf 7852630117))) (node (node (lf 12147925139) (lf 13087473688) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 7084261376612771282968) (lf 3557187603) (lf 3557187603)) (node (lf 59928551710733) (lf 140749837656120) (lf 59928551710733) (lf 59928551710733)) (lf 15906480301)) (node (node (lf 7969822186296669536392) (lf 810733699330375708) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135801968418967) (lf 6715389548831227346974) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449493) (lf 1152999579327774732) (lf 16443449493) (lf 16443449493)) (lf 7986913385))) (node (node (node (lf 7231862348606289805445) (lf 3260711) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575583) (lf 10402988040) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 107763951239216) (lf 1826975) (lf 1826975))) (node (node (lf 112710479093899) (lf 3391835) (lf 112710479093899) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 117659287601196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1646665) (lf 11812429872) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 8707800048277673082928) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 47830433718279) (lf 13087703092) (lf 47830433718279) (lf 47830433718279)) (node (lf 64324987412501) (lf 7379481339386699038744) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306155323533) (lf 1107994370387132486) (lf 130306155323533) (lf 130306155323533)) (lf 16040960209)) (node (node (lf 990878240020267148) (lf 1008892084880957468) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 35737953542169) (lf 810734799580200990) (lf 35737953542169) (lf 35737953542169)) (node (lf 12618104419007622332438) (lf 7305658327697637818380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140753998954686))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 98966247473176) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744825) (lf 828747552983023628) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976714764496) (lf 134152767569976) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43432789794823) (lf 3342697) (lf 43432789794823) (lf 43432789794823)) (node (lf 91277957943850287122169870) (lf 123157382692916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 110514274869385) (lf 891802896575283236) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 1044953874094161990) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 134702591025317) (lf 6641539521041959993372) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364581849158054887438) (lf 1071986464089030764) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 15638077617)) (node (node (lf 1335331) (lf 107213927809068) (lf 1335331) (lf 1335331)) (node (lf 833265998702641304) (lf 963864889532268588) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 119311441666201) (lf 96766553096206) (lf 119311441666201) (lf 119311441666201)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 819750800632234030) (lf 99517145063557) (lf 99517145063557)) (node (lf 855787295240175770) (lf 900814488709169196) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 96767089967126) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (node (lf 8633859947400709554314) (lf 11275583518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953832472922519257092) (lf 936833944174329870) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990891) (lf 127557308317776) (lf 1990891) (lf 1990891))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 167130062790702) (lf 15033172046) (lf 167130062790702) (lf 167130062790702)) (node (lf 8560262138234951729288) (lf 936845489918836784) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1941613)) (node (node (lf 101715094462613) (lf 107212584894488) (lf 101715094462613) (lf 101715094462613)) (node (lf 93696104730989123407855638) (lf 7527082315773431414812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 1153029265873731592) (lf 16309215443) (lf 16309215443)) (lf 134706416615604))) (node (node (node (lf 4630683653) (lf 3440927) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 107214463942708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12685058205) (lf 900818886755680308) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 134151425392676) (lf 1826911) (lf 1826911))) (node (node (lf 13624500363) (lf 3359055) (lf 13624500363) (lf 13624500363)) (node (lf 97318390292645) (lf 13423149128) (lf 97318390292645) (lf 97318390292645)) (node (lf 98530627489893313900199942) (lf 10403102742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852564517) (lf 17181802604) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516071190661) (lf 10603749406) (lf 99516071190661) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 783718704340123672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59928551661581) (lf 1044942876092203076) (lf 59928551661581) (lf 59928551661581)) (lf 1648378493627318350)) (node (node (lf 221195) (lf 878301993364799516) (lf 221195) (lf 221195)) (node (lf 9076653869361651925158) (lf 774706002561171486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269854691524) (lf 107761535320076) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 206716105719864))) (node (node (node (lf 2617319431) (lf 3391789) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 112155421147203) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564855) (lf 936833943771676680) (lf 1564855) (lf 1564855)) (node (lf 193520556818524) (lf 129754184122416) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 57729796874311) (lf 13959913552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274567) (lf 972891881070002232) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832446984211) (lf 12886237248) (lf 47832446984211) (lf 47832446984211)) (node (lf 64324987297813) (lf 7084360455804573614104) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132676) (lf 1071971070926241872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040927409)) (node (node (lf 1302559) (lf 783715955963707422) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 7527136360068471586846) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415303) (lf 1153018271025725452) (lf 135804250415303) (lf 135804250415303)) (lf 2105537))) (node (node (node (lf 13355901063) (lf 3408183) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 112160387203096) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545776) (lf 118757658820620) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 114362363281476) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9961593105863866925062) (lf 3162479) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221927) (lf 12214452278) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668906183) (lf 1071946881670430756) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781927) (lf 1062968273274765392) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424759972) (lf 7895918118056491204636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1712209) (lf 1108016360619688046) (lf 1712209) (lf 1712209)) (lf 1153052362329948336)) (node (node (lf 417827) (lf 109962437656611) (lf 417827) (lf 417827)) (node (lf 499763) (lf 900818892795478068) (lf 499763) (lf 499763)) (node (lf 1008925627905540248) (lf 135249460641806) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3547567)))) (node (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 7527082325669036064814) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 127553416003606) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793297612932) (lf 3293509) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926403964965) (lf 100066161770526) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758963909) (lf 1071941932995690510) (lf 13758963909) (lf 13758963909)) (node (lf 1990819) (lf 17181573200) (lf 1990819) (lf 1990819))) (node (node (lf 15944596496389) (lf 3506557) (lf 15944596496389) (lf 15944596496389)) (node (lf 11879702697) (lf 6346382606463792283672) (lf 11879702697) (lf 11879702697)) (node (lf 5302231115) (lf 1071953478740197424) (lf 5302231115) (lf 5302231115)) (lf 7315693613)) (node (node (lf 119309428007063) (lf 711654507528044572) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802102669491) (lf 7527172387765978988572) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564352149) (lf 1153030365385375752) (lf 14564352149) (lf 14564352149)) (lf 7986798647))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 918834390481076278) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362592311) (lf 864791189248278582) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 101166210285606) (lf 6376054863) (lf 6376054863))) (node (node (lf 42333143932939) (lf 3211601) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390243469) (lf 15033761888) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023060679) (lf 882790749182656534) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241477) (lf 17181868148) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537312389) (lf 11543085091) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 6420241640352802766872) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 1107993270875504708) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791)) (node (node (lf 1269899) (lf 900827138327379996) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269451923604) (lf 127552744914956) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 208914994659388))) (node (node (node (lf 4764852231) (lf 3457327) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335497) (lf 117658683621454) (lf 101716168335497) (lf 101716168335497)) (node (lf 1581121) (lf 140747891343368) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 17181311024) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 918828891447050372) (lf 3539297) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637904994343) (lf 117659421818926) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535120437257) (lf 15838961772) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1153030369411907652) (lf 7449927719) (lf 7449927719))) (node (node (lf 87421443301523) (lf 13690830883) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973740197) (lf 864774696573861912) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854107422429315212) (lf 127557845606504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248919785)) (node (node (lf 10551960982613777399822) (lf 819744752982736926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288719513) (lf 963857187447881758) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798002144061571270) (lf 1153030365653811212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075))) (node (node (node (lf 1188963496369373188) (lf 3391803) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118005452542083208) (lf 86871887822876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1153027620096901296) (lf 1098963530625744908) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 827427) (lf 130855037943876) (lf 827427) (lf 827427))) (node (node (lf 86871016292486) (lf 3309935) (lf 86871016292486) (lf 86871016292486)) (node (lf 131403384971407) (lf 112163071557696) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035269) (lf 792724804284579878) (lf 128107132035269) (lf 128107132035269)) (lf 15638257865)) (node (node (lf 7896026205551489900690) (lf 734173610880778264) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857885867424645268) (lf 900812294920405020) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750395977) (lf 82472499068936) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219)) (node (node (lf 1466531) (lf 783720897659125804) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 900825489865244736) (lf 417835) (lf 417835)) (node (lf 761883) (lf 1153030365788028942) (lf 761883) (lf 761883)) (lf 3260681))))))
set_option maxRecDepth 524288 in
private def p31114 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a61708234a0cf0b5c08350599152416411a5065834e418e13880a0a0c3239c37e505f88ba417632781e891df200c44488ef0df90b0e16182b9082d416e7b088a4a0b3234442842c5858a154c06f50579fa6239a82ac2e30469414e03c8f76a0a317ac827c5910bc541363c086c90d4523f61c888fc9b9300ac0138dc88dc31b842e384baa09723444005049833a01a404f43bd8dea01b426543bb8776102c1de50478076405a822c6bd0e113f0e0f88fc291fb07cc47e4813920a204a821c5d909954106006800902f523f636c8061046d131624684c4904307cc084818b070e08dc0ae884f11fa208281fc2770a1e028281ec07309910dfe10b814306f70dfc202837a9ebf01e47af503b82d219342f15039826a18cc2dd50378bae13120c1c4570f9d05fe0c1801502fd384675f8e3b06ae384281ac4430c7a3ec2819c111028940c631585f10cdd21664818858a05f0a1c177502d8d9a08a22d1c5a30c3940ae05680daa0531e043cb50278f021b243cb5025874a0e7c20b502388a60ed2810c7d50ce9407e44488ee841707c401882ad041540760a08378a0371c343985019815a040280bc0ad01bd40563eb847a9fbb10047ee8914822b06ec08a861ca02704b4805501183f6093e37b824ea01f040414680ad05a54036218845108f519de191847a8ceb19dc3048674910f100444a888690f3243443c500b8c6611a2804c2cd05aa0a3406e41d38372074a803c0ad01b940160df81b901b9400e2c98786a00302b407f4fff83fa0a340114fe180b23f82784cf0907d205121c4c389046d3ff600b86a29ff71b9425cc48509713fe6242806509753fde19c84169feb102420a82ca9fe707ec37986a29fe308dc7f7c1050ff13fb612f86f300d6092a7f5c083107f20fc7f4c9130ff5219e48288669fcf166c30e4fe58dfa08d47f1c10511cd218e48888629fc3121425c8fdf8106228e45189110ff11e0e35187830c393f76491887c922f110423147ef922e1fbc7edc8d50cad3f6620f84649217246c3da87f18fe2242a7ebc4210f791eee31087ba8933120c24c4fd5907a3f4e48888a29fa3183c30d85589f9f07c41054fcd80d2026a7e5ca6907aa2ad27e4c4270f793f1e24186ab09ba12627e2c80d10813f0e1a886ad006a08327e0c1690c9a07b2072c64f08ba1f42070c0e100160392470c45511c13ec67d886569f7f18c424f85589f7b192c3d587ce9f771f341d4830c9f7306d4223814b03b93ede0da844901e6077a77cc4411df13ed621587210f813ece32c8fb188ce3ebe46d88dd112107a60dd81e89f5b191c3ec8fab88a21f423f1c8c7106d11fe190877288fb07e401f86cb06de09ac11340a388fe100c23e40a18146002405047e1800e1f8c3f04fa98e2214aa2a0c0b10a82037a266c0770999208e4868822899b12342ee86f509993e9e22d87d29f4b07ec1d382610499206e356820a8fdb12343f647e98fd2206a2d8c5d7099516862d085b10c393e8e0fd86ed04ba092a7d0c0b305f603f27cfc6310ab93be621084669daf3b5c77a87b11df1131e24684c69f3b13a47c44f9b891607e402680229f33164430e4f9789da211a40bc913102d23de48888f69f2b327c30e4f938d9a0134256489f91a2227a7c8c913107d3e3e3c087ac9f1b0d1c1f644c78bb213c426348478dd63e223f6c5d909e2132a179c7ed108d02e60df80b885e30bcc17884169f1712342634f89891a13227c3c6f11f031be41834f77891a3e02419cf7710653e163f988389f07093c37986f70fa53e0637c84c89eff07ec1274f7d822605ea7bdc11102f520be317882e9ef310e40e848b78c76188c2b68659116e3dde49188d29eeb04fc0968022827304a409c80229ee70a2c18541d18c6607427b8c6310b713dbe24684cc9edb123437c84cc9ed707ec37c824e9ed310cc23d4f678b2216fa7b2c89b101b24144064f5983723d627b1c923116d2276092889d103323f440c48f3920a23ca7b0c91311313d7e37c824c9ebb234c461c923118522ee41488d48fe71fcc45d48579232215a7adcf1111a9231e3f888c69eb310cc0e94f57913e23444224f038c6a3c0a7aac899122623a27a9c1bb037e03fa7a8c791084e1efa7a7c28b060d3d363fa891e9e9702ec38b8f449e933c447a1c4251e853d1e0fe81ff082d3d1614582d09e8718a43c887be9e8310fc78f4f3f9e4e119279ec88d105324644144f3b9e4e118a79cc211086a0b2a0f5c0fb03d5045608a81e890e324644384f37891e124430e4f35865a0d6a799c5410c393cc608c87890b753cbe19c8f2d851610d420b4f2b836618a40e24f2987a21e4423187bd1e4f3c444464f258b9a162c30e4f23886e04cc2344f21961203cc5514f1f865a0e5a78ec6290f7d3c6e09d81b091c306ec0b381e8912720f4082c9111091040e081801302091fde3fb88928fbf1f7c470868490bf240c42f485d9246217278cc11100453c5e0dd81ea9e2b16442dd4f13842e09fa788c919122d3c3e4458f0d924620ca41dc8dd10753c2e05d82d09e130f8c783c42f08e93c1621a82cc9e0706e406c882f8872074a3fac7f5105d07460dc813503a111ae34b8691037607a40b481670f5911a60dc81d087eb11ac1fa84689e0306cc311841f03893bfe0da863d0886077232ec0970361196e32e85f90cb53bf638a84150c39) (ReplayFast.packedGroup 6 0x43c687890589ecb1ac40538033055203247b28498a23714c47e3511988ae105a88bc8291e01421e0309086a22b226c4408580a2271bc47b751118c5616e27f2c05d1fc93f8e7f190bea1a3434425c510f88ba44363278f16a2171c344595109825e045a82cc03320b1441e35a90c4a20b054425d51038d56240a880c6e90e1143fe219846883cb113c0f250fd8676045a717c26300d60272716ce2f09a238b287dc63121f316e487bc6170ab143d632781e6a1e7096c0358922a1e3220444d50ef821200bc05387e0a1db01b47c550eb957615f455f40b98a4e02e2874ccef0c39439e2998498a1cb126433c84b8a1c723a48614f559eaa430a7f1cfe32185438686186ab006e436647490d79ec24312867c6d7097142fe02e90bea12f1b6411a50898de2132a82cc5331f8d22ae4558ffaa09b1b142564fe5a1c61b9417088aa9f77192478b4f838fb2028a7a0c62f039d37f62b285631bf922ae45588530469248e17b89198de6092a003c819000d244e37c84ca92231bac265490d84b2433a482c4571f75240e36c8fe491cb1b7482c48e383f63e0a46ec48b21c1236e03390d891a301d486b48cf80a642fa466c05720d1230603090889167122c82646e1890a1b82458c065212d206e0f8881a838b06cc0e241d9836a07620efc1b503bd08260f88208841f07c4107420783e2081a106c1f10419071e0d981c6839306cc0e441c38366070a24ac4830929125e2418496893b120c24e489587863d020f0c1b503c107760da81dc83b706d40ed423983e608e2118c1f3046112ee24284ba846b07cc11a423383e608ca0f5c45903d512de24284b6897b121425e487b912a21ea418c8951061209644a8824915f237446d488991ba22ca3f5c8890fd5200e44488028fcf23443f348a991a222a2407c8d1101d02ae48180aa915b240c4584885920622b2439c90d10e521b648c886c900f2464403480592322012441c919115d181e491860690eb248c43a4881920a23023f2c9130fc90a2648982889017244c40547dd92221f72342c8e50d0921fe47186848c0f2334303486d919e181a200c885080121ae440840090ab220c200480790fe100219bc86d066d1f9643583368513215414440ab900e02aa003c7e5000d1f763ee80068fcf1f9c00347eb8fd6001a871c6e500ca159425c508f8372423a84cc05f213140fe0d3903ea0db0194836503d891a40f2816c1f920593fb60fd8fec84171acc1054ffb80ca3fea7e0c1bb1f813ea62478fa89f6f190c7db44c780ee131a3f6c0770fd93e860388fa0905f06e44174117837a045a14bc1fd052d092e0fd824a849307ec124452b891e14aa0e6c1b90399073e0dc81ce83ab06e40ea422983f208a2113c1f9044d08960fc8224848f07ec12344cb891a132a1a2c1ff0689088e0fc822283cf06ec0f341ed837607b20f2c1bb03c93c762168f1c895b122c25650b18dea42c27d2c0751f490bd603882f49f7b115c7de4f6b80f23daa7c9c48b1f2537ee02f80651bf543862a684aca1bf104420683b6a1bb0fbc21783f085ab057c01142cf859e101c16a50db89de3e2286cc271013141ee0368f2f8de23e221dec4f9091a175c1de43018d8a41ea17ec4531e5d093612f806b03f63fb437982fd0602093286bc11121ad214e4448852a1af0ecc0c0424d849a0e761ce84169fcb07cc1718fe4a1ab3f8c37e489980821414824449b806e121442589131132126a869c00b0201434682b86fca19f07ec126824b073a0bc2839c1fb20e540de37a9036a19b1a9c37e50cb868e0492864c2591ebd431e79e84609edb1bdc1d48f8e8b6701e47b645a38b66168a862c483093508de0f98236a10f07cc36c9086a1871aac37e50c184b20e9c1f8505983e642641749058849f01d40fd83b3049d3d7e0fd8f5ea0ab07cc82a4f5f874e3d7a85fc6d920d142f60398f6ea1771aac85cc6d30df941ce37b9072a03f407c40150b79fd2021285acfef00fd2006400831511a221a2859c8530d0a22244724fa380ee3e8a2cfc59f0c3942c624680770bba132a410c061104142be31885baa15b1bac264c48d00da1322855c70b0e7523c648988f09023244440848fb920a23ea854c2a90d6214dc1d250a790920c52852c10705ae0c52842c19f2109428e00d8106a143068c01e809e92031cec42988891201427e3ea86470ce521f6491887d080142762289014a13710d41be506983e641a284cc6dd0ad212e284bc38720d942560d1803d0135424e24686eb09f613222e0c1fb1ebd16f62de860b0b81424625c881381ee204c453508f8c66073a431c6170c26177a424c863109142363eb80a2a1171bb413186e38a0e1b8a40ec9111039422633f8679210f0e1c11b507b8916011c83d50858bb60eac0bf508386d60d8420b438983e60e221d2c70b0e450e7e1cf83a5058542063b6875701c9410e084815c9f471bac24684f720850bd617a8fa2a0ff1a4c34a8022a0fb0b5c080507b8aa612b22a8c5510a8a18722d8c48d0dd213dc2d850798c961f421d8c19707dd0eb61d683b1082d41de0fd824ca0eb1bac27686e38d7e1c221c4c6e30711022622d8416810f021c0008088a0e70ea41265071890600b424d506f905220d27f4cfe9113141b60f986e5046d3e963768fa4900b2014055506b88ba193c3e74ff183e606341c38ff1010d)) (q (ReplayFast.packedGroup 6 0x4a5e43c888ea52b07f40fd8304a52718cc05a861ca523188c8fb417782e605dc01143738b2217a42dc430d86e60c3291fc61f247d4a3e22a864d02f207a2946c51b0a261bac7b7528b8fe62322944c64d02d207a2943c0d503a94a1630b86130bc54a0e0ef92819066195a776c31f25013b8e2f592749b473b8c6d184d51dd94a0611d8308a4ff1c3c29542b3883a0c4c159430d8d9608a2184c30d081a0c2293ec135211d496621b92589f6b187c8ff8fb485670a1c159527b8faa49ce3a29272a4f31f54338525d8f56497293bc7990f9d49d609a85b8a1bf08ec86f8306a4e7116c3e852718c5e3c8a937c4510fb2498a936c87510dd49ae42e82eaa4d31bdc124526781760732932c6211ea1489e317843308d211443ec8647244e11e2931c42f07ca11e2930c0c50565497e8588913076d49760b783b8a4b7191c33852598266073292bc6c70449482608c9208a4ab10bc23c52538c5e10cc7d6909d0eba427a430c86105dd494640388770725218641d8860a49f1614316909ea49b1f6c8f0c62b23c1492e1ff8358a49308ec1835247886611e2922c3290145490e226832108f549063128fb485370ffc14d8358a47f147c29d523d8c8a19ca91dc245204548e63f3887ea46f1e943d492358e5a1c9c35152338f123c72918c45108e948be19c83789e773cec3df522d84820ed2915c46324533c9c3e05227834a19c2912c32d242d0e561158394a42f109c90b522390f220da910c6c90959487e3798248a3c7191c8f1521d8e8a116c18380710615045e2ca8116a4371fdc48752199e221efa0f0c64301e6078290bc35b10e6246c3df52158fae484e218832708f5484621686290e2e1f02907c13306f148361088376a41716442f052098f120de2903c6450bda19c2902c51f0ae1480e09d8378a3db10c48f6520188620c9c84e51ff923e47f645786528f773c443dd51dd84d647727c2cf850ae147ee32488e0a3f31bd426251f7824207128facf111ea147ce1be8411059947c620682cca3df02ec0e451ed88a21f6423d51eb828211a28f4c45108f1479e2ce861ca3cb12c42e850ff8c5e43fa15ac34d0569478632291e0a3c718ac33851dfa3be07228f0c5e70ce1477e456882ca3bb00fc04f44c98dea13228edc7211f6a031448e88ad0a754136025904c9e0f112c1eb8f06a3b308ec1824f598c5e3d628ebc62f03a5475603b8f8a90ab1ae48b2452394f229b40798a66871f00fc11242a380a601fa0abc18f22c620fc04340ab83e212143fd87f91f2204147e98fcf20da12e425d82a305360e3c1c6815710aa1f8429180aa9e3301bc78c51d38dca08d28e8cfeb22c9473e0388f54a14701bc8518184a39b1ab401587fb0ff23e44082881b041a425c21182872391472e0158feb2365472636c8057212e08dc196844505de217c42a51c78db2471635686fca38701cc79751c1a09623b48b4491980e224628dfc0450449416e1a882069ff7416c7fd51bd8d6e0d5c03f883f0419462e024918a9fc71ae47f151bb8d9a01348a151b984960bf483b51b780921b2c1b98226a36b23142e451b38d5a45928d8c0b11f5146be36b84db005646b6356919aa35700b404251a98dae1bf28d3c6ad0da644cc8b250b98d5a42e28d2c0272347014c0414f5f84a63d7a8d0c5d909d6244a8cfc26506de089a8cec0270da6466e47780828ba717542e9861c9087210c10648198a5a12623ffc8190ffd466627488dca32f1aac86250d18da6158c86851958d7212647e7852d0532405a8c9c6bf09fe23728c8c04d2289237602388dca31f0a9418a518d808a451612b9144a0ab1b7c82a518b84da1b041b68226a31301e47cb51878dbe23328c1c3532305461635c849889e71bac27951778dbe009c8bb51838d6e0832873c6b921cd460636e80270ac63f828bfc5250e2945f619c83b89087210c092484f9032213a8bdc6bf0a061c228bcc6df00ae45de174917581063fbc11a44f389e640f28b9c6eb09ee1c22486c6ed0e110da603a914485e3088c4868687044e08941af82b705e2105c1d0824684470af41b48222a2e31be4125516f856e105a8b6c0532132228c04042c786d20b1a8b5c06b013d45a626b86fc9f9b06747e65131a26212628b3c067015a449a8b2c031054a3f3a8b1c03722c30d4410650498a1e00fc1379048a2bf01841c38236a2bb1764876515b8d96089a8acc33908a60ee28abc6870449455621a8f44a2a7058c08b515184de00fc0359144a29f1b04112514d8df2436a898cf6122610b1e1638222a29715ec53c51498db244a28a3d1331035451637686c1228741dc125822705fa08928a0c6cd044d05260a487dca27f2c2c53a814d154544f60208501013944ee3668224a2730afc1125137807e088a89ac6ad22673e44898c8e90df9096e035825b013144be036909290872064421512d8082141c04e512b826610dc31a8468a25300e435686fd11d23d847c884991f9e14b414c90469fc700e486245618db23f8a2adc55b0c1a1582455c6e500ca0b8c2b188aaa24f1b94032810520fa08d27aac3030de63dfa48cc303123116a67aa90588b3f16a42cf48bd806614cc45e50e58cae21b446a48bd8b0222fc45e8f611fa64392892c05f21320b94409512386720dd2801c3412005448614986a2a23f416c84c40af815e0a5a88ec44f08f5) (ReplayFast.packedGroup 6 0x3e6c10b826d0abe4ab46068409081e1d4c23b8c0f07a234ba959c49925633fa404152af898e410c15484c708121054168861b037a183c0df8f9b0abe2fac956c7552571410e3a98cfc9ecb06fc0dd8efd8606041a6b8c5371ec935be47a889f0931359607f830a9a933e444324d398a6e2b2a263c415081e131c63dcf53061516c61d39040898f131c2d88cca943718f49414a05a03e020a2d8c5b1098e338467a820b1082219c62d81bf0376041c64445b19436102420a82d113aa131c6708cf50c1e185430d86191dfa00946348c4b0d663f3c41e810518f616c4635877b80ae41522d8c70b18d21acc0128fcf1f2223a441e881d03e2003c0088d3918f21bb41308f7f140a31c424185b10fbe1dec38286a28b631b6c36e8c8118e616c463b4a0598de31a40f8800f00221024209804b0d7e318c1ba86a306a21dec50287df0db61e946404d398da61bf426784e109b631c46398c77009646844898f6b18c63194685c5c3070201540c4904298f7102420a82d1037e06ec9578be09437319c307861b13aa01042af8409082a0b442638ce119ea06fc0dd8a1b0416210447988672152316c07e8c9298b70b9418a4a1b808206fc0dd8ced0a6e301c17280fd1915283e0838f94898f131c6704a018dda092a263c9d5009200fc0128409082a0b443858a01141e312c63184c718d6092c36886ed255a31e2507c2a915592806024803f037e06f47cd802514020aa45078c53195a286c680884985c61b7c02b8315109208d250dc1bf037a3e6c12982571a4a34dc0c786d31436433480f80869437103c20984cf09b6138c6988d331a6a3dac48986f90fda175c1dc4a0f8a6e1ac485488f5113e1272500c70b009200fc0128c4b18c6131c635825718f21b4c95644c7837e06ec17186df00ae08d4426885111f6412c39d8c77020e31842b482a30ace31cc0c48c75098e31924eac409082a0b440de840f037e283c50081f904023e6c69592bd004612344ea8c5b05524acc63e8c7118e631ac958830705c631e413787071896135450d4c5b891a183c30d855f082a06e42078c7b1ade34e46a48c5b060e342c1718a23018a26aa62dc6dd0066095412b8c5b1aca135464ec0591413020c80f90c293ab337c204841505a2183c30d81bf037a28047cd855f03f2008c95e8201141e103c959830713a928065078409082a0b440de840f037e28246b88a01060e07ec0118cf51289280667a81bf037628044ea8d6f05ca03f464e49d5940206fc0dd8107037a06fc8a381fb0046122c4ea52af85ca041c6304cf599ea4abc63d4d719412283c204841505a2186c0de840f0c1e06fc2af848b004607ec1838d1d228e280467a8d7118f533d615282a919e9451e8a382e505c234328a3c61b0c2a183c30c8c8d05c63e5268ec1bf0376041a504ca0f08121054168861b037a103c30781bf037634746368d1f19d62824156855f0916008c0fd830719fe28041748107191d283e204841505a2186c0de860f037e06ec5078d1d18da4af467582ad1412157c245802303f61a544e98cff13da451c1058d15107a1b940328105046a0b5c0838a0d01e6323a504cceb055a06f40df8a090a6a14dc68b8d130916008c0fd868f095a140427f827d13d94af66368d1d0c3606f430781bf03f23e6c011855f1a2614dc4b252b79a020b846494d7198d6318463482e1054e2802695c1bd037e4ada507cd71081210541688d2b037a06fc50782a7055231a40fc92bd00454afe2b292a8a57b0aa40df81bd054e31a47cd860f0c36157c6358415081e3d4c1828c6105c21c8451152bb9fde020a95bc22503f21a340114a0f881210541688d2b1ae24adc307861b0abe3d4c5074a0b88861192504c1bd037e28245058022a5734ae429a853118e14ae663a85371a65283e20a81bd081e06fc0dd8305140227540118a0d13a64ae450449d58376283c50589d5257303cc649853718c14ade204841505a206f40df848b256b25040114d71837a06fc63d8d71004607e467a82a5081210541688940a28f3e2427784ed04f935ce15289409ae3102420a82d11a56342c63d81bf0376122c2468d391a9200cc37280651ae633d415286b91f9e35c441e4d739a1612346a480650dca122c69c80330d1a06fc0dd82251ae635941378c5b09aa020c3fc8d71820a41a46b84d739a1612346a4848b1a7200cc26986ab1ae6227c8624d7380ca1b940df81bb10a242fc6b8c23520ce3272695c1bd037e07ec011868d228e31ec95a8cf5044a094c12b8d2b1aca1ec46b987c51ae14ad61528944a28f183c30d848b0abe123495982a70d66282c95a8c7118e600e495b8c790dae134c8a352b78c1e186c245855f054e282c95a8c710a621d5463a52b5891614dc29a8d3309161d646a052b38d1a123424592b305522512959cc7118e631a4358822504aa095c6258c79005a138436b90d90df94ac663e8c7b0d4e102420a82d118da06f420781bf18d60c1c1718a01054e31a40fc8f9b004631c42468c7300ca134c4814a01837a06fc50089fd00454abe1538c68a55b06fc0de8f9b18e200fc0248c4b18c6138487052ab837e06ec15180ff18c14aa67a98c60a54f05340ed51bb8df201e48dd52a5818a071a951c23b07c20a02950c13b07ce06ba94fc7431f114a76392872b0d454a6e248848d0bc14a663108f3f0f81))) (q (q (ReplayFast.packedGroup 6 0x131c95592caa58f031456052ab837e06f47cd84c709c21d946a04f81882a103c0df81bb020e3e0481e525f8ff601fa7bbd0bb2132324a7aacd61217634d264ec05300aa32643f68c86990304144674c359a6a31bc6984a059eee09f233fd2c3197d19f666792c9098e281464080270cfa19fc61a86d7235e3f8471885651ea6322a61ac6fb0c361854307861921d2472c8d3805700a601546a58d03192a330448c8f55173f0e9c1414a4f9a6246bc676467f804e1bec30d81bd0c1e06fc7cd85590a2a19fc6988d330dae3f842b28f53192519fe013867f1a861b5c64e467f83f206f40dc81bf20b214cc2d488a1149e30045cf86d71006008c10b8087009230d40908cae8cfb4b242638ccf190206f43078619037e123433e867f19e207e47cd8023009216e233fd1cb234e015c0298d611a0e3d9464c467d898e333c9648c812556332c50284c7199e4b2464092c725561234013861b037a06e430781bf03f23e6c011855900924b3469d8cad0da64b5437e867d0cfe1aa469e925f25be32fc0c48055168a04243fd87f90fc2041496e905525b6340296fc6c7042e084c3cb86970e614b7659e80bf16394b6e0df81bd1f364b6c69f87b11a4a094c2fa8ab6a5b7175c2fa8912a4bf06f4207841303764b0c0cf85d9030a17d492f52d5804e23a44768f612096021c5a2818725864b52966c48d004e4b3447488ed1ec2412c96d9059010e2d140c392c319854b3685d90c30da21b549668d76a58f4aac2468027037a06fc386874d0de24b1c3fd904b1ec223b467e81f90d8e3e6c3518d4120b2430c88386d51ab21e046ad52db837a06fc0fc8f9b00460124658905919594b560de81bf1972330c7cd9059197d4b1e0138087234a020c0c3805700aa4b0c65d8f65190d4aae15291b323962104422805300aa219c8258315010e0b5c0c392c31a3a321a640cc7725aa320463486ad00564aac3fd904b1ec223b496d86fd18e21b4c36a84eb18fa4b1c2eb9088a5b731a401586ad21894aae9558083030e01546324c81a5aa12340de81bf03f21b1c7cd802318e200940248c6319024aac5a2818718cb4b0c6324c818ff6412c7b088ed220e42ec8618c7f18fa1b5436c870d190231ac3c08ff2a5ab06f40df8c7325b21b5c02c8f9b18e228260168a08940b4b2496a84c70eca1d3c667861b0c2a183c30c8a0525b24b6c87491a71a954b6e8d78cfca5b331a463991af80b246ba502c4c70e9e06f40df8f9b25b231c463e8c73005a42ec02c8a04a5b306fc0de8f9b25b634ec6a586d725b14b6e0df81bd1f361b4c66992d9804e430c476904b25af020c02c8cd4a5ab336c263874f1ea613c466784150812103c209830b156e2b648a386f91efe244c3f685d70772094c1ee82cb15fa0c4c56452c9898e4b24965c76518bd4b269648c5d2596314c6258c5720b214cc44d88810b02159c7a98c4ca5a7019448152d1814e44962b49124a5934b2426352cf80be4242966c5d71edd4b2e6258ccf098e06f40df92ca9edb175c7b652cb9f3631448d38c5d25931d3462f52c7990233ec8e591a700ae014c6bb8d111eca328a653cca70f8a328a962c6c525594b0e0de81bb0bb205f295cc6c509fa4ab62a584aca35313742d4507f8c2a103c3af874b0fa1410e0de81bf20fd35c63b084c69a731afc281890c9a5f20fc03f44c7898e333a67ac5331595131e2638cde98df13c47974b4580aa062403f49d5814e0322263c409082a0b444ea84c71a5e313c5a2804119a6183c30d80410abe0aa469c4c0d99aa134c66e4b45804a186c204860f0826312c020803f007a157c6388cf518d235c463c86e720861d5495c8c770a1e41140488277168a31bc1ba83d31819410e30786190b7d35c6358881b108a3e4444f88e9223631d463b850b1e5e31cc26991a89a5f319c26389d5004a102420a82d11a5e410c9568d71257a4b067a98c9aa57b016435384db0dae466a6b8c059090a0aa401280a7257a35c469b804d009633cc65981f1041620f442088450fba203482580c7023601fa6b8c4d51ae14af635384db0dae23bc8d252ad804a4ab41548d47257a1fec4258865062a0b5c960804b195e347464a90bf0546340c0c4818f0de63dfc66083a71a4d4b0630d860f0abe34e469852bd8d4e186c0de86150c1e18640df8f611f22082c8748f9b1a6214dc2708498a55b186c30786f11f12133c27484f10abe4ab47a982a91a72324a956cd711a69410e69782a913aa0094204841505a2186c307855d257a14d495c8d55009a38c40f891b3107a2104422886720960c5416b8d1d192e014c96282a29a5f0aa426389d5004a102420a82d10c3606e430784131a5e08040f886b322ca20f4422904b255a4b042ae9043090a01648e8807f09aa13646998d5900960df46588357170a303405f811b0fb9410e30d860f0aba1acc8b2884520962104406883d03e20aa40128409082a0b4496184cf208601fc962c02503722b2c54189430a6a4ae405f804b0fba046c6585043800a014c064853520854b0e3599165108a412c420880d055247448d28005019214d495c8c971a8613b48e152c18eaa131a956d2ad0eaa4af61548409082a0b4430d860f0aba2b2a957cd4509b2354a956d2ad0a6a16ac3aa8d52a087325c8e18d429a5f131c15489d508121054168861b037a183c0df92af2086) (ReplayFast.packedGroup 6 0x27be697905a90d338c41528d430dda07ec0de86150c3206fc4f7802310d23e9483985e51986356c2e38bee90d338c41528d4300b210242098d291002133c8228d5906ee0d4c5f14801854a020c8e887fb0d723e44699905b1ad9081e6678c5d0292358c62c86ed094610542078257019731ec12540c78dca3f82002cbeb167a032c667814918ba358c62c84c7141e00140638533257e31ca063cd310ac61d2c69d400581962fac59e8a0f0af2333c62e81491ac63164263861b082a06f430a840f0c1e18640df81bb09163e6c3a58b81100243a46a582a513f2159c4328869192a202c7c8904b020e081c0418087060e00140fd80c7004604840258cae9003186c30a860f0c3206fc0dd80590ac6159467b8f95054a041c04182d710012e065c08c72967b06f40df8a1d1f363142507cbeb1ac6283c63984d9199e3174263814918b23f8436e8dc8941f2fac0658ccf029231746b18c59098e14cc5078d3109b22cf2507cbeb199e31740a48d6318b2131c20a81bd081206fc7cd82cb0e9606fc0de8f9b0c361854307861918be43a46a582a513f2300443292af1f2245942d58a0e98bf1d7c0df81bd1f36136460082a519f9300660b870717d922fe26880330b0222f445f800510160322065c0cb17d52fe61f3827897d7333c6b1814918ba317c62c44a3999e131c0a48c5d1ac61d2c62c40cb898e333c0a48c5d1ac6316430d81bd0c2a183c30c81bf0946136426f92af18e634c42d68f9b195e43a415280cb13f21d2c6a549f9837e06ec62d831520ce3252065c02710ca21a44058f91209603240658207000a048403f44a3999e31740a48d6318b2128c4fc8c729703158c63e49f980b206f40df89f918d23e6c6288c7101061fec7b084990cf24afc7f049f980b2131c01580830ffa22048528dc88947333c0a48c5d1ac63164263802713f231942518d31167b1d2c8c08d3a894733044fc8409082a08041658acb0916102420a8201059606f40df84a32569283e35b8d4c8947102420a82010596128c56449f9999e31740a48d6318b2131c30d86150c1e18644fc90e9230241324fcccc1004e333c62e84c70292358c62c861b037a183c0df8f9b0ab2349c4fc82571a06015c04187fb0ff2202c08289d520aa283a4fcc1bf037a3e6c0fc81b917d630045c089f90a26008c024821d195e2fe409085f51679497e69d925f1925349e02c8c5d037e06f47cd8cc1004e333c0a48d6318b2131c04191810ff6202c4ea8d27141f095c5074d278c3631743078d26a4bf24646804a0f8e96186c20a8615081e183c30c81bf03760c1c50750a58ac61602660ccc10ff6333c152802718ba131c0a48d6318b242948c0904d23023d84013861b037a18543078619037e3e6c3a58d3b093219e47f08565231f3d4c7ca50a5854a06f40df8cef1f3642946984d278ab22ae2660cccf054a0a6462e81491ac63164844805900ae01546818cef1982095c6958fa50092349c657818f010d42260138082a09b1d2c67b4c59837a06fc63c8c591aaa351c01384d900b2413484482a519e63e6c69b90a5216b1fec04150a59ec2125a844cc7918b235546a3904d00b2136401380830ff6202c4ea92c0a09b016426c8027037a06fc0dd85331a6e3e6c67982a5010647443fe867910ce3f842b290a51935358e0a48d6319b9319626f8c6510a9358e263884709ee1d7c6b14fc5828616e262fc4c70ebe317a6e4c74b18f935c63a584c69adb012c6584d1da31e33b2642ccb1031e34a263fc057216a4152632cf5721cd31760a48d7119b906960de81b900920db40d281448dd31ba43e94c5598d6343468192d11919314e1838d1c98a3009c0168c70989b1b747f04c4b8d72474261acfc50191224e4499054943b00ac0138c6893ff1f146b64149898e27fc3a781488cfb133c797867d09c2136c61a467d98aa134c6294149898e27fc386867d099e333c20a81bd081206fc51086c51f360b2c0a48c4b18a2315c15280312366135c4208c55101a470c62689d50a5a1cc20a4c409082a06fc0de867d14423e6c16589ff099e333c0dd84e309b6354c63a8dc91c62350c0f882a52366470c844883d108a325c2ec904b12862a6405380531986052415149ff8cfa06f40df89ff143a3e6c510ca2109c2138c6994a2198ae13746294a1d93fe19f466781bf037628746258c5d18a20a948d9884110ce316c18a9067189928760de81bf09c2138c26d8d331aa631d46e48d571c62350c24582a523662104422886720960c541718d0503f646840118cc300962d1465849ff8cfa133c66784c7082a102495582cb2592138426d89ff18ee31a46388c730056152c8268f8118c616ac6308c7f00a646f40c3818918c927fe6a78ce11f0228844ff8cf1143a3262510cced143a324a4ffcf810812104c95c854b009616ac1be89ff1956321450ec2a52366352462d49ff882a103c7c0830b004e1bec0dc89ff054a322c053805305ca28140628c1f143a048492f4a05940a2dea50ec0c5023a287451087e093ff009c965880b1f2246cc64580a700a60b9406389fb13fe301408e87e0a597009c3fd8865168a316c18a8c872342451a6a7c0270c361854307861921d234c46a58d45054a46cc95c804b1082211465785ab10ce412c6a68315168a1ebc16b82e31982353c1278d02a5934b2c26352ab8cfa)) (q (ReplayFast.packedGroup 6 0x8d411880f50d02054c3ee4caf89c61b648d64c85a0863e2263dc629085a1f02632cfb718c73c3c2324c5f882a103c0028071060e31760dd810298b3346c26d8d1498af138469a4c538ace15946a54c4b80f245c2606c4e30d5a46725f6c6290f812fae20786150fa12fa630d86150c1e186464b8f950ac632525c0c14d19892cf63a68ce6941f06ec54b861b082a1854207860f0c320c2c55d8aaf01e6323c64b8f95228e158c03c8c9493f34b6463c48bfa36622066a4831490d3407c86645a9974e03cc5f644c785c6429c82a4007800e0492103c0390d7221a442a41499a6a357c2698d4481971a343478022800b131c002876519cd025636280410a024ab2025cc0d19a5001600280cb0096131a002c61b0c1e00140a481fb17d615646678415037a10240dc8413037e319c103826304be095416585a9091a008c01e809501220dd45f1888109ba20046568a8314d6048456148819a6e314c67945a98b5234dc6798d470a6600cc15286b91f9e1344434cf57093116a630d86150c1e18642c0886920b216a445086d705e646cc87448699a6233b436b83bda26a46ca103c005029207ec5f583bd10d2081c2c0c4d709ba34c2103c869077a052406586f304960b5c6338733000a07ec5f5822b040e34c492f86d700be029c2b29090840f06fc0de814903f616040118c670c36183c0028beb0ab2081a2c0c869199e0ef40a4861b0c1e00140fd8beb0ab2032c48c8c67082a102401f82cb117e14cc82c889b1142220417985812366322c2b28cee90d3333c1de81490c36183c00281fb17d6156406586f30496319c20a81bd081206fc2468023007e0b2c43488bf20b2228417991b3199522fe01f81b910022cf45f44869899e4a7a1dec4c70292186c307800503f62fac2ac80cb0e9624646678c67082a06f420481bf1a6e14cc1de848d004600fc1658cf3054a2b2a1decc9b1a8e159458740cb800a05240fd8beb199e032c434825f04aa0ef445f8c6918f231f463880390d5a137486c90ba917f333c002814903f62fac065886904be09541de8409082a0b2c30d860f0ab227e45078b811002287c26e88be9703186c66780050292183c0fd8beb0ab2032c4348409082a0954165825f077a27e45c08acc941f351c6798d671a6e158c1528533183127e60fd81bd037e123437c8023012a3e221decc751a66355c6aa8d291c62469c2698d531a860ef43d88d5a90d3335c0028149082a103c0df81bb10d200fc8218d65049521a666780050292032c434861b0c1e07ec5f58559098e105420482cb13f200f4625917105ae283c67a8d3719da34746a491b2941f31e463884dd141d312e30d860f0ab22fb45c0cb8119ea289e69885631a7527e60de81bf00461a3434c873090d30a6451389f910d1289e01f8d2a93f307ec5f5880113f21374511cc79054a33ca4fcc1fb17d620040de81bf13f2287c2468023007a283c1528cf319ee1b4c2d44a0f98f231f463186d321c127e65f58801117e31a463c8c7d0d72434402f92a8917f0a942998cf319ee43c4852486998ea0a94718480190d231c2065c415081e0524376800504c6032a251c5630a6622fa0a4ca0f13f2283c40080050292335427791c28293333c0028cd70946102420a82cb100235c430d860f0ab205246338cd319ba13745114a1f8c361854307861918e60a948744a0f8812105425182cb19ae001466784c7144e283c8a3874b143e0a9460091b3108a227c6259059256d312e4a08bea9803326c1708d08943f33a41708c8a941f333c513840f082a0c14400840909460b2c00281b9141e1a544fe89a9054a03146778a1f21b63f42507ccd7081e10541828801000a06f40df8149141e008a5f5c1bd037e122c0208022944f103c20a83051002335c0028ccf18e631ac63082e1091a06f40df8a0f128e008a507c61b0c1e01042ac8adb15ba2abc2bc809515b1200666b8ccf082a103c5138305100231ac630856505c22b72400c40f082a289c182861b1002102425182cb19ae001466784c70c1e283c600855917d6312c629c2a519e9312e6748dfb19161b942b280a705c24242600c1bd037e010401189670aca32225f7c5651915283e0de81bf09a22fac0208023141e1d2c8a389fd144a0a946fe4beb99da324c68082a50aca0b846044a279002102420a84a30596335c0028ccf0c36183c63389f91ae2289c2ac8a2309ae134469b4a238372288c59e8be3960e2a340628ac8967b02545408ab9018a2ab2511c1bd037e288a513c1bd037e0104511c0231ae6332a507c4090826135c6798d5f0b5616b41528d6919660df41ab8a0293f310542078c5290033d4c4004869854a33b2400c415098e186c307848b0ab2335c667840f060a200443491470e9627e46848d010dae135c2d449f98dca0b8464984d10b52326a434ca23144e14cc2b28c92900331ac630856505c2289a251ccd7037e06f47cd861b0c1e15640028c67037e06f40fc803f00463e6c66982078a6625920a4c48d19a9012e3a68d5c800b333c20a840f037e06ec62e8d63000a350c2518d5700960c1c682810705c6325c2b48adc809731740028c571ac6350c02c8b3d199e31d40a48c59082a06f420481bf03f6081c1658e31054a21a41308d2913f2012c011848b1a661354625404b80b2200402584d51a6527e66948cb1190a) (ReplayFast.packedGroup 6 0x337c0dc81bf02a634a4012838882a701c47a940f7882a103c18380f700ae054c68a8d1f11ca31746474389805a00ac6898ceb03e3154c16480e282a703dc07a8ce10db2015c66f81b9037e0b8c82a8903098e2134428867b0d560a6447d904b0e76020c01280e30a9e154c5138d3281ef03d403e8cdf037206fc6818d0d00b246bc67486c71ab20b2402282810452038c1b7854f1a1e341435490d081eb03d462f874518ba03d60a9800500a2337c07a81f11a8e345464a8c73014e12e48d287f910220e2407b82e50dc2352a1c4c00500120e24370ccdf0e9a354225cc4e30972350a1c4cc73192a337c6a58c531a860e2425cc4cf09c237f4698438999be469482588ed217634c495c8d4483e3337c07a8153000a014400481f109b61b5c1c484b9004e020c7f087f920963f4c476880119321b845f48c9f25723dda370c05100ea321c3708ca30dae337c36380190e661c343f08ff3194245a2400c00500ea337c2b285690fc2330c3a78cc88fc3014466f86e10fc22334400874f1ac123366ab8d5b0f8a3572400c00919be4ae469d8d3f0f8a35023f0c6d7218512e636b84db19be318463387fb0ff23d847e984b90aca31dc63a92b918a2465c638438989b600140288cdf0712009c6368c6118d623947f28c7d0e9e31d21c4c07d000a01ec36b84db00a2186c30a860f0c3206ec04187f9020a3f4c25d85c30fc2323c646905520da3e541c0817f194e020c3fc8105071232640cf8c908fc3136c36b800500a2020c3fc8fd3020a3f8466f90990aca35c436b84db1fc2159466f90bf18aa1d3c68245a98d5612620f8c00500a2002466f8d1b18f2326c01389f901061fe408281f1198e01d468482438dca23320f8ccdf1a36326c63c8005001227e49688d6700a2009c04187f91fa61b844ff8d6a81eb054c002805119be105420781bb1fea287440080830ff61fe47c88fd30b52121412182d7060a091403a823d01ea346c6798c791936331c0f891d1054a029c3f08679174e055425d40f5890a00140288a1d01061fe44088fd30dae12ec8d78c8b18d232e405380f502aa056c4f987dc8b53351c68a8a1f103633ba121c0050b52014450e8cdf02a6200404187f91fa6090c36b8fe117c246bc6954be199be1d3c8d78bef1c61090e002807d04fa090c03a8051143a337c0a9880101061fe47e987fb1f22005c68d8cf318f2326c663885523a24b443708d370d6e359c6b5910b1ad12006002800918b2200426d89f99aa613646aa48019a8e31cc27184e11a861d3c6a745a9943a3fd40a980050012337c0dd88011b9234a44fc8d53143e32542d48be09aa7136c26a8d5f257234da4fcc153143a372430d8615000a0144307861901061fe47e98aaf13f234ac87449f9943a34a47fa800500a206ec4fc91cb054a16a464d4d2b9916426467b4d2998b234546478d1b1a3e1b4c2b48fe0967b1d3c66f4a238f561792400d0430009054e002807d19be01e4039815304fa2004507cb3d141d200603e800500f2054c13e840f00e6105418280510012337c3a78c81100234246748cff18d6288c6804c8189d24b12400c00500a2200468f8d6719ee31f469d8a2389c2472a400ca1d1fea00140288cb310a2412c0418c8105d22f84691880109c2288a691cd1b09c2344a659c6df20aa08d40d2c2e9191d054e002807300f201dc028807d19be3f4414081530e9e32cc0d28d1f1a2633fc6478d1b18da13848bb41a5834a348c64f8c9b191a440c6494d2398ce1fe4825810511da348446791871acd34866848d0d21763402659c4e91bf9069666f84cf1bfa31446408cb309c2315c6808cbf034a233c656885120962d12659cc8118a231e46638d09180232ca640cc9b09c2324a0a9c07d000a01e47e88281081e01cc20a830500ee01446908c8102a6326c2718c9682a701f469184e31442330c63a8d051aa6009c05382e10b5a054c65887f91689348e63c8cc71a1230040138cb3814e054c6af87f9034a2d146594c8180e601dc03c8051190231e46638c9b1a1230046954c8180a201e403b80731a5206ec691914715362b6456e84c115be32046468c87193e31840a6802718fd320663385670ff232046864d29992e330c63a8d0518ce009c05382e11a51348e00b8cdf0e1a1b1c00c86f10d4601cc03b807900a2348c6468c8718c21b6401380830ff2412c08288ed11fa1bf46518ca18d521e046504d2380f2319c3fc8105217e3332633d1a518cd3486002807300f201dc67f8c8f1a3631b465e8d17004e138c8bc91a51a3e1fe408288fd1a421f146914fd1800a01cc7e88d1b1fd6410e6e48a0e9fd731b40028073191e01e467f805119be3fac8bb8dc91a3d3fae26784e11bfa344a7e8c005081e01cc20a8079060a37248a38aae9bfb152c7c94dc9967a337a6b9cd0505c2325a6b8cd1f1adb1d3c68b4d59808a35626b2c7ab077d358e0ca80989ab31b1c16482249a9b153c8024d49837206fc6a48004819706f40df80ca9a93401469ac72f01b50b0616092569a5f1b2c8cf48438d6e0d5c4214d2b804e46940538d2982a61fe2693c26d22e508c6170818d070e0a8c7f782308ffb20343fe4d1d958603145744cfd882a10240dc81bf01ba038402282cc99eb00ec04e4cc5837a06fc0fd80790045330635c80391fd63f3a340c6df2351054e0f98811020a)))) (q (q (q (ReplayFast.packedGroup 6 0x13e43708c848cfb052c65b4581813602740d3827a871301fc627873b0cfa337c37083890fc20014180858119aa335c3f685651ea632223f6c1bd037e294452980228b0316046a184d31a651f861c486e10e7619f466f84150812103c20981bb00d6019c18287e11002340c6a18c95217e0b8442687ed10ce160418a86c50b560c0414c8a1f0b5a0894114826b06f120060338c890cfa1cec1c487e1081e01ac20a8067060a01a402881bb0fda121466f84d309ae34cc6828cc3060207cc85f85ad18ea212c8778cb08fdb3c8456c47e180ce345468b8c8f09ae159458443898dc219f41c48cdf082a103c04a8d4d000a01ac03383050fda1f8466747ed80ce32223f0c06b009633341708ad88e770e2466e46e1801200ec002467d80fe313c66f850b0cfa337c002808f00ce283a33fcd731a2d19f601d81528cf701fc62745b1882a10245608aaf04de0b2a25ec0390d723f3a25ccd1500ca347c0dd806700d2323c6598cbd0ad20ba44288bc517e622a404584bd029a2d4a1c4d07f19bd0c5e12b8d58861b00647fe41f18dba1b94686407f99be41fc03f41578ac6313207bc6b902ad03d635c916280ff01f466f84150372103c07a80f7099e0c046918cdd09b613845108c571a621f8400480250086011433e8cad19da34ec7c0830b0d5a324c02982e5140a07c403f8c7f0ff61fe46808f91103a1be44898f6b041a1fb42e18381023a057465f41f1830e062433f40f781ee33720d2c5651fc1038e7b0881901c503de07a807d19be06e40df80f7091a0c340d28025005a00ac0148cc50cf607c407188010dc1069618680f701ea337c0d2838909720c5c66f848d198a011c3a78d32897303d407b81a5091a12e46628047008601142d844b981ea03dc18681a50712337c0de81bf0e763e6c4008e311aae345c68286ad09711cee6808f5300ae1cec04148018d8a466239dcd13228e1cea1c4ccdf0cf6002480241a5861a03dc07a8cdf07120694004805100e6353468b88011a0906961c4830d19be069418bc74f1a0a015c18b8b3d1ea6200664b92bb119d0c5e6b68cde834b0e243558493061a03dc07a807d082a103c183831719fe345c68f87e1008a09f468c84f11f0206945f847e19a9a337a18bcf53228e0c5c02980830e771fe4825810511da425c6904317991a0c5c25cc05712050e2607b86ab061a0e2486b87fa87131aac86c86f900f2020c02983891eca42ec18b438980a6327464b43178c3618543078619231d0c3607b80f509720c340048047008601141c48ccf0e763d942d886ab21b242ec8618cf7196a1b540ab8d771a5a0ea480882d70fc2226c450886710060bcc18b8087041a117c0c38f8c8fc342ec8838d751eda3d522d8c1bb19da32b43568d3b0da61bf447488ed1f22412c7e18087168a34940c385b1197d1cee02380450086123466f87e119da32b464986ad00a6020c3fd904b1f2223b410686fd06ae1b543698d3d1a7e1cec69d47e1808a123466f81b910023f1c29680e1053220443fd904b1f2223b440d90bb21861b5488387e09023020c0298c88900306ec4508f61100623a404180872186014c02a81870daa321c65183b320811f8667b8cfb19f21cee38687810d863fca1c4c30d001212e407b83890106021c02b8055030e32ec9618d06871303d41868045008e003c25c80f7209623b41c4873b00ae32ba39dd04b11da1fec7b0848d19be3404690870d0de2441c8618d0f0daa1b0c68887810d450e266768ce90d561b6437e430d897203dc24680f519be06f40df8cc50fc214b42a9873b1002020c3fd87f91ec204141868fc719da34040fc88cf004601cc1c44801837a06fc0288057004607e4674473b81ea12e43f080f7091a331439d8cdf0aa614b43fd904b1ec223b47e391c71a011f8680280f48e77020c02b8ccc897303dc24680f500fa337c0dc81bf004a00b40158029198a07c42a9830101c613ac1648cf083e333b465686c71ab20b24114836d050103de07a807d19be03dc0f88025005a00ac01484b90aee1cec2a98cd28e7706e40df80e3059233b465583010b5a146225cccdf037206fc33d80e3059238c467692b919e107c666f81b9037e12e439d80dd1a9a036c3f08299059222840f88e308fc314b42d4867a8e7712e439d87fb25ad1cee7b08f910e76465c669473b8aee01f466f861b037218543078619037e154c18080e30a3216ac14c82c9103643a467c80590dae1aa48e080828973002402380450fc212e4296873b1ec216a452747e1808a002414c873b1f22206c665473ba16a06fc0dd805900ae014c6818efd192912e60dc80e0861b14b42a785531a2e3f1c68941f185e6206a0a9c1b9037e34d406e40f781ea03dc0fd8153061a12e46a586d303e242ec35590d883e3337c0de81bf1a62122c023802303e201448d644b999be06e40df80590dae3f8404187fb20963d847c888ed0e761f848cb8d3b0972154c40d829901c51f8602391971a751cee66f856321761cec0238045149d1cee33d90048dc30b24718467b8a9e154c699430d83f6337c0de81b9037e00040128003005a00ac01484b903e244941c480710046122c5278cad05920c340718d3d0a9e1aa48688d3283e3186c0dc86150c1e18640df90e903e234c225cc1b9037e34ec0f88cf6871306e40df8c9303e2322a0a9c0f701ea) (ReplayFast.packedGroup 6 0x1f0a7e3c1e900de3c5a72cce3d1bde0ba472c4fab8076026a647c633191d3e5637b807104953e363fa867e9f0300340c04f7780d641da7b9c175245931d63968c749edb034c1654cfb88b21d143a48cfa9ecb052c1cb4cb38c6632ca7aac6250a6a1f027a9c43f0792119267fcf2b1e3a046467f4d158c9e117468a4f2988421efa790c7ab0fa53bf620b864f1a553b8e0738eec9b931c948bf4d7782760dea6bac211064a0b3a6b9c21706f51d2622d8749060e1bdc65a4d718e7a32e26b6c13706e935ae02385b89ad3067c0f4460b8c16185c2af4d6782760cec6a84d61863a0a2c22d87450cf633ec37b8f4e9abf1d140724d5d8f823d3433f4d5b8e5e401a6abc28f082d0b560b282d49aab019c04e4d0381b2340a6a9c78918a131563c48c549aa3057c08b4d4f842209ea6a6c5eb0b2240e26a5c1bd06763cb26a1c629085a350c0e24d0f81f6343a6a4c21d026e0dea09ec13d250d351e05a855c872b0c1c43a83949a8b21ec4904d439e9a3c726a0c0e721e934fe69b92589a7b08748034d3b8f121efa69bcf17015a331a69ac2d30ece0b2a699c4350e5a087c1694d318c9e2382696c4411df20a1c935888a9a573c5c0598cc69a530ab471d4d25825604f40114c858e0e3212691c6431f7123ae47586fc9a433cf42334d1f88860f5463187e0995f1c1c18f8cae9a37127c2ad4d19886e40725e4c44108862f2268bc527198d345647180712219344e0a8819099f31044203841519f13446208840706ed343e07c8022822b07a408a81809a1b0cf43c34d098abe13f42ae4d07886a3cb47a3833d0d453246318849f192216da430cfb708922182682cf0d03bd340e31a81d48ab302d405685589a0302ec0ea4cff8f120df2658c7a9196108f611e80fb061133ee1838cf106150a5e2928527052d33be2348cef03a533e67a39121082d33de022914e99e701148154cf180e241da677c04301bd33b6108827c861b0c34351801f020133ae22d8f7299d30cf420b44a5894a33863ca86ce99bf1a2c34387ac911322241be4cdd91e62102666c4171e8e0a3c3514cc998c63ee2663c1e91e2e01bc0804cc58f1205046494cc39e1e11821afc43506be45ba65fc01b030132f603390f49977127c2ab4cb981660a5a65bc49f0bea16f265ac64f08ba1f4a659c14103a932c63d286a2940b18cc5024caf8476025c1404cad851e45fa655c43f1e7d329e3fb846499473c7408c87890b79327e3a28c9e994317d493a4c9f8e0e0c7c3ba4c9d8886077a3a3c74722fd326e22a8416856721641594c99864a08442028374992f011489c4bf1886e2fc264ac15b0c820772649c43504220c94202837c9923185c2ab4c8f886a050406c81d4991b04ec2de4c8b863e1cfc3b94c898e660bb2643c33918a1222620882d286cb0d94169485b9112216a642c325012e31f6108828298eb10d418e821f05160b3239fc73f0e861a8a639c035237922f626888bc85e3094c1784a51949e29420a9c4d702a508c602b823098e31b648664c6d83724a4a635c42125310a6e211829a98d3135c8684c678dae45a21b4c25706d1158626e856098c3015c7f841f18d6e07c262fc45724b931762c88ee298b315ec91f4c578c824a9a5a2c0291689315621b920e98a710948fb4c51886a4832627c03121cd0b1602382c4900b0174834433783ee0cda0dbc1b710091f960fb87e4851307d41444a278852289a33fc42d0cfd313601c9184980301948e94bf3806e441a5f8c63323d50b1e02282c6844709941114bef80ee46825f4c48d206d2f862278fba9703108479446c78ad21b7417290aa83d706ec0f541d1886607421cdc6c707352d4e2468cc4967b013489d491380f2244a529c04d2059294632780e520d6238437787ac949f113c94442afa4960aba513c6272549288631390c72549287e32485f30ce128763118a0f884a195c45d9290940b11a40e980ad1ee927fe09f81d493f310b431488291e2207149048f1c93e708ec81141c38aae156c30b80bb0b7e04640e141838c8e060a472c62d0b0a19b2467c8cf0d460cf479648cf847e1d0c7a748cd8fae3eaa40cc6391023188c32b480187aa0fd23f6c43703a1001e053802f000d1f86320814d03b91cee32487db0ce51ce622991d88dc3059c22a83b4880b10442028211059919fe31481c68cf7116c3a287cc87ff190c3e787cb087a1ccc7c281de87070ffc21f846107060baa30cc03f04ce0b021cdc045059208a21ccc39b07f60e622d8c70b0e71141e02b909689733d847f143898a0e42b2182c069022206540c041f186ae08320a9c06521a1023e86a823480ff01fc0478c4e82930fa413c408f99be1b846a481490712185430c806d00d6023c046806700d217842078415060a06ec5578a69152e2af40a685b1197905261c48d190712054c002840f00d610540338305097207c403686150c3201a42f08cdf037630040a485b1156e022c89f45b199760b8464341498292025433f84d71a8912e603686150c3201a42f081bb155e2b7c54d808b170229b20f8c153000a01b430a8619071201a42f0840f00d61054033830519be1d2c0f891470b6209bc55741f1881e01ac20a8067060a01b468a8cff03e212e22d8c00500da019c207806b082a0c148a385b115b22b7c56e84b1143d054e66f86e102a50e2633d838900da)) (q (ReplayFast.packedGroup 6 0x4b7622187e0a5b720a433f80bb086a0b4420889f89e1727e433f84111e154b663c987869fb3110c7ec52d7a4822b1a8f3d1e715354b5603b84ca9db7004c00480da906720cc32c4da58b7616e43ca80470959366e2718ab6852b0a5438a4d939db6364c6cd8da4a56f4adc2df52cd8c2e18342dd52cb8cb63ebc1fa52c983f24b2269ec435059a34f416844a18a2a122c25086a2a21302cc20b50b5801a0cec09790b4996710dc6594ff58b2a442264dc1bb1935349669284689ddf27e446a4d49886a08746a48ff506e93b9620f81c69db73b6c77284d51ddd4b260fe82cc9b37134c6cd4edb89b6138476d52c58e2e01fa8a9c59922a53fae0b78fea9bc70a9c1528de2a52f4a5c55b52c3a4822a62960d28715fd3fd621a8ff4a57f108450552bb828e4a0232ec3e70276197295ad2b515314ade7c9837aa56b29fc5138aa4a55f12b400786a2a55b255c955c94706262502954cbb90e422f72953c3392507115c1da5109867644228a9c33b22a5479e56a8c9515bd44861b69282a163448406e505b8f2a0dda2d3c5a723cd3bd665a845d216207a2775c79320b5333621a8ccc9a5b0c4c6964da19dd63bd426d8da0a3e710d48f952a58816100c1be51a188ae1e948d0529f80da00fc04e483390660772940c63d2502077294cccb10fa5446619c9118a52f15fc55c52958822101c1be529382d217bc2f0528795b60c4c565523ba4762ad2941cf9306de16f26a7c3e71a9d2fe6033807117f1410e21090431e512fe61088bf8a4eb0f24635526d9e224902935ca9906262a6a931c63d0886497e32c883303bd49761e58bae90431b7c41052598c7a110c9415257915e196a91dd23b155d49561e58a70a49718e42e4523f879a2bc265fc013197d48ee1898aac85cf11240da82e6a34b289c79e90909ecb49b41ad45fb8bf63d425f6c0750bc10e4e21688291e2219fc5f680bb23490b0e1618f6485cf3c3443a887d03b20b9c1c952398f321ccc3e54c5d8c6631727d0cfa1075920fe042883f1f9d419e31981d2876310cc8f44015802a419a1d7c3af24710b0e83584331fe6117432781e90756443c07281b92472105c17f832305860ec40e650a58016429207ec19b03d1005600d801501f91e0e79b8782a473044c89d522d87ce085c0488278a2771e141a250b3888e44ea6b8d127107904c631a8131216505860b08d70a4473c9c48b520f87c64952681c4391a0527fe319843901a627fa906c64d209d48260a38894a16703540e7423383e642cc11951f788421f028f5c2d90725345e3098d16a23b0a1c21188069ecb10cc88e434d865a0f147b242b190ae201c1a682b0a3b3451c94b839899870f0c66150c3803a005c861465d8bea19728bcc42522f1474e7a4888d07a20fd210ac215059d471e09081451c09470600e801701f946fe3d087b4a37b006c00a81008cef10c433b51ad878a0e5a8d2c717059d30ce3d59050985b46946168c32a34b0f441e38c40a3430d041db4359865a0d628cfc3190476114c7a7519d879e4014629519984260244141519783f207ec13d4f2b8426035c167434f922a209c2128f2b069e3c7289ac6292269463e0a68190a30f1d141835185854221f28c0c40720013c8622b8f20a2ff1c1c24f85f50a3530b61e58c2ca06f115481b49f38e7210444f95073a0e620aa8bccf49111a45de1e8846486ab10b41aa4d71867e27ca3f5c5950b260d1217fc2ff1ae1048e0738738823b047409187eaa2e31f5c6af516f8d82089a8b4c83112423d4268dc5831a3544d689a8f4286ab20a47888f2b06aa3c728b1c4a90d9d456e4469147887e11927a5c42d0c5220a47888f4a992b111c64a4f4b8cfe3d2c3e051419052071289fc04d228144ee0ad8641072e488c0ee44778642113423b51398d7a1e5a89ac91f0fea314a3e1c629085a1f0c33f5125808a456a890c04500860dd2886c0e11b8d3e068818f8101bd442e1bc804906ed441e01e8278a0030c2c18380712001440e009800901bd35b610b8d6c85f3443c22c82f908f53dc625581431ee143c621790e88abf18c42af86170b7d43be2588e8685f30be407250e98642427223ac32108e917ee2fd85cca1cf0a4406780b88f7b0a7c3de46918d2e1a443d650e18bd2164486cc49f1ee14356110837aa1a31bdc3d650cd83fa07ec1834245848a48ec0378308a18f192c3e95069886e32cc0a09068a18703fc94a50b586ea1b2c11250ad847e0c22855c5910bd218c424f85b682eb05d40b88022a14f010c022837a9f3318c47cc50a58012040284bccbd013504f631a84370279424620e8466991308ac644507f906e41ce4118190a0d31b2c8df83748d970dd436583789ee711547b94d738672346264dc339193520ee41d8400845f04dc6b9422d845e08b491c506780de05ea82dc12f06f1181631f8f63118615c430285cca0b31144826c7d724c5410e7938466a0733c9c78e4c4d8a6231322abc6310aad40de326817903d940b619492308f8720c43e14cb99972105a6e4c73d1b91408e21787d708f1407630485b8a023193c79b46e98dce1ba2802cf3d08c93ff6021900882d705ac91d4ff588220d9c1664f6d886a08747b64ff3889e11e27f8c42d1e5536662698d989fd70ce41da4fd187b2345265ec069197933fe2168cfe9abb10b43148d5c9f1b02ec7c647c39242) (ReplayFast.packedGroup 6 0x243c73a84d71cf5243e26884dd1d11226e246848b1d061344749482599ba0e92406c4e11b3115c67a68a268a270f6c7f5448183ea07dc403430d863a45520a7cffb19ae144474f407d92ba01f42f8901e815310bc19c83d713f101f64bc807d0cb6053c054895d091623544148f110cfe31ec05d87170b06156a0a7c30d029e23544148f110cfe14dc63d414f80fa196a054c07d0cb624a4186807d12ba120424588d311aa3d8c46188291e223fc433f8f1d18f600dc50486b51946225c44d85f50bd223cc406878b1326296c08d863914b2053c06480a701520e942b8430d80fa122c73b830d00fa144c350c9790cfe1a6641488d50cb50c3603e851312f23d743b2895d0c5202ec2c189650ee225ac31d865911a62354786830d1f6a2512186cf110c523d444a7896b0d421a64349868d0d3a455418689491f6e443c49c45138a263d7424586630cd2334c79b4513891639da03ec07d12b9144633386611e6d01f603e85110be225e2288c07d0c52144c8ae85108a27144c03e451191aa1442408c42f08f5144e31485110a2623520a7c0bd0e361f743ef814f096a1e742e845138aee122c414867f01763c4463d87170ab62592288c5e922ea195a03ec07d0aee19d43ea807d92f2122c03e88111946235203ec5770916123428886fb0a26124431b863d0c7645d494d85df028e1e6438387ab00fa4a4c4e8407d80fa265c41283cd13e920960c98825121e1eda8bac63b0c72298a8aec42d10523c447aa867ea20b25ac2bd8964994720a47888ca31fe1357629985311ab9407e24584910c56407c2dc90b78f1204646a1501f8916124497c501d8c8e3cda7fdc66b19ce197c3328f369f5302ec6ae4f5d89163a0a2abc6170aad20fe359883e873b0e841ce4f3f80a6138c0414deb80aa37aa6f6c1051fa6441411b4deb805606340424de980ae42247f48a089bcb164480e920a9bbf10cc50246c38d8640a2103c533040d28263588a089bbb3a8474a84d71d0d376e35986108cdf18ac3374dd789a23fec6264dd3915e195a630c6e509b231825a9c04d16a646ea6e8c3271e0d358e2168f3f18f5305e36c8c1680d301a46b14dcf80ae023a6e6c2e30a0d372e02b91749b5f13d494f4dad80be15948674a0980662822182c3810b860c126d5cf5d0ca935ee02c8029031e0212641c02d2235228e45184b698ef1aac2709070982f1bf480f92fa971342dc8384a098a6e126245ac4e12355168e2ec91d4846713e48ae420985c61c2c11941c98b0a1d643aa80e11bd607242c280e10eb235ec2c280e10eaa1d3c3ae87590b0e41ec5c482091bda03842d186a71bbe374c6f480670dae1bf44739127001622d22d1c0670b4631da308c2a71f9d168e7c98041095a44f4504809b0d9218ac13d81a10c2216ea104cb890b0e41ec2c280e10b461d3c3ac8c17041131de6ef84d31bb9305e83d8ddf09a636dc02084ad0d1218ac6418de90cbe28242cd861d002614aa104c58501c2161c2bb8c170d5a31dc36c8c150dfa36b447482a71f22082263bc6ad1ba2373c15386d72266082260bc5850b0e305c6e88dad1b9630547c986ab1bb5305e3538c171b9e36ac60ac05d1829305e6d786a700be374c60ac2e1011d2e262c3907b0b0a03842d1874f0eb231e463b8ddf1b9a1b5c07085770d5a1bf44748f9104120a9c6f64209982a2e2460b82091f9e12f428f8627084a00d48ef853898ef377c2698c771bd131e6035803f04aa027263bcc770082377263bc06b1169282602088b58be6026a2d1c75d0eb2375a0e4d30f0b0a03843aa874f0eba1d642c385770b4631dc63c86d700b201f40708ac916122c1c5468ab70a3e10a413e8f931412189c29c8ddb116a4af44188029039131e62c287590eaa03846f54c7789b637aa2d1c58501c21d543ac85872622377c3788f2f098a004c0048fa90b4631e46f286650ba5168e27085e70c8a376463b84ad0b461b2478a53118b0a03843a787590b0e2b2458387211bd94c3e2c280e10eb2161c8298ddf0b0e16143ac875d0e9e1d540708deb09b646bc55b8ac9160e4c3c12987211b954c3e03e82831f2637b495e802d1bb94c3621981cca6171bac38453098e160ab439150f78c6243dc2df408f8db2023a173c44308360cb423082e711154c1e221863d1f654a662299298a60b0f2c8a3530391762062980c649089e07a235bc02d0d624312107c0350d6e083a41fc2a7107d44961b791249df7369c77884d91df54bfe033809a99ef09a467b52fd8056020a97dc057010533de15f8cf69ff31b947fc4d6f8a6e00cc6b790a8a5f318ac2db52f78c2e18342db52f58c6216da7abd1831eae1272308c6110ce14bce0a5844725013c5631585e71e29222621a821111114bc67f8906f03b9480e19c83db24054bbe4858f28a5db1164327910f03d2057c68752eb88ca3ebc32d47cd88b61f32974d28f151145de20d91769f0b03cc7c252e78c72195a7f9c071140132863198ca0995f0f84657416187c20582117c3e7045d35462198ff28e8f04a46a8429385261d1a50fc62b143d07c601a81f0a52310949484415882a01fc38b840905a102ae03280aaa32b00e48ca42af88460aba510c42914414b962538ff500454b7e20f92dea4eb10fc93a52d58bb24b52971c42b0f7d4b8621481c6a5bf40140e35153824e454a7a6cf4d2481))) (q (q (ReplayFast.packedGroup 6 0x38746bf84e31c3d009e39188490b56009c2d1819f1d123a3c3d98e62804f44fc39185ab167a10d490185eb0be6061c2d68f930a4e14fc2a28613068e3fd47cd802700e6079c55b8a97157a2acc875815b1c39009e6dc8d851c12386c0138109024a1ffc5a247238c263e4c29f866f156e43ac74a468391323fd47cd805100d601b40338e431b723a2c7478e091c3637cc0f986af005e042405380c91012203c3ee88f50d061c8a424c0110b563e4c2928617167a0a6489f86cd03f241d48808d851a1a1a8c37386ed1d1a390c4248e510eda3a4a4fac06d21b527ae024914484a309448dd49e784ce36ba4eec02b00aa02124e5c0432329271e81385b8938301ac13190a0937b313c7f49088936f015c97e49b185d2017404749ab9ef60f6481949a78dae47124d0c3cf01fd16de2c885e70b6d264e22890c6932310442038374917f0a9445f497d9c3236040c48e0692f325e459d83d1167125e61e983d517e9000e96780031fc114d64bc85351bc214c46ec45358a6a14dc77049799dee379c2998ee692e3110c940496b8aee47f24a9c7f71293107c982493d88aa059c1ed917c876318841d84939a22e2352494c6470f95219622b87d08d33392475c82e91bed198e22792128cab495c48f44759d26158c75d444d889a11d2307c2ad054a3b3a248c6b11add012e26b84e31b1d0046008804b12f1123634c9290891710a415481c6876310847d843158c46195207fd2dd1e1e282a074c623083e4c1a00fc62108424c1a00cc4db1b210046310801101d206e431a9011137a192c18a83b1003e006407f8939088625c492c928101e6056c4a48953127a10063a28eec81d300440dc862101d210044f38633202110061d88633084206e479b864b14b64b9c68f88d513263c447918f5114650c561d8801113d6298c221831525cd03a631080e912d50c5621088d511be3c443fb8f291ea24c142328789146e290c1e08d728513116c49440e9802212340dc9011076218ec2bd865911aa3c4428f848b0922108479487c11ea249043c4878b0e3203a44ee81410b7d03a631d865911be1fdc98288d31e1a22bc0da844324c64c1c0ee8fb70c0e03a4087831510ca1f941448400891b18cc008407d9f5e1192008c01100fa0ec424689cb12b6235446f8f110fee18842108f511e524c144d88789136e04ec9018991086a198c4e0448d80fa0ec424689b7091610843109305111a3c444be448d8c961234248860e92fb3d4479489b10f1217ac646495b8c424b9a4a7c57b0cb1183e0b78a2280fb00441d8897d084218841ea860f00fa18ec32b88df0fee282c4a781bb2021183e1d889c70c1e25f41ea8621084218ec32b88d511be256c3fb930508ca26dc22086311356270417e857b1f6a269a4adcf1100223d444d8494f8022268234ed1f511a90ec61d8869d12b5195632a88bb25211a764b5863b127a1884194908d07c6253c346d1ff1ea10ec61d8895b0fae0d1c346869d0f2e1e4475f49bd837218d479b49918916124431885be92670eac05143b18762256c4a784510fae10bc4a9892f87ae11e21d8c011076244144998621037218d480892f312710ec688283b1132228c489589bc87631f5c497894f07ca0ec24e8c451082d26fe219909c932f11540b3917c92cb09bc384495d8ece1d4407243fb87a21e442108f51242e24841fd8ca6928b1e5c3c88e5a90c30a1c079886092531d14185490f9e4e282a3e3c42f0f8d240622e9288913b398c6c084db1cd1226e19683c70f4242ca449c4211e7520ce3269292904b101462847c786720f5c1bc47b188423d4a350c57b1f691a4e3ae80e487630ec449946719e1e4c12334c101221d199e2c390208cc749044d346618fb2496a30ac6490c5e19c2308c2a50f85144615384bc891f192c30e414f8c7a111c419407d8022271a025c62b0022012c80e81b9137e161c30a9030809712340254011891a01f4008804b8096123c66d8cd509a2053a247c5110096123c24886630c221984333861c8c23123448086111bb9198e24784910cc619a430e45119136053c754404b89163a0c66985111cf1004603e84cf091a122c4128611009639d473d84db1b0639e44bc865b11aa3c4478e8011034e1ecc73040118032004404d404b904a012c05d86a0809701f402584d3104a18442678e971d4213546c486931cd23ac400c80111b7e00cc3d890951f9a026c7058e1f030e04243e388d50cb625e23e3c355113a3c4478e86b509391ec629b87651d551a4e00c80110d25012e03e88250c22133c246801900223a242708d851d0e012c7318693834e026a025c07d091a20943088e891d263a1c245804b091e1a4c2d387b10f8e3a42349c07d091a20943088e890f663a3a308c48d0c223a143b58e928c23243c26784d511263a7c6c6868d0d261dbc72f87090ec209bc13187551d6e38ec7258ebb0d621842449c90f09aa133c349868d0e121d4c3b5876d0ebe3a6c6c38e531d3209bc13186b11c623914308c03900ca224c308490f89163a0c3b58e76904b01f426786930d1a243c412870892031344743482580fa243c44d848d09161db43a9875f1202137c6ae84d11d1636147288e8d0d6209bc7168039054e20943084901921e12342458e751c9e39fc73e84d90ac61b743858d8304c6390403282e312024152487c48d0916) (ReplayFast.packedGroup 6 0x357444688291a5219fa492c6950d3e47ec3d6906a83df110c21f844113ae47ec50b417d886a3822083c92b1262041c1ea845d0d2a1a7c3ea906b0f5a41741d58e72820f191c3ea8a0d02fa0f540be8629083e06cc34a81fb03de005c34f81ff03f2007489a8e13124a249c4eb84411aca119496f8d630f121e2c445888d10523fc408c802f02360df4706840313a61f3c15082ad017a3dbc08387ad10fa3b246fd87e707020cda492c41f01fe282c514888b1e1a3edc52f417d8042005c0be841f03de24944cd897f0886190470a8e131416318c1a3888b111a05540ac8f0d1052313a70ac3c1079637cc4c54e138c52107c70989210f7e0d4c4c3844301fe467451c4e13883e1fdc4188a0b1fe225fc09089da9c1b07fc0fc909a9a3f1e244468d1f06f5382e86192aa9c1307fc0fc8e0786ee42dc1ba4d0f9ac60aa496f49cd83fe07e44e64a118faa41aa4d9c64713652836323927a939b04ec1ba49c38c42243e21083d1121e3d424d9c7d511c926ae3108da707233d6c973436b9386397c70383e707b20f040fd800f03fa005c71e8e05199e0dac84189cd13661f244d18e5d13560e4470b49cd87ea343c44649c39c0e0f641e081ff03f204641be84191c1238a41fa888d10523c444e186290cfe31ec1568a07142210fc7d8863b1419270e4e689b30c4210fc4e1863b1f6138263ea8e5e9c0f397c0fc837b1c0e16b472a4e07a32e1dac3af81f91c52393472d8e571c9e394c35980390a623d5a6d8ce091b6237026d9c1f91c9a38ac15391971ce61d7c7354db19c0e36c41538db29b4f18847944d65a07211924d1c1bb134528ae6d38e270312384a50aca11062628aa4d4c8d511be20a43fb8465088226a450a4ccb88aa07ec0ff81791ac9277e7889264935b110c21f89de871b11944468f11071a26b493289cc871b11944468f11105207ec0fc81b30c52358c33f8f4309160a841568a2d100e3b0c1c68e24997718f4501c6210cad27b608c8f149353261494889a8934b188482149a388ba3d1a4c1c5db0bed1b8e232921b0f6d11c61438fdc800b114400243538f22276a0a4c58319750016347869f06a605248468005085e10cc23889830f2e268c38b800f002e1b8c3bc809b0a02142c2de46e38d2a1a3c13b87090dc6143c2de4983829242340028433085e268c347869f034e1e5c2de8005211a11c41f4814906a6005c89e83e90d2a1b8c38b8778800b00141a981fd03fe105c0fc867d99960a9c6674005a11a07f400b802103fe00141f28f07085e260c50384170376274c0bd867c800b42340a481fd03fe26940028416934b1a3c34f84330f2e38644d189ed07d2269470649a3801e00840d0814482930d4c3eb9015014610cc21781491c161a3c34f81f90f2e27b476982a71d990526347800f00421a7c0fc81491e121e5c4d18e191cbe0a9c71d49a383f23b4c7668e15054e26921a9c07f06a63d1a308c4dd22610d4e219842f0d1e1a7c0fc8353134627c44f687970f2218421a9c433085e280c007801d06a6465a501c433085e003c01084711e12280c4a646119cb6184471b4a038d1e1a7c3cb81f91c2105260fd81f902910d4e06d80a30ebe1a7c0fc8dc11cd638d4704913914060d4c7594005801e005c00e81b901b6001273fc1fd03fe10c496492c5082d39f63c8894c9cf70e4c8ad4e77887e110450b4e4b8d2a005c7ce4e4588b6430a720c425233919a600b801d0cd138b66b983f49c3f115c7a34e198f22280a4c3c791130d2696501898302422692705c79113e138267038e35054a395a703c2ad055238a26f9c1fb03fe4a0a6f3c32d2359084e048821304f137863a287d29bbf28cc8874ddd954e15ec5524dd98616433451940138026002406e4dafa0e63fc26cdc15b078e1e842238f1e98c7318c0ee4d9982763c526c8c441062646926c7c4591f75335e66b88269b1b05349404d898e4235726c3cf0f1f6d36161ea8a0a922f0c4c48b4d83a1060fba6b7c4330c5e475c6b7846891333c5c7e388989b031e9c3d185429ae73ebc32b4d6fa60232345f04d5d884248a42334d258c8e1f6422887ce9a3f0464687c8291fe134367868efe9a0f106c314919c99f341fc0ee4cdd87aa108407f4cdb90523c447f88f310f7d335e7868fb699ab3e147db4cd38f220f449774ccd8c5e496a046c093011a008a658c02d09be015c9594ca385520322646c0ad008600424eec37b167a157a40fc18913b91f960398f8a82bb42fc7f782a2821b04341c287e5103e0572645c55b14a638c2627c1df000f3fc4003867e84931bcc17b839d04912fd688c87ac8e1f1c3c058852a8023004478c4b3b8022377a59cc0112531298e00892ec94b700449574a5980224b92521c0111a4928de0088ccc82eb00440ba42d580220b52519c0111a1d28c60088d069447004467c4a05802232c2467c011246d22660088a049093004446747ff802248d239fc0110e7d1c8e0088c8a82ef00440bb4139802204e2351c01125391a0e0088f748a8b00447ff454380221a8a011c0110045130e26f8c4c83cf015c8e689b6804f3e4c29385430a8a14b459e8299227e1c8c2d585ad0d061c8c7c9853f1092009c0f38e851b0a366c74441e7802216ac7c985250a4e14fc3098617227e1b340fc8be90b4634347fa86a31f36130c03981e714d22adc54b8abd029a)) (q (ReplayFast.packedGroup 6 0xb840cd8ddb1d6a090c757874b0ec23ae474e84df147d090e36c84e10a0e0414661419b80ae20f442281052096415485f91a31d723abc26f87551d3902ae03280ab0336090c6c584d909aa3a7474091931b8a0a943aa8305898e3ae2121c19b099e02ac372806504863a0401c84d11d3a3a9c81f8e71060a212c7c884d6860b08d4402915f05ae37dc710806721a63f32121c0ab0336133c0208ea71f9a40fc2d585ad1c4239c475e8e0f006a082e084818b1085066e05580650486362c6278e9d03363a0404a91931d6a3714105883d020a415413bc7551d71066e05582431b16313c74e850d14860c14738827703360282121c0ab00ca32b474e82431b8a00c43598a3f1d6a332e3a58eb8995b00ac05588ab1d7226dc3fd8f911865090e01580ab048620f426bcddb077b1d8475a42438dca01940828235100a0b5c6fb80ad0206449c037905e8157019475786ad09ae090c6c580310155090e75784d70dca313c74e83bd0485135e75786e50622080411584cf09b6135c2698d8b1d3a3a047538243008216048d98067107a37dc082880484873abc18882010456371405584cf09b6134c6c58e811d4e00ec2a685810026440c31984390b5a11a2055cdc50d5a1b940328ce3195a362c0158cc3020a090c2838df705ae02b4080806f1c4237b4055808499871ab48304cad8d5a1b948308ca7820a459c85f8df6989f1b947f28df7189e3abc3568c67077a239c8b38dc4989f22ac61aceb90ea63b02619cddb17131d2c75a4305860a383c07a8845113e3f8a182c6e500ca12e442588a5046e0c147fc4a5f9486296e7e68ea69487290c81f8ea6948738841158e7107760e1c5794a3f936e3fbc3bd47378f6639c224ac5310da6137435584950ac61c2c44b88f70e6d28f63b88ec09477140c2878e811b1614c4358802d00b24aca2a8c1b90c9616442a88c5c94730c747a2490b8c421e444858f50946b12b42a4c5490a7e3f9a516c02d171128a600680090301288e9819290942f107c7d8416f8c9605ba307c60f1ba9052631881488cfb19f403f49a18836268224ec03709390e9635383a4901b13744064a0780ae42220b7c16f186501a601e806893e3116c6f049c18a1e27024f6c4d71b59276e35e9028841f0d5c107470f881a288a2a3c5470e1d1ca63948cac909313d483d42b188460ac2116c1f3045904567e3811487ef31d442441c38c62070a1c1c3f70705274e65f8f8093a304dc6a449b3886e290a4b0c3cd1a2500c601891d0929b0cf477549418c9e3bd21a6c447069923961f38d6c88df192c6c087ce869304d468142dd9a6e49f203ec07d0cad0b663af846f232d09e64a0827908620c44964871700fe07f40ff89d084f325040fe81f9062209e496482cf1e0a10e416580bb136624c213cc8e51282255c16c8403087a1c5c39781fb001e005c0fc831112c224ec21086250f82276c49087f708ca0f0413c809b07a227344a642d9928e274c21c84411262107c0d9871703f607e463d8d63122a247c1e087f502fa3fc4165834906a221f416c82dd1d8e1d3476249db862224ec21086250e0e1f048cb89210782329a4e9c3110e2e01fc7a349b38c5245a433f49ad87ce27324d4c15b1c45262e0188c351f9d261e4dc8a2f001e00848e3898e91fb018482a8eb911fa3ab24bfce7f000924ae2218cc319292396188835383f607f41a9469b947a111450c45b7883e189c0e242cb859628ba1a9c45b230d0b2e0838a3b1262188c20f8353124e28b421f897f05963ec21a9c931020e28ec2db88e506a6261c1f089f086a723944988107147616dc1a9869b083e117c0fc818707e6332c4d18a390876206446a89a906320e4a472c931020e28ec2db83530d36115422f81fb03fe07e41da81791472268c40c843b11aa237c1c987f706220fd234dc1fb03fe0f041ea86e1130d0d4e4988107147616dc311835308861a6c1e092bb1be51a6e0838a3b126216dc1a984430c46107c4bf90348b6f188c20f8da7123e248445787f725ce4c1451c8a2d199632ec4ed42cb8c7628d2083c1070bce0b2c08389310b6e239449581fb03fe262c704869b03f226b45038571136628fa4d6c41f087e451c68f8d64931726b41ea83cb131526b60fd81ff1c121a6e201869a92570b2c083868f001e008434f892a91cb0b2c083868f001e008434f88e512571e5c0a28f1491cb16dc0be89308d371eac1db45b79262041c34d843d0b6e19143ea87ce8d370f0420f84651aca22343c4882913da3fc2337c78913d916de165810708be1eac4d987d507da19bc34d86950d1e1a7c31585b7135a48f2337c64511ca1a6c34a868f0d3e0dc43158591247a26b42dc42cb820e24c416583c10cde0f6c4958d990f12266a4d6c58714b5266e20f8d64925710f494489ac8cdf1a3c34f87970bda191431585b71e2a065c9058e4b0cdd0b2e165892b020d25fe3148311083e07e42328d651ac64b7c44682a907263862495c1ff0faa317c739892787a20f2c51642cb924e07ec08389cd08063fac94489ad126207e41654927820e27342019289086a24961888e0a859718a420f84671a3e410a0f7c2d30ed20b2a083c1071262249c3ea8925141a07bc0fc892b12ce251c7db89349257107c41a8f0d0726222c1888466924f28344a38931020e28343ea894103de18a40fc83131df2) (q (ReplayFast.packedGroup 6 0x383c01a8ddb108a412c0558e49168a46bc7108e9117de3a9a0a9c0031c7202ac724802b1d5e383c01a80c705ca3ae437982d70d5a0c4436283011b8a029c8d982a513162114296904b095a0024020824b1efe362c1418b45074e3882063c0c71d6a0c0445f8dc4818f376c1538880812b414c748400381ce00ac7578e0f0d9a000c000802f005237146c580951c920b8485f88511152031c74889ed1d3a140446e40958d9a0134672825500d62d4c6ac91431d223ad43798eb90ad21b1c63c88ff099e22a486740038d9a01340158eaf19ca000c6c5809504aa01ac5a991431d221bcc02f8eb90ad231e426790cf25a2229c6e288fb1ab21b1c75a40958006362c36680e700563abc72482e1217e212c428880b1152031c74889ed1d3a140404a8f9311ba3ad42968dc5014e328a063c31113ea13bc3788309018e054c75384ef0b45054e7388e4900563abc7078e210776062c1c387b3169a3af42d581ac818f09ac94f40038d9a01340158eaf1c1e3394063818f031239c47108ea70006392485f885120963cfc97d8e9d099e136c51a8e910baa4752001c3a704a63d7c03a824720ee3a4416b86d10de6136c00185691d71031e06381531d2205762758ea682a7031c26782a30ff23f4c95e916d13da13b2063c2a30ff23f4c0ae8e491f26414c74892bd13da3ad42a58e9c8057383c0158df702a639740638e910712362c01491891c9202ac71c804d1f2e01dc7108189021208c45a28e710ff609b440b90cb22dd031e0a98e5d005637dc70780c71d3a464c27f8dc5005e079c72481a51f26066c71c41a5a3263714053852d0a96069475a41e7a326371405384ff015638e46fe8f931d6a14b40d2cca3101223dc3aa86c71d71031e0a98e5d0d7e069437381e7018e0a7c72480ab12ca38e214fc6bf0581031e707802b1bee15940f381a50dce362c01484d9018e392475382c51ce20a7c6bd805114ea1fec33c81a91f220af2162c26122f50af667280751f4a464473891611c7106960f3802b02a637dc2b281a50d7e0af4160c26312190af66fb85651b16136458441a59bee397475c82e506122b72032d16d1d71014626c81a48057383c032806f00ce01cc0388e211b163a44724802b1c720144134ce5d02a71db47604051805204240c4805100123a9c0a98e7104da45ec8b786e7068e3ae4092884f20a9054e0148c61057a3a72032ce0f19ca054c71c9191009a392475385031f2616941348e5d00ca09bc1368d8b1ce200a414f8c7f18690af614f8c7f04ed01960a98e39009a3a9c2818f930b4a09a472e8ce5232239247cb8e9100ca453c14c83050dce45ea134c269058233dc8a782bd0ede28e46a3810083373a9c15280352116362c02c8d3904c239c414f89ee82a7054c7248ea72116362c69c82611ce20a7c2d58e0f1ce20d446c582011d7a0dec6398a6f00b206a47d18e9082a702ac72e8153032b1dbc74e402b815639740ca8d8b005601bc7108ea70b5a16ac7078ebd031204244214153815639740a98eaf032a362c0cd82731ce20b1426784d91d223a9c48891c30b5a17642e18eb91c1e208471042c582a63abc0558e5d032a362c0cd82731ce20a7c0158057010a1fec7c891831d7a0b142da8e0e858b054c75780ab1cba066c1398e71032a362c0158057053e02143fd8f9106a2083435982ab8ec63ad214fc18f1d4e16b4707419b82a63abc0cd81e78a063a9a0cdc1531d5e02ac72e81951b162adc35f84d91d2245cc753419580ce09d48964153815639740cd8dc5008e054c6c58067032a133c04e8ea704e216ac25e8e70832b019c0558e5d008e1b6435686fd11d2239c7c8810522ce3a44277809d013609c47388fc322be06520a9c19b1b8a02ac72e80ad058a3ad435680e719c600ac2718c711b9e23a447382d71f22041440d820d05560a7c8e481531d2201cc80c419b81ce02ac671819b1b16015c2718c0d03cd066e0cd8e9100ca1ab46348eb9015639743ad8ec08b033a9c2a7c5ab097b1ecc75e419b8082019c277809b03363a9a0cace0f032a38820cdc4ef0bd61f92055c4bd1d02066c6c580ab1d220e2402084ef00da0c44100822b0b023a9a25ec4bd0a9e3a7225ec4bd1bee066c6c580ab1d22201475c91c3099e13ec1038eaf22923712402c4bd1bee066c6c580ab1d221b7c40282071b8a00ec8948eaf09f6297a402c0ab1d22066c6c5806d099e13744238eae8a9f12f46fb80390336362c0558e9109e62124757854f103620f408288fd046738841198ea68a9f0a6415382a51d6a37142a79046897b066c6c5803901563a4403684bd1d3a15848498eae897b066c6c588051b8a017424980ab1d2201b427a88491f563ae482a884b1f22376c25e8eb50532153c0708c5d21d9201602e86b90336362c0558e91054a2154053883d1316041429990551d3a090e4248eb8833702ac748802b04863a044028eaf147e137c74e84f3033637da51fc8051d5e090c74086b9005602ac748819b1bee13cc74e8a3f19623ae42988b88900b090c74086b90056138460b44ed9d6a3ae4263c74f1d39090e015805701563a441218eaf0d5a1b642639055217e3ae46fb91c3099e305a263c02b109604147c88cc32366376c2678dc506023ad2121cea701563a4427686eb005616b496a8e0f1c422d140c487fb18fe3e446198eb88337) (ReplayFast.packedGroup 6 0x1368798eb8807b00f46c589c11d4d00f60268e9d00063a0401684df007a388402a80991c72462c8db8e711d7a063435a80810ff63d8424c85310a663ad418b8dc48133013474e803d1c4201540018e8109be00b40638082807b00f42e186ed00ea02647b78e908133339403a89eb1c72000c740804d1d3a137c01680590106019625c87fa80c71fec7c88062807b013401e406380063a043b787611cba144475a404d8ed63b0201ec0031d0200f47f98a01189601ac7488d8b09aa018a01ec04d00ca362c035803d0342026204ac5631179019674e80031d0201348c58e390d7200e47d28e210dda339402a84df00ca37dc17a8cf105f639741ce8031010633046e287fb053202b402181cb01c501960018e811d3a137c7d28e2100aa019472e8cc1054e3ad455d8567199501960018e8109be0bdc75c8567055614c488a8c4c809b000c740804d1b16019404a8e9d09be2ada04ac19b1bee01940268d8b012a000c74084d5005a468c3fc8fd3213209da0cdc065009a362c0018e8119ca01c417a891913d6397475c8e3902a63a7427987611d223ad426a80590dba14447ea84ba82a7246475c80031d0200b426f8157012901960328e9109ee3a9a063c7fb1ec2130c052ceb50ebe3b02032c04d1b16016426780031d023394032807105ea24644f58e5d1d7238e436e86b9097600c44528dc51ec23e444e54065809a133c03185091d4d018e6fb8d8b00b2000c740802d1d3a15944518082809b01a40358a0105ae1bb47bb845319ca454471c803d03f6000c7408e2107720cfc01180a5009a133c28684fb1d3a3a4403180651bee0bd40568e5d010f081c6e240658aca204c25b404d807a38ba01ac27504de39740558e38805726dc71c40299c4232346fb4003800616b475340278b463882001cea7000639c4015854f1d5d000e0018e5d00563abc01386d7018e3a42013cea7000639740158eaf1c1e33940138e4904b2021c6c58035005238e402686cd0446094417882251d2201c403a82b709b637dc710824903120192043c0410a0a069c8b540359d4e054c0018e5d004e392412c8ea700563abc70781f1107a207401a8087034a362a043c4cf04b2136c74890c90b82244c6858e20806b383c0f888452096009c72480031cba066c6c5881f010e3b04710818708e64302013c0271c7200ac75780350d5a383c1238ebd226607c20cdcea70006066c72e4035804e38e475380031cba00d46c58271034900d6267802b1d5e08ac753805709b6138c7488e9d006a002c0048c6f03c620f4082823505ae040434c41e39d4e383c0f881538b563af201acea719ca320475a803505320ab46e288dd0a9a1a1c88185410b4a174c265403599023ad40158eaf1c1e00d411580031cba206c41e8841020a23cc11a875d1d721a641d2829f0a5a1a1c25640279d4e000c72e802b1d5e383c672804d0d9a099464b82251b8a0a640178153099e3e4c2d2852d034a362c26d8e91004e174c3f28df70b46029c7108b450ffa03220d2c4cf034e02820a9c0031cba01343668265044a3394113835f08da34bc75e8ea700563abc70781531b16066e282906482a71aa40a988ef010d054e0c3818907e20e8c71040c78db21b4c7248eb900f20964491409da0a63922001c0c71c72054c7538505000637dc033804d013a00ac75781531d4e16ac75e80c71c7209ac39b415d8202078c8844153818e38e40018df700563abc7078ce51b1600a40a9815d1d22066c26784e31f263a7475385a50a7e174c3f2419b80e6362c72480571d5e1b340fc8c170d4e020c75a87f9020a37342838eb905ae1d34378870d1ede040c22e846e82bb362c0a98e4900563abc707802909b6057474e88ab182e3ae435381e71d6905760158eaf09b6054c7248e0f0052057475c874f257a3ad20aec6d905c6372a0a9c02b1d5e383c014819b1d6a054c95e8e9082a700ac757815d1d721b4c0cd8eb50d4e031c71c80031bee383c37c81a5053e1bf474e88ed2096054a0aec19b1d6a00ac75780c71c72000c6fb8e0f1232094c73882bd1d2205748e142bd89b61b5c4348d7a853f13a481e419b8336097e75c81e78e9a3b020cdc02b1d5e031c71c86d303ce412c476819b1d3a138c37e86a91d7a091e2d58ea6833701340cd41e780563abc0638e39009a383c0a98e9d03374ae475341538052138c0ab8b45010e3a44710818f1ebe39c2063c0031bee00ac7578e0f006a031c0f38eb50d8a054c4748f912366206c6e28299008e154c80b41539b163abc0a9819b1d21054e0558e491d5e080418886f9034a054c37c807103f624648e7870d05060e847b7874d08dd079e6c580ab1c923abc01a82010622376c4228f91209623a40cd8e910df206948e2881f0da6388475c8919173e473a0d2c4cf2079066e26d89a6818f02ac7248eaf0082031c7c888e903363a4436b8581238a39c4267825f1aa9066e038914c818f46cc40d8ddb1b8a0a6475a8553208d000e0158eaf000638e435680c70336362c27785011d223a744f6905718cd066e06384cf000638e40158eaf1c1e00d402991a32396066c3fd904b1b8a3ad47c888ed0d8a154c40d82992036054e85c8eb8818f000c71c80ab1c9200ac7578e0f006a031c16b82e51d72054c75a81a50336362a0d2c02b1d5e3fb42c08e70833700ac75780031c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc74080291d5e1aac0188eb50c32397401a8e9125a63ae4263803d80523abc36c80031d021aac63388e72352329c6e24035805638e40188eb50c32397401e80351bed00f60018e8100523abc355856100ba3a744818242806b00ac71c80311d6a186472e80291d5e000c74086ab23863ae44818061046500c60158e39007e00a475786d900063a0435586fd11ce04140188e91253e09ac738908714b63882018c0031d0200a475786d90d561bf44748f6114123714473802b1c72329c72e8267156d00ae0148eaf0db2000c74090e300523abc0018e8100723e4440d8f610b5200ac3908eb4805702ac72e80291d5e1b640018e810d561d443b48eb91d3a1a044d88dc5225237da014c0291c9200ac71c80ab04d100ae01880350056362c0018e810d8200fc8978e911d4e143c01e8e0f00a2069c23e809f0e123af403386e717e637dc88f8eb880a300ac6c58ea7209238842878031006a00a47248e7107760e1c5fd403d8056362c753850f006a068c0504031806a00c475340358056362c01480351c9100c6267803d1c721b04018930b1d2100c6018802b1b1600f471c803f099e000c74084d11d3a1d546aa8eb91bee15a4014802b1b16392473890491c420e1c1dd8bfc807b00c473884cf005239240018e810156397401e8e9109a2065201ec0031d0200e40158d8b00da1bac7d190a1208a3884707820b1d7900c6015903f1b1500ae0148e4900063a040188e710056135426f8e911d4e3a743b78e5d015638e43608d26805700c473880291c92000c7408ea7005638e40558e5d04e61dbc74e803d1d7201448b98e910ac6375c15540518052392436f80031d021ae401681f309061aec35e8eb51d7a130c385889711421f7c179878d041900f60148e49005638e40558062805700ac71080311ce23a9c0148e4900ae000c740802d0d82462c13691731c1e3a440c480511cba02143fd87f91ec204145f9877b1d7a3ae4892874b1b8a37a475a402b806239c475380291c923e8c748802b007a38e4360826d00a239743bd8eb90dce1d2c38487551d6a28ec74e40518052392402b80031d0233dc3b78dc51d3a1d5c04a8eb8807b00a47248fa31d221b940188e71033e015c0018e81005a02ac35c8e5d20da09cc3b783811d3a0fbc4de8051068e37146fb820d015a01bc6b8402b80523924428904b00562144825884b1ec200a472480311ce2000c740918b04da383c5f98ebd224a281c6e240318052392402b80031d0200b401e8031109621447b0904b010a3a9c0c78e0f0b5e3af435a9070807b000c740802d0052392426a84df1d223a9c74e8fa309e61dbc0328e20806300a4724805700063a0401692b1007a3a440188e211f463a9a018c03d1d2200c471c80291c92000c740802d22be230436f84991d721d2c75a8a090a62371474e8cf709e6019672e82311bed00f60148e4900ae000c740802d1fbe00f2031c7571cb90056037815d002900f60148e4920da0e0460082d7116238847fc85c3007a3ad43a58699196a428a01ec0030d6e3a02018c0031d0200c403280291c92015c0018e81006200b40414031805239240558e5d00063a0426f81948053000c740803d04c6095c1308d8b1c7239c4016802909aa137c7488ea71d3a3e8c2798e211bee063403182a28053020470780031d0200f412b8e390d72098c6c5802d04c239c412e8e5d03f6021c74880590062371401487fb1f22376c04c8eb51d3a1d2c0ab8eb88053000c740802d234637ac014409980063a0401e82571c72097472e82631b1600b426b408780063a0401e82631b1600b412e8e5d04ae38e404387fb1f22376c05240878102383c0018e81007a098c6c5802d04c239c412e8e5d04ae38e40fd91a31bd637dc71084f3191a021c74e408180063a0401e82631b1600b41308e7104ae38e40c780f5108a412c1518df701023a442798e9d09be03da040c4d51af500f6040876f018e02646c580031d0200f470780371cba03246fb80e31142200c15140e39cba02041de80991b1603246fb80530102031c01e8e0f0dda000c7408ce50d623a9c28490451d7a12745f98c730a6e135471c8dc51d22011403c91448193020406380991b16000c740803d1c1e00dc6728071123213cc75c8e9109aa01640648eb5107e124471c918d1b8903263b08081818e02646c580031d0200f470780371d3a137c04080c912323ae40a981571d2229a427b81b081933a7404c80811ce2362c01e8e0f00063a0426f80f71c72031c6728df700a62adc53481b1035213dc1b48e91008a159445e8dc4810302646c58fa51c4201540018e8109be031c01e8e0f006e1bb404087fb1ec22fcc75e9045019237148928e3909863ad4753874b09ee3ae40ab8e908193000c7408533092d031e04c8d8b007a383c0c781891ce23e94710409980063a0401e8e0f006e1bb467291511c72031c6e280991bee029c0718e9d0a66066c72e90f31d72068406482ad0555068629986b9101e23d498482aa833737dc6e28e9d00063a0429980a70d720a944c540e38a1a1d8475a82ad00063a0429b803713aa203c4229045041e3af204cc0c71b8a000c7408ce522a238e435c806b007a383c17a89191cba3ae404c8e9d0ec23ad429b90a911ea227c24e4099854a000c74084a30131031e01d8e2f0a1e3a9a04cd0931d21) (ReplayFast.packedGroup 6 0x47669081c6820f00840a280cd20cd041621c81d2800b001423740f7800a3232046c005011903d60028d8081c700146ef40c9800a2262063c0051add004600280108157001459d40a7800a2ce2052c00514c5027e0028a58813b00142504099800a1e0a04ac00502e9023e00282d4810f00145194085800a2812041c005119d020600283f680f300143ff4069800a1cfa032c0050e45018e002817680af001409c4037800a1a8a01ac0050d0500b600288b2804700142a14021800a008a00ec1490c2e436200bc621001f18ec2be868c800b0074007893b0042001401a81fb03fa005c0fc802d0c5e015c01b8439105e0b3484f85870ec23eac13e4057806a015c8e08def12ce24d4079894680af00d47224037806a0d4c956402d806a07ec0fe81f9005a0a6421c8279059a0d4c4a38e5f0e9a470472c402d800a00d41a992ad0059008649d800f000a00dc7bc868f0d3e1e5c01a8353255a39f472d4005806a001414c827908624b2472f82d912fd003e01a80631262255c20f893b00ae01940348035001e005c01081f900f20514165808104f20a6433e843b1346387c0bd89270719020620f803503f238a4702835106ae359203cc41f00d200d40fc807908ce22341c9841f00d201e4233888d1e2200d4919836a80f3107c01a827905320c4c1a98a15130a188c1ea807d0c762892032c06500d3041c4ab406592ae007402b893b00ca24c420f8975126a18a44e1863d05963ec44e6817d08062492032c931083e0f9c1e08465111a3c447a182ca803b00d400e845d0c9e0d4c66340579276019402b8035000a0d4c73b869a80af00d4002869503f6005c0fc805706a6286422489e1251e193c5268f6f11c2292403483d904f61c1c52284b11c860b7c7284069931e26e401a81fb001e00845178987028a048416f8e0280af00d4034835300ad01a622089a30c9e238403489fd130a0f5401a800508760f646d94069806a0d4a032c065006a0a6421e86950d1e1a7c0ff8279199e28dc4a282ca80cb00d421e897e80c7480400240619b0e3be202fc41b1255015e220844313ad015631585870be219b2028c7912085013621a9118809319245068cc6807b17cc01cc7d5199900d601a8329127500d601a8947063e24ea01bc437135900d64ab8035126a0b5c334403588821084188846711163c347db8966806718846ae40318b22179c2f1402d92ae25d449a802b8842188481a4029967a01242de402783f2008c148854522ae092a001c10900b61f72000c0291d5e000c740800109c2362c26e8e9d09a63a444248eb9099e00c403680271c72279c72e802b1096213447888fb1d821d9475a90a91b8a33d412a8e4905c616c2015c0291d5e000c740800109c2362c26e8e9d09a63a440138e3913ce39744248ea7099e00ac2ec8e2111fa00d2015c0291d5e000c740800109c2362c2698e91099e43b2013c02b1ce2000426780031d0200a475784d31d2200c42708d8b00da3a9c8298e49212a383c7e1883d020a457c013402b80523abc0018e81000213846c584dd1d3a134c74888491d7201b475384cf0d56069c8318fab1cba37148ee8e3922ca02ac15288411c92219c37c8c5b207a37da000c0331c9200046c580031d0200b401c88ed2096468c6fb8071005600a401e85150a361be401b403d8002362c0018e81007223b4825802b007a3a442788ea6807b00b402c8082807300e475a80291d5e000c74090bb04bd00e675380331c9200a475780031d0242ec75c86f30002362c016802b0d561bf436b8e9109e201e474e8c831142200c01bc08300aa3dbc2ec8e20806700046c580031d0200b40148eaf0d56305a000c02b00c2000475a804d1cba00cc72480ab1c7200fc0fc80291d5e1b640018e81235200f42b08dc51d2237dc056839b059201b4823902b0aaa26ca000c0291d5e00cc72486d9009a397401580031d021aac37e8c1511d2239c6fb8f6100ce28246e29167015a3a4427a8e9d2236000483e808e806700ac0148eaf00661b5c0314033806600ac0018e8100523abc35586fd2262239c2968fd3006e3a7429891a91d6a371475384f91d2227b46fb9129208e0b2471c403780be00aa019c0291d5e000c7408033006e00e46e28e0f1c7209548db8d591d7a3ad402b8736809b000c74080291d5e1aac0288eb5147a3a74298804d0dfa18448d488e7004a00dc01c8dc5020a383c71c82bf04ce44dc034836d1c4239c475390870346096c724404d80523abc36c86d3009a392202bc02b19ca0b1c1268eb900ae018e74884f91d4d015e015805700c33a7402fc50b1d4d015e0148eaf00061254740403180523abc36c809c805700a475780031d0200ac6c580311ec231da018c8e9114a1fec0018e810056362c01680291d5e1aac85d91a31d7237dc8e18e9100b21b5c6338ea7097622d474e85c3030e17dc3358ec08057000c74080291d5e1aac241802b1c9201ac0188e910dae3a9c02b89f72142383c01b8061114a23a463390bb1d3a3ae467a86f312323b046e29077049637dc335805f014e12ec2e185f724fa069c0ce90c516fe4564450811d17ed01860018e811d4e00ac724806b00ae4284707803700523abc35590d680af00ac72480311d2200a475786d700063a0412a8e390972438a028c7671d8100d663c8e4880630274015c02b1c72)) (q (ReplayFast.packedGroup 6 0x9cc576857116221f5c58a827704f22b7c50687450cf60c8458c829f04ea111c57c87a90f4a00dc3c8847f13b63b4a14fc62911a6195a13cc1b508923edc41a8f0d069e447213bcb150fae09cc5768a930ae22c443148311049a3c347db8adf141a1d1433d8b1904ea111c57c87a90f4a00dc7a1877712d6247a13acb151e1a3edc56f81df01ce0a24203909c84e710bc3eb8b1504c6490c56f426383ae0b5c12cc0f3020637e2126c629104e24542458c7a8403190c58a40d981b22bb49388a7b08420f54505888d0282323c7888b110c4a1efc3e087890e2e324c55e41fd80c22c5206cc42107a2282c445888d1e1a21c47888439084e1e447a88fc90c4a1c5c58880d91a06046458a835d1f6e080456f828b05a507963ea8a1e832b1bd413940ab8156093431181b30912121c87281e5032a02ac12686230c7607f4525842d04b2290498283cb087e22344488c6b02ae4b7c4148f11115e1c5c3c480bb1fe2196c08c85771eaa295c2af8f9f095212ac292852701ea098a12cd28f03c907f60fe824c83cb093405586230912121c0d9825921c9065612680ab0c46122424381b321ca18ec0f289e9049a02ac3118489090e06cc872863b08a218e431b848514c206540f441e58156093431181e484e73dbc266807321e909c620f815b0c82318a130ccb50b22193c87a82610bc509be09083d31e6909b6058802084d71f5c7de41ed81220584045802080c7193403181ec84d3106c9824267819e035401042659a0214e212cc63d0c7627a20fec63904b102362c1808c83a70f0c0ab40ab83a602ac0fe42638c96164422e8063196a07b490682618bca17a48e141fd83fa25ba12fc63b0d4108961e6843f00f907f61268225049a24dc3108483090e417c887825f017602b403180d501a6258c0fe894284bf423c325845d1f8e443c2c88c6d0069097637d87b684b71eac4f842598c762982128d2410626488a095c59902e604ac87e41e58c7a09420e9c1d3139e07944cf82258c7a096a0f2c9c503a6273c31d8a030156272422e81d3139e4a244bd863b03ca26ec242848711a6237c7b187f704b21ccc2ba80e7206e089212cc64b1e4208963d889b483ff108498241e581562724242905f032b1f5c83585db0bba3bc2055c1d3091212140558259139e18e412e81e5137606544cf844f20be051c2e581ff118a0fe478887bf0f2241344d7419584b207944dd8451036a09740e989cf0c7202ac244848703fe051c0ad89b507be06543038799122a45f47a889ae83ff096412e81d3139e18e40ff41e584b2074c4e7863904c208944da825d08ae110c24484852502195c0f2814711a60f04461924b0f32097a130c259133e096412e81d3139e117431c8489090a079432b83c111a6230c92585cb0f32051c1c589b504bf45f41e889ae84bb09640e98621139d0966055825904ba04d4126863912c6097c24184870ca63ed446a8943110610e4933853884bf15ec4b4425d83a618843128a5c84b302ac126863904b2096e0da825a84b324dc098825924f9089624484850449096e24384890c42439212cc0cf046b023c82f40ab8156074c4ce862103a6267431c8489090a08d43cc924b118e235c0e98657133908d62e18235131a096c0a3817f08ba096212dc1d3133a18e4244848504ba172c0ad825a846b074c4ce863908ae096411a8251130109762448487118a21b40da825ba0be260212cc1d3133a18e42448485090e172c0ff88c9036a1fcc4c0864f196a3c5c39980e70aea2652128c489090e06d487240ab84a205340558235133d079621081e4815709440a6824d0c7202ac12c84830912121c310842121ca07946688cd9031616b46544259828e417c4f142578c420e447a841e58912121c03e83fd21c902ae219900b028e053405581e5126d02ae05580730906121473a85ad1d0d09561c1839684a3093424284890c72172c46388d7140509360e98976849700d484742498866113c064424388ba193c69b930c846b051c82f41d383a625643ec862b0c8e19cc11a896f0aee34943cc8fad0e6625a42448485090e18fc2b5928b0b9106562448485032908d62f382430469091e292802284871f64754423583a625620ffc489090a07fa119c88d260908c688791c3128108ae78888291fe219bc78e40318c8a00c2113c057004212ac2dc422582b632543f185ca841f1f5426291f9041d074e0e987d523c5088e2f086f52079074e2f981d283cf1e640c141d3925a179c4b781d30faa079c24289371d262fa45084195832a46d2107c7411251074e32081d30fc64b72105c45d019103de3178439105e03dc234417982f21eac906420786720f6c62f4177893e05dc3c48c9125ee1c5c7d48fbe83ff065446285ca83fb4904390891d115a14f20fdc7890f821c5c64841f98c9218bc33941f382823c520f8c3d5257d079e2f8866683c7149c02b41d3891212140a685ca8397193490541a7885e3fda0d2c6f513e9068e3ca87930045068604381ec833f32cc0a0843720d20aec1ba419b8c6600d42df4195890e1224436417d88a6437a046c49f0bea18c409a8ca1003a43e42ca8593006e033c04686ff0a3505de3188d431e3a046448f8f8d21f105d61e583cd078e2d5a0aece611cd2134c7314157884232ac79441539bc6183a0a2c3190e7104e6324809503d1) (ReplayFast.packedGroup 6 0xda65ac83d318550d9622e87270e5a03d4002874d19690d7e07a873d0e290d768a58a7686af0d5c62e40d3887204cc8a980d286af48846a6435588220d921a9c339077d02e605c80208033368c40680191db1068622c81a086a312a497a40b98a8a02e21a7c5970f0d06ae46f87f722ed058e0b6816281a7075406680d280db05b42f0806d035505ce32684591e2e07a40b980868647487c934899286332fc454e42f1863a0a2c325845b0e8a27c43d187a705e1058e0b18020840b15ec58041e3810a19ea00ecd1b0292007476d81e2823b107c08e40d381a60082101c203040a0b2a18bc3cb1cf50c161d6878521a10c062f9925a85f31c5c30542f7895616f217ac4db1d0d0bce4e18c3885e301e48008a3883db1c1418f81ed254504c609880a485df0c844df42d98fae49ca0fdc63d03f50b2e16582d885cb1d1422d831d0516400418642df9eb649020bbc5f502ed09564148f0a8157110c1e4814b03b220e441b8f0d10be21e44458254800702ac00140078156001a104c0ab041108b6055822c85b302ac43f42d581561a12169c0ab0fbd0b2e05587e68593129c2de42bd88b206ec397843505160c7463a830d19d2035c15e42c78c52314a158cf1123ee3f5c2ff82b0858b0a2c18e84590376193c4f887450e92105c7a78785075a1eb2160c4451bcd0afe18e828b087211640dd8c7519d23db415ec0691a96376215dcc7d1fa233b215cc0bb092614e215bcd4b05fa0602112c63b04490aae31d8b66854f127c2fb92cc854b0f4c48542a399d22fd20fec3c9199107ee31d8bde83cb07ec3df41398c421a7465d40af815e105a07bc62f23ae11a40218455027202b47dd40eb906a20dc403887923d5031e0638b0301ee07f454981e503fa2a4c0638b0301d603da0fec2b701ed036621a82110672381a063c0d9155203dc0638a9305460a9407bc0f7163218ec58a40f781b22aa40fe8b190c920a9c54980c70c5e2c0c22e905f221e03dc1558ace856f036455480c71606417c88780f7159e1924317845d05571f54506924f213e1f4456f8b110eba1d3c18987211da10a9e0fe8b19054e2c0c15581e5959e036455481e514f618a45068adf0882390457683d51ac64b7c38b80bb1aea2af2155c1fd163203ae05580d91552079453d845d085a18a40d9864912da1f5450687d115be2c54399844106260a1c7208ef91aba410c445888d0e3e1c6c42e887d10520bb4177877f1fe219fc02e80eb005e046c3f3822d066d0a9e0fe8b19054e0a9615291ec854f07f458c80d915520a8e567857116220a1631685850e75044e1ea92ca80eb044c03a426387aa01f20fec62103fa195c46a8f111ea2098a121c433221e193c22e81bb0fae48044668d5105860be417f9083048501d603a818083fb0a1456781fd0c422a4c3eb8b03162a0a8c588894f0af6235415388291e222b7c33f8c7b1e8602ec38b830d15d90a8e0fe87d71606188454982a3050a2b3c39781fd0fae2c0c5498621054e15f458582ab1fb50a160fe87d716062a4c2b88b110c420a14151cadf0e8a195c06c8aa90c9e235446f88291e221fdc7f8867f1e3a31ec4a4811901761e2438b8af90526157c25480a6850b2a4c12cc42d0c4209620fec0d9155207f414242019e9223520fec2a3160607f41538201162215ec58a420183fa0a8c58182a70aee2a4c3978b150afa2c2c155888d1df20c441008778855720a433f80bb1a350a9e2208a93085a188432c8fb311aa237c18883930fee2af4232821106aa2bb2151c1fd05460a961918abc854740340fe42859abe2b7a0fecacf01b22aa40728733152610a4310874515be07f4581825988820c4c7d841fd81b22aa43278a930c4209642228af911c207f4576865704ef10bc19c83d71ddd096654986210cae02ac14384290366234c46a885d10fa20a47888ff10cfe3c7463d8f430232042c06080bd0f121e2c3c7871b09162bb417687c7045a2be2100c707157907f65498621141e29ea06cc20103fa096458c82770372036458184511eb243fc3ec8d25244e491c8f6832305720e7c6c14277952610b40fe8a0d15be112413b8b03050a20d478688291e22222c33f8c7b08ca02ec38b8355157a35d45764285941a0a1456f4277a40207f212cc1fd04ee2b7c14582590fae0c7458182890886039c14fcd0504e90a167db8b1484f3116c14584170516116c3a2831d0cf63d3c80087850dee01e451c4277962a09ce7db8f0d04e90966310825915be2c540fe828b08b6075c3a2831d0cf648746758f4f01ce1bdc7b78273160611d493142738e8a2fac22d831d1e9e33ac33d84310cee3e846b0425985ae075c12c8b1483fb08040fe426397e22bb20fec2731632098c5818acf141a07f456f4273959e098c581841d0c4209d4139903484eb234c5014273959e098c58184430c4209d456f8abd04ee0a744e18aed0e8a107413981b51e1a21f477f81df0656039c7768af902960f2c53d815707ce315213bc7450c42110c8fb8c6b122a0f2c7868af91dc6077a13ac263160607f456742638fae09cc228826315be0c847b44263962a1f5c131427395262b3c1398b03040218a4221842903fa2b7c5068b191f6218a422181fd15be1d1421481b5062209347868abd03be077407382891dda0a1457c887d070a343a0fec31303f909ce56782011526))) (q (q (ReplayFast.packedGroup 6 0x3c00986211516043c39780e915fa2c0431d857d0cb22354414867f017635d455a410f8026003c0668a8b0c4210d457f810f154218f4580894f11a62354786839f01df0c747a540d381e60e1205cc64d02d2068204fc0f3143501ae32592728027004c007843505e2004c145800f086a05cc10e831d06ca0b32009c06b1f7a004c0668621001e17ac0bd809f07420e3432b8faf025d027e32583651aea0db42068d3680d7068c39780cd0c42003c21a864b013e0e84081865711be1fdc097838d0672081c3d58f2108ae03bc3a9875b01a608441ec8f2b18fa01ac1ba83b9022202e20d1c0130bd60334310800f0c960d7c1d0865711be1fdc077812f071a3c843a680d6825f25241e592bf14fd03be7e592bf152d035e21a8211064a0f646ba8ffd0779034e19c83bf076e051c1ec820b152d01de09d90e08027004c397800f1d521884325809f020616441ce835101ae03bc03b904f0bbe02e40a382e9025e438204fc64b0e5e10d4887845d20be46f4037900f214a34dc2a2821f05a203bc1c3406d887e110456a40139d52004c00781a301a6164409d864b0f461e9c3e2806d00f20e4407a828f0e2a027c306852906e6129c0b140d38026068c00783a30c42164481d864b040e41440a380d312e23772069c0d3152d068e0098621001e19442c485910276192c480806d03461e9c7c4920b028e3a54105839a8347081c325813b0b2210d42ef83490fa6102c0d18f1b06ea084494f41a382760f041f3912106fa1e240ab8ab28027004c754417b87e23f2c7394013801e16440668621086a0d7c0d187ab0f461f243d387c500f206f41c880f5051e1c5430d841706760d54009817b013d0d5621a8d3506aa0d9c9664391843e1c0c252409f9fea0a3c38a860d0a52027c7e28020837b19442c483910719068e066800f06be192c2c88621209e01dc2ef814705d212fc0d181bd06723c8439e874d0ea60fec96c802287f7087c25241bd886a05ec7bd8f7d07e2006c0de894d0d960de48588079146e1e24206843d05a20c444d241a38c960fec19c8f2107b2314439e81a287f70c9410884351ef641047be900906fa0fde3c9807885d3040c79790531bea0ba472343bd886a32621d3caf30afe2bd21cec64b0e5e18c42c884350ee21dac3ac839d0fa603bc10f879522c50e76206840f1e660b42077c7c501dd0d463ca835080ef16442ef8077209d043e0078435019a06ec087800f019a0d7e3268435221e11741b291bd214a401c7e38cc70a8a34cc16880b506be0e1a100d2a1012e13220bcc43f08823092087c28b08b231d418e8ce900d20c2c1b28d3c81df1ca407a400f819a003c31080ef15ca2a2c58082010c76253c0748afe81df03bc20d8179021e0e9c46a88df10521fdc9488269073a0f44505816f14cd0e9e0078621077a03bc0bc810f0c76253c07489c3154905e608780ef077a1644310800f07ee234c46a88df1ec620a43fb929104d2443c1d380e7106612bc0bc83f98c76147c2bd856c87ef18ec4a781798bd203a43c881d302f22bd2087c0ef077a003c066863b0c423d441fd891f023222bc870894f151d03be1de800f019a188454383f7153a110c20f81b3129618ec074827515d23c3428f894f1dfe077c30388d511be043c07788290fee361400343f7819a2a1c1de8621001e18ec2f480e915d2253c46f87f7129205e457143bd95d60ef44e18aa6877b03345488aeb001e17a42c88621226a1e4453c81d320761eac57b43bb93e62ac2074d0ab216e4382007c62101d22bf4572800f160103a631080e9029e0eec1d0839b088635cc8bb43bb81d2053c32683bb04d20ef42be8af31e4245dc3a2844115b10ef657b917708823c843a28adc8777053c1d2c9df11190e6e551857d154d0d5e546857d1521053e573857d15d503a6066862106ae18f4221865911be1fdc8bb86210c7a196446f87f724c6039c22181d7150e2bac0a780e901e60e741888ad305161ce45584357873603341d28356875b17ac0ae43a7a51e29c21d2c6551e850e6e0668357153a196c46f87f712924a3c57143578c422a1c53f8a9108360f4431d807d087e4ba212dc64b04b50d262f185df02da3cba111c40d198d035e25580d70ab506963b8869282bb05a432682232075053e8bb8949150d041e253851681a718f432c814f11a6343457840d1913a01040ae40b98172034401040cd837210e432581070b2218cc4ff83490bd6317409a816f0c3a0d5c0ea80cd02c641442f081a5098213a42a381af01a60e6c1f543a387ce32121d0c63d0c762a9a1cfcad71f6e2c02044c28b01110e765788ae3153e0da6221917684174a04221844915ad041e3258439037219442c8863313fe187410582f11e062fc48098469020a040c1b48107019a46c42958f210d2e1a24147817507da0d143cb8e6d1be2105c73787c9073a39942c485e90982218a1cec5670f222baa1cdc707064a1de43e287748723040c7548df51d2a1f142918ea525e6159c553438d95ee2bc456a8a9f01e649621c5d25514e50e261ea923e85d31f4c752843d05d24a0454d4387996a1d6c83543858c7a497a1c1c17507da39921b5c711016a14aa1b4cfbd070605d61b58174841710e4325820a82eb05d41b4436b82ea0daa1c1cfbd07da39ca1b6c211064a3c121b5c3d507a22d521a9c91906a5) (ReplayFast.packedGroup 6 0x30ea280c6ef054513b614884ec857318cc0ea82b90b7d13fe31c844104c50de6208840706f113ee78884211b4e1f0403e87890e2e0f0441292db16f913e65638a27151513de30f865311aa3c447da8f51158513762bd9241159902a630f865711aa20a425f8fb509ea02a454144958af64574548431598460c545ca448fa4823042126c57b188907fe2248d8c801f07fc0078a76844b222c1269090801f07fc007842109ba1884112412b8b22123a007c33503fe003c24a833b09ee096c61e83cd0c9a303c0dc8621085627c43cc82051216196c61788d5025616443198cb302823c4424791030f7e02c40108789008e16fa27bc33503fe2f5c19a81ff09ba18849798c3c892b07fc54781ff067613e427b8495154a4a3c311822595ea089458744f9866a07fc57f4495883e188c31e84430cae01f424a928089ef107420f8b8a89872a947dc8af487ff314c574429596e6314c5e641ff852a0d7419d8295001e0ffc16c81ff0c7629e214ac2950af6003c16c825b09862bdc102872124e911b61e491d8852b003c12d8295067611b420e83fb087e2bdc31d84be88db0cec210846d15890a5616c84f705320a5227bc2d906762b1a27aca8318a62b0a1ffd28f07fd11b621f83fa87ff0ffc533800f0c7a0ffc16c825b06760d740ffc61f0cb211b446f87f71f6a07fc5a044f3863e1d0c85643ff87fe0cec00782d915422a6420e825b153e4c1479392c287ff003c16c833b0c3e096c979863d15e2110c1ff44ef9ea22eb2276c4531fed0ffe56283ff15e113ae188880089d349045c344e3892e2dd42b88bb689bb096c00744d7883a2daa263c3f312f239ca25cc61f0cad121636d80be866b003c16cc64b05b10ad60a583cd19f104362158721144e0314413882d0f8621f442c82b4813f15fc2bd8b08801f12e456d8621001e12e404f8aa50c9a12145878287085618ec4668243059a09ac32b8733151e1a9457a88d311aa06cc222885d10fa20a47888335098d027e25c800f0892027c08644cb983e314c5c944c786664b843e080bd01821c6c154822d05d904365b187d725e6043225cc4c70972003c2bd835d0ae249043eb8a91122a3ef41218f0d15ee2a9c1d08fb8898f12e4261c57b06762b32260cac11f6a18ec56e44bf9f6a2b1225ecfb5159912e600784b90fae3aa225dce950ee23aa225cc6510bd216243eb8e9e896f3d445e74499893214aa252c79502864352251d2411755033606685de86eb0dd454244a19522289c566449da58e2a1224cc713082d125e31d8490892b062c49c4271888e09c2024c45d0091124630f894e837b0ca40de42cd8fae0b32127c57b049d09be212826e833f10440cf41a78896069a244c33b018d05161458144890f107c73d42e787860b9a139c44318c5082636f820881030c7c04040c3879a46fa036c44108862f0a007c00f00da030c1398c2916c62f6c220863d072109ce007806d04e6030a242c33b159509ce31d848508860e4431d827316a112165998bc3069f1884220834e89070f54221840b8c42108403e43ff883a098a1c8c421071b1884131434f8842098a007c00f0af6030c19d8add08d22b320f8c3c90721044e9208b428187081400740bf9e3a1df400fc67f18f6030c05f87190e3a0b2a007c38d001e007c089844307fd044e31e86210cb2237c3fb88d51e222d442108fb50f7e2cfc3c492bf078210844e1930516962d346438b36821b3ef4621401f8c420e34007801f0c7a196446f87f703e1007e1c6800f0b86110c31e865911a63c340ee88df0fee2354788926301da06d400f84210f7e4afc4e182db110e1e2c086400f871a01b40078b3308162f0a007c38d00da003c59584210c3e192c08983fb0622196c21f88d311aa2ef47b18f111f7a3c843d5811124821efc3a987330e821cf43a68bc50b220ce45d587890c76147c1a7856b004612bc10f86cf0bbe16b48f9447d8c762f12007c38d00da102c234800f165111a6220846888eb1fdc1d1438d80da0cec550863d071a2bfa237c435072611bc12a44738c7618f45ec40d38892034a237c21107e111b65ae8fb5168511a61898721006510569208b82881f10d412a440b88820ffe21083fb87aa4baa1dbc7b117210e8e220831321210e7620e93048723107c8a3438d9f6a2b1a1b9c63b129e3ed446a89df181501b6947806c86cf107448b425188420942027c4a7009d01b619d806d06760d9a036c20500da0dcc310842107190dce1b98204871b3ec46ae863b06c90d9e1c8838d2582187c1b3863b129e237c3fb8fb514d61ec4562439195fe0a565808295158d0e36036838d0c7618842108fb2871b044c53c4375944e2b021b9d2c10af60d9e56e831315990d965878721159908161028afe852b18ec7da42818a520a5213dc03b212d086e10d86cf008209f201fc27b050200fc04d418d80fe063420a41bd812e1c1c0de42559e2209521afd26515a50d569328a9c8677480400742f1889624ba12ad21104a90ba6542812115a50b3639e8004851f18c425485b8849f18ec902420b8e0a008a002c451000906f61f4828083471884979418d8e2e33f20bdc64b1e4104be10889911e7104469328bba821f3d445c740cd849e1782031c64b11c63dac5f6401b803600348de806280e306346be406780e2019c14040138a3e03cc1ff400f819a)) (q (ReplayFast.packedGroup 6 0x1b4310800f009a04fc06392e711ae1fc441188d51e2220a431c842d18f60a5416583d504c60934220848b017e301a165c04d15fd0ae625984b505950a5619c82e9086a0c5213bc621001e013409f80c725ce23544148c53185e108403688d70fe2208c31c83d504c6110405f84ca80db1884007804d027e031c97388d51052314c4698f0d04ee013497388d51e2220a44698f0d0c7210b433f8c7b01761c5c036830d052a2f5c5da82a904990a5696e8afe80db4b9c4698f0d0c720a545eb806d04c50a5696e81ff184d09de61792dd052909361ea8e2c827f1884026800f049a4b9c46a813f06720f5c547842f13f104fe310800f009a093497388d510520ffc09f424d8c422e8c62491350c76195c13b8c38827f095c5cb41119e1e0d9a068d2430146101c1d4830681530f241cc404d8c3e003c02680c7011318e416f8656809b022402680a9001e0344063861f0c72195c02983d511ae1fc4327825702221d144f887990f6e1bec5f8861f0c72195c46f87f707ea0c4446a8f1123ee1c5c3ba857709ed04465f88c0481a3187c06886390cae234c46a8f0d11063c4496e84ef07222edc21b83fd1b4e147c2bd878910da050412640d1977207ec2414089801e02a4026835f0112014c21c82c5009a2fc412b8ad281130d7c054861f009a003c31c865711a63c3496e88d51e2210e40dc805301122fc408840538c720d3a026c04d0152108430f800f0572031c31c865711aa235c46f8f1110461fc43fb8f53060a014c1ea841509d202fe32789f10f3206543da87b7221e417c37d86a901f2051c1d983ab012a064c71f80d11b9d014e054804d001e0ae406383050c3e18e432b88d5105216dc08d805307aa457430f86390cae23544148a2711ae1fc4788864f13e21e643da84bd127e443c28f878b01ce007c45b40538c3e18e432b88d5105216dc08d8a270366235c4118f1111a6230c7b18c0913f60f5428f8da710da1e2c09f801f03260fe42e880530f3a02fa15cc04d0152187c00782b90c72195c46988d51e1a20a496e92b485730ae40fd857b1f6a120c5dc410f886a326a026c04d063a116c3a2828b060e0c2c30f800f0152031c31c865711ae208c46a8f1111a6230c22f91f70e2e043c6af8cb5092a34f43cc905f028e0ecc2e88a2907da05d41c190071b6a06440c9876b005e4af4734410f8c3e18e432b88d51e2247dc38b831d0e8a116c145830b01ce234c78692dd021e095c1728b6e821f187c31c865711aa3c448fb8da711a63c3496e88291e9645747808ee518a610d408d852f096e276445b878b003d013630f800f0152031c31c865711be1fdc275861f001e02a406386390cae235478891f70e2e369c3c483530376237c3fb830506aa0edc087804d05d20a348f982cf028603721aac61f0c72195c46a845f07260d54174846e86ab18e40d9861f0cae235478891f710523b9429790e50b1a3c0408d8c5322ba235c41188d311863d8c6108a13027e007c1ea81930ba215ac1fc805309090c1630f830486a7187c31c865711a63c3496e8a9b060b108427f42c18c9e1174695424f88720d4a0a2c15105810416146804d197d03c60a887a105810226145845b063a1d140448f4f20020c14082860913e102a60a2800f0152187c23b863901e1007e25a84b3003d04fe0a385c521ea039c1fc40f18cae235478892d68153051409f824306be187c31c865711ae1fc441188d51e2220a44698f630c9e1f5c8b888cd0942137483583750e66147c7da80a90f32093c2b58a8302a20f344b087b701e212cc2588c7b0e3a064c08f919a827f04fc0a2835f085e0f4a09fc145001e0d54218837308ed04b608c813f025a06440a381a088ef304c12f8c4486e7187c31c865711aa3c44247857b0c3e0dca218c2430866003c06383d38c3e18e432b88d51e22234c78692c303fe315c97980e70c3e195c46a8f110fae137425f84c106421d14482847686ab051430f800f018e18e432b88d510523c4492084f48573306c2b88ba4849b162c15c4145828a0934900861f001e2bc49798aa103761174327905f1f8e32fc15b8cc681a715ec069424d828a187c0079201049a10e457892f315420d4e22e864f019109360638a8b14462b920a2c145049a0c6e17e831d031909360a28bf1049a051419c84350c3e003c06386390cae23545458ad703fe2a8417483159e2220a467f42e9842210d464d828d08ae0ce40dd8d57043e08740428095196a0d4c87a424d9ba2051630f800f05d2093421c831506be18e432b88d31e1a0b145508c5701ce051455a431588720a2c18a424d8c3e003c18d824d0c72195c46a882909190c6e174828b08620c5618d87450fae48c43e68beb20490ba6174835f062a0f4c5724315862a187c31c865711aa3c4430f835486bf003c06342e9801e0ba41af80c70973095c572435f8c3e090c00780c70c72195c46a8f1106ab0d540ff835e85d3187c00782e9018e18e432b88d510520c54246ca8b18a62b9218ac4310c3e18e432b88d31ec6193c12b83270fae23349188aeb20d61ccc1d58d41049d09365ce8c31049a1232174c61f062a18e432b88d71046235441482e914fe314c54e42e983fe0ba48c74315862a07ec25c431591a623547868829062a2f449488b76862b187c18a857b0a050c5631e861f062a3edc281cba518a6) (ReplayFast.packedGroup 6 0x4b847f887c1066a02ec15681190e2e1e242af8d1b14a612a4255814f1d9628d471842498c9e027400f824915c90eb61218b56866b4b8c78e8b8485f3429497f4241832a444c65a409d85f2480400f809d05f210d41208d1508ba193c55a813b07ce0c941088d4f077a35dc37483f685f3027417c845d209909060dd833907b6059c49e91190dc243d40598f950482040217cc01f013a193c22e910f20be34c46638147016a240432780c70c7206ec17c8623158e2bc43d085710cae2bfc469863111863c9217cc64f08ba34fc54542c18c6220a47888ff10cfe3c7463d811901761e2438b855d034f185c0d342a78432416a082c67f18f602ec17c409d813a04120d3c631054e16fa04ec7d70c9e443c22e8cc720be06ec16081a7197e0cd42178ce9214a0394835847908f6483c37784cd0bb60eb439e81a52102027477d8ab6852f18c47cc85910f2a12a414b90830b7d041600f864f08ba06ec82f8d370582331c58083f9067604121fcc63b221e02d482f81bb0ca20fe465f9119083210dc3108a7315162b1c32b804d11aa20a4788829525c21f040d28583055217dc72a43f98c9e06ec7cc800e875b236c88743a996c649045a343158c62052424f8d1b0c2e0c542df42e19e2220a4216867f1fe21f0405d81190e2e2772155c1491a36184c69b4295875241ac65a87410e9a091c3c9900284b3235412688291e2200ca0b8c639055501f60b88ff4803f007c569801f08ba193c03e833b018e09645368d3f150a206446a88df052a1fdc4a48ad484b3188417092e715aa23545f88295150901f600f864f08ba1884560807d14da2b7469f8a850ae22b6c09d8259018e4b9c46a88d911be20a478888850fee3b9416f8da701761c5c24587891a36157c1fa8ad90926098e3d9857d07fd0966887859101d20eb203ec62115ba18ec1268a0311aa2fc44148f11150a00ce24582de803f00cc2108621088211743278aeb0c76098c537801f05ba2a1a00fc42115d618ec22082751ec618841318a6f129606cc12c8ac309124b9c46a88d900fa20a4788888507963c0477282df1b4e2b8c08c80bb0e2e1e243c587b302ce43d4073842315d2147c1fc90e50b1e007a211caeb196e157c573814f09260ffe25884e484b32bac31d825886cb4b9c063425587962aca019cbf1006508068529016806718842208033091210d431c83ff0622108c24483ff062218e421a84210c42280c20588d507820952019c62108be1104019831324762b3431d839114d6359c1f381cb018e4b9c46a840b1e220f2c16f8da7158a1c5c3c48339132e08bc6bb8f7304320084042873d0501072e2c885eb02d2072c100903a80671084310844108ce2694019888b11221e247b188af25ce031c218816921ea039c09d81690c9a16442f59051039642bc257820106ca0fe455c44318c424b9c063864d0376003c22e910f198e02d47cc4423a5ce23542058f110796369c27d87892405095612a826314c90ffe31c83b087fb19442fb8ea887a7188c50b42e18c7210fc2108621079201f20ecc1b5029603ac0ec82e105b649421e6c7910f6a241c48488c31e2217ea1d4c7a90f4a00dc12341e1889207821acc32d084622341d4887106b10efe229874523421c3c18343b78c5208946b1918525bd089e31882268753222c446887d1e221ef2123c55b1f3e12a412342b1856222321c9c43b082d0cfe0b1928482530cfc094811683fb10fc0fe425d8f3209721c1c55b0aba12ac2938020822304447db413781760d3a08ec6270239049e0938137004107de1e5827083eb07d40fb887c86d71f6c7d68d250392176c33a4315823247ba15dc42d08562c7a10ec21d0041092e2c885e70c5619240f58d8f01f205cc01a8d6b0495073e50681ce85671c8492082b31239034622587d70e8a034433d41f98672354c7944083810648040fc427b8fb6198a0fcc08314fa29dc92987db06290436143810c81ef20ec7db408394fa283453b808314e5035e2168cda810729f41b58a6914da035c22087d50106161c07b832514ca299c07291790e9e1d5453782bb04f635d207bc1cf14cd020e3ea8441064a020c07b8a6514e245e41e58487042229ba07bc1f914cd020e22087d5010610e407b8a6681af29b406b842114e229e419bc6711f6d035e536833708861f54041ca65030645e404180d714dd0cde3128421066e20d47888f510f821efc537871719890cde7db8a788217042c19b87e902490dd6042818286d729f4506836a86e7101c1488cee86130c24262436b94ee29b4539835f14d5073e3ea80e508ba06ec323862f0c2a34dc88781cf06d6167a1afc441062618946c4435599ae289a13bc7ab04ed0d4e19c837c869f189c772431586164432184c7e50de2414c184430b94ca0314535430582fe26a2084c109000d0a8e1e092be80db051c3d58030809b0134151800f018e01b431092e711be1fdc57a87b115fd0a8e00782cf060a193c0dd842f08a21f5c8b888cd0e8241ac16082a2860b0134036800f018e18e431092e711a63c3426142f38c423632036c06d17e20b3a16fc62123ed0b3e026800f018e095c57442cb915e280a13bc4570fa632241df413f85e62f7205fc257179901b6026800f027e031c0368b990c424b9c4698f0d25ba2dcc46b87f1104618e41ea8391088202fc5c9406d84ee)))) (q (q (q (ReplayFast.packedGroup 6 0x38e5ad92411681036e59992411651029e221844716b1026e64a92f3164901f631c81fa80eb42ac1b890e080e3450446a40599f0e42f201fc411080e442a008c18b00e100361a380071abe00fc0dd8347000e003417e8bf1009a0d7432880e114ee0c2c6dd87650ed616246e08dbf099e1a9c6de84fd09e2142c6db8db91af20164516400d807e00342e18347000e01d415f8437221e417c07c8a290022274c0e640758ca20d1c003803f009a00342e1845903760b5c1ae864f0e8a27c40ca910f20be07ac3488cdf14520adc398901714ee0c2c6dd8dc31b7237043b585890dba16c46df84cf11f61a9c475403f868e001c01f87710eda1d6c3b382930c9e01d403e8295014e038c023804519c101d63288347000e00fc190864f0ece1d6c18f82bd001a170c1f88075221e417c07c8a2901b6346c2fb8141097501d622c8437027a41a40cf90b5010e068403a830e807f0d1c003803f00fa193c4f887a920be038c1d983ab094a0efa01fc631068e001c15e800d0b86116432881810c9e27c4887905f03d60454514817301f2004430b81a71f1e1ba411f81c721b2026c01f836f04f9071e3c486390b8619442fb8583193e1c5c50187bb11a905ce67d840702e5071620882a70e1d06061a39171000d05ce1f890b50301055610b91071321050632890eb156d009611f8f12801b031c1a38007001e05cc32684591e2e03e40f481eb004a003416b83470e8a27c43d387a30bb6177401b8ea31d4a3a1c14981410dba03d42d8822111f238cc7c8820c82831ac43598e791f3638ca029c5911ee1001e00380cb00a6000c00f8a6702823c340a1c8d312b5050664a8a7081db10bc17840538006001c042801f00f6014c065c3d70896408a029d2010fae014c31092e711aa170c0bf804d0ca2388c1fe81510b060b045b8405381a61f5c2e1817f009a19440a0862125ce2a6446a842b1e221efc3e087890e2e069c0a485f7014228aa003c01f010a000c02980cb0286108431081b5088218e44d592e7081600ac92c92810f1223541e0831305b603b40aa88290902201c003832b1a322c7c6288b1c828718e422086210842280c2058fb111aa0f041e583131e222cb459381f91651032e0428053003e2cbc2248621143603cc5af40538006021400f8053154201ee31081fe8007031c00190590006007c081833b001e194422887d704d6192c3e79079059a034c191842f0b2218c43ca84a906a242ac7b385d7130602840a1807b01960a5c23c40d3885e0962001c0c70006071c04281c504ea0ab4244861f01a62a44150cd91159909d600181c7038a0ab42448274819b3dac0664275801e188404284490c7a061c13a8f0d03be3bfc7db84211742295460c805b1e7a0e8a092c42d0c7a286c94086571176016a001c01f010a071415082ad00061224234800f0842081c5d79305112222bc2714003838a003c00f808505420ab43108441030e27945b9820717a60f2c96f800309122ed2001c421260a22344148ff1005e11041e5899b0f16358c357888b10ea21740d9828706260edc38d80bd06660494116881505d6000c169879f07310ab63f6800e8543007c55041c5818e02140e281c705420ab424486210b2218c42f584210c7a496432b903501e6235418980d717190ab689582a189121884224863d24b2195c07988df08ea0e445a341c7838a02145f884890c42071c0c382778c42112431e8a1b0cae4a0407988d51736291c414842d00b5071e32584490c7a286c32b928101e6234c46a814716be2e6c608885d10523c449798c7b050e30fc24581c6838b021400f80c715422fc4220833b24d607141d083d284c73ec41e984d684333edc41a8829091621820e3c33904ed07165ba863b0761062606b8fda810b2b4c03bc0772402007c0c4807715822a6c1f2842f010a10ac31e81b50c42195c46a88291e2227e40e387c106560ce41508ad5088e201a042c1d1150901de00f818900ee021456b41099e7a4c12042c4210c7a110c13a8f0d1dfe051c0ef8621036a06240c38657081623541e083cb10523c44240805b1b4e0b7c3c487170fda2e445bd813b1aee0ce422b922f077a08641dc8407082a02146e48b9280ef2efc03b847d140501de03b8b6d0276188421088d511b2237c08488291e2222143fb8435038e369c16f84a3260a2eac05d87890e2e2f0c5de8bc5055232dc2af820707ea2f042498263178d01de3108437026618cc659810925ce2f1c2f585910aa201dc6d241098842235446f8f110fee369c982878924062ef202dc05b02120712136c127036101de325859100ee454c0dc86331966328419d91030c3a129c136418995a6007c0c48a6d15361884979842f08a21f5c23c83d715a909661f1902c8493188412c8a028313007c56b8a9b0c7a110c210838d14d90276327845d0c62069c08a401f813a007c0c4920115c906260c4809d003e2b94527844f158606ec32788cd1a62443c3eb873d0e8241ac5758cc7016a337c04c825f0c622ba20c4c09d003e09241568a6f0c422a1c02684890c724b9c46988d511b2230c4148f11110a3fc433f8f1d18f6046405d87890e2e157c249849f15d62b9c0a784b109ca139c0c487af0ba10ab61d68f03059d0926327809d003e06ec1248a6f15ca01345618a87085218843eb8aeb0c76195c46a88291e22) (ReplayFast.packedGroup 6 0x9da012c621068e003400186390cae235478880770892001c21781d1030e0094901878925c62a0c49f8124804b1124940815b004a25440924027a0b2001a012c4492502056c544400d819e003404880c70172001c01983e7004e04ec012831f14fe32cc310841d0c72195c46a8f1108b61d148008d3b06f102460488025004e29fc05cc00700660f9c0068027004a02e4063831f02260ce4229816b0476058491680210522461a089c62325ce237c4a98a9e8173001c0198025001a188c1f380270bd6164405c81150ae22a9431880d7111a044a08ad25d1ccd044e1ce8a9e801b001c0138025001a2a82067c027004a2a62045c82900b73c340da81df03ea016a013c0cf018e256c01384430116001c09d8033086e0f9c31e88d31e1a077c07384f302260452067c08b012332cc0038033063e0f9c2f58c5d019e011c06f90170245022e019802701163c340488143018d02463108007006602e4013808b1e1a234c445865d0c7a04ec32c8037074e25241ab408b800e110c18f83e70c7a04ec77f81df028e039c7fa81a90122022c010812385220a22013ccbb00660c7c31e800711a63c3409380c7192a048c0138af082470f9c091412791a63c3401980070c7a454c2f583e7027606b478d814702da02440ed802101ce0a4408a41238672114c11d816102d60ed49168021028e0a4409181da822707143c98378819f454c0998437027a18d40ea80cf04ce058c04581ae81b7099c0ea40b988a608ec28940a78c7a195c46a81b5085a1204092403397e200cc01280a7004e188431e865711aa3c444148347000e061c545895500b23c740928789088e0b841ed8af0814f001c3108a7f15322a842b883e5154a029c46a83a10cad029e78882e10f123c749718b6a80672fc40194081955a15c455c403388421884040863d206a195c46a88291e222a040198aac812722441d08dd28103009454b4053808e4882027c33902d6049c01dc1bf09d9009688780e3000e00940148cbd0c9e116407e80f9024e00ec0b480a7010201042648de48077009400380f9005200ec04880928077009465e800701f2049c07180290c9e116407e804f19be0e3c1bd89910f021eb46b38749010e25740d2803b008243ec05c404f9a62001a014c19d20bd009600387ed221e001c08983e701c6009406d845901f203ec0938d67010e00a40a080530b220384027815c8283193c66f819502821ba48808f8f05910506083865102822adc6c98da109561622014c36f0051044e00380250226443a08ac31f0511044e07c80fb04d9036e19c816707b605ac87a81b101f2049a012c0070fda001c69880e30c9e11640038d6901b6072c052822f0f021eb4374802481b7038c003910f01f603e4093864f08b235a406d837b13221e042f5824119be1eb403487490dd216ac2fa80e50ee2050400c8ab681b7038c003910f01f603e4093864f08b235a408a80db0dd242047c7837919f5036e0138115018e18e4003910f01f6090459e8cf31abe17d406d87710ece156c310811311be1fdc0a0801917f62dfc4a48bfe81b7001c887802701c61e6407d80f9024e193c22c8d6919f60de431087890cae235c3f880da822b17ac00341138cae196c31d809f161d038e32789f081b71ed412a8ab4817314d455c40a7a2a602e2049cd67011e008404592a080a7359c2f58053017102062f78093035d016627c8afe807f2f9c5f2894916f100ae5468ee515f9009e003800d885e0f942264007868e001c013802b063600ac013833b091200fc21a8347000e0a2c006817f08b60c743a2921d05ca0a240c6835d1e9e1c9c02c808104f246e437b87650002026e70e85c71d0900ae0068027068e00ac003403f804e00341a38007009a00ae39782e4804f026c0268621001e0d1c00381710e8a003432b80a711a6235446f833901963c3478887f701b6038c01592bf1b4e3bfc92c831107821e240a380e7051227cc12292a71fea344401f802681c7044c5ae40a7801e05c432b88d311aa3c3478880db0752038c64a800f16ca097c5a4409b829218f43288173022a2fc4310865711aa0d1c00387450136096c05384431686060459140a7857618f432b88d5105206d49408a1b0902039c02d8eed1639026e31e817317e2188432b88df0fee235441488d31e1a0d1c00380a7033e32540e18119006e026c4cc8124806f1d14318864b1f4e1e8c3d38037052603d43ca84a91ecd070e15d8ff1260a2c8a0cfc989024a2c820a4c65102e600341a38007165218842158b350c76195c46a88df1e221fdc3e0871702922cbc5f8930516362cb412d818082931d1416c80d3119a032c3eb86130cf611fc0a4818b99be44020b9c1730c7a120c5f881731976235431092f3022a0d1c003865115e2096c5458ac703033c4421587c10e2e4b8c3c488290582122c18a85770bee12ec72a417397e2194400681150c420d1c003817303021d1403e8657049a062c46a831116d62edc5d7825b05822ee42c185f7061243bc5d9407d8c7601f412d8bd483170f54310800d068e001c32b824d049223545b88f1116d24b8c16f823b07b21e3c3c58e3f041239b20c0c3d5084218840068347000e10fc982815707220fec635888d0f1218dc31d807d0aee1c5c41487451f4e0a4c5ba80f50952070a0b9c00d154104561a390f1000d)) (q (ReplayFast.packedGroup 6 0x6f438380970506294c28b85b30b220b641358062808f006c54b4045803601145518017154d011600d8003153900fe31e80710cad00a60148ac7008e00a4022801b007d0116022863d0052011c0018c2f0c42499448f820523f90116014808e807f08142398fb480530224022803f017e00a405c40bf807e027a05cc4971599027e0018ac2808b00fc023801b00062ed45d69265123e22bc022409380062eb400b8bb6807f000c044803f0c7a024c1b4926d1119024e3508aea807f022401f801b00062a7430f83d108d21e4454d815704b62a7a044c0470036000c0498aa4807f011c01f801b026a027c044908f017602fc31e80b8817f4aa4920891d115a31645ef4089813e187c04440b9a4820b2c48f409f808e006c001813f008e006c00180bf0127270c5744047807e000c02380578c9606e42f58d4d18ba3e6425590270a4e0cfa023c0c7000612e4023801b00062a644e18ac2808f00fc31a8003026a011c32585511a9a43842f5859118ba0754813840306921f4a023c0470c7a031c50184430c7a06d420e800311a6235446f8f0d1e221fdc77f81df192a0b7c6d38a0b0746119c0a380e7053a0f04188887d06962b8c1dd8084808f00fc00d8003153a2a9c00b808d154501062019180807f00fc00d84730082188c02b804681230a3c81490ae811f006c550404780062b92020ca8b007f011c073803f008218f422181df1e1a0894020863d008e039c22181df1e1a222c001917715850106023801b020600fc311801b0126006c01f8003153a09a4020801b153e2a5c657839a80832a74311808f11aa010432c408f8c4647d201fc04701ce00fc033c63d08860a7a01fc01b000600fa023c01b0006011c2398a8b0c462b9402bc7ef1e85011e023805700ce01ce221917880cf110c31181870006252c0924057808e006c0018a9d22f2474c21f926b152e100454f40478006011c4e18a86808f006c53f4045892e2eda020c63b00fa09a45e7403f8c422dbc3c8825703a62ddc0b78b7080571124079857d070900a622181aa803700fc001801b149e34c48878029003e42943eb906b14a2337c3c0822900561f5c82f8041032e3842020c7d701460ca455d857b157100ae00d8029149e00ac00f4029a2e2006e22e864f00820b74020802908ba193c0dd8003008a443c0b4816f0b22178400d826100e644ec08080b3072501166988003007e031c022843b0082443c8de80670aee00a422e81bb027a41ac65a87410ea642f428c809701022a02022c00308760104014910f237a4294698845d0c9e06ec68a813d20d632d41c387590ea60bfc20b83450d1608a476b80fd04fa0faa020c901008a193c4f8910f01f603e402b80290006031c0208066808b240432789f1221e03ec07c8057000600a40228041808203ec12080f900ae06c4023928d0a32129c383808f004204a41f540479abe193c4f887710ed6041c04780210e8e04a41a184110e921eb2020cd31014a337c02090290b790116328803f0b123a54014c03f221e00a4100927d007e17d4014801f008a081404f8357250e474a022c029003e17ac015c091018d00a62f580c70c72193c22e8d690bea443c014803f0376000c07180f901f61e64015927d0c66238482f80a508d6011466f8147008e14ac814809903361ba437b858b04fe173494b86211b5500ae07187990bea00fc001862100560814669814e805718842f580c70c72194c46f87f711aa20a446988c3007e188400180e30f3217ac06386390bea417c69881470ba2044c2588be3005500fe01f905f02be193c22e8fc7037602e406785930fae294205cc03f20be18c422e864f0376066405c8d171a6e18742d385930b3643dc52887650c1502e68b8803f8c9e1174057803f0172443a057d27d026234da01fc0c7000610ec01f80af022a095c00f41158aee18c422e864f0246038a057c5f500cf095c0a7403fa0be000c21d8115007e019c22e81bb02ce057c09e910e80cf1174327906b196a1d6439e874d015e417a01fc115000610ec22e864f221e35a432d91bd214a237c81587f7026618c422e81bb20d632d41c387590e821d343a982ff048e0e0c64584170682019c0a9803e822b000c0638639221e03e407d80e300ae196c08a88d28247048c87a80f901f6015c09390270d86155c4e340af8c6206ec0b3816502be033c1c187eb015d04ce099905e827b1a4489d8cb8826711740dd83af1df9049e31885bb0b7a165425581a0824706ec0b38165075e337c20b90290522015c17b808e822b230c82f87990c62051c0b3808f0b9a337c255858b205216fa089cb0115d609a457b40cf8c6218742938226817302e42f585910c9a05a42f0863102ba01cc080849f0b06156205cc5eb0b2219340b485e108b23f040ae807301f202e2048c621012100762fa801c8173015c86c40918c721a3203bcc0f223a309a02dc00315862bac12f8ae88067095c0634025865a11c2006c70f0e29000e019805b068e003400f80250c42000c03b92e711be1fdc1d180271541016e1a3800d003e009431080030c7201dc02d8bb1088249ac131405b804a0d1c006801f01a62e9a019c7ed000d009631080070fda0d1c00680030c72195c46f87f711aa20a403b84492502234c50d80f3004a001c0c3803308920d1c0038187171a10b402d40338746) (ReplayFast.packedGroup 6 0x1ee0018a9480f3000c58b4077800629f2035c0f90129019e396821480c7191c315867280bf1f547de402180c60c9402f828b051a46f45fc802080c70c9421a83e7233227444728701067a01e202fc32506da356c79c405ba0be1e849044057888618a420f8fd904e6016c445405380be007c0638d4d24fa317402b805280bf3de400f80c70372192c6a6927d18ba023425385a10162037a027c003161901360018b0515a20c4c570403b80062bbc1e88b048073192c031401f97e2007a014c32d078e3d946cd401f803e28340144033887e00e2014c00315de007c1778003005230b401d803280831e4401cc42708c600e4449403b8006007c0988afb15561e84320815b079900ce001801d005230b401940398bfe0d62019c003084e007c5898afb0f221894319832d087e1e843df8893122a0c447bc837308b61d141ca40298006007c55f80278e8a116c18f823b07c205f48d083070f520a440f6870e803f007c013802924e22b4a014c02724a6009c938801f15ca00a49278ae88053009c938801f1ef22b0c15980bb24f9009e00f8bf1004b000c577401f803e00940018ae1004e007c698905f028e000c22f8347185a110457d832d0f420e5c43c888f1ef20d9c56840278006007c1a38d3120be090c327845d1882051c6168445065a1e841cb88771e223d442ff86251ef202bc03b4025a0be443c01c8049033202b47a0401f807a000c5558003003e2f240da842715c225cc3c883d1162e03cc7bc927d15a202ec143831306ce01445c0888b111a17f438d8f0d10ba21f442b8871036e07848178331065e0abc0ac87350405007e01e81d1003b000c582400f80062afa003c88d03e1001607c90e6800700940028003086a0cec00382c5003d001e0028003001e001c2448639067610d400e845b0e8a352c1728c7505160c7402f803b0e5e1c9c90e8ceb031a16cc518818501ce09e437b87650c42000432b88d31e1a026c6ee8c9d040900760128085003a11040028003000e122431c84350c421084501840b1f6223541e083cb06223c4416f8da70e2e1e2441292031565007600280030c42122497388d31e1a003c0194005801e00140128029003e0074063825b02ea01045758ae30c76013200ec0410c424b9c46a8f111b4e1e2416f871711ae208c46988c30c72170c027801d000a0094014801f0c9e27c43cc865114de2b0c1ea802704922a1a027c01d000a0094014801f0e8a193c4f8845d0ca20a2c18e8f4f0e92417c1d988d11f1e027200ec005004a0074537400580820094014801f0e8a001419d82c50c421064002848925ce237c3fb930515c6001400f919f1561013621f840a8053009454e8041009a013c0128067018e096c0148a6e80cf110c01282f314dd013e0128005009a1d1418e8ceb01ce01040338a9c809b00940428041153a18840459258808300940078ae4807710d41ed803b009a0ce4891816b043900ce1cf8aa0804f18d40dc8187025a069c30e858b0b2a17340a381a1024e035468485f6804b00943108257054a49943cc891f115e195c31d802701c6031c019804f251e05e2019c00f1601009e3109265123e22bc32b863b0f2204e40078bd9009e074c220807d17890096012833b00650096310800504ae1e440638025009e074c2208a6d04b629c2012c005001e29ca00bc0f31521003e900800f08661f5c9218081001e1f5c01382c3002e021453780251f7a00a654e81a315c5009653780c700f62a7200bc081001e1f5c01382c308a200cc7de864b0f9e1e6415281030a4632945338a6d14d629c4213926508920092007c0270fae00a40208d5f003e41ac3cc800f054a2992007cd5f003e41ac3cc8257018e003c152801e801f007c0078a7901d2005c53a40418cc60012014c0890fae1d149008005064201ac22890e90052028c72f83fd1d76101c02090dd099e0c1c6e3870704a63ac48d38e3a8113022404287d7020637e454e808b81e62baa044c7d7020602046fc85230742022489a8a7e8113287454880f315090206900800480bf0c747a7401b992a056c0da841b00be0f0c196801a80e3065483540638f8a178a02dc08b1119013e1d29176809b0f6c02740478c620e0a022c63f23c900fe22184608057190c66a40298642034200ec1870099006e22280ea800b000c0028029003607440158a990c7a00745618f43123e1fd44578491094100ae0028acb008a18f4015801d0c4618c40028ac902ee127c2fa85770cb223544148f11007d0116015801d003600145d9858302ed00ae00e86230c62006c002802b018e16442f580930c7a0622015c01d103223547888623000a3d4404f401d800a00a40e88a82800b00a400e8005005617d402280c70b220b64135864b019a06f4040404584ae016a00ec02903a20014547825f152100162158621005617d401481d1003a160c0f2872b0e4a247c45787d7000a0d9201fc10501ad00ae0148003008e00ac57385710f22095c5838d43018e04642f58591215e0a3c3cb86970fae0012015c045008e00a40c380030fae15c431e84290c4600fc32b811911aa20a478892e11e864b8c3e080bb15d22bac05387890e2e00ac223855f010a2b8c254829303c5011e3108045000600a40e8863d008e23547888f51150d011e1ab8658808b00a400180450bea114402383e90652))) (q (q (ReplayFast.packedGroup 6 0x3b4579406fa3c2013a035c75d102100a6413804f26020114142806b04f600a2035cd250f323eb43ec806317c215dc39980e72602051c06386051611016e027804700060a140238b31104e3c340278047141a2d847db8b4e80a320c449080451e862a32023c04706522ada023c04f1f060f94573804f1f060f7c57983e9009e1f5c50f91e11752226c6014045805a2bf4929804e805b013c927802c806f3374063402d809e00b4546803d0006073c551803715b211041ea842118ca2c22016c037083e2b64583844122f20d7c5738ac9008a0c440168ab6808b00dc56c8b0706be2b24220917915ce189c08e8d5d01761c5c6ba8ab6805b00b4108831715e500fe0588fd8806f2834027402f8e5e023a016c3d901b100464be8011012500a65f1836a804f147c01540218d9200b42d0852509590056041800180020354010400180f6000400a8021004e00bc040808b004a00a403b803708a219dc007402982421144014403780fa022c2c885eb08a2192c3e780250f2218a41e392250ae204640488084805f009c00a8fbc804f008401380d50049009e0638021002a0004040807b1136022c89a8f4300ee245478683df00f23edc04a4021802a0004040807b003a009c01080c7083e110c73980ff03ee01dc04583db22f20092010c0151f7a022c03d801d083e00040408443004e45e403c864303fa015a00ac001010201ec3eb801d004e110c20f8021002a1f5c000808100f60094013801d0886107c232888d105200dc063802f010a289c03e843501dd00de221841f08ca222c786864125ba015a017cff1023200da010c08918ca01e200ac07b0fae000404080730039000600a802f00f6022406b801d0882000403e8015083e009c8028027003a45e44cd8ff1004a1e2408c80ae8003005422a800101ae009c00e807b053200849478e670bee00fc044804d08823934510895d0556021201fc015005f01ac88740219a62005606b800100f6005403b801d011610fc01386291a0e358c0f892df004a223401783110552103c03e4015a21e417c0a3808b000201ec06b801d004e240406387a1002a029411a80ad016601e401f80210622003c79c8025112a35147a1402180f618a406b801d087e01440128021001d00fe04487a1003a01f41b382511116021400788c3012e0114027401592021174327801d004e002c00a8cb508d6337c01f8cc700fa002c00a8cb50c52022c48080c70f42417c0af806f221e10fc20f80d1004a016c188895d034a224c91587890e42429c023808480b7016c17d8155001d016e67d87491f1e0dfa01fc08b1202031c3d0845d003a06ec01f828b063a1d2451880d1004900fe68a800f064a084a00ac45d0c9e1d146634001801e037c045807b01ae007402d83e720be443c03a894901862234414809d0f8a00043d080c7002a0d841b1803e813b035c00e80df011601ec02d802707ce417c0a38949111a20a4445887500ea030c887843f20d61e641cb899b1ac619fc7f8832b0f121c5c05d8119002a027444480cf00f9030e03b804f04620074013905f028e022c21f8949111e208c3f8819103260464061879920d6038c3dc8789007f1d143a68c93007d038e3d7899a818700043db898305e901d682f814700ee0074045843f083e009c65a87991292223c41180750462013c4c186e305ea064a03ac08b20be051c0138cb50f32007421f8949111621d41cb832b111e1fc4411888d105201dc20f846d221e133c00a80c7018625843718193023e1aa460b401588ba06ec03a8085144e01f421a8f2d0029016e06b80df00f60fb4480801d011600944a4888b10ea016c06340df80f6003c1f083d900ee44d401240d781ae1f5c922800e81af0354012807b0c523d443c8891b10e6035c045826f00ee0fa400740d787ba003a06ac0d3001d028e396821f0f2a47ca04ac095014500fe026802f803a022c03b83c9084200bc040803f11163c347dc864300f100be00e808b087e01dc1e48421221e039c231888d10522fc403d8d630cfe3fc44cd8717017600bc08c811b0f121e3c3c580d50112003c6ba807d0e3602f41168d2c81ab02ec5f8830d00fa033c01b809c80df417c037910e812f160c04b917e816f02dc20b406ba2e203ec947824100f201ec698905f00d6417c0a380770c520074063838105ae009c071879907660eac71f8e631cce36bc97784b50dca12c42fb878f0472129c24d8e6081a318a466940cf810a031403d40cd8e02082a05fc441050e0ac41b3404b886a0d4a00cc0bf0032203402540bf803202fc26f84d11b3902fe6ca84d91db902e62c8864508ba092c7dd8fc718da0402058c22b111902a617180a8815f0ba494a810e813f076404f40a78f2200ee21092bf04e600ec446409f82960b9a04dc62b0fb60c0204ac3210111024e4be8d7f031e3802047c5850ef1020e219909d0652003a01dc5f9243100a63c883c5084e0cb41ad802910de031c43a864b24ee0d32013c08300ee024c1c080830782007401d8347012a06cc20f8629001e009c0448441011e01f40268287044a0e8c821887d111a1e2c414867f1fe203040854095840e031c00f807a812700741e5808a811f10d4108813b2245020e1ea801c8007000c041408d800625ca045c00315f502260018ae0810b000c589408180062aaa03ec00315a1) (ReplayFast.packedGroup 6 0x400492530c5e191c2c287d5010a15dc1cf8ad715fe20d441c8837089203cc28f802711061fcc41187330ada1f44432840315e2052c00c82b50c4a064c08c805304c9002600085850faa02142bb802b006200241cf8ad715fe20e43f980450035002601880010b0a002400186470faa15dc01f8a8f150a005c05980131f6e1ccc3cc883710ca21e4544814b015202aa01fc443006200042c28009000600fc023c7e11a463edc063805f15a900fe018802b001200042c28003010a20dc78688c7111600d4063805f00323f6201ac7d503ae170c0a6802d041e386c00a81e702fd00c601580090002161400187d51602478401b401ba3c2031a004c02b03ae000408186470b0a1f540428577006a1ccc3e887cb10ca100c206843d00360024018839f160220e407987f3008a031c2f68df48063002400086470faa00d439987cb10ca1f4420185850056103421e801b006206d404285770c4a00fc57b8a890c86147c7db8835107220a443687f30b6e0d3c2c58045023202ec06381ef0bda3e4c888403f8842000402380c7066e00fc5484047884219c464a40458c8203cc28f80928013000432387d5006a1ccc3e588650fa2100c2c2802b081a10f400d8beb010a2a1456b8ad5083e01142db81190ce22b7432181d703ba479c0a385ed001101160848ad4806300ac00085850aee01140188a8515ba2b0428f808c808b0e7c8378058806302540188a9115062a241e5811080630a841aa83371589006e5878aff15b62a3c57a8fb7083e20d47868ab91052222c00d92870111006e57f83250cfe02ec01882d11e721c9c57480f50036031a01ac02b03ae000408186470b0a1f5404280350106017c4328183041e031c3cc8045161e02c405740458c821d742bb85850166061c0428627008a011c013851f005a2b5c2b58cd31172015c03c8ad2808f2c046698aeb0276028a022c5770b0a02cc05b81c8806b15dc0008585016600ac01a804501c202dc0e48dc2808b00042c280350c4e061c0228ad715ba2b5448783cb0159011600085770b0a00d40138b0115ee00fc06386410036056c64a8aeb1576011c41a832507ce04644148137025d00fe1e5803e806b2c3c57f8adb15ea3edc20f867080570004228805d0faa20442bb80010b0a3eb439980b3005602c401a851f004e02349008ac0806b2bac56e8449009e4804566402ba40215dc00085851f5a1ccc059862b0e7a1d0402e8d250c8e072401a8425016e2c3c56d895f15963edc0158449050e18a410c80bd018220e428e8521011e01fc3f9812b01320cc41978045018e1a9415c40b7893a03140138acc81672a3c5428027152102c658780f315b502be0168dfe815b190c02b40a7a49e073a052c7d923d1025e31585f10b5a166c2d592b68083025c020409fa4a6000204ec40323e1025e05b861c80df01bc3e74095883e10745414093805a15b2048c02d0029023e0da80f6811b189c8ed407580ea000a045c02d1d2502261e58460810b161c000401f803e031a041c3750e7a2192040c0b904562a0a03ec62b0be6019a03bc8351e1a103c44582a280bb0c84194805d155d01d6927800080bb01dc03e8001064e0ca41889253249e2ab45408ab9050e017428f807480ef0ca455d40758e42189403b885b00e901f6000864700021f6c02a407b8c5e007c90380c680f30f0420740778852498203ac0c50e4214ea037c5010fa101ae3ea800080cf191c93c40098c8a0024905402989c200a202ec5790051016e26d802880a71354014405189a600a2027c1b3021901361e880a6808f110c9784031864a019a010c7d51251002631586450062164478a86f50b723e240048020808b15cc301856e8083126430e40359a3a2a1a019c3d515fd00b62588028804b2834000401d8b0a000200cc3890715001628a8019005100060028bf1000100562e886010b9d003e1968443079e106c04f4005800a003c1278000801f0054000801d004a0204781890f0c4a0212002c02d002a0074012800100a601dc1e7841b000a02044d08a0b018e222c43a864b0002014c03b802513e2096c3cc834d01150016016845b00fa005400e80250002014c03b83cf0c9e00cc188800f0e8a27c411e87990f2218cc02280c725de01042fc862501160f340429249028e00142088407006a045c06d4045800200b403e8015003a00cc0298077004a0f3c32789f10f32096c0458041887e0cb43c8841b0f6a4bbc48487f10bfe21c414d886a8067003c327802d08b601f400a801d004a00040298077079e1d1418f87910066022c9248407019100b603e80150112013403c802d002a007422080250002014c03b83cf08363194040402d802a0074012800100a601dc1e78441005a031c9478041011500b60008025002a00740298077079e02fc38d871f06ce223c3f8888b10ea2174220808d050e1e4407887b90f6a1b543cc879b05aa32d4429873305da40bc02e8236805300a40168afc8053013c0238285009e011c0148045151a19fc13d8be2808f011c0148045151a0b1c0288ae6808f011c53a405180a203b43ec804e80a3013c3ec8af31546011c8f08305018d00a602787d90052016c027805117963eb422886470c5601ac339405b80de013c03a8a0d00b6209c78686431f722bcc7db805101da307203ac051104e3c3461b8c47192a)) (q (ReplayFast.packedGroup 5 0x4e0198f93006e00042d685ab085e006495292950826011a000c5ad0b5600d40198037018e01247c9800107e60fc45f8804b00250126021803919ce1522000c0350002131a023c01b00dd004e00a80130ae22a02005c00b257100a6016802380463bcc76f80291b3d008e011805100b6365a011cda900a63ba2005c00b24fd003601180690019000604b8000808b019c000402180420002021c063000101061078000807f0124000403da1fe000201dd09f000100e632f8000806f179c00040358be60002019c5f1000100c63158000805f1924000402d8cd6000200fc6650001006e3238000803310bc1be4007838200047d6920103920314003401580362a9400f8ae900322bfc000926f000610bc0658af5029618ac00a401980322a3c22f801f15d2006c5528001141a2b6c58780611f6e0c4403b92c08033007c574800124e2000c21b862f0372006c552864700322bd419c845719ba031c2c88040803f007c57f801b154a00040168a8f007a000c00c8af519ba013403680c6805b006c552801f00e62bfa00fc01f0006027c89a8a8e803f026c00040198032031c00f8cdd0005006622f8381000200f400c8003029600ec026878903e62ba200dc0010faa006c00087d5005e000c00080a7151e1f54835803115ea00b402e8933260100c600080a7151e1f548358799141a2b6c0a88031119621ec0a28ae91572034c016caff005a2bd41e4815104e207c4552888b20d6230c3cc80318002191c02a8091161d00b622f85c30002191c0198cdd226a2a945748055161e01c40168ed507b22ae2017ca1f0001009e6ba80bb0cfe20c4490882b0fe20db414683250422027421a84050382000478e878906fa0ddc02183c101ba191c3ea87cf04ba00ba003c027158e00040038a6b007a02545418013018e00040b78ac5045608ca003c02b004e2b1c00980c707aa164400085e70842001c54c92bf11163c345668d230c862b14139817b028e00e2003c00101724a3c0408a83000e2b12015c013018e478400040278002004c92680c6802f017423d40159a4a1f6433080a5210a388a009c0010c8e170c3ea8055159a083c045400f80fa0002004c02500021f542c2800924a601ec001801316022b74007805f006d003e0018af7001e2fc457540138002004c22180470026000432385850faa02142bb8839106e3c343f988c71116005c56d851f002a031c02f87b115a90056321814d005a005491c856a802f3c344458837118e004c0c380010b0a021400b8027006a031a013c05f0f622bd200bc013030e000400492530c8e1f542bb80270e66219400c8f0d11164afa009c1870c86) (q (ReplayFast.packedGroup 3 0x1c1400380cd0e2a0a0411140078b260032002c003221e02d401f4003804a00140048003013e2a82001c0091536110400e8015000a003c00183d50c4a1084232888d1e223d4418c4005801229fc002800f003a0054553851f000615dc0468a9900d62a6c550844107aa44d47548d63153a1c5c0138000800b007400a800714fd00060008035006602840058005006600dc020400b803600dc019803100d600ec3aa802110ca062a002c029000900060358043003a00d401b800100ea16b401980a10026002c225844f07de05fc008400b80663e4c01c85ad000200f42cd803100ba485400b80e1081218740058db10055) (ReplayFast.packedGroup 2 0x6b0086000c0d2800100620112000c003221e00043a78003005a0392000c01f000600bc0dd80050c3a000400385930b2a00b43b9800900ca021c181859d04350026042802d000a001c3b991c3001e007c001802f0376187417c859b0045001e00f8003005e06ec30e87550ec200042c9802f0e02)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31114 : (runProg 6 (evenMask 217) (s31114,get4 s31114 0) p31114).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h44 h60 h62 h64 h72 h80 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u126 := (R u62 Z3158 62)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s31114 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z4316,Z883,Z883⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5373 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2302 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3593,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1040,(R (R (R Z4752 u8 8) u20 20) u72 72),Z1040,Z1040⟩,⟨Z1659,Z6094,Z1659,Z1659⟩,⟨(R u49 Z2497 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3825,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1192,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z1857,Z6410,Z1857,Z1857⟩,(R u120 Z2661 120)⟩,⟨⟨Z562,Z4055,Z562,Z562⟩,⟨Z1360,(R Z5079 u20 20),Z1360,Z1360⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z6782 u16 16) u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z4387,Z929,Z929⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5513 u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R Z192 u72 72),Z3641,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1105,(R (R Z4773 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1750,Z6158,Z1750,Z1750⟩,⟨(R u113 Z2520 113),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z471,Z3879,Z471,Z471⟩,⟨(R u120 Z1236 120),Z4909,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u45 Z1885 45),Z6486,(R u45 Z1885 45),(R u45 Z1885 45)⟩,(R u62 Z2754 62)⟩,⟨⟨Z605,Z4124,Z605,Z605⟩,⟨Z1391,(R Z5157 u103 103),Z1391,Z1391⟩,⟨(R u106 Z2170 106),(R Z6856 u44 44),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R Z4483 u103 103),Z970,Z970⟩,⟨(R u29 Z1555 29),Z5658,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z264,Z3691,Z264,Z264⟩,⟨Z1134,(R (R Z4799 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1800,Z6258,Z1800,Z1800⟩,⟨(R u113 Z2552 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z3990 u8 8) u72 72),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1293 93),Z4954,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,(R Z6566 u64 64),Z1954,Z1954⟩,(R u127 (R u120 Z2818 120) 127)⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨Z1413,Z5225,Z1413,Z1413⟩,⟨(R u106 Z2188 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1024,(R Z4627 u103 103),Z1024,Z1024⟩,⟨(R Z1627 u16 16),Z6030,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2467,(R (R Z7434 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R Z297 u72 72),Z3765,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1154,(R (R Z4821 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1834,(R (R Z6334 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z7741 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z541,(R (R Z4014 u8 8) u72 72),Z541,Z541⟩,⟨Z1336,(R Z5013 u103 103),Z1336,Z1336⟩,⟨Z1976,(R Z6638 u44 44),Z1976,Z1976⟩,(R u120 Z2878 120)⟩,⟨⟨Z750,Z4210,Z750,Z750⟩,⟨Z1447,(R Z5313 u20 20),Z1447,Z1447⟩,⟨Z2237,(R Z7009 u44 44),Z2237,Z2237⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z905 u20 20),Z4334,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1487 93),(R Z5423 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3613,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1065,(R (R Z4756 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1197,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1197,Z1197⟩,⟨Z1861,Z6426,Z1861,Z1861⟩,(R Z2678 u124 124)⟩,⟨⟨Z567,Z4073,Z567,Z567⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6787 u16 16) u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,Z4398,Z934,Z934⟩,⟨(R u29 Z1508 29),(R Z5551 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7399 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,(R (R Z4778 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u106 Z1755 106),(R (R Z6173 u16 16) u80 80),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3938,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u120 Z1245 120),Z4922,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u109 Z1917 109),Z6502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2770⟩,⟨⟨(R Z612 u80 80),Z4134,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1395,(R Z5198 u20 20),Z1395,Z1395⟩,⟨(R u106 Z2175 106),(R Z6873 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 Z3043 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,(R Z4522 u103 103),Z984,Z984⟩,⟨(R u29 Z1567 29),(R Z5790 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z270 u8 8),Z3721,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1140,(R (R Z4803 u8 8) u72 72),Z1140,Z1140⟩,⟨(R Z1814 u103 103),Z6278,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z7538 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z513,(R (R Z3996 u8 8) u72 72),Z513,Z513⟩,⟨Z1310,Z4960,Z1310,Z1310⟩,⟨Z1961,Z6582,Z1961,Z1961⟩,(R u127 Z2831 127)⟩,⟨⟨Z696,Z4167,Z696,Z696⟩,⟨Z1419,Z5230,Z1419,Z1419⟩,⟨(R Z2210 u44 44),Z6951,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1028,(R (R (R Z4735 u8 8) u20 20) u72 72),Z1028,Z1028⟩,⟨(R (R Z1631 u16 16) u64 64),Z6046,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2475,(R (R Z7438 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z315,Z3794,Z315,Z315⟩,⟨Z1167,(R (R Z4829 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1845,Z6350,Z1845,Z1845⟩,⟨(R u113 Z2603 113),(R Z7758 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z545,(R (R (R Z4019 u8 8) u72 72) u103 103),Z545,Z545⟩,⟨Z1344,(R Z5057 u20 20),Z1344,Z1344⟩,⟨Z1996,Z6662,Z1996,Z1996⟩,(R u120 Z2882 120)⟩,⟨⟨(R Z773 u80 80),(R Z4223 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1456,(R Z5317 u20 20),Z1456,Z1456⟩,⟨(R u106 Z2270 106),(R (R Z7021 u44 44) u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z920,Z4350,Z920,Z920⟩,⟨(R u93 Z1493 93),(R Z5456 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z181,Z3618,Z181,Z181⟩,⟨(R u93 Z1082 93),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6126,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1201,(R (R Z4870 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1865,Z6442,Z1865,Z1865⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4080,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1380,Z5103,Z1380,Z1380⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6840,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3458,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z957 u20 20),Z4428,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1528 93),Z5602,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z7403 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3675,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1117,(R (R (R Z4786 u8 8) u20 20) u72 72),Z1117,Z1117⟩,⟨Z1770,Z6202,Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z496,(R (R Z3978 u8 8) u72 72),Z496,Z496⟩,⟨(R u29 Z1261 29),Z4927,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1936,Z6534,Z1936,Z1936⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z617 u80 80),Z4140,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1404,Z5211,Z1404,Z1404⟩,⟨(R u106 Z2179 106),(R (R Z6932 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨Z88,Z3505,Z88,Z88⟩,⟨Z1016,(R Z4558 u103 103),Z1016,Z1016⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5974,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2435,(R (R Z7425 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z283,Z3756,Z283,Z283⟩,⟨Z1145,(R (R Z4808 u8 8) u72 72),Z1145,Z1145⟩,⟨Z1819,(R (R Z6309 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2575,(R Z7681 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z522,(R (R Z4001 u8 8) u72 72),Z522,Z522⟩,⟨Z1321,Z4970,Z1321,Z1321⟩,⟨Z1968,(R Z6598 u64 64),Z1968,Z1968⟩,(R u120 Z2870 120)⟩,⟨⟨(R Z720 u80 80),(R Z4192 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u60 Z1426 60),Z5241,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2214 u44 44),Z6966,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R (R Z4739 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1645,Z6062,Z1645,Z1645⟩,⟨(R Z2484 u80 80),(R (R Z7442 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z319,Z3811,Z319,Z319⟩,⟨Z1175,(R (R Z4838 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1849,(R Z6374 u44 44),Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z550,(R (R Z4028 u8 8) u72 72),Z550,Z550⟩,⟨Z1349,Z5061,Z1349,Z1349⟩,⟨Z2001,Z6682,Z2001,Z2001⟩,(R u120 Z2886 120)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4262 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1464 u124 124),(R Z5330 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u106 Z2279 106),(R (R Z7071 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4378,Z924,Z924⟩,⟨Z1500,(R Z5473 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z188 u72 72),Z3633,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1095,(R (R Z4769 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1735,(R Z6142 u44 44),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1228,(R (R Z4889 u8 8) u72 72),Z1228,Z1228⟩,⟨Z1869,(R Z6466 u44 44),Z1869,Z1869⟩,(R u62 Z2742 62)⟩,⟨⟨Z595,Z4097,Z595,Z595⟩,⟨Z1384,Z5139,Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z6848,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3464,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,Z4446,Z962,Z962⟩,⟨(R u93 Z1534 93),Z5619,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3682,Z244,Z244⟩,⟨Z1124,(R (R (R Z4790 u8 8) u20 20) u72 72),Z1124,Z1124⟩,⟨Z1788,Z6238,Z1788,Z1788⟩,⟨(R u49 Z2532 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z3984 u8 8) u72 72),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1281 93),(R Z4939 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z6550,Z1946,Z1946⟩,(R (R Z2809 u56 56) u63 63)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4146,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1409,Z5216,Z1409,Z1409⟩,⟨(R u106 Z2184 106),(R (R Z6937 u16 16) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1020,(R Z4592 u103 103),Z1020,Z1020⟩,⟨(R u93 Z1593 93),Z6006,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7430 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,⟨Z1149,(R (R Z4816 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1825,(R (R (R Z6321 u16 16) u44 44) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2579 49),Z7733,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z530,(R (R Z4007 u8 8) u72 72),Z530,Z530⟩,⟨Z1329,Z4991,Z1329,Z1329⟩,⟨Z1972,Z6618,Z1972,Z1972⟩,(R u120 Z2874 120)⟩,⟨⟨(R Z745 u16 16),Z4201,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1441,(R Z5260 u103 103),Z1441,Z1441⟩,⟨Z2224,(R Z6994 u44 44),Z2224,Z2224⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,(R (R (R Z4743 u8 8) u72 72) u103 103),Z1036,Z1036⟩,⟨(R Z1655 u80 80),Z6078,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3820,Z340,Z340⟩,⟨Z1184,(R (R Z4843 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1853,Z6390,Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z7801 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z557,(R (R Z4032 u8 8) u72 72),Z557,Z557⟩,⟨Z1356,(R Z5073 u20 20),Z1356,Z1356⟩,⟨Z2031,(R (R Z6716 u16 16) u80 80),Z2031,Z2031⟩,(R u120 Z2892 120)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4280 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1471 29),(R Z5343 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z900,Z4318,Z900,Z900⟩,⟨(R u93 Z1484 93),(R Z5376 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2303 45),(R (R Z7189 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3594,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1041,(R (R Z4753 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3830,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1193,(R (R Z4853 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1858,Z6414,Z1858,Z1858⟩,(R u120 Z2666 120)⟩,⟨⟨Z563,Z4062,Z563,Z563⟩,⟨Z1362,Z5088,Z1362,Z1362⟩,⟨(R u120 Z2068 120),(R (R Z6783 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z930,Z4388,Z930,Z930⟩,⟨(R u29 Z1505 29),Z5515,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z193 u72 72),Z3642,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1106,(R (R Z4774 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1751,Z6162,Z1751,Z1751⟩,⟨(R u113 Z2521 113),(R (R (R Z7469 u16 16) u44 44) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z476,Z3881,Z476,Z476⟩,⟨Z1238,Z4910,Z1238,Z1238⟩,⟨(R u45 Z1886 45),(R Z6490 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,(R Z2757 u56 56)⟩,⟨⟨Z606,(R Z4126 u20 20),Z606,Z606⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨(R u106 Z2171 106),Z6857,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3037 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3493,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z972,(R Z4484 u103 103),Z972,Z972⟩,⟨(R u29 Z1556 29),(R Z5672 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z265,Z3716,Z265,Z265⟩,⟨Z1135,(R (R Z4800 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1811,Z6262,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z7489,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z3991 u8 8) u72 72),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1299 93),Z4955,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6570,Z1956,Z1956⟩,(R u120 Z2820 120)⟩,⟨⟨(R Z692 u16 16),(R Z4158 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨Z2189,(R (R Z6942 u16 16) u80 80),Z2189,Z2189⟩,(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R Z4628 u103 103),Z1025,Z1025⟩,⟨(R Z1628 u64 64),Z6034,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2469,(R (R Z7435 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z298,Z3773,Z298,Z298⟩,⟨Z1155,(R (R Z4826 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1837,(R (R Z6341 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2590 49),Z7742,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z542,(R (R Z4015 u8 8) u72 72),Z542,Z542⟩,⟨Z1337,(R Z5021 u103 103),Z1337,Z1337⟩,⟨Z1983,(R (R Z6650 u44 44) u64 64),Z1983,Z1983⟩,(R u120 Z2879 120)⟩,⟨⟨Z767,Z4211,Z767,Z767⟩,⟨Z1450,(R Z5314 u20 20),Z1450,Z1450⟩,⟨Z2238,Z7011,Z2238,Z2238⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z906 u20 20),Z4336,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1489 93),Z5432,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z175,Z3614,Z175,Z175⟩,⟨(R u93 Z1070 93),(R (R Z4757 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6114,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1198,(R (R Z4862 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1862,Z6430,Z1862,Z1862⟩,(R u49 Z2682 49)⟩,⟨⟨Z568,Z4074,Z568,Z568⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2083,(R (R Z6791 u16 16) u80 80),Z2083,Z2083⟩,(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,Z4402,Z936,Z936⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5587,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z7400 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z218,Z3651,Z218,Z218⟩,⟨Z1113,(R (R Z4779 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u106 Z1756 106),Z6178,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2525 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z491,(R (R Z3974 u8 8) u72 72),Z491,Z491⟩,⟨Z1254,Z4923,Z1254,Z1254⟩,⟨(R Z1920 u103 103),Z6514,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z613 u80 80),Z4136,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1396,Z5208,Z1396,Z1396⟩,⟨(R u106 Z2176 106),Z6892,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3044 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z985,(R Z4523 u103 103),Z985,Z985⟩,⟨(R u93 Z1580 93),Z5954,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R Z273 u8 8),Z3724,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1142,(R (R Z4804 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1815,(R (R Z6294 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2557 113),(R (R Z7551 u44 44) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,(R (R Z3997 u8 8) u72 72),Z518,Z518⟩,⟨Z1311,Z4966,Z1311,Z1311⟩,⟨Z1962,Z6586,Z1962,Z1962⟩,(R u120 Z2867 120)⟩,⟨⟨Z714,Z4168,Z714,Z714⟩,⟨(R u60 Z1420 60),Z5237,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2211 u44 44),Z6954,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R (R Z4736 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1632 u16 16) u64 64),Z6050,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2478,(R (R Z7439 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z316,Z3795,Z316,Z316⟩,⟨Z1169,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1169,Z1169⟩,⟨Z1846,Z6354,Z1846,Z1846⟩,⟨(R u113 Z2604 113),(R Z7769 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z546,(R (R (R Z4020 u8 8) u72 72) u103 103),Z546,Z546⟩,⟨Z1345,Z5058,Z1345,Z1345⟩,⟨Z1998,Z6666,Z1998,Z1998⟩,(R u120 Z2883 120)⟩,⟨⟨(R Z774 u80 80),(R Z4224 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1461 u124 124),(R Z5318 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u106 Z2272 106),(R Z7026 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z921,Z4369,Z921,Z921⟩,⟨(R u93 Z1494 93),Z5458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z7277 u44 44) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z182,Z3619,Z182,Z182⟩,⟨(R u93 Z1083 93),(R (R Z4762 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,(R (R Z4871 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1866,Z6454,Z1866,Z1866⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4088,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1381,Z5106,Z1381,Z1381⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6841 u44 44),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2982 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z958 u20 20),Z4436,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1529 93),Z5603,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3677,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1119,(R (R (R Z4787 u8 8) u20 20) u72 72),Z1119,Z1119⟩,⟨Z1782,Z6210,Z1782,Z1782⟩,⟨(R u49 Z2529 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z497,(R (R Z3980 u8 8) u72 72),Z497,Z497⟩,⟨(R u29 Z1266 29),Z4928,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1937,Z6538,Z1937,Z1937⟩,Z2787⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4142,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1406,Z5212,Z1406,Z1406⟩,⟨(R u106 Z2180 106),(R (R Z6934 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,(R Z4560 u103 103),Z1017,Z1017⟩,⟨(R u93 Z1590 93),Z5990,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7426 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z290,Z3758,Z290,Z290⟩,⟨Z1146,(R (R Z4813 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1821,(R (R Z6310 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2576 49),(R Z7686 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z524,(R (R Z4004 u8 8) u72 72),Z524,Z524⟩,⟨Z1322,(R Z4971 u103 103),Z1322,Z1322⟩,⟨Z1969,(R Z6602 u44 44),Z1969,Z1969⟩,(R u120 Z2871 120)⟩,⟨⟨(R Z721 u80 80),Z4194,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u60 Z1429 60),Z5249,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2217,(R Z6970 u64 64),Z2217,Z2217⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1033,(R (R Z4740 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1650,Z6066,Z1650,Z1650⟩,⟨(R Z2485 u80 80),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z320,Z3813,Z320,Z320⟩,⟨Z1179,(R (R Z4839 u8 8) u72 72),Z1179,Z1179⟩,⟨Z1850,Z6378,Z1850,Z1850⟩,⟨(R u113 Z2614 113),(R Z7786 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,(R (R Z4029 u8 8) u72 72),Z551,Z551⟩,⟨Z1353,Z5064,Z1353,Z1353⟩,⟨Z2002,(R Z6686 u64 64),Z2002,Z2002⟩,(R u120 Z2888 120)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4265 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1465 u124 124),(R (R Z5332 u20 20) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u106 Z2281 106),(R (R Z7073 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z925,Z4384,Z925,Z925⟩,⟨(R u29 Z1501 29),(R Z5482 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3635,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1096,(R (R Z4770 u8 8) u72 72),Z1096,Z1096⟩,⟨(R Z1736 u42 42),Z6146,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2517 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,⟨Z1229,Z4904,Z1229,Z1229⟩,⟨Z1870,Z6470,Z1870,Z1870⟩,(R u62 Z2743 62)⟩,⟨⟨Z599,Z4098,Z599,Z599⟩,⟨Z1385,(R Z5140 u103 103),Z1385,Z1385⟩,⟨(R u106 Z2164 106),(R Z6849 u44 44),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,Z4450,Z967,Z967⟩,⟨(R Z1552 u126 126),(R Z5626 u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2384 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z247,Z3684,Z247,Z247⟩,⟨Z1127,(R (R (R (R Z4791 u8 8) u20 20) u72 72) u103 103),Z1127,Z1127⟩,⟨Z1789,Z6242,Z1789,Z1789⟩,⟨(R u113 Z2549 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z3986 u8 8) u20 20) u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1286 93),(R Z4941 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z6554,Z1948,Z1948⟩,(R Z2810 u56 56)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4147,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1410,Z5222,Z1410,Z1410⟩,⟨(R u106 Z2185 106),(R (R Z6938 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3533,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6010,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7431 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3762,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1151,(R (R Z4817 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1828,(R (R (R Z6322 u16 16) u44 44) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z7734 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z531,(R (R Z4008 u8 8) u72 72),Z531,Z531⟩,⟨Z1330,Z4993,Z1330,Z1330⟩,⟨Z1973,Z6622,Z1973,Z1973⟩,(R u120 Z2875 120)⟩,⟨⟨(R Z746 u16 16),Z4202,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1442,(R Z5277 u103 103),Z1442,Z1442⟩,⟨Z2225,Z6996,Z2225,Z2225⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z139,Z3579,Z139,Z139⟩,⟨Z1037,(R (R Z4745 u8 8) u72 72),Z1037,Z1037⟩,⟨(R Z1656 u80 80),Z6082,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2491 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z343,Z3821,Z343,Z343⟩,⟨Z1186,(R (R Z4844 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1854,Z6394,Z1854,Z1854⟩,⟨Z2628,(R (R Z7802 u44 44) u64 64),Z2628,Z2628⟩⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,⟨Z1357,(R Z5074 u20 20),Z1357,Z1357⟩,⟨Z2032,(R Z6730 u64 64),Z2032,Z2032⟩,Z2893⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4313,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5353 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z7082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3363,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z901,Z4319,Z901,Z901⟩,⟨(R u93 Z1485 93),Z5418,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2306 45),(R (R Z7190 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3595,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1042,(R (R Z4754 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6102,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3854,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1195,(R (R Z4854 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1859,Z6418,Z1859,Z1859⟩,(R u120 Z2667 120)⟩,⟨⟨Z564,Z4066,Z564,Z564⟩,⟨Z1363,Z5089,Z1363,Z1363⟩,⟨(R u120 Z2070 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨Z932,(R Z4390 u103 103),Z932,Z932⟩,⟨(R u29 Z1506 29),(R Z5524 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7308,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z194,Z3644,Z194,Z194⟩,⟨Z1107,(R (R Z4775 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u106 Z1752 106),(R Z6165 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2522,(R (R (R Z7470 u16 16) u44 44) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z483 u42 42),Z3899,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u120 Z1240 120),Z4915,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u109 Z1905 109),Z6494,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2763 120)⟩,⟨⟨Z607,Z4130,Z607,Z607⟩,⟨Z1393,(R Z5166 u103 103),Z1393,Z1393⟩,⟨(R u106 Z2173 106),(R Z6863 u44 44),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3038 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,Z4514,Z979,Z979⟩,⟨(R u29 Z1564 29),(R Z5726 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z267,Z3718,Z267,Z267⟩,⟨Z1137,(R (R Z4801 u8 8) u72 72),Z1137,Z1137⟩,⟨(R Z1812 u103 103),(R Z6266 u44 44),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z7497,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z506,(R (R Z3992 u8 8) u72 72),Z506,Z506⟩,⟨Z1304,Z4957,Z1304,Z1304⟩,⟨Z1957,(R Z6574 u44 44),Z1957,Z1957⟩,(R u127 (R u120 Z2822 120) 127)⟩,⟨⟨(R Z694 u16 16),(R Z4159 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1416,(R Z5227 u103 103),Z1416,Z1416⟩,⟨Z2204,(R (R Z6944 u16 16) u80 80),Z2204,Z2204⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1026,(R (R Z4733 u8 8) u72 72),Z1026,Z1026⟩,⟨(R (R Z1629 u16 16) u64 64),Z6038,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2472,(R (R Z7436 u16 16) u80 80),Z2472,Z2472⟩⟩,⟨⟨(R Z299 u72 72),Z3774,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1158,(R (R Z4827 u8 8) u72 72),Z1158,Z1158⟩,⟨(R Z1839 u44 44),(R (R Z6342 u16 16) u80 80),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2591 49),(R Z7748 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z543,(R (R Z4016 u8 8) u72 72),Z543,Z543⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨Z1984,Z6654,Z1984,Z1984⟩,(R u120 Z2880 120)⟩,⟨⟨(R Z771 u80 80),Z4217,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1451,(R Z5315 u20 20),Z1451,Z1451⟩,⟨Z2241,(R Z7016 u44 44),Z2241,Z2241⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z907 u20 20),(R Z4338 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1490 93),Z5434,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z176,Z3615,Z176,Z176⟩,⟨(R u93 Z1076 93),(R (R Z4758 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6118,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3861,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1199,(R (R Z4863 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1863,Z6434,Z1863,Z1863⟩,(R u113 Z2708 113)⟩,⟨⟨Z573,Z4075,Z573,Z573⟩,⟨Z1374,(R Z5094 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2095 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u62 Z2953 62)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3455,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,Z4422,Z953,Z953⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5593,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2357 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3656,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1114,(R (R (R Z4784 u8 8) u20 20) u72 72),Z1114,Z1114⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨(R u49 Z2526 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3975 u8 8) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1255 29),Z4925,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1924,Z6518,Z1924,Z1924⟩,(R u120 Z2773 120)⟩,⟨⟨(R Z614 u80 80),Z4138,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1401,Z5209,Z1401,Z1401⟩,⟨(R u106 Z2177 106),Z6896,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨(R u93 Z1581 93),Z5958,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z1143,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1143,Z1143⟩,⟨(R Z1817 u103 103),(R (R Z6298 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z7565 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,(R (R Z3998 u8 8) u72 72),Z519,Z519⟩,⟨Z1316,Z4967,Z1316,Z1316⟩,⟨Z1963,Z6590,Z1963,Z1963⟩,(R u120 Z2868 120)⟩,⟨⟨(R Z718 u80 80),Z4170,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u60 Z1423 60),Z5238,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2212 u44 44),(R Z6958 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,(R (R Z4737 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1637,Z6054,Z1637,Z1637⟩,⟨Z2482,(R (R Z7440 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨Z317,Z3799,Z317,Z317⟩,⟨Z1170,(R (R Z4832 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1847,Z6362,Z1847,Z1847⟩,⟨(R u113 Z2605 113),Z7770,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z547,(R (R Z4025 u8 8) u72 72),Z547,Z547⟩,⟨Z1347,Z5059,Z1347,Z1347⟩,⟨Z1999,(R Z6670 u64 64),Z1999,Z1999⟩,(R u120 Z2884 120)⟩,⟨⟨Z776,(R Z4254 u20 20),Z776,Z776⟩,⟨(R Z1462 u124 124),(R (R Z5319 u20 20) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2275,(R Z7030 u64 64),Z2275,Z2275⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z4370,Z922,Z922⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z7291 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z183,Z3620,Z183,Z183⟩,⟨(R u93 Z1088 93),(R (R Z4763 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1733 u42 42),Z6134,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2514 113),(R (R (R Z7461 u16 16) u44 44) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z4877 u8 8) u72 72) u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z1867,Z6458,Z1867,Z1867⟩,(R Z2731 u125 125)⟩,⟨⟨Z593,(R Z4091 u103 103),Z593,Z593⟩,⟨Z1382,Z5109,Z1382,Z1382⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6842,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R u106 Z2992 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z959 u20 20),(R Z4438 u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1531 93),Z5608,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3679,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1120,(R (R (R Z4788 u8 8) u20 20) u72 72),Z1120,Z1120⟩,⟨Z1783,Z6218,Z1783,Z1783⟩,⟨(R u49 Z2530 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z3982 u8 8) u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1267 29),(R Z4929 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1940,(R Z6542 u44 44),Z1940,Z1940⟩,Z2806⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4143,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1407,Z5213,Z1407,Z1407⟩,⟨(R u106 Z2182 106),(R (R Z6935 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3519,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z4589 u103 103),Z1018,Z1018⟩,⟨(R u93 Z1591 93),Z5994,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z7427 u16 16) u44 44) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z1147,(R (R Z4814 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1822,(R (R Z6314 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2577 49),(R Z7704 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z525,(R (R Z4005 u8 8) u72 72),Z525,Z525⟩,⟨Z1323,Z4979,Z1323,Z1323⟩,⟨Z1970,Z6606,Z1970,Z1970⟩,(R u120 Z2872 120)⟩,⟨⟨Z722,Z4196,Z722,Z722⟩,⟨(R u60 Z1432 60),(R Z5250 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2220,Z6974,Z2220,Z2220⟩,(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1034,(R (R Z4741 u8 8) u72 72),Z1034,Z1034⟩,⟨(R Z1653 u80 80),Z6070,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2486 u80 80),(R (R Z7444 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z321 u8 8),Z3816,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1180,(R (R Z4840 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1851,Z6382,Z1851,Z1851⟩,⟨(R u113 Z2615 113),(R Z7797 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z555,(R (R Z4030 u8 8) u72 72),Z555,Z555⟩,⟨Z1354,(R Z5065 u103 103),Z1354,Z1354⟩,⟨Z2003,Z6690,Z2003,Z2003⟩,(R u120 Z2889 120)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4268 u20 20),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1468 29),(R Z5341 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2283 106),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z4385,Z926,Z926⟩,⟨(R u29 Z1502 29),Z5511,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7299 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R Z190 u72 72),Z3637,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1099,(R (R Z4771 u8 8) u72 72),Z1099,Z1099⟩,⟨(R Z1737 u42 42),Z6150,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2518 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,⟨(R u120 Z1231 120),(R Z4905 u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1871,Z6474,Z1871,Z1871⟩,(R u62 Z2751 62)⟩,⟨⟨Z600,Z4103,Z600,Z600⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨(R u106 Z2165 106),Z6850,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u60 Z3007 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,Z4470,Z968,Z968⟩,⟨Z1553,Z5654,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z255,Z3689,Z255,Z255⟩,⟨Z1132,(R (R (R Z4793 u8 8) u20 20) u72 72),Z1132,Z1132⟩,⟨Z1791,Z6246,Z1791,Z1791⟩,⟨(R u113 Z2550 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,(R (R (R Z3988 u8 8) u20 20) u72 72),Z502,Z502⟩,⟨(R u93 Z1287 93),(R Z4943 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z6558,Z1949,Z1949⟩,(R u127 (R u120 Z2815 120) 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4148,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1411,Z5223,Z1411,Z1411⟩,⟨(R u106 Z2186 106),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1022,Z4603,Z1022,Z1022⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6014,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7432 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R Z295 u72 72),Z3763,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1152,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1152,Z1152⟩,⟨Z1830,(R (R Z6326 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u49 Z2587 49),Z7735,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,(R (R Z4012 u8 8) u72 72),Z536,Z536⟩,⟨Z1333,Z5003,Z1333,Z1333⟩,⟨Z1974,(R Z6626 u64 64),Z1974,Z1974⟩,(R u120 Z2876 120)⟩,⟨⟨(R Z747 u16 16),Z4204,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1444,Z5279,Z1444,Z1444⟩,⟨Z2235,(R Z7000 u64 64),Z2235,Z2235⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z1038,(R (R Z4746 u8 8) u72 72),Z1038,Z1038⟩,⟨(R Z1657 u80 80),Z6086,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2493 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3823,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1187,(R (R Z4849 u8 8) u72 72),Z1187,Z1187⟩,⟨Z1855,(R Z6398 u64 64),Z1855,Z1855⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,⟨Z1358,(R Z5076 u20 20),Z1358,Z1358⟩,⟨Z2035,(R (R Z6749 u16 16) u80 80),Z2035,Z2035⟩,(R u49 Z2895 49)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1475 29),(R (R Z5355 u20 20) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),Z7091,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z904 u20 20),Z4322,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1486 93),Z5422,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7191 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3596,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1044 29),(R (R Z4755 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6106,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3858,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1196,(R (R Z4859 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1860,(R Z6422 u44 44),Z1860,Z1860⟩,(R u120 Z2673 120)⟩,⟨⟨Z565,Z4070,Z565,Z565⟩,⟨Z1368,Z5090,Z1368,Z1368⟩,⟨(R u120 Z2073 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R Z2942 u125 125)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z4392 u103 103),Z933,Z933⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5533,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2338 45),(R (R Z7382 u44 44) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1108,Z1108⟩,⟨(R u106 Z1753 106),(R Z6166 u64 64),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2523 49),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z488,Z3907,Z488,Z488⟩,⟨(R u120 Z1242 120),(R Z4921 u20 20),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z1906 109),Z6498,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2764 120)⟩,⟨⟨Z611,Z4132,Z611,Z611⟩,⟨Z1394,(R Z5193 u20 20),Z1394,Z1394⟩,⟨(R u106 Z2174 106),(R (R Z6868 u44 44) u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 Z3042 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3496,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z4521 u103 103),Z983,Z983⟩,⟨(R u29 Z1565 29),(R Z5762 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z268 u8 8),Z3719,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1138,(R (R Z4802 u8 8) u72 72),Z1138,Z1138⟩,⟨(R Z1813 u103 103),Z6270,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z7500 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z512,(R (R Z3994 u8 8) u72 72),Z512,Z512⟩,⟨Z1307,(R Z4958 u103 103),Z1307,Z1307⟩,⟨Z1960,Z6578,Z1960,Z1960⟩,(R u127 Z2828 127)⟩,⟨⟨(R Z695 u16 16),(R Z4160 u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1417 60),Z5229,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2209,Z2209⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R (R Z4734 u8 8) u72 72),Z1027,Z1027⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6042 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2473,(R (R (R Z7437 u16 16) u44 44) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1160,(R (R Z4828 u8 8) u72 72),Z1160,Z1160⟩,⟨(R Z1840 u44 44),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2602 113),(R Z7749 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z544,(R (R (R Z4018 u8 8) u72 72) u103 103),Z544,Z544⟩,⟨Z1342,(R Z5030 u103 103),Z1342,Z1342⟩,⟨Z1987,Z6658,Z1987,Z1987⟩,(R u120 Z2881 120)⟩,⟨⟨(R Z772 u80 80),Z4220,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1453,(R Z5316 u20 20),Z1453,Z1453⟩,⟨(R u106 Z2269 106),(R Z7017 u44 44),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,(R Z4340 u103 103),Z908,Z908⟩,⟨(R u93 Z1491 93),Z5455,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z177,Z3616,Z177,Z177⟩,⟨(R u93 Z1077 93),(R (R Z4759 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6122,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3864,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1200,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1200,Z1200⟩,⟨Z1864,Z6438,Z1864,Z1864⟩,(R u113 Z2713 113)⟩,⟨⟨Z579,Z4078,Z579,Z579⟩,⟨Z1377,Z5102,Z1377,Z1377⟩,⟨(R u45 Z2096 45),Z6839,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3456,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,Z4426,Z954,Z954⟩,⟨(R u93 Z1527 93),Z5599,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1116,(R (R (R Z4785 u8 8) u20 20) u72 72),Z1116,Z1116⟩,⟨Z1765,Z6198,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z3976 u8 8) u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1260 29),Z4926,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1934,(R Z6530 u64 64),Z1934,Z1934⟩,(R u120 Z2776 120)⟩,⟨⟨Z615,Z4139,Z615,Z615⟩,⟨Z1402,Z5210,Z1402,Z1402⟩,⟨(R u106 Z2178 106),(R Z6900 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z3054 60)⟩⟩,⟨⟨⟨Z87,Z3503,Z87,Z87⟩,⟨Z988,Z4556,Z988,Z988⟩,⟨(R u93 Z1582 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7424 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z282,Z3735,Z282,Z282⟩,⟨Z1144,(R (R Z4807 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1818,(R (R Z6302 u16 16) u80 80),Z1818,Z1818⟩,⟨Z2574,Z7662,Z2574,Z2574⟩⟩,⟨⟨Z521,(R (R Z4000 u8 8) u72 72),Z521,Z521⟩,⟨Z1317,Z4969,Z1317,Z1317⟩,⟨Z1966,Z6594,Z1966,Z1966⟩,(R u120 Z2869 120)⟩,⟨⟨(R Z719 u80 80),Z4171,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1425,(R Z5239 u103 103),Z1425,Z1425⟩,⟨(R Z2213 u44 44),Z6962,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z4738 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1639,Z6058,Z1639,Z1639⟩,⟨(R Z2483 u80 80),(R (R Z7441 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z318,Z3800,Z318,Z318⟩,⟨Z1172,(R (R Z4833 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1848,Z6366,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R Z7776 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z548,(R (R Z4027 u8 8) u72 72),Z548,Z548⟩,⟨Z1348,Z5060,Z1348,Z1348⟩,⟨Z2000,Z6674,Z2000,Z2000⟩,(R u120 Z2885 120)⟩,⟨⟨Z830,(R Z4256 u20 20),Z830,Z830⟩,⟨(R Z1463 u124 124),(R Z5321 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2277,(R (R Z7070 u16 16) u80 80),Z2277,Z2277⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z923,Z4374,Z923,Z923⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5465 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z3632,Z187,Z187⟩,⟨Z1091,(R (R (R Z4768 u8 8) u20 20) u72 72),Z1091,Z1091⟩,⟨(R Z1734 u42 42),Z6138,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2515 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z4878 u8 8) u72 72) u103 103),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z1868,Z6462,Z1868,Z1868⟩,Z2734⟩,⟨⟨Z594,(R Z4092 u103 103),Z594,Z594⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨(R u109 Z2121 109),(R Z6847 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z960 u20 20),(R Z4440 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1532 93),(R Z5609 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,(R (R Z7408 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1122,(R (R (R Z4789 u8 8) u20 20) u72 72),Z1122,Z1122⟩,⟨Z1787,(R (R Z6234 u16 16) u80 80),Z1787,Z1787⟩,⟨(R u49 Z2531 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z499,(R (R Z3983 u8 8) u72 72),Z499,Z499⟩,⟨Z1278,(R Z4938 u20 20),Z1278,Z1278⟩,⟨Z1943,Z6546,Z1943,Z1943⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4144,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1408,(R Z5214 u103 103),Z1408,Z1408⟩,⟨(R u106 Z2183 106),(R (R Z6936 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R Z4591 u103 103),Z1019,Z1019⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5998,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z7429 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨Z1148,(R (R Z4815 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1824,(R (R Z6318 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2578 49),(R Z7705 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z528,(R (R Z4006 u8 8) u72 72),Z528,Z528⟩,⟨Z1327,Z4980,Z1327,Z1327⟩,⟨Z1971,Z6614,Z1971,Z1971⟩,(R u120 Z2873 120)⟩,⟨⟨Z724,Z4198,Z724,Z724⟩,⟨Z1440,Z5259,Z1440,Z1440⟩,⟨Z2223,(R Z6981 u64 64),Z2223,Z2223⟩,(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R (R Z4742 u8 8) u72 72),Z1035,Z1035⟩,⟨Z1654,(R Z6074 u44 44),Z1654,Z1654⟩,⟨(R Z2487 u80 80),(R (R Z7445 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z323 u8 8),Z3818,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1181,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1181,Z1181⟩,⟨Z1852,Z6386,Z1852,Z1852⟩,⟨(R u113 Z2616 113),(R Z7798 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z556,(R (R Z4031 u8 8) u72 72),Z556,Z556⟩,⟨Z1355,Z5067,Z1355,Z1355⟩,⟨Z2030,Z6694,Z2030,Z2030⟩,(R u120 Z2890 120)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4273 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1469 29),(R Z5342 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u124 124),(R (R Z7080 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,Z4386,Z927,Z927⟩,⟨(R u29 Z1503 29),Z5512,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z191,Z3639,Z191,Z191⟩,⟨Z1102,(R (R Z4772 u8 8) u72 72),Z1102,Z1102⟩,⟨(R u106 Z1749 106),Z6154,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2519 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z470,Z3878,Z470,Z470⟩,⟨(R u120 Z1234 120),Z4906,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u45 Z1873 45),Z6478,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u62 Z2752 62)⟩,⟨⟨Z601,Z4123,Z601,Z601⟩,⟨Z1390,Z5148,Z1390,Z1390⟩,⟨(R u106 Z2166 106),(R Z6855 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4478,Z969,Z969⟩,⟨(R u29 Z1554 29),(R Z5655 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z256,Z3690,Z256,Z256⟩,⟨Z1133,(R (R (R Z4794 u8 8) u20 20) u72 72),Z1133,Z1133⟩,⟨Z1799,Z6254,Z1799,Z1799⟩,⟨(R u113 Z2551 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z3989 u8 8) u72 72),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1292 93),Z4952,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6562,Z1951,Z1951⟩,(R u120 Z2817 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4152,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u106 Z2187 106),(R (R Z6940 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R Z4626 u103 103),Z1023,Z1023⟩,⟨Z1606,(R Z6026 u64 64),Z1606,Z1606⟩,⟨Z2466,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R Z296 u72 72),Z3764,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1153,(R (R Z4820 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1831,(R (R Z6330 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z7740 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z539,(R (R Z4013 u8 8) u72 72),Z539,Z539⟩,⟨Z1335,(R Z5004 u103 103),Z1335,Z1335⟩,⟨Z1975,(R Z6630 u44 44),Z1975,Z1975⟩,(R u120 Z2877 120)⟩,⟨⟨(R Z748 u16 16),Z4206,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1445,(R Z5286 u103 103),Z1445,Z1445⟩,⟨Z2236,(R Z7008 u64 64),Z2236,Z2236⟩,Z3318⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3591,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1039,(R (R Z4751 u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1658 u80 80),Z6090,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2494 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3824,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1190,(R (R Z4850 u8 8) u72 72),Z1190,Z1190⟩,⟨Z1856,Z6402,Z1856,Z1856⟩,(R u120 Z2660 120)⟩,⟨⟨Z561,Z4054,Z561,Z561⟩,⟨Z1359,(R Z5078 u20 20),Z1359,Z1359⟩,⟨Z2041,(R (R Z6764 u16 16) u80 80),Z2041,Z2041⟩,(R u49 Z2902 49)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4315,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5363 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),(R Z7144 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31114 ok31114)
