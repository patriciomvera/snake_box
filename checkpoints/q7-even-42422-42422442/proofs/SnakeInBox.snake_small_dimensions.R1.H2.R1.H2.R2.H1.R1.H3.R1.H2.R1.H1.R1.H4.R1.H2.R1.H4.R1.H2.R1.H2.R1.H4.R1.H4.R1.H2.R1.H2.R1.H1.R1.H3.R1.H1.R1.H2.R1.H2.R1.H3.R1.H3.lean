import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s31824 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473755) (lf 78074720927756) (lf 90117)) (node (lf 1417261) (lf 918828887084204048) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7084369473998944649260) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 1130500273023090702) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 810737553325326360) (lf 8707655914397899292686) (lf 13624254603)) (node (lf 4362477613) (lf 7379409281792660979736) (lf 4362477613) (lf 4362477613)) (node (lf 131955422757064) (lf 131953073193006) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129722695729) (lf 15973179502) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 1144008874291871788) (lf 11811881008) (lf 117108257235091)) (node (lf 1499317) (lf 9372026936926361485336) (lf 1499317) (lf 1499317)) (node (lf 12691792317210438467608) (lf 9371954895824997842998) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 958573) (lf 138001997561926) (lf 958573) (lf 958573))) (node (node (lf 10478164998020038606860) (lf 1080976073842098252) (lf 1107982273275953200) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 7895990176750040891422) (lf 12819292335) (lf 12819292335)) (node (lf 15101313232) (lf 9372026971011221946454) (lf 15101313232) (lf 15101313232)) (node (lf 3457325) (lf 13288669254) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3195245) (lf 114358605185036) (lf 1335443)) (node (lf 103915728511117) (lf 918833285130780688) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980235) (lf 8265042159511796252716) (lf 13758980235) (lf 13758980235)) (node (lf 7584194637) (lf 1130494775867523092) (lf 7584194637) (lf 7584194637))) (node (node (lf 112710479093893) (lf 711654507528044572) (lf 134150351650836) (lf 112710479093893)) (node (lf 131954281685164) (lf 95667712540696) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762089264516544363790356) (lf 7822320306140008218676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 1130500274633703462) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 135253218738246) (lf 7822230220957683957892)) (node (lf 1548467) (lf 7084333436405832597532) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 8855392024062220468288) (lf 2056415) (lf 2056415)) (node (lf 925793) (lf 1130533264412213352) (lf 925793) (lf 925793))) (node (node (lf 855771350710796430) (lf 963886874261880899) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 9371765731446508404766) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 107762542510148) (lf 1892515) (lf 1892515)) (node (lf 3359035) (lf 1107975677414391844) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3219847) (lf 8707908114877520871436) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 918844280247222288) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 9371900847131911159852) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 1130500273559961622) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 6493992586751244533782) (lf 95667109314694)) (node (lf 12148170901) (lf 100065759117336) (lf 12148170901) (lf 12148170901)) (node (lf 65426915254343) (lf 9371900851529957670964) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852679253) (lf 1130538757541249062) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615985488019) (lf 1144014369366499382) (lf 135255768875116) (lf 100615985488019)) (node (lf 4362575925) (lf 105563585773596) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 139651399532616) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 9530572814) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 819738698689216528) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 8265060166213724373022) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 10403020812) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 1062946278210371632) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 105557613084688) (lf 108861181181966) (lf 13355835527)) (node (lf 131404458745999) (lf 1080987063388209168) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 7822284274044454305838) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 16845684774) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 11006574628) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 112160387203096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999917328870719638) (lf 8265060179407863906358) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783959) (lf 1130538758212337712) (lf 17114783959) (lf 17114783959))) (node (node (lf 153937533673492) (lf 13423108168) (lf 8707655927592038826022) (lf 153937533673492)) (node (lf 864795044384964764) (lf 8855392004271011168284) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321431) (lf 9371954907919625748556) (lf 15101321431) (lf 15101321431)) (node (lf 3440925) (lf 1062930885047582740) (lf 3440925) (lf 3440925))) (node (node (lf 8486322024707295297670) (lf 1080949679992307728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 9371954882630858309662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798663) (lf 1062934733606715404) (lf 7986798663) (lf 7986798663)) (node (lf 3375445) (lf 1098987169857306694) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 82472767504396) (lf 1106053)) (node (lf 59926403915789) (lf 1080958476085461008) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 8855256905078282829868) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 1130512367651176462) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 900809545872900120) (lf 1071934784022446094) (lf 1155085)) (node (lf 62125695672337) (lf 8264852997332330070040) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 8855401021365870575662) (lf 14430150867) (lf 14430150867)) (node (lf 7584161873) (lf 16846340214) (lf 7584161873) (lf 7584161873))) (node (node (lf 86321931657349) (lf 900815593925050414) (lf 134152230699056) (lf 86321931657349)) (node (lf 12953493657) (lf 7526983236581629083676) (lf 12953493657) (lf 12953493657)) (node (lf 778323) (lf 9371846814931498893376) (lf 778323) (lf 778323)) (node (lf 14093884494345342271550) (lf 1071965573368102982) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 990878240020267148) (lf 14362632278) (lf 9076843028238220197958) (lf 990878240020267148)) (node (lf 17114325167) (lf 7379508364282998194206) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 85221681725454) (lf 942183) (lf 942183)) (node (lf 3506479) (lf 15838806124) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3162479) (lf 130851279847436) (lf 1409392645)) (node (lf 130303739076749) (lf 1144013269854748688) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 7822338316140471222316) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1130512368053829652) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918820095354028164) (lf 783715955829489692) (lf 9076536755975767752724) (lf 918820095354028164)) (node (lf 16308936883) (lf 8855220865286147522584) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 112162266251316) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 1130512369261789222) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 134154378182736) (lf 47830836387863)) (node (lf 1564851) (lf 9371729701549977747484) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 9371909865326282195008) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 1130537662727225452) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140077751713934) (lf 1144031961552699459) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 7822284265248361283614) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 16845439064) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 936839991085629478) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 82472901722126) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 13690830864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629957) (lf 9371954890327439704108) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574767) (lf 85222218203158) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854093) (lf 774708756708950046) (lf 9076590800270807924758) (lf 26939175854093)) (node (lf 12685058197) (lf 8855256894083166552088) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038939215151174) (lf 9371954894725486215220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 1130512369932877872) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 12885450816) (lf 6494001601647080685604) (lf 118209782210711)) (node (lf 4094074925) (lf 8855301932278463594524) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 8265105225299742343240) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 882783601417551886) (lf 3375377) (lf 3375377))) (node (node (lf 1026915284114751620) (lf 963853888912556048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 117658348077086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1130494775330652172) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 936856483760046148) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7305658333200028598407) (lf 548880) (lf 129751902421006) (lf 7305658333200028598407)) (node (lf 8781505959783715651726) (lf 6346382606463792283672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 109962840309806) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 16845930564) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 134151425392676) (lf 14161436819)) (node (lf 12282388647) (lf 116558433779736) (lf 12282388647) (lf 12282388647)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 1130517868833275972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10268876937) (lf 1008916280780783688) (lf 7305793455477668479024) (lf 10268876937)) (node (lf 4362592287) (lf 9371954881531346681884) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 139652204838996) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 747680010642702358) (lf 3359007) (lf 3359007))) (node (node (lf 7046832165) (lf 810734797835190288) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 7895990184446622285868) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863)) (node (lf 3490133) (lf 1062963870396416080) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 8559964867118130970636) (lf 1597573)) (node (lf 90673421238059478307651596) (lf 864786790262095888) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 7822284272944942678060) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 1071941932995690510) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143965709) (lf 13087473688) (lf 9002686729286012026900) (lf 42333143965709)) (node (lf 62126769446929) (lf 6715389545532692463640) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430134419) (lf 7527091336166825705524) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 882795697320525860) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 1008901984982138926) (lf 13154058308) (lf 99516339626117)) (node (lf 105565331554456) (lf 8855148809891132719132) (lf 105565331554456) (lf 105565331554456)) (node (lf 12765570287955020955674) (lf 9371864829330008408128) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1148555359906676926) (lf 1130538759688732742) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302559) (lf 15033172035) (lf 8781713142954398154832) (lf 1302559)) (node (lf 1441187619047702576) (lf 8855247890182446678046) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 2056328) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 747687707224096804) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 8707610877302113878028) (lf 4630814725)) (node (lf 8707709976289488486540) (lf 1080963973643681808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551661581) (lf 9371864818334892130348) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1130531059751780372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 900805692213452828) (lf 108861718052886) (lf 1171471)) (node (lf 1482805) (lf 7527082313574408159256) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 9371864822732938641460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 1044926383417786406) (lf 7986913395) (lf 7986913395))) (node (node (lf 87421443301523) (lf 1144013269854871604) (lf 15972810840) (lf 87421443301523)) (node (lf 1466539) (lf 8855247889082935050268) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 112163608428616) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 9396355084) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 1144037459110920259) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 109961766567966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 138004548092012) (lf 7852597349) (lf 7852597349)) (node (lf 3440961) (lf 1071947979906990118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764917767) (lf 3473791) (lf 8707538820807587446798) (lf 4764917767)) (node (lf 131403519221927) (lf 1144026463994478608) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 9371756733043346669614) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090799) (lf 1130534358420930582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225005488064806924) (lf 819741998096760862) (lf 1098960780235833366) (lf 1225005488064806924)) (node (lf 103915996881045) (lf 7896071238244798824472) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038389123694614) (lf 7896071254737473241142) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 134705544077493) (lf 1044931880975925296) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026202252887867526) (lf 1008913531800387648) (lf 882795692824231972) (lf 7896026202252887867526)) (node (lf 499757) (lf 7822338307344378200092) (lf 499757) (lf 499757)) (node (lf 1008927826794610844) (lf 123158993305676) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277077) (lf 1044913188003184654) (lf 3277077) (lf 3277077))) (node (node (lf 3691372583) (lf 783712100156669968) (lf 3691372583) (lf 3691372583)) (node (lf 12027664485213765386246) (lf 7896161313535881281566) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 1130511268005314572) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375437) (lf 1071964472581406788) (lf 3375437) (lf 3375437)))) (node (node (node (lf 900803497552822404) (lf 123158389325840) (lf 738668410120208398) (lf 900803497552822404)) (node (lf 3288719405) (lf 85772107743256) (lf 3288719405) (lf 3288719405)) (node (lf 12396716465226405969936) (lf 9371846805035894243374) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856946225) (lf 16846028880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004497941) (lf 918828892922937388) (lf 11140792358) (lf 29139004497941)) (node (lf 12282290327) (lf 139648178307096) (lf 12282290327) (lf 12282290327)) (node (lf 53332287348809) (lf 7896161326730020814902) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896681) (lf 1130531062973005892) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286299) (lf 13690830915) (lf 8560181059691454447664) (lf 1286299)) (node (lf 8523341879) (lf 7527046288075924013086) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 131956428636256) (lf 6510338137) (lf 6510338137)) (node (lf 3490079) (lf 936831194992607254) (lf 3490079) (lf 3490079))) (node (node (lf 7181033515) (lf 954849988058529808) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 7379508371979579588652) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 134149546344536) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 91268860657676) (lf 1597575)) (node (lf 97318390292621) (lf 1008901980485435408) (lf 97318390292621) (lf 97318390292621)) (node (lf 1044945627757707400) (lf 7527172396562072010796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1130485979774369812) (lf 16040943787) (lf 16040943787))) (node (node (lf 95118293049483) (lf 1080953530968047640) (lf 114359142055956) (lf 95118293049483)) (node (lf 132504104607917) (lf 8855211858086892765208) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 105565196386356) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074417) (lf 1044925283906158628) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6641530511650192507012) (lf 864790095440904244) (lf 114362497499206) (lf 6641530511650192507012)) (node (lf 516139) (lf 7527046286976412385308) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 131954281152576) (lf 2056413) (lf 2056413)) (node (lf 1040449) (lf 138004279394392) (lf 1040449) (lf 1040449))) (node (node (lf 10551960982613777399822) (lf 16107724912) (lf 1108019656671527000) (lf 10551960982613777399822)) (node (lf 565315) (lf 7527091324072197799966) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 91269868093478) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 90169081004068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 8560181039900245147660) (lf 13221568645)) (node (lf 26941189316623) (lf 954868679756480528) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 131952938975276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994218402152652) (lf 738675561106538518) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96217938911371) (lf 10469531676) (lf 129752439291926) (lf 96217938911371)) (node (lf 11363716799950764785700) (lf 8855247886883911794712) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9003002017000365523092) (lf 131953475846196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1071947981182058534) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 963870381587324982) (lf 130857453863016) (lf 100615985504407)) (node (lf 2056363) (lf 100066027552796) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 9371864833728054919240) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 891789701160681484) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 711652306021711888) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9371846796239801221150) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 698136016963354636) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 891809492369981488) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 89620801110032) (lf 90169483231246) (lf 11208302727)) (node (lf 131403384971407) (lf 16107044880) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 8264961095818015064110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485231) (lf 11006148635) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023082331250700) (lf 10940039198) (lf 96768029491236) (lf 1225023082331250700)) (node (lf 30239992635415) (lf 109961363914776) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 7896107283534492270646) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 1071953478740197424) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945346069) (lf 1144019866924638272) (lf 1044925280483475492) (lf 48929945346069)) (node (lf 12953559197) (lf 123155772080156) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 8855392030659290234956) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 792714907404861460) (lf 3408153) (lf 3408153))) (node (node (lf 819750800901554310) (lf 900805692213133328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023060679) (lf 8265105202209998159902) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 85221547114508) (lf 7047274567) (lf 7047274567)) (node (lf 3539277) (lf 108860778676294) (lf 3539277) (lf 3539277)))) (node (node (node (lf 109961364447364) (lf 702645109250031640) (lf 7231916388498450808846) (lf 109961364447364)) (node (lf 3288719377) (lf 6346391613663047041048) (lf 3288719377) (lf 3288719377)) (node (lf 132505178579145) (lf 8855355985369596788782) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210993) (lf 15570526312) (lf 7584210993) (lf 7584210993))) (node (node (lf 83418980732527781374738436) (lf 954857689941966892) (lf 135251071254566) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 9371900836136794882072) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 8265105215404137693238) (lf 48933972287513) (lf 48933972287513)) (node (lf 16510779624) (lf 1130534361507938372) (lf 16510779624) (lf 16510779624))) (node (node (lf 1286173) (lf 954875284275494988) (lf 8781587024572645507120) (lf 1286173)) (node (lf 12953575607) (lf 8855211861385427648542) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 8855401042256591503444) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244331) (lf 11006967844) (lf 3244331) (lf 3244331))) (node (node (lf 15772000427) (lf 810742494416699408) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 7896017206044386557996) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 747675606019432462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342681) (lf 1099005861554978920) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 639588118806249484) (lf 286725)) (node (lf 26941055082509) (lf 11543085072) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 100067101294636) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 882790748645785614) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 810731500307120152) (lf 882783598196326414) (lf 11476787339)) (node (lf 3288702993) (lf 86871619387416) (lf 3288702993) (lf 3288702993)) (node (lf 131956429430988) (lf 139649654702126) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194641) (lf 16846274670) (lf 7584194641) (lf 7584194641))) (node (node (lf 99516339626131) (lf 1144008871808360492) (lf 127555160834096) (lf 99516339626131)) (node (lf 12953510041) (lf 6346391615862070296604) (lf 12953510041) (lf 12953510041)) (node (lf 12691792317210304249880) (lf 109964048269376) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1711431637323710524) (lf 1044943975603830854) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85837127663780156267462668) (lf 14228414548) (lf 8707908134668730171440) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 8264925058224903012382) (lf 12819292319) (lf 12819292319)) (node (lf 15101296848) (lf 9372026976508780085344) (lf 15101296848) (lf 15101296848)) (node (lf 3506477) (lf 13959757904) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3244397) (lf 9395961868) (lf 1597587)) (node (lf 130304007577741) (lf 12080021520) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772246155) (lf 8855337969871575646252) (lf 15772246155) (lf 15772246155)) (node (lf 7584194605) (lf 792718756500865044) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552835717) (lf 774708756574732316) (lf 135249863294996) (lf 112711552835717)) (node (lf 3691421747) (lf 7822203197156533583896) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 7896107282434980642868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 882796796832153638) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 13959364688) (lf 7822230220957885309060)) (node (lf 1548459) (lf 95667980976156) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 9371900858127027437632) (lf 1826971) (lf 1826971)) (node (lf 925761) (lf 1130534363923857512) (lf 925761) (lf 925761))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 7379562407478526738462) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 138001863737412) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 792724803009511462) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 81373390077966) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 13422362640) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 8855401020266358947884) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 882790749182656534) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95668115988618) (lf 1008913529384468508) (lf 747680007421476886) (lf 95668115988618)) (node (lf 99517816152213) (lf 7822239225953552613400) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 8265105214304626065460) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 882802294390292528) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 900825483422752832) (lf 134156391448686) (lf 118208171532435)) (node (lf 4362575917) (lf 7822284264148849655836) (lf 4362575917) (lf 4362575917)) (node (lf 761885) (lf 7896161336625625464904) (lf 761885) (lf 761885)) (node (lf 3244301) (lf 738668413341433870) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 918817891967762448) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 8855355976573503766558) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241445) (lf 16845471756) (lf 15638241445) (lf 15638241445)) (node (lf 3162439) (lf 1098975075229401136) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208417415) (lf 107215269134352) (lf 114358739402766) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 1144037459110920208) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 8265006131814288850990) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374702) (lf 11812429872) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161191059) (lf 1008913529518686238) (lf 127554355527716) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 7822338305145354944536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951382) (lf 8855355989767643299894) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783927) (lf 891820488761327684) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 13422362691) (lf 9002803832771928522790) (lf 84122774184073)) (node (lf 1564735) (lf 9371900838335818137628) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9372026965513663807564) (lf 17114603743) (lf 17114603743)) (node (lf 3473693) (lf 1098959682066612244) (lf 3473693) (lf 3473693))) (node (node (lf 3288653861) (lf 1144000075715018768) (lf 3288653861) (lf 3288653861)) (node (lf 1035937878814244998) (lf 9372026940224896368670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1130533258238197772) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 1107994369112064070) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 6493929530858903093260) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 1144008871808172048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 9371765739143089799212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 85221681332238) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 900803493190197272) (lf 1107963581578280974) (lf 15944059559947)) (node (lf 4362477585) (lf 8855148807692109463576) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 9371909855430677545006) (lf 16309199059) (lf 16309199059)) (node (lf 7584161841) (lf 747687700647411739) (lf 7584161841) (lf 7584161841))) (node (node (lf 99516339658901) (lf 918829992434565166) (lf 135251742343216) (lf 99516339658901)) (node (lf 1581237) (lf 86871887822876) (lf 1581237) (lf 1581237)) (node (lf 778315) (lf 112163071557696) (lf 778315) (lf 778315)) (node (lf 1148555360443678942) (lf 1130534361642156102) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990895282651873428) (lf 14362001475) (lf 9076897071433748742214) (lf 990895282651873428)) (node (lf 17114325151) (lf 7527082316872943042590) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 137998239858702) (lf 942187) (lf 942187)) (node (lf 3375413) (lf 15973023854) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3244399) (lf 134149814779916) (lf 2483134469)) (node (lf 6936768500368374268044) (lf 864791188308672528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162629) (lf 7896125292435443646508) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 85222083985428) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 810737553593761820) (lf 1062930883168370708) (lf 918828891447050372)) (node (lf 12282388627) (lf 9371729699350954491928) (lf 12282388627) (lf 12282388627)) (node (lf 134705007206597) (lf 7822338320538517733428) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367919390896) (lf 936839992360697894) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 1080962877555081268) (lf 135253889826896) (lf 47832447000599)) (node (lf 1564843) (lf 7527082315773431414812) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 8855446067257749012544) (lf 2056395) (lf 2056395)) (node (lf 3195139) (lf 1130538762373087342) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 1080987066810892384) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 8265006123018195828766) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 127553751810152) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 91268592631846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3539325) (lf 6493929531958414721038) (lf 2617368583)) (node (lf 97318524510375) (lf 954875276826345488) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 9372026947921477763116) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834670) (lf 1044920335768289302) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 44531361898509) (lf 783715955963707422) (lf 882787996242837526) (lf 44531361898509)) (node (lf 12148056213) (lf 9371765728147973521432) (lf 12148056213) (lf 12148056213)) (node (lf 103366625961301253300994070) (lf 7527136373262611120182) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443547861) (lf 936845489918836784) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 747687704002871332) (lf 6715326495144419672198)) (node (lf 4094074909) (lf 9371810766343270563868) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 9371954905720602493000) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 891790800672309262) (lf 3408145) (lf 3408145))) (node (node (lf 1026919682161262724) (lf 1080947480969019408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 123155906297886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 792718755963994124) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 107761267048516) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110511187370119) (lf 1597456) (lf 134149948997646) (lf 110511187370119)) (node (lf 8781505959783715618958) (lf 6420169582758764707864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843385361) (lf 7822320302841473335342) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 13288824902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 135250937036836) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 117657945423896) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348821) (lf 123157516910646) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 107762542116932) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 84122707067016) (lf 1080973874818842696) (lf 882802289893998640) (lf 84122707067016)) (node (lf 8523358271) (lf 9372026939125384740892) (lf 8523358271) (lf 8523358271)) (node (lf 17114587295) (lf 123159664394326) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 792716006916489238) (lf 3408159) (lf 3408159))) (node (node (lf 162730942447652) (lf 819741997224149008) (lf 162730942447652) (lf 162730942447652)) (node (lf 44535120453701) (lf 8264925065921484406828) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 1107999866670202960) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3195235) (lf 8781325796003048243212) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 918829986595848208) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 8265006130714777223212) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130534357884059662) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 954852741401444376) (lf 90169885884436) (lf 42334217707533)) (node (lf 106114751783085) (lf 7527046284777389129752) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 8264961099116549947444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 891802896575283236) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 127556503011396) (lf 117108525670533)) (node (lf 499763) (lf 9371657643955939688476) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 116561118134336) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 1044949473161969744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551816850382935736334) (lf 15033983072) (lf 1062977062656868440) (lf 10551816850382935736334)) (node (lf 12953575601) (lf 9371756724247253647390) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 90170356465700) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 792723703497883684) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 7305703363693911605260) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 1144014369366392848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 116559775957036) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 1130533258775068692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603766799) (lf 918823944650850332) (lf 114359276273686) (lf 25840603766799)) (node (lf 64324987412517) (lf 98966247473176) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 116560312827956) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 1130531060959739942) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 900819985864613942) (lf 16375513176) (lf 100615582834835)) (node (lf 1466523) (lf 9371756723147742019612) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 7822338331533634011208) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 747674513084563468) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 1144046257687216240) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 7822320294045380313118) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 138004682309742) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 1098969577671262246) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 8781325797102559870990) (lf 4765048839)) (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 7084369475098456277038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 1098963531296833558) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1225023080250851340) (lf 864777994370547742) (lf 9076843001849941131286) (lf 1225023080250851340)) (node (lf 134702322458773) (lf 8265006119719660945432) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 8265006136212335362102) (lf 135804116164807) (lf 135804116164807)) (node (lf 1103514964915290292) (lf 1130531061630828592) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 1080969474624847936) (lf 8560172045895129923620) (lf 7896026205551489900678)) (node (lf 499741) (lf 8265060165114212745244) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 131955086458956) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 1071934785767456782) (lf 3162391) (lf 3162391))) (node (node (lf 3691307015) (lf 810733698323546128) (lf 3691307015) (lf 3691307015)) (node (lf 12027736542807803314182) (lf 8265096195010743402526) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 891797947766325260) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 1098986070345678916) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960357789828) (lf 139648916504592) (lf 6494001589552452780046) (lf 109960357789828)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078722576) (lf 112161863598126) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211049) (lf 720923) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 127554489745446) (lf 46731190542357)) (node (lf 16577388711) (lf 7896161310237346398232) (lf 16577388711) (lf 16577388711)) (node (lf 53332287348761) (lf 8265096208204882935862) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023669) (lf 1062957274601717828) (lf 2023669) (lf 2023669))) (node (node (lf 1302683) (lf 13691805772) (lf 9076689893756261417008) (lf 1302683)) (node (lf 4228243487) (lf 94568603549726) (lf 4228243487) (lf 4228243487)) (node (lf 6510321745) (lf 139653010145376) (lf 6510321745) (lf 6510321745)) (node (lf 3522847) (lf 82472499609622) (lf 3522847) (lf 3522847))) (node (node (lf 90068884478223274941366282) (lf 1008893184392282128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 10403037198) (lf 16577781959) (lf 16577781959)) (node (lf 3539287) (lf 135249057988696) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 96766418878476) (lf 1204363)) (node (lf 130303739125925) (lf 1080959575597105168) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 109962706092076) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 10403086356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093899) (lf 1143997876692082712) (lf 9932832788) (lf 112710479093899)) (node (lf 105564995961004) (lf 9371720692151699734552) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327403610133) (lf 8265006135112823734324) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507191877809) (lf 1062939682415673380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822122132367603810436) (lf 864790088998453300) (lf 13288276038) (lf 7822122132367603810436)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 139650862661696) (lf 1810587) (lf 1810587)) (node (lf 8523751521) (lf 138004682096728) (lf 8523751521) (lf 8523751521))) (node (node (lf 86441664369572064459407374) (lf 17046986878) (lf 8781713156148537688168) (lf 86441664369572064459407374)) (node (lf 581699) (lf 100066161770526) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 137999850471462) (lf 1925351) (lf 1925351)) (node (lf 3473719) (lf 1044925282631090212) (lf 3473719) (lf 3473719)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 9076689873965052117004) (lf 10000375941)) (node (lf 61026184060967) (lf 1008911876090232848) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 139649520484396) (lf 114912724082829) (lf 114912724082829)) (node (lf 1080994218402152620) (lf 747682760361295894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911367) (lf 954852741669879836) (lf 130851950936086) (lf 96217938911367)) (node (lf 11363716799950764785684) (lf 9371756720948718764056) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269653250196) (lf 139650057355316) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16309182643) (lf 1130534359494672422) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 1008906383028650038) (lf 134155988795496) (lf 118208171548823)) (node (lf 2056347) (lf 8264961085922410414108) (lf 2056347) (lf 2056347)) (node (lf 761941) (lf 117661166649416) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 936825697434468364) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 774702701744422928) (lf 3557138469) (lf 3557138469)) (node (lf 125908377215173) (lf 112160789856286) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1130481581190922252) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 936845488643768368) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 107213926793232) (lf 91268994875406) (lf 13355786375)) (node (lf 105015105872015) (lf 17046683664) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7379562416274619760686) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 11007123492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 10603749406) (lf 107763145932836) (lf 1204243)) (node (lf 65424633159703) (lf 7822320290746845429784) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 9371846809433940754486) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 1130534360165761072) (lf 16577880279) (lf 16577880279))) (node (node (lf 153933305790484) (lf 1144021520621748288) (lf 9003074047650059616292) (lf 153933305790484)) (node (lf 12685058221) (lf 131951865233436) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 9371900864724097204300) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 936830095480979476) (lf 3424537) (lf 3424537))) (node (node (lf 1035927981531652258) (lf 10469212176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 8855401012569777553438) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 137998105247756) (lf 7047274535) (lf 7047274535)) (node (lf 3178833) (lf 1044943974328762438) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006739467) (lf 711652308504789016) (lf 7305703364793423233038) (lf 1006739467)) (node (lf 7583703087) (lf 6420178589958019465240) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353741) (lf 116559910174766) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 16846225512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 1008900885470511148) (lf 107763951239216) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 9371909843336049639448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 8855401025763917086774) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089211) (lf 1130537660042870852) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 963882476215304227) (lf 1044931877553242160) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 9371720695450234617886) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095056) (lf 9371909876321398472788) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375405) (lf 11141185574) (lf 3375405) (lf 3375405))) (node (node (lf 11745452171) (lf 819749693805658128) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745221) (lf 8264952087519248678956) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 747682759824424974) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1108013060809736296) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 5534689831825006821388) (lf 90119)) (node (lf 59926672416805) (lf 954857684640038928) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 7896026213243641315372) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1130511268139532302) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 819738699561877528) (lf 891790797451083790) (lf 13624270987)) (node (lf 7583703085) (lf 7822131139562495524888) (lf 7583703085) (lf 7583703085)) (node (lf 131956429430984) (lf 8265096203806836424750) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584194609) (lf 16375832692) (lf 7584194609) (lf 7584194609))) (node (node (lf 117108525670547) (lf 1144021519279570988) (lf 129754184122416) (lf 117108525670547)) (node (lf 1581239) (lf 7084261378811794538524) (lf 1581239) (lf 1581239)) (node (lf 778333) (lf 7822320312737077985344) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 1130531063107223622) (lf 2089087) (lf 2089087))) (node (node (lf 121506572181645) (lf 14227767363) (lf 9003056039848619868208) (lf 121506572181645)) (node (lf 17114325175) (lf 9371729702649489375262) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 85221547507724) (lf 843877) (lf 843877)) (node (lf 3359023) (lf 1114200) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7158066364012550996100) (lf 3260781) (lf 127552744914956) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 954862082686615568) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053954476615417994) (lf 9371846803936382615596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 1130500273425743892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 774704902311346204) (lf 8707601874500905631764) (lf 112711552966797)) (node (lf 12282405043) (lf 7895990173451506008088) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 8265042163909842763828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 1130511269750145062) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237015) (lf 954862087988478004) (lf 127557308317776) (lf 1237015)) (node (lf 1548443) (lf 8264925057125391384604) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 8265105220901695832128) (lf 1728715) (lf 1728715)) (node (lf 794689) (lf 1130537662458789992) (lf 794689) (lf 794689))) (node (node (lf 999903581552459926) (lf 1144030862041055299) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 7527136360068471586846) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 138001997955142) (lf 1925315) (lf 1925315)) (node (lf 3440955) (lf 882796795557085222) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 6493920524759159963662) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 1008916274136809488) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510062301325) (lf 9371909854331165917228) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999))) (node (node (lf 95668115988614) (lf 1080949679992627228) (lf 7305703369191469744150) (lf 95668115988614)) (node (lf 134702322573461) (lf 7896026202248525037592) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 9371909858729212428340) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724904574675183108148) (lf 1130511270421233712) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 918841539252813888) (lf 135255903092846) (lf 100615985488007)) (node (lf 4362575901) (lf 7896071240443822080028) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 8855392028460266979400) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 747675612596191246) (lf 3293453) (lf 3293453))) (node (node (lf 810742502000967812) (lf 10200743952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 9371864810638310735902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 738675560435449868) (lf 16443613413) (lf 16443613413)) (node (lf 3211591) (lf 1107982274484158512) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355901063) (lf 112163272884240) (lf 9530179598) (lf 13355901063)) (node (lf 8781505959783715651750) (lf 1144046255204073488) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 8855301942174068244526) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788341934) (lf 16845766704) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12013723795) (lf 1144001175226966046) (lf 129753378816036) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8855355973274968883224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108003719927611542) (lf 9371864823832450269238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 1130512371275055172) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893333) (lf 13423370312) (lf 8560226090190170095654) (lf 10268893333)) (node (lf 4362592311) (lf 9371909845535072895004) (lf 4362592311) (lf 4362592311)) (node (lf 15101321375) (lf 123159530176596) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 10067443734) (lf 3490077) (lf 3490077))) (node (node (lf 7046750245) (lf 774706000279355408) (lf 7046750245) (lf 7046750245)) (node (lf 8486466154191170060422) (lf 7084333445201925619756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1071941932861472780) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 114358336815184) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 7305586270103599759372) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 810743593928343568) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 7527136367765052981292) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145161) (lf 1130531059349127182) (lf 16175145161) (lf 16175145161))) (node (node (lf 15944059559941) (lf 918817891968114712) (lf 82473304375316) (lf 15944059559941)) (node (lf 7583834161) (lf 9371657641756916432920) (lf 7583834161) (lf 7583834161)) (node (lf 14295916691) (lf 9371954891426951331886) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 747687708499165220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 11678277678) (lf 108864805060676) (lf 117108525703317)) (node (lf 1482905) (lf 7822131141761518780444) (lf 1482905) (lf 1482905)) (node (lf 778267) (lf 7822338327135587500096) (lf 778267) (lf 778267)) (node (lf 1148555360443678910) (lf 1130537660177088582) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990895282651873420) (lf 14362894422) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 9371810785588483047582) (lf 98966650126366) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942147) (lf 137998642511892) (lf 942147) (lf 942147)) (node (lf 3391797) (lf 16375677044) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 135249326424076) (lf 4630618117)) (node (lf 8707709976289488486564) (lf 12214255632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 8265060173910305767468) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 137998642118676) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707914) (lf 819744752848519196) (lf 90170020102166) (lf 918828892453707914)) (node (lf 16308953267) (lf 6715425574329711493144) (lf 16308953267) (lf 16308953267)) (node (lf 121510330671253) (lf 8265060178308352278580) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367650955440) (lf 91269867700262) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 47832447049751) (lf 1080962874132160564) (lf 15570108504) (lf 47832447049751)) (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 9371954901322555981888) (lf 1663131) (lf 1663131)) (node (lf 3219847) (lf 639588122027474956) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 8855301933377975222302) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 138004279656552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 1044926382142717990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764852231) (lf 3359103) (lf 7305586271203111387150) (lf 4764852231)) (node (lf 105015240155303) (lf 1008918473160097808) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 98967723868206) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503521126143666995246) (lf 1130533258909286422) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44533509398543) (lf 810734798842003486) (lf 8560181045397803286550) (lf 44533509398543)) (node (lf 16443154597) (lf 105563317338136) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215151126) (lf 105565330604086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 96767425839152) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 954868679756505152) (lf 792723700276658212) (lf 7895918115861830975622)) (node (lf 499765) (lf 109961632350236) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 116561923440716) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 936826796946096142) (lf 3457297) (lf 3457297))) (node (node (lf 8412526040113556504708) (lf 1143997876691730448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 131951999451166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1130500272888872972) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 1044942874817134660) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187370117) (lf 116553870237712) (lf 135249460641806) (lf 110511187370117)) (node (lf 8781505959233624260750) (lf 6715317487938654404632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 8265042160611307880494) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 16845946950) (lf 7584211053) (lf 7584211053))) (node (node (lf 1220629) (lf 819749701120606252) (lf 96768163708966) (lf 1220629)) (node (lf 12819292327) (lf 123155503644696) (lf 12819292327) (lf 12819292327)) (node (lf 48934106603593) (lf 131953610063926) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310192311) (lf 138001863344196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 237595) (lf 1144024264971190339) (lf 8560172052492199690288) (lf 237595)) (node (lf 4228309039) (lf 7084324430306089467934) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 131955757547606) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 882787999464062998) (lf 3440927) (lf 3440927))) (node (node (lf 1400875) (lf 864777994168942608) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8855220876281263800364) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1130538755796418572) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 127552476479576) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3228003) (lf 9076473701182937939980) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 11677319184) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747652) (lf 8855301941074556616748) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726059) (lf 1107970730014720014) (lf 15906726059) (lf 15906726059))) (node (node (lf 42334217805837) (lf 954846689523949592) (lf 96766955749396) (lf 42334217805837)) (node (lf 132503030849709) (lf 94568200896536) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8855256909476329340980) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 1130512369127571492) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 134153572876356) (lf 117110136348821)) (node (lf 499755) (lf 7084324429206577840156) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 117660629778496) (lf 1810643) (lf 1810643)) (node (lf 1040497) (lf 1062963871671484496) (lf 1040497) (lf 1040497))) (node (node (lf 10551960965571011592206) (lf 16107462768) (lf 1071984262045827160) (lf 10551960965571011592206)) (node (lf 12953559217) (lf 7084369466302363254814) (lf 12953559217) (lf 12953559217)) (node (lf 1990885) (lf 137999716253732) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 882795696045457444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000343173) (lf 3195253) (lf 792710506137124876) (lf 10000343173)) (node (lf 8707709976289488437388) (lf 900825483422728208) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344237589254090412032012) (lf 117659287601196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1130537656821645332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961376916589078724614) (lf 918820090991370268) (lf 10067050518) (lf 9961376916589078724614)) (node (lf 64324987297813) (lf 7822230218754297856024) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 117659824472116) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 1062940781927301158) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 12215148598) (lf 16509747288) (lf 118207768879251)) (node (lf 2056371) (lf 7084369465202851627036) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 7896125307828606435400) (lf 794717) (lf 794717)) (node (lf 3326211) (lf 792710509358350348) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1144046255204073539) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 7896107270340352737310) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 138005084962932) (lf 7047258149) (lf 7047258149)) (node (lf 3522881) (lf 1107976776926019622) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 89620398407696) (lf 9002686725987477143566) (lf 9597689991)) (node (lf 96218744414351) (lf 14362001424) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 100067235512366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 1130537656955863062) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10035389090457605750796) (lf 900806791725080606) (lf 9076897045045469675542) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 8855301930079440338968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 9371810780636921724982) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 1062946279485440048) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1080969471201927232) (lf 891802892078989348) (lf 7896026205551422750854)) (node (lf 12953559221) (lf 9371864809538799108124) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 139651667968076) (lf 6510338135) (lf 6510338135)) (node (lf 3326231) (lf 9933226004) (lf 3326231) (lf 3326231))) (node (node (lf 100617059360903) (lf 819740897712504848) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 8855392005370522796062) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 1130512367516958732) (lf 7449944167) (lf 7449944167)) (node (lf 3440973) (lf 1107993269600436292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900803497552822404) (lf 139651063988240) (lf 8707610878401625505806) (lf 900803497552822404)) (node (lf 26941189365777) (lf 8855139800492854706200) (lf 26941189365777) (lf 26941189365777)) (node (lf 101553901350691461164236816) (lf 7896125293534955274286) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856913489) (lf 1269848) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 11544059948) (lf 129753513033766) (lf 46732801155093)) (node (lf 16577388695) (lf 8265096191712208519192) (lf 16577388695) (lf 16577388695)) (node (lf 48934106505241) (lf 8855392018564662329398) (lf 48934106505241) (lf 48934106505241)) (node (lf 2023657) (lf 1130533261996294212) (lf 2023657) (lf 2023657))) (node (node (lf 1269907) (lf 954875282128011340) (lf 8560226095687728234544) (lf 1269907)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 139654083887216) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 1044917586049695766) (lf 3309861) (lf 3309861))) (node (node (lf 11745468587) (lf 1144001175226662928) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 98967589650476) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 16845488142) (lf 16577781927) (lf 16577781927)) (node (lf 3211609) (lf 1062977064535949416) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 107761535320076) (lf 1335435)) (node (lf 97318390243469) (lf 864790088797028368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044949476249731208) (lf 7822320301741961707564) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 738675560972320788) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 1144021517937393688) (lf 129752305074196) (lf 112711552835723)) (node (lf 131953275027628) (lf 6715398552731947221016) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 8855301945472603127860) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1071946881670430756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7822230220957885309074) (lf 900818886352986164) (lf 127556637229126) (lf 7822230220957885309074)) (node (lf 11584834534455200006170) (lf 9371720694350722990108) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 7896161332227578953792) (lf 1827027) (lf 1827027)) (node (lf 8523751489) (lf 138005084799064) (lf 8523751489) (lf 8523751489))) (node (node (lf 105014031999119) (lf 17046683715) (lf 105014031999119) (lf 105014031999119)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 96767426232368) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 1062939681140604964) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 1044912086343942156) (lf 11074117765)) (node (lf 61026184060943) (lf 1080969471201902608) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 7896161321232462676012) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 1130494776001740822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 954848888547205148) (lf 134150485868566) (lf 783713206178758790)) (node (lf 11363716799950764670996) (lf 7084369463003828371480) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1761367) (lf 7896161325630509187124) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1130537658029604902) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 1008913531129298998) (lf 135255500439656) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 9371765730346996776988) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 123158724870216) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 76974941470732) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044026257412) (lf 783709901133381648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111478853765) (lf 7822338308443889827870) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 698139315498287116) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 96766150770736) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 98966985670672) (lf 96766553096206) (lf 10134610055)) (node (lf 131404458746023) (lf 1008922871206674448) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 7527136368864564609070) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144046262788374758) (lf 16845668388) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1543675923) (lf 13087522846) (lf 108862657576996) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 8265042148516679974936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804116066455) (lf 112162400469046) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1130537658700693552) (lf 16577880247) (lf 16577880247))) (node (node (lf 1261056275853262868) (lf 918844280247222339) (lf 7674638259462424887334) (lf 1261056275853262868)) (node (lf 12685058205) (lf 139648446742556) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 8855401037858544992332) (lf 6376054815) (lf 6376054815)) (node (lf 3375389) (lf 81372987981844) (lf 3375389) (lf 3375389))) (node (node (lf 1035923583015338118) (lf 954848888546885648) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 9371909846634584522782) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 1044920335097200652) (lf 7986864231) (lf 7986864231)) (node (lf 3211601) (lf 1062958372838277190) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033287691) (lf 774708756306296856) (lf 792711605648752654) (lf 5033287691)) (node (lf 35737416622097) (lf 6715326495137909162008) (lf 35737416622097) (lf 35737416622097)) (node (lf 132506252353737) (lf 117659421818926) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194665) (lf 15838961772) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321931657363) (lf 1080958479508570156) (lf 108863462883376) (lf 86321931657363)) (node (lf 12953510069) (lf 8855446045267516456984) (lf 12953510069) (lf 12953510069)) (node (lf 12691792317210438565960) (lf 9371909859828724056118) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 1130538759554515012) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 1008918473160097859) (lf 1062946276331159600) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 7084333437505344225310) (lf 12953575583) (lf 12953575583)) (node (lf 15101313244) (lf 9371954912317672259668) (lf 15101313244) (lf 15101313244)) (node (lf 3391789) (lf 11812274224) (lf 3391789) (lf 3391789))) (node (node (lf 15772016811) (lf 864785690750451728) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 8855247897879028072492) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 1130494775464869902) (lf 7584161865) (lf 7584161865)) (node (lf 3391835) (lf 5460875833932270125068) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 81373255860236) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 1008900880973791248) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145189) (lf 891797947900542990) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 864774695835664408) (lf 9076689875064563744782) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 7895918115857467949080) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839167571) (lf 9371900848231422787630) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 16510050422) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 819750800632234030) (lf 130853695766576) (lf 117110136283283)) (node (lf 1499289) (lf 7379409283991684235292) (lf 1499289) (lf 1499289)) (node (lf 761939) (lf 8265042170506912530496) (lf 761939) (lf 761939)) (node (lf 8523800687) (lf 1130533262130511942) (lf 8523800687) (lf 8523800687))) (node (node (lf 846763051944411276) (lf 14228676692) (lf 1098987168514900038) (lf 846763051944411276)) (node (lf 12819226783) (lf 7084360459103108497438) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 137998105640972) (lf 876645) (lf 876645)) (node (lf 3457327) (lf 15570370664) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3309933) (lf 129751768203276) (lf 1089541)) (node (lf 130304812884133) (lf 1080962874132037648) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 112161729380396) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 891797948303196180) (lf 7315497005) (lf 7315497005))) (node (node (lf 774704907278172292) (lf 878296495806578716) (lf 9002749779680795328532) (lf 774704907278172292)) (node (lf 12148170899) (lf 8264925054926368129048) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 9371846808334429126708) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587504) (lf 891803996086911014) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 30238650343447) (lf 1008905283517022260) (lf 129756331606096) (lf 30238650343447)) (node (lf 2056381) (lf 8855220867485170778140) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 8855401031261475225664) (lf 2056403) (lf 2056403)) (node (lf 7584096321) (lf 1130538761970434152) (lf 7584096321) (lf 7584096321))) (node (node (lf 999903581552459918) (lf 1008923977362178134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 105563719991326) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 138002669043792) (lf 1925283) (lf 1925283)) (node (lf 3473723) (lf 891803994811842598) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3441021) (lf 8781316789903305113614) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1144024264971190288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 8855446056262632734764) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856929839) (lf 891797948437413910) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 783713206178758790) (lf 1144021518205829148) (lf 792716003695263766) (lf 783713206178758790)) (node (lf 12685058213) (lf 8264961083723387158552) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 8855446060660679245876) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662549) (lf 891809493645049904) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532423) (lf 12886237248) (lf 135256305746036) (lf 118208171532423)) (node (lf 532541) (lf 8265006121918684200988) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 9371900862525073948744) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 792711608869978126) (lf 3244303) (lf 3244303))) (node (node (lf 1026919682631049378) (lf 954846689523597328) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 116558836432926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 747682759690207244) (lf 15906676933) (lf 15906676933)) (node (lf 3227975) (lf 891820487486259268) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 1335312) (lf 127552879132686) (lf 13356032135)) (node (lf 8781442908838841073806) (lf 5829873772398985314328) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192777) (lf 9371810776238875213870) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983726) (lf 13154607172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 130852890460196) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 9371864807339775852568) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1108007568553853078) (lf 116560447045686) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 936856485035114564) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893321) (lf 954873085252239432) (lf 1044926379995103270) (lf 10268893321)) (node (lf 4362592303) (lf 8855446047466539712540) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 131955623329876) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 738672811387944982) (lf 3522845) (lf 3522845))) (node (node (lf 7046832167) (lf 783713199668314128) (lf 7046832167) (lf 7046832167)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375)) (node (lf 3473749) (lf 1044949471886901328) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 675616915825278988) (lf 1335429)) (node (lf 90673421184014633310388236) (lf 819750793317302288) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 105564659515436) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 1130533258372415502) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957921293) (lf 10201096216) (lf 675621313871790100) (lf 24740957921293)) (node (lf 7583703057) (lf 6420241640352802766872) (lf 7583703057) (lf 7583703057)) (node (lf 16309215443) (lf 9372026949020989390894) (lf 16309215443) (lf 16309215443)) (node (lf 111225344864161882050265136) (lf 792723704772952100) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 117110136316053) (lf 13087653934) (lf 114362363281476) (lf 117110136316053)) (node (lf 1581209) (lf 8264852999531353325596) (lf 1581209) (lf 1581209)) (node (lf 679963) (lf 8265060184905422045248) (lf 679963) (lf 679963)) (node (lf 1148555360443547838) (lf 1107994370387132486) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8117414155484147122316) (lf 15033720928) (lf 8781695128555888640080) (lf 8117414155484147122316)) (node (lf 1581121) (lf 8264952079822667284510) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1269896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 16509894774) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 8707601870102859120652) (lf 4630683653)) (node (lf 8707655931444491223180) (lf 1008906378532012048) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 8855355984270085161004) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1044920335634071572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 96767089967126) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 7084360455804573614104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 8855355988668131672116) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 137999850078246) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 84023517546404981246148614) (lf 1144013272338382900) (lf 15838576728) (lf 84023517546404981246148614)) (node (lf 2056383) (lf 8264952078723155656732) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 9372026958916594040896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227907) (lf 666609719791747084) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1144037461594194016) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 9371810767442782191646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 129752775065708) (lf 7315726437) (lf 7315726437)) (node (lf 3408193) (lf 1062940780652232742) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 675618015336906766) (lf 2617434119)) (node (lf 97318524477583) (lf 1080976068271767568) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 8264952088618760306734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 1071941933532561430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398541) (lf 819744752982736926) (lf 9002902903167637831702) (lf 44533509398541)) (node (lf 16443154581) (lf 7822284261949826400280) (lf 16443154581) (lf 16443154581)) (node (lf 103367511405016791359471638) (lf 7822284278442500816950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443416757) (lf 138000521166896) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551489900690) (lf 963875879145463872) (lf 7305793448880598712356) (lf 7896026205551489900690)) (node (lf 4094009373) (lf 112160655638556) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 117661435084876) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 78074453098510) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 774704900767711248) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 139648580960286) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 882790748511567884) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 1062957273326649412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 83572078723204) (lf 117658683621392) (lf 6125057700878335901710) (lf 83572078723204)) (node (lf 1450033) (lf 7526974227183351070744) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 8855337970971087274030) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856946257) (lf 13959913552) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944596496403) (lf 900827139401121836) (lf 114360350015526) (lf 15944596496403)) (node (lf 12819292311) (lf 131951596797976) (lf 12819292311) (lf 12819292311)) (node (lf 48934106603545) (lf 139650191573046) (lf 48934106603545) (lf 48934106603545)) (node (lf 9372058511608756486326) (lf 1044942876092203076) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 253979) (lf 1144024269602144328) (lf 891809489148756016) (lf 253979)) (node (lf 4228309023) (lf 7379472335485979164702) (lf 4228309023) (lf 4228309023)) (node (lf 53332690018385) (lf 139652339056726) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473695) (lf 891795198718820374) (lf 3473695) (lf 3473695))) (node (node (lf 3154485291) (lf 10603446288) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 9371729710346070769708) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 698139315632504846) (lf 16040911047) (lf 16040911047)) (node (lf 3408215) (lf 129751499767896) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 90169349013516) (lf 1335431)) (node (lf 97318390292645) (lf 963865983540641808) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560226109437932765320) (lf 9371810775139363586092) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 698140415546802196) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017446539126980612) (lf 963853888912908312) (lf 107762072190996) (lf 81000834017446539126980612)) (node (lf 132504104607919) (lf 8264916047727113371672) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327403610181) (lf 7527136372163099492404) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 90170356072484) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117110136283269) (lf 1144021519413788718) (lf 135253084520516) (lf 117110136283269)) (node (lf 516147) (lf 7379472334386467536924) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635)) (node (lf 1040481) (lf 127553751547992) (lf 1040481) (lf 1040481))) (node (node (lf 10551960982613777399830) (lf 16107044931) (lf 1071986461069115480) (lf 10551960982613777399830)) (node (lf 106115624304816) (lf 7379517371482252951582) (lf 106115624304816) (lf 106115624304816)) (node (lf 1876163) (lf 91268592222235) (lf 1876163) (lf 1876163)) (node (lf 3408183) (lf 891802895300214820) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 891789697939456012) (lf 11074084997)) (node (lf 1433647) (lf 12885426192) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 123156845821996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 10403102742) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448974183116652550) (lf 10940022812) (lf 127553416003606) (lf 9961448974183116652550)) (node (lf 11363464594523139899412) (lf 8264952076524132401176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1098995421161226388) (lf 123157382692916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 1130533259983028262) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 12214362166) (lf 129757942218856) (lf 87421443301511)) (node (lf 1400987) (lf 7527091322972686172188) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 8855355999663247949896) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 882782501905924108) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 702645106632753168) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 8855337962174994251806) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 138005219180662) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 882802293115224112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 89620666875920) (lf 9076473702282449567758) (lf 10134560903)) (node (lf 131403384971431) (lf 15033171984) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 7896026214343152943150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 1107970730551590934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023082331250702) (lf 918821190502998046) (lf 91270471270436) (lf 1225023082331250702)) (node (lf 1499191) (lf 9371810764144247308312) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 109963377180726) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 1130533260654116912) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 1144019869408149568) (lf 8560181053094384680996) (lf 1253401)) (node (lf 12953559213) (lf 117658213859356) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 8265096220299510841420) (lf 8523620447) (lf 8523620447)) (node (lf 3375385) (lf 738671711876317204) (lf 3375385) (lf 3375385))) (node (node (lf 127005875364007) (lf 864776894657298448) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 9371900839435329765406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 936833944040112140) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 936857583271673926) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109961364447366) (lf 734172511369134104) (lf 9002758783581515202574) (lf 109961364447366)) (node (lf 4362477615) (lf 9371648634557661675544) (lf 4362477615) (lf 4362477615)) (node (lf 123709085556937) (lf 8265060175009817395246) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 2056280) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801187861) (lf 13087637548) (lf 134151559610406) (lf 46732801187861)) (node (lf 135801968418967) (lf 8855392002071987912728) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287332377) (lf 9371900852629469298742) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007273) (lf 1071964473856475204) (lf 2007273) (lf 2007273))) (node (node (lf 1269899) (lf 954875276826345539) (lf 8707800048277673082928) (lf 1269899)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 8265105231896812109908) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 1062931984559210518) (lf 3408169) (lf 3408169))) (node (node (lf 11611234443) (lf 783720896249823248) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 7822230229749414133804) (lf 48933703852101) (lf 48933703852101)) (node (lf 15503777959) (lf 738675560569667598) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 1071984263790706792) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597579) (lf 3178861) (lf 108861046964236) (lf 1597579)) (node (lf 130304007577765) (lf 900818886352863248) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772262603) (lf 7896107278036934131756) (lf 15772262603) (lf 15772262603)) (node (lf 7315742797) (lf 747682760227078164) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 130851816718356) (lf 95118293049477)) (node (lf 131954281685166) (lf 7084333434206809341976) (lf 131954281685166) (lf 131954281685166)) (node (lf 102762974726248130400632900) (lf 109963242962996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 792724804284579878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230218758660702340) (lf 918833290969448500) (lf 134153707094086) (lf 7822230218758660702340)) (node (lf 1564861) (lf 6641611578635998052380) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 8265096213702441074752) (lf 1827019) (lf 1827019)) (node (lf 8523620417) (lf 1062977065811017832) (lf 8523620417) (lf 8523620417))) (node (node (lf 122606218043535) (lf 17047249022) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 8855256897381701435422) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 138000521560112) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 1098968478159634468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 1107962482066653196) (lf 13221601413)) (node (lf 61026049777679) (lf 1144019866924613648) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 8855392013067104190508) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 792718756635082774) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 86871016292486) (lf 963856087936163868) (lf 135249997512726) (lf 86871016292486)) (node (lf 12148170917) (lf 7527091320773662916632) (lf 12148170917) (lf 12148170917)) (node (lf 48934106587159) (lf 8265096207105371308084) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 1107976778201088038) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 1144014371850010678) (lf 130857722298476) (lf 118209782161559)) (node (lf 1548349) (lf 7527136358968959959068) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 131954818023496) (lf 761933) (lf 761933)) (node (lf 3178765) (lf 1044912088491556876) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 810731499300257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130484879725854732) (lf 15906709733) (lf 15906709733)) (node (lf 3260741) (lf 1044931879700856880) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 107761669537806) (lf 11208351879)) (node (lf 131403384938639) (lf 1144030862041055248) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 105564793733166) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017710) (lf 11141341222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10134659219) (lf 954849988058832926) (lf 114360215797796) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 9371846792941266337816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951430) (lf 7896125297933001785398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783975) (lf 1107982275759226928) (lf 17114783975) (lf 17114783975))) (node (node (lf 153937533673494) (lf 918844288233209928) (lf 792724799788285990) (lf 153937533673494)) (node (lf 12684992669) (lf 8265096193911231774748) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 9371909871923351961676) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 1044916486538067988) (lf 3391773) (lf 3391773))) (node (node (lf 1035927981061849222) (lf 1008892084880637968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 8855446048566051340318) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 1130531059214909452) (lf 7449927751) (lf 7449927751)) (node (lf 3244369) (lf 1071965572093034566) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597722763) (lf 783715955561054232) (lf 8560081961807954444302) (lf 9597722763)) (node (lf 62125695688721) (lf 7084261376612771282968) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159329734856) (lf 123156980039726) (lf 123159329734856) (lf 123159329734856)) (node (lf 62129722695761) (lf 16846258284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 1080971124496269356) (lf 114361021104176) (lf 99516071190675)) (node (lf 12282405017) (lf 9371954879332323426328) (lf 12282405017) (lf 12282405017)) (node (lf 12691760790363645214744) (lf 8855446061760190873654) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056427) (lf 108862053744710) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 1008918479804039244) (lf 1071953475720118320) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 95668115193886) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095056) (lf 9372026969911710318676) (lf 123709958095056) (lf 123709958095056)) (node (lf 3440941) (lf 13154451524) (lf 3440941) (lf 3440941))) (node (node (lf 8633859947400709554314) (lf 900814488306286608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12101460473106039095364) (lf 9371756731943835041836) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 13282160193960349040712) (lf 792718756098211854) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440987) (lf 5534662810227242549260) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p31824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126401780faa5cf4b5c96352e58b7e184c348863c87a30e6c1e852e38b461982970c3a30bd2102c1f147f9836647c225dc71709f912de25b851509751d561ab822a825f037424c812f09fe1d543d587f8a5bf00d403a52dd8dce13921e5c3a107954b6e11f92d987a64b5e05b87470f8d4b562a68188a5a7164c3304753805e126406e83b3025e1ee441f8752a5930e8401f92c8a5a30b24160833ca59f184431452cd849e48ba965c59f0b420092964c44d0791112e225843f0a5d134e269852ea58f177c1e952c58db216b2409c4030c1d1f0642088130b1d1cce39987c0a5871c1c32552c18f961934402882ea57f08ec32652bd85e6077a95dc6130cc148ae0b2922aa5731a442f28660a56f1a4433052b58e9e1daa959c5eb24654ac60d981de8bc30e6c2f084c107a94abe1c5856b03494ab6110821906794aae3dd87c4a54f1f2c95385fea553088c22680aaa54f201440e52a58f86205a933c3990b76125c1d944e78746101493344e589ca1474273521380ce484a951c48909c54a8624c83b2a53f1c3c333474790761d1a94ec00d0012052a94dc00902990f7e1d183dea53301841f152978dc21b8c0a752958a8a4a4e2b0857aa3e3019c8f85291827615a4271528f821a153425a4153806601bc00980aa829f054c00a814ea4631b8c918528d836200f40e2528b81be0462321c47d0b0118fe32185930c7d2126424878190661e02944c1ef048d07362e781cc895312a4297528781be0532942c46d08ca3542941c0df023d4a0603f80c0a2f301fc0555177a2ee45e43359174a38b05cc8e2852e83c317d40f0524d86f6493293fc0c103ee01fc1194583874215142a383cc8b03160c28985808f3320f43cc418d82e2063293ec07f015149ee24586bca4f31f1441ac841106949de03f80bea4eb06d40fb8024a4e7005c2d652718bc60f4e1cd83d2906f0e6c02983d4905b20b441b526f836617c42d641dd8be201640ee526d8f861f6a935c015003602fa934c1f504c5211e42387e5907a1f92933c039079549962d686fd0d6e14ba1d8c39907611f0e41f87c2a1e7499493390f303c6438a933c1e903ce435a932d0d92206079487652638a3614b4228526180ae01c24e4c9c9138204b44dc46b38dfa1aca92fc3990b660fe41d846b38d6614ba92ed25d019e0324831525da0020334810525b834a0e2c1c38662815f15ac1c58710815b02b400580aea4b3118c06a46658706199292bc54b076e1142376c6fb0ace1bb4387525582de0dbc0938196a4a7183423c86aea4a30dfc37d86d90e1d06960b981a4a49f158c925524d83ea0a4c134524b8df60dfc3884d839b0634b438a8d2a9b071c8c38c8d8282470a5c353411d823a00340914079836200dc2e682cd039501de03c800900ed492602b8076a48f010c1e3472d8922008c00a84e309c217cc1f1472b800e1cb439552458c2e1092921c081087602aa1f3c06507cd490637d86d90e1e147435e523f90161d6e41e875a87cf0e8c26e85f307cd48f61c48712a47717041e252398b86183a91bc1b303b948ce0d99232a46b06cc2fb81dca4670bc40ef5231870a1c32255c4a7095614ba917c1b30bd60772916c2ad06791fde2a584548e631cc43fb84fea457037c0a847138df61c4a0ecc1b303b148a61d081b1008a0092709c4890a5d20e622086a1090120a641f88288e671ccc41c4e119c26384429752278b9e01141e45225900a1f02911c6a3053d4886203921f8bd24862126c0e10679021e0bb808684970934125833ca43b20b43fb521b810a02fa1f0c3a307c148661d183e2a42f17bc2fb8264a4270e8c90952078ab230da3b4d2070ed1485637d81e10be217d438952138bee0f8a908c5f503bd483e0d981e0a41b037c0a5520b88ee15ea8d4c549235148261af818aa40f213c403520582260414012520383ea09a20c5c54d031548062a584b2a3ff17cc8fec3a307cd47ee1d185f707cd47b60b891eca3f306cc2fb81e0a3ef0d641cb51f58a8e11dc22851f3891212e28f5c7bd0e8720ec3a1482382e247aa3a8c82d0ea11e4e41d88228e771cec3c947bb90821eea8f8c5f703bd47be411883b0f791fb642787ec8fe31d3c404477d908a1df23cec7f1101e1e728f6c54f23d70d640c651e986ae473a8f3c7bb10821fd28d5c54f235547963c7883d0ec11c3637d870ca3c71eec4208818a3c305cc0bb80bea3bf1e3c41e8846a3bb17b432e51db83ea09928ecc59d0b461972418c5910b26197239bc7371061475e17d91d5866209b28e9c0a1031947460da81b70679473e0fa8230a39b079487551cb80aa01cc00580bea3930d948da51c78e6e1d3406a475f8f5e1d3e422875e8e731ce43a751c581ce06923c6c8450f19470e1d283a70a5d470615f91bca37f0e8c2f7806507c50a9615291bd83ea0d6c19e51bb82da150c0bf51b986ba042c8d0473d8e7a1fb426651b7831a06241ae811ea36b0a8c170466582e604e40d246638cc6166c33240c581664172061c0c3002603123dac73b0f691e1e41987868f0b213c3c251b381be00920d3c173034d46c624484b49087211442151af8f5a46b642787688ee3203c3b8484d909e21328d5c171014a46a61af818ca34f05b40478181234b03548d1c75f108a1d2a0c5c171021a062a8d0c1710315467e0b68537068a05fa8cec41f089d) (ReplayFast.packedGroup 6 0x1f2490e84be875f1f2490e87c50f7600bc24c850308c60eba25fc157214a058c85684c3097d42962ba85030a02125c24c84c1214e1bc485447bf8822436a3a8c83f00961cae20590dc8097438402590588adf049c674407da3b21bba025d0d7107e01f420a915721c615bc41f83e921be012c01c915300de4374009927125521f0c872881705d5012e86f883f07d215bc025803901b6437493887c70f921f7c90e847308de19fc213932521ca1d4427e40db8aea437a025c0571002454c86e839b24e21f143e38747009502d624a83cd0b8e172c852849b22b5012e02581ad202e01ec05a8191029a4a1c06d872b21251d462e38495079915be41f81670add1ca62d885fe8adf055c1f490df21ba4c9493887c9243a12fe2ba850085d716bc33f85fe80fb435c03e905881f70bac0a8407da1c220fc02d83e921be12fc03e880122a6438c80b92a1085a1ef43ef857508dd03e616784b080fb20fc0b3816921c6012c0d6815707320fa486f80fb011242b472c9093005e1edc24c80dd0f721efc3948751243a01f407c40fb87d2437c856901701f6424a25fc83f080a436a07dc02f00f610b49a640f981f603e428184ff069614dc0c0856f097e1e9c3ae534d8732037424c87290f720eba9a5c5ef23f94d262a284b2a68f1ee43e19270a68b0e2c9a1c56b034d041e08380eaa54300b49504cd98b760eca5cbcb97176a049c66c4b97825604a45cb534180724cfe2e083c8a67b033486c51578bb6178c8ab533b86b2468299cc37d03414cde63e812d18a94cd602c8072a667153c0c4533189664cbe2928450a65b147c2bd532b80b22112994c7df0f794c9e3b98510a36f15940d1483fa64646dc41f8d3b264b437487084c3215935262618d48a647016c1f051d380b620ea8dbd1d300b646da990c56b0351474e8e9883b236f46dc86f51d3a1be4c8402d91d2a643437c1f091d2a63710840434e959d263a5429751d78702475a978c42d076116161d8858507a5453e348860e907f20fc976803325e2437a41fc057229e20ec9768039107e437a8a7d0df25da00e4019914f25e3290c8a9d0590196405a8a7c05707c2454c8ab83f9229d10fe040843f248949b62ec868d07a649b423952ed80ae01ca950c42d24bd454e1f983eb22a548562e383c88e5700a439551d3a1c60fcc86e51b7a1c20fc486e51a78aca069a8aac549031145462b185470afd213e28e84b4908b0944420c5f1246d20fe41f915507d6454241fc3f707e2453a41ec5f707c920ee2f483e48ea705643a9412f82b204ba419c171236d20561a791a6901f177c326480583664852401c3a126352006019806e8fff015403747fd8bca4bc23f4c67125d905fe0b6817e832705bc0c9419982de06620dec54f23a506ae0d581bc830305b40c0418382da060a0bdc16d02f505f60b6817c875b0e641d643af87320eba1dac3990769066e0b7819a832f05bc0cb419582de06521eac39b07a90f5e1cd83d68f6f0fec950479f8f6e1e7a3b9c7b70ee51d9e3db87668f57203c3f447358f561cd23e5c8050f951d1640287448faf20cc3eb47cf90661f3a3a6c8330e991e3e41e878e8f4b21143d2472f908a1cba3e9c8450fa51e9e42787a68f2b213c3ca41f3907607ca3efc83b0fbd1d0642087408e5320fc394458f902a163a288c8030a211fee3ff85108f53200428847a78ff614423d2c7fd0a210c763d4831c8f471e9418e47798f4e0c72397c7a3063907ce3bc81f2800f1cbc00347298e52001a39ac735000d4b560b892d4a63f17bc1ef52c7809a4b1a94cc3a3253107360d881cca4f71bf493d527180a649c2922c3a52489491e1d09246a4770e8491d523380c648ca98ec5eb247146a60b891a881d705d407546bd8dfa1af20ffc1b503fd1c2e37d870a8e1f1bec38747118df61c420edc1b303b510961d28424830f05c40c3418982e206220c7c171031d072e0d881ca838f06c40e341c9836207221e3c3a1078d0f361d083cc8c371bfc30d43e587460f92157c1b7055d124e1d38492838b06c40e241a382e6068a0d4c173035106860b981a087930e841e443c587420f1217cc06305f14bde2f992f6a567018c95952cd80be4b32376c3850dd902be37d80aea3f3019c8fc52278742489a837c04d00a641ba98dc44307914c6624484dea49304c4012423582ce4922117c22f064608d298bc4052431479e93391e70a054c5602d91fca62719ac2ff52a1805e4a82988c05b259317bc90c47658c2618e2152c5c7259109761c082a483bf1d9418e880f0f51077602c81b303ba17c412b825d03bd4c3e33b85fea61b016495e41df83be0ba6174833ca617054400d80c0a47b159c91e53098bda184c2d6521180de002c06042f983660be490853078e561f12982c1b305e617d40ed52bd83664af23f1c8450fc54a861cc85b325414c0e3af8390a5ff0e6c97f44ad80ce47ea254c4ad09510ece1cc83b2a60317641e941e180c606cc17c81e0a5fb06cc97e52ff89860f528f8c1b305e647c297ec2f123e14bee040852ea5f301848fe52bd8bea4af296fc16925bd134e26c84d2a5ef0e8c03284dd07c94bd62a584b4a5e717a41f1c3a300b60f8a978c6990c1d20864208820a5df16ec24e86c4905720ec41552ed840e16e421892cea5d7158c2bf47a1909e1e8418e52e986fe0e5a07dc0dd02b2)) (q (ReplayFast.packedGroup 6 0x14b41d0845728760814479943f287a51060f48ddca87b146c29683a108ae0814479943f1b9e10aca1e8dd6a87f08141d08431085e3b9c0f48eef287b1a5c34288fea877165c1d0943b040e23cc21881c91d2150e619283370462372c0ba8177287206cc01281e90b2e50ee0e48dc4a873372c0f38dc691d305d40bb88e911ce0092a1bc2051b8950d62cb81c8a86704a40ca473189821cc42f053798bee019c9bc5431812a0602a17c62b0c6216b2a16c5c70b8a12c2a15c7990f6150a637f86170a5d509e0da81b304c550962a6808500fe14bc193818ca84714dc9dc54218286051c012541f870615a40a481a4a83b14dca0a541b8ad204ec0d154198ad204ec0d254178506036210ac5250a3e138a107c215062a083aa0ac34f011e0602a09c53b0d861c0c4239411890e13bc251540f871209ae37085670e1d099e135832b04cd4b5608692d4a81b195ca03540b821a12caa04c563280f0e2438854058a9246e2a01c37b04c950062fa81daa7ff1b0c15d53fd81fa124407553fba7ae16042a38480a7f306ec15b53f78a2a138a9fac05f03b14fce04a8210a7e31e3c15c53ef8b9207220c1c34f03061b0c3b3884b27c54fb635c9388841b1e843bd820ca7d7018c0ec53e986920a8c0dd82b70efe08520e3c5c9038d4f9e371870e8f131dc43c453e583a209028efd1df0571454623d91508f5715149d4479186f60a5c1cb450f85761e2c3c887a10f56143c25153e38c4e14fc381477f8f1e1dfa9f0c65724614f7e18b82ba8a13142425153dd8c6618b42d653db85324ba29ecc5c707954f5e2b1857ca7ab1e643b653d38be2076a9e8c6570712099402f8268a79f123407553cd8ece1faa9e5c22b0b92072a9d5c35705264eaa9e4c48909c10b7e0e882dea65b4cb422a53c780be00929cdc59527354f162408580a7871e1c3cd53c1859601040e553bf80ca483203ec5ed00f94ef62b286648ef30a8c0e887790f0e090a9ddc5f307bd4ee6078817ea76f477c15d53b58a1610da9d9c563274d4ec608a91a0a75f189c61c53ad8fca127a9d5c37b072d0ace2a4933a84270acc10953a98ac215f29d1c7a9086514e69d1843483070d2429c809501ee060a9d3c5450af94e969cf815aa7471f5c3b153a18be60f8a9cfc74f0eb14e7625a84b1008648529cdc5a30c714e6602081c4a72f170c0e353958a92208a9c9c54903194e4603283e0a4b3024c0598275033249649c7c74d0edd4e362e1938b806e07228e9c40b23a546ce02e91b2a713038415750db80be436a9c3c5630e1d4e1603092c899b3127466c484180be2102971c59d25c54e0e34b860ea70317340e348138b82204a9b7c5cf26dd4da60209368a6ff15a40d3537d8012072a9bdc6b5055d4de62e7804504b90b4e02085cd05a6072a9bbc7ef09914dd601f83c6a6e7173c02283cca48b020492241ff8c3207fa9b8c2cd03954dbe02283caa6db1004401536b8b821034401c03f10051ea63eb87a8a6d3170c16581caa6cf019490f53658b7a0ec29afc5e926bd4bc62de92f0a6c7107c30d53618bd2183a9afc40725314d7610b833c844b0b1c112535b8fca1fea9acc5cd03954d5e28984e2a6ab0d6c8e7533d806e016499e457b8a3a15ea9a9c49907654d4602b806ea69f058c0374225844a07129a6c4c307e20f5299ec5eb0b8609769589237039609740e453298b9e072a992c32b04614c1e20986a30c1d4bfe01c840f00e54b5e2e781c8a15316cc85452a9843a07228fdc7db09861cc639887c88f9b037403d80290f9947ae02b816700dd1f361cd93070fb51cd601b81c487af1cd43e683d6a3c70164037515b80b6102c039515980b64b828abc039082201ca8a9c10b21c70d742a791a088b3094c060445388a6145c22c50dd8c6a1aa286dc25f0be2483a420c25f108121162d9874725411f6e02892fe8003000482c4585805a10b423887dd0fb61eec3e18584907f0134963823d25ad1cae2fa92368b0f07f42d645018b0e11c2257c8190bfd0ebe95383d28003000487040b5895e0f32000d0db0e560f3c41f80b50752105400090df00b20fa499e9153108a20048738157258e1f241d7921d2126058c99285010c1a11b46b650dba1be15d42c08a56816b02d441f90db0822438a05ac72b009a437c1e7800100b220fc1f485fb0bb210541e980390f8e1f243e187df243a205c175930d21ba454c03790e521d611340ab8169098202d427f50dda1be20fc1f491570002016486f868d0cea43728abc57508e54376873884521b1161e2ea87db0fbe20a440d864d0b0e17fa395c72b21b911be950842d08dd42a63db8747a3c617fa395c00100b247ea05bc37d072d0006000905880971b3c2584001a1ae437c025933d0e5620fc1f490a90822436486d90e1009a49c411c87c70e8e02dc00087c50f76499c37b90e8a15342a40f390e2a153012c86c50a7a6524a82852c5b900f600b4103809723d60ec23dfc51d09651cae41f872b009643ca3a8c1e722b113f602d806e897f10ac92f446fa65211c206dc49902b213fa025d0d700961d4487090df107e0fa493887c9243a1efc25f840b01b6454c0198801002a015c85693250aea140427e8159092a125c849811f059e43a206dd0df107e0fa493887c70fbe1efc25f80db08de109c216842b202e4394281c22302a512fe1f490e124e2) (ReplayFast.packedGroup 6 0x9401b8dc583d2396a487c037121d36e642d80c70a5a146c6c781b31482114447885f1256225e4731890b019e3bbc6cec42d149125e62f886130a460cb44bc490b818e23c42f8885b0c26148c19692b1121637744bcc6911c55242e73180c711e221046dc80cd1b1e06cc0ba8177121600dc4358024921707a46e248f19cde363c0638337065a05dc0b988f1006e374c6ce923691e3398c6c780c711e2242c0d98a41066e0c94115852d0a361144613890f085a371a487ceef03d23a42485c2010e82243c0d98a41121625e41fc8ddd04063a624bcc1b31482242c4bc8dc7a88237124bcc0cf040610b474c8e9d214e3c52487cdd70406437a485cf1f1b9d23c619b832d018e17ac7474005885a00123eec0f52825031e06383370fba398c42d832d04c623c46fd8eb11213184c95c48f19cc62424196833704c623c419287dd0456363c0b8890f0b42239c4548203012a3a4c485931724c5243e73188f10fba363c520897907d23ac429685230a3614a490f890e948305d40bb83a1007200924bcce6312120cdc47883250fba08ac6c7852d0a46146c29484511d6225e4205890f921e3a9a4bcceb10a5a148c28d8529243e3aac487c1e31d2924263ee89091cc523c63ee8e6311e224266e381e31b8923c61968337018e098c296890f064a1f741158e6f1b1e398c42d851b1482242422889791bee080c4784df7819e3a348378df70bc601ec11c92d892130cb419b8263148205d40bb80391ba600942d389091bf64adc75849099de62422520c17502ee0fac4bc80391ba600942d38e9b256e37ec48649799d22380c751820304722f9a063c7dd1cc625e40638eb093b329044ec809513fd3a6e1f983f11e2d031e42d8325066e1f741158d8f0b7e031c972869124c610443074979866e0cb474d490f921e0c9419b87dd0456216c296851b07421144731832d1daa25e41324f1f84063a42487c325066e1f74115885b0a5a146c1d084511cc60cb4131890f1bf625e69728eb08fbb39bc0bb8175245214b428d84511b1e398c6e0817702ea06c401b80252452399c28d8529085a397c0f38e7926d212cc73a8e1b093225e23a0c037286900161f5802d08e216143ee80050e82025a77bcef71c0621047514f158cf611c2773c6f509c53ae62df83330a52184c2d686f70dea1af275ac6910c713aae7558ea31d1a10b41018c189d37099476a473189321cc2747d1e104d248da715d3e70cb9389e2f2865c9c2301ec96c483f80f6032441f4def80864a2a6f5c61324dd379e0f28e8e9bcb0e841d1841881f305d40b8851b0a52046c07c81189bc311041e44dd382ea05dc9654dbd8e0e34e2063c337065a05dc0b985e50bd609940634d858d3a183a42dc85b1cc523c6067842d1401229e0488c1890b739f442d8325066e08c4296851b0a52229c6c282071b1e00e401a84570966374c6f088f11bca3b9ca1d8dbc9bcb104c0f48eee9bc3081c2188c291402379406491e11bdd374e294851b007200d4259852d08ae36141038de1086230a46f28e2b1ba64b247134de5893239d26f0c0391ccd376603d80c9012d374e296851b07520fb422b8c189b7b033c5004d858a5a146c6c28039006e00d422b8e111b8a07a46ee8dd3287636f46e7851b0a52376425984991851374e6de8dcf0a3614a420986972442374c6ec84b30d0a0fb424c8d449b5f10c48524da1904e48941d84d9d817e09a2478c8f1008a00e46c948f19b4200dc74848a7866e0cb445391e104d123a6178929c914f23a44538d93114e23a475a81e9246e17ac6d548a79b82146c296885b0072115c1928337046223a4708803911e2229c74848f1807207a40f18c2708623bbc9178ea291d3146c296817702ea48a422b885b006e0c9419b82311b0a081c6d088a78862309a42dc325066e08c4a1a8daf064a0cdc11881750a460cb40bb8d9d1d36384447888e904ca06cc012885b114e3794a1c8ddd0e22241438387011bd61bc46f348a7874210c4733485b9c2205c44538de10122216a474ce1111d205dc0b980c702ea05dc6fd81b31e3d384670894371bc13a6e6ce8daf064a0cdc118852d02ea0cb428d817708ae0e8401281b304ca3b546fd88e91c2250f46f04e118406081c74d4dfb9bf608f411c8eb89bf714b4291851b0a5237ec11d8e109dab05dc0b980c69b3b36bc1928337046214b40ba832d0a3605dc0b98ed51b963b647478d9d0412115c1d080250366099474f88e9047e031c6ff4daf864a0cdc118852d02ea146c0bb8daf1daa372ca1f8e8f0412367478a84569b3b3a3c104817502ee23c421784311d963b0c1d080250b320f242078d9ca87f0c9419b8231286950f66e38db91b8a08e410288e8a86b05d40bb943c9b5f36bc1928337046205d40bb9435040a081c6e2943d839206c42cb8024a86b0c9419b8231286923c60ba817711e223cc012543ba87610bc2158dcea877375c2188ee6a86b05d40bb88f51e3f23dc0124f15874223d40124ef39d62104475acd9303c63662758ceb103d2079c7464eb19d32078c7584daf864a0cdc118817502ee37846d7802503623a6c10188f49b5f0c9419b82311b5e3ad4a1a81e31d3536be29681750a3605dc0d980250742165c22b943b1bc236bc0e48e9a9b5f0e8477985970be2080c479842d1e2a07a478f86970c1e104c6d7543b8a36))) (q (q (ReplayFast.packedGroup 6 0x138c17d812f107a11bc71b8e6b1cea386c7338e8700a21cc2097c1b31482059c0b4817502ee0fa40368dd3004a4ac41d182d71c6e39ac70d80511cce39d4261812e85f717ac18392b081f3009c0b385230a5203e417d8ee723a50cce37984e281f308e48f08239004e059c19b8523065a0bec3a0806d1ba6377407c869f0dea0c3c387829f0cba09b207ccddd1ba6148c29484e1066e0cb41998263256e1bd407c47418b7e0cdc19680730066031c34f87fd04da0c3c14f4239804e059c02a805900b608e417dc90f1bce1dd472d42398a4614a42708337065a0ccc48586f504da03e617d80f91cbe08e47038f0f1e123bfc11f82db098a315a11cce8102e606ac7058e1509860b6c67441ab847e4cdc5bf40f98a460cdc196826d0a5213847248df11c76391c7278e57098208fc63e4027866e0cb428d8529004e06ac07c800900aa016402b82631c7638fc6f881e703c608e47258e3926d201e46ce8e171ca612e4721849d18f503e60d5802702ea05cc063803300ea374c3a089791c6e05340a582f501f125e66e592331c7238fc0f48e4a8e8308a43a041ab8eea009c0ba81731c6e015c0a6814b05ea0bc472d81ab1bcd1dd601b8e988357148c29480f91c3a137a07cc5230a52102c26f402781f2009c01c8037006600d455a85a30b26166c4bc82010c5a370472d8e670b7a37fc737842d1b8e06ac3ba922526ca4a841f4860f1cf1371e70d851b0a520ac415a8e8509661b4a4bcc0f9001200cc55a859b006a00dc01c8dff1b8e14b428d89789b8f031c192869f17ce1e446fd4ab581f200240198035007214b4192851b02ee05cc55a8dff08a2387c5f387911cde02f46e34e1f8a5a00e428d8033006a25e46ffcdff00ed387634f85bf26c12ad607c80090066031c01a80390a46146c55a82990afa387403b4ab580ee00cc01a803700722f9c55a8e1d9c36399c28d852909662bcc73a84090932056473789c715ee11b457a4ab59c36399c72d8be70a5a0c9428d83330a5247d431c85c505aa12e474282b5093a2ad40ac8e749bff1024579c5230a520494270851b096639ac5798e7481f303e40374dfba46e37ea6eec17502ee16942d3802492f3114431f40f980ee0fa407c87ff1c3a01644bc8337065a37ec34f890b04da0a741118e6f00b601646ee8dc1019637ca6fdce5b1bcf397c0f28e7881f325e470e8de700de015402c805b1b9637ec09285230a52138407c8e1f03c600026fdc90b00b6016402a86f51bfd379e4bc8e1d1bf601d452081b31bcd37ee09283370a460cb4294805500b2016c1318dcb12161bd427480011bfe078c6fd8ea71c463afa6ffc523024a14a4274832d066e098c6ff8ec71d3e3b6476f823f1c47131c63e4dcb9d62372a6f3c4111de6372e7688de71d3d25e670e85c900f2072c74c81c9059608a4063805912f236744874dc58bda19826cec51b0a52104425a93d892f308a40638055065a0cdc02c826310b636744bc890b1b8925e64bc80c69b3b14b428d845110b63b2c6e58d9d1d852bce70d8af31ccd387614281250a46146c294807700de0fa42098409008e015402c84e101f212cc70f8e1d0b923a640e482291c463bbc7178f0315e63c5a711c1ad0bb6079c6ff8dcb1d9a3b1c3e68e229c3b14a428d84b30a4604942708e1d1d223a4c5798e9703ca3c5a749cf0303ca3a4a748ce9103ca3bba70ece2f03ca387274cc21f27dd387e294851b0966148c09284e11d5a3a9c7518e1f15e7130c24c815915e523a647491ea91cf17349b848a99152023c4734a2193f202545104e95866e0c940b88177015202b401e822c9d1f00cc0394e8d82ea05dc0d98067004938ae12980c29c2314b40b8851b02ee02b4053803f089d380e27191fc9bef4dc40e582cb096937862af819897cf2f9c6c7805523c12f9e5f38de10d421a746fb80c71b1e0a1402d846e9bef0cdc19682691cc637cc6e08e811cf2079c41f8e5f1bae39aa6f0cde11cdd371e0b88df31b82032c6e34de197ce0cb429187111be637040658a370e32296a6eecdf31b8239ac7408e5f00f6177c02692da9baf019c91a4dcfa57a138a6e3c9db140602545244dc59bf628526dcc3f324d92f9e3488695018e363c4bcc059121f398c73c81e71cbd242e00b80190bca3ae2478c5bf0bca453a432c5bf0c1d216e0638e631b8203246f980551b1d11be42d846f07de0fec77f485b9dc63bbc1fa8eea88df11bc78142858b8e00e42078de0818f031c7318285036206cc75842859b1e216c01b82851b8a398a42dc2851b1e398c0ba8177004a07a40f3806f0b2e374c72d8e5f03960bfc958446f87da3c5a142ce79018f031c6c78e6310b60cdc192832d0b7e1a74209860f0bca17ac6e98265006e3b541158dfb066e0cb41328be7064a0cb41428281072e3192063c85b018e23c42f8846f10ca3c4c4bc92b090cb363c06388f10be2216c95888650b9200dc18081ca90cb11bc73181e921bd11be6c780c7036629046dc8dc708de0fcc1fc8ee288df371c6dc80c711e217c491b82371cc6242c06786451b1e06cc52081cf08de3b8c77b85d9009a3842237c17702ea031c0d9846f004a398c48580cf0a5a146c6c78a4108a210b4432446f9cc636e4346885b018e363c0d98a4111e217c495889791216033c237890e9b8f398c6dc80c71b1e06cc0ba81770746) (ReplayFast.packedGroup 6 0x106a160c65707121beca0380af1c36147428982c1068e0a2c1c483010de61b7c8b190f70c2a19042e3942d221244041c890fb0f5e125c3a78d56a1ef099496d82689c2335cc65b92730c9643dc984829a8a5b146c2968e1108a94c2e82d905903ca419a96cd1a125b20632984c657071209bc37d9407015e4c222c3d1d10b0e0cf2984c553068e0c34180860d0d4a11e4160916307221eb43d791ad0e9e33ac9848ef31c3a30b2984ca7324aa2c3a8b1c36906ca2e72160c5230a260d748d0818d058200ec19e81fb015543de6b98cb722c643da978c27d050e2faa742c30d1d09458e6b9916324e54bbe02f92bca5b7017c95852d9807602aa95bc18d234200ec8bc51638cae183435351618c1a1a92874c1d120b5192e3258d168d2b458438091628c97192c316863321d21a5410f86a104461a7c14a8be7015e030c6f292b7070a4b2e82c906703ca3d04931905aa56f0d6c37d870d23a241ac70b50ffa4ba406c87f80cb20b944de30686aca1d344dc87451c1956a16b400f80c0a1d318741868301015e470487483892405470637d80c3071207d48e093d124ed450e37d856b0716069c46091d1003e020c2d6913b85520cf289bc65721ef0c3418090e985163a12835c3a107461052742d2c51d093c2605981989aaf2d7c70e8d569d0b030c82e8de598fe02cc5e548c1834a069c02e80c08c9718347848301061a192c23c92530d4a193c3298e850e020c049e9828b061a0d1c1ad91ab258a38ac96c86cd0d920b3455a906b06560d8c1198391011220043d78de50e9e16b471c88c0a0d70c049e992d90de61bec9658523253d192e3068f0905160c04186864b220a41ac35280af018644fc83490e90dc24c1494b90f5035642e2874c45b068e1c34195836307221ecc3a692eea0d73c24180830d0d363a169e9912721ea44dc9628e2b03ca41a487280cb043a409a325c60d05161c0495b864b065a148c38786f31d09192e3068f0905160d1c33483e925b61a9405780c321d20cac1b183910f661d3497886f3260a44ec8a1906b21ee17546ff823f102e20a432552f188b64bbe37c835b059a08cc04480d8a1d31bec972870d0de64c1487b913b03ca43a2973d1af07214b6e3068f090c9e194c34d92daa5cb0d6c15f935ca5b70c049e9830d258a38ac96c86f325b60cac96552d9a1ee4b6489452db861a0d6c36786cd0d920b3455a82331002107496bc03f07994b2e18093d306b61bec8e8929f0ace4b2c96b90f725b344ec83581e5019643a410e902aa5af1b343648ab50b5a47f41d08414a5974494877912903ca0b340008f82a58b15ac1c58e3f034a069c370805d26154ae600d8150a56f3c2418086a727a6442416690f2a55313bc85a5273a29e345a936c41d262a1052931c05903b147060fa835b08de47041155259876e113a91ac291050e311a919ce3f1b8a02ba8fac2bf06791c4e2b5838b0e25478632d85aca29f1c8c6b84e758a9a39d2773c6271dcd429e0fc9362a14b15740cc506f86d20662827c74f1c393c7e1af80a504613c5e0598f15824e064a789c65926c53c3e3d683909e13195c14a86a69e0707e430d4eff807a4aa2751c35d1d453bde096855d032d3bce2a194149ddf3a740e4803708393bae1dc85d08d831b043e04ee781260842771c08901a13b7e1ae91a09db30d6c14a81c103ea08b276ac093282d3b4632886550b593b361b992588b0b0fac2c24ecb88264cd26dcc0cd1b713b1e0b894249d8701349734dff8baa37fa3eec34d0fb93afe244940a9d731574a194daf819236ba758c34b27713ab6028934c805700ac97841f3805e4d4a07dc0e501f506be0d781f29d270d3c7494e3986a638e2703c05b1c0d3aae0189364902717a44094cd9805e3362753c35127c53a8e2a693b0844b00f41124e9f86fa469a326c6710bbe08f4308864c837b05c40de42c586b2062a070c2c501c102d62e580b49d1b0e8c7464e9d808a4b5a74dc411268120f6033883c839b01140e64e9986fe492c984870e9d2f0df4a0c4e938a8250c2748c541260650c2740c5650af939e691382a5045539d68d0818d00fe4812737c113031d39ae29d80f306a605fa733c563070a1c3a72fc5471caf11ec2bc4e5386860a1c1c84e1d8a823872727c6cf0969392e28c818e9c93195c0574e4783324e3c06b4e438aba04a40cb48158512205271fc56b07161c3a71dc26504d201fc9e34e398a860602717c4c1209d388e23280d49c3f0dfc6814e1d8122060270dc3890cae1c3270bc6df258938561c5856b015e1c3c32992c49c170e2c990444986ca0e42172c43d089214ba171c2e5062e0b8a325c6110c950386070937a9c0f102474742278b92089c0e440b5808602d26ffc5af262537ee20892f282c7015c06f816302a137c67a28f4703ce3d42487cf4503c63d0a0bbc17502ee243a6f3c0092431372e22086389b8f01740aa4dab824e38da6cec635015136662df8d849b27017c93b4ab5803249ca520c523065a1c424bcc979137e03cc4e9497981ee03d44db490f836200f4012490b8b660ec2432c4010e831104913473386020c340a740f9807a03e2398c0451d3111be0138e7c847308e46d542fb8e664bba013c0271b1d08e66cc81e51b2504be34f85eb10c903e62e482290391009e2918529004e055c0b48167047203e40d992bd1482)) (q (ReplayFast.packedGroup 6 0x48d691a8c13051234aaa70c28b0506304a5ecc12b024e2f62a6fd38f032553763ad876ca9b71224900c3b7240153660da81b304c9535e9ea82dca84f02fca1354d58b9218eaa69c6d70e110516244854b076e12c20a0c14502820092a68d4c900c6098a89dc6fd2275533e141828f188d53261348263292317c495842d986020c2c8a1829b22860c2c16c830d0e0a524415894c89c27152c70954cd9f0e3dec0f28f78a997002406054c99efa0b0403b53e3801601ba16cd14329220b641aa8d83061a0b1c14d94c885b3450ca4882d906160a6c80d8d832952023c8a1829b061a52441588f7d299201dc16582c1030e1c645a341ff810607fa16cc08905b2532ca66830d2286524414d93e30a9e054c7be54cd8a260df49ae54cb861a0c2c8a194911b060a6c9f18edf059653267be807724c64f9e30690f2a7c7450c14d94911efa20040198013014d0b668a194910616360c18693e3264252a41a18e530f5a46b49f381ef05b2531e38c8be0a7c7318c6098d2d1756527478480b327c55316248852ea9871db4a5bc75b02b90456367854d02294f9e5c18c8d154e514c62c4385870a4f9a9f1c1ef25e21dac3b7877d0e9a1e1c06a824708b619149f1861d06a20842978d2f1296e318a08ac1152361530629f86210e050c763b8831ca97f024c313820ea97b1db43ad815aa97709d40f78848a9734e3c06854b784fa09d460954b5a6f60842a59c05d029552c62b481a8a95f0db43d054ad8e462d9aa55cc130e46311aa54cc13294f1c6462454a588563aaaa51c37d034d528623580d890930d4475388491dcd527e2b48149035152761b683751a01518e1b991ad0f0a0664123855328c50b668d682d91e123402a4dd37b041551d63b394748c57193c31554998a4e146425954978ec61e0410754958eba0dd48d68f08a9271e04105549184f20a0c5f5548fa34603629cfd39f02c1522e29e948aa91b0a2c1478d2aa8af200401994569f473e8c7df481b8f26206aa45c0f302fd51ce145827918c50afe1ad82bf28e53e8e7c981e51f45197e2f8865e828f15a40a381a8a913004c0ec417d812205f2a43c51f0132021aa42c3531c3951e6a3c876ca483030c82451bb86a646ea0d7c48f0db61b249204007835e001aa41c0b321d1450e8a194818616345aa3fc5191dbd51f629184e0a8f70fbc7eb54798eb6057a21bc465086d51de13c81d11f4551d64258702a8e7086c19e4fc19f861c047e04d9d9b3a08aaa38c1a500ba069aa37c06f100200d40c352e58a3a069279acf471e6a032c7dd4e4b86b64b9410e82cb1c9548de2fa9236a8d70154a35806ea8db0154039946b801602f2a34c05525014d4694e9350a8cf1c546b853a586a64e948dd42c385860cf2a32c7950eb949fe95d927ea423015490854638c8a1c42a30c05702a1517e9e994010e1951763f18758a8b700340a8545983ae09928bfc059256145f68bf917b0cd645f2a2bc013015151263ca8756a2870e3c8a15341871251228a7c6e31c7d450e8a1914e9db318cc76c51438e324d048a15455824e0b828a1c7192285514e2af9254a8a300240ec51f9a80247e40ec806309c9512e076944aa28735cc186914305620b0403b944f818637947a05341852a4d046b9544d8f021dba965cde52595512e044817aa6c70c541c8462b8c564d8aa24c65b0cb2192aa23c635045d3856057864f1c290b6605982d8900b1dac8524647871615ac40241f183e2191c1235445865608caa21c635045951061a28e1ca87f1454270543d80aa01740b5543b827a0f6c27254398a2a149422b5437a7c235caa1ac29503ea0e2432b8e1b21ee17d48ed5433871215ac0578253034d50c614a9340a46f017c91b54258dfe07e419e42d982de46b43c282d90f413c262af8f08a4931c646b94137826e4922a09c05500e54fbe6238ef316cd3a160528e84a38f471c3b7478381aa1ce639c8782a7c70a6c35553d181860a6c82e5365a6ca301a9e7c131279d46be8d7819684831e543c281d104814f1e1b98198a77305d415391bc85cf0c6c17340b9817602e29d8c54f1a1d4296059837321494dee3c08762a6e302c470553659de62cea120c2df0636090286ec47921b906fe0df927ca28702bc1c5856b26a6450a9b0c6b105f54d760d3807f1181450e329864f06b60e2c2b58173034e23048a1807f06b618cc0e082328ccb15ac3324d579aae1daa9a9c1a7269b020c46051efa3de18a2081c103022200929a1c3b708a54d0670d86df0cae48c41c4933783ea43da990c36706d22e0a402c80500be4d0a969c59125a54c5e0448e38a62b38fc37192c4a6270cc419183370b0d02e605c802481ff03fc01251c5834a47140a85309958e33e40948b9ca4830aa435e42fb85f633624d5c9ab135a16b291ec2a90d92490289bc53f0a862d4a884c6e124793bae15380249c2318dc0e0860b0d9a3baa325c35b237a474415485ac85830b0468b461583a241ca16cc24105b2064a160cd73196e49cc3258e1105820a6c30a4e858a9e063a6abc74f1de5185616092f106023a12160c657058218ac31884790c2a1a7ca038e1b0ace0c3436c86df156a44240378d568c2b11e432b91368583195c1c482c10d421a7ca038e1b0a3a144c29185670df61bcc36f926d0b8e190430a9109079a4b4425a5109a4da002401c8d57a3fa) (q (ReplayFast.packedGroup 6 0x1dfc15b4de586b24ba25eccbd92611371e1b7954c99ff153475f49a78a9a06324a8d53b12a216b249ec05d02990bde17b833c92272bcc6e3433f95e652ca12cc0c31bca46ac4d340e581ca0c340e194670df638fc057838b268a15ac49e9547122603940d2813105ee096419f914f024a1b54a468d170e4633fa12cc17123a20cf430c927f03fd0396a33838b229e1bec0e1856b127a551c0d2947102e23524072831106ba096419e91bd26a5311e00d8d48927b519c623893ca4ff525c4d6c09f0212061a489c913135935261c5914f04d60542695d53929250bde17b8d4899ff33fc6958cc71c970d94a154c47a8ce38fc05785ed071615ac0e1817106b24d14a3894332456311c725927ea45738fc1ac838b0ad6069417a9471268a02bc0b886fb1a920cf40ff92ad030e09ac91541c3838649ca9f1c05527c602faa27c00b29950c6e0b381a48387070c18d946725970dfca8d52c58016002405f5285839600542ca82aea46b53cca304cf9806e01ba579c01b002a02f24d3c483250a418a4a8cab5003e02f249ed433053d244e391895091c749ac15741c3a4e609bc18d946706fe0a4c13592c5060a0c3ca2f814f1226087c10b81c30e1e154c6f280c3209241a482d906d05b633fc5ce8c590d060dcc72341c383620c141bf826b061e053c1ab82c10daa1b6436f88e3038616b40e5800d1bca030c1578df32849070e1ab837f05821bec0e185cf289e53cc03782af0232016c19e8af31c6d244e962830528ce0dfc135830f029e0c6c149945f12263794061904920b641b416d9065098a33e2489c31b05260c1496286f501864b2a471c8e31252244c49e89a706e648d2962d46706360a4c8a7830f2589525e05c8dc4a7ab525c61b523585464f526a4c0e529250c6e18d94ab063648d46a494ad168d35261608d49292f06ec65b54938d720aba9f7c2a3230b0dbc9ea4c47a8660a7218dc30f058232dc18d8c37292e2d6218dc2c106352d9ea72876295fb19f438091848637533c5b38afd198e311c9f7955d06a653dc04787630636524a2e2c5c50da5556e2a781092ab53a161af8e84839f049c0e7556582b653740c95497851e06ec31194969cdf15341af809f1cdd558e048948f1c3955860f28fe6a9a70dc4a69555f8166391a784c3751e112d7e0788b5eaabb06ec62353b1a702071c94681cd27324ec2a5ec3710abe049ca5e8196aab702840c4555986820d0c5fd53b7a76e1c0aaabc6d50df1555636d848f09bd554e35f86f8aaa31b6c37293dca4cb17cc932554f81ea5042aa6c76d0f325152aa5c36f06ee3402aa4c1ef06921cbaaa3c359016d3c7e31a8f1ea8ab0a8ca2a4703869a1c0aaa2c00b0036047a5eccbd915d9509e00e8017284d550e3399102aa8308ac309953f8b9218e2a9ed2b5214954ee00e8017017954e600d8015018154de37092a2aa6b03b425c51e5a3ca3ac20efc36d0546077aa99c34b01e253d4758553180760462a97c34b2a0247949ff552d8d761244157552b85460ae2a94c4b3096a1b2c1e455278b42169c32e5525803600340545523803602a2711c27f1c45534e2ad94d2aa43187435f870296bf03d45af551f818206a2a8ec0330151546e1ab8396aa330d941b58d00aa2f04a40ae53f1a7e21e8aa8ad1e502f5544e2f485aca93f0e0ca4f55118f1e1e8a0e7c36f0f2a46b416e8193039e02c413154b7a96e1d8212cc1730df60e2c2b59345015e09ac0d2947102a2039419e81ff84b207fa9b8c317024a4dc4123550f845a543601e950b8b86072a93dc2ad0d8e49ea6a4cd49292d092601b81ca848b092418c8244a68711e49a15509a402149492b542ba85647229ffc0f727fd541e36586c723c154162f592daa85750ac1c855038d3202baa80c34b0a7a03dc0bf54ff806a046277bc36f1ded53f609882aea9f7039415754f7869a53dc7795497811e525c77954f9808a4ca2a7bc0f129eb1d843c782b6a7ab04b42ae82e127aa065aa79c00d002a01baa78c6cb0b5953be2a1835328ea38e2a76c231045a539e01e9358a9c7007400780a8a9c30e9c1d084b0a3c319648f0545ba902516c05554a98012046a6c9c2691b260992a40c013001202aaa03c01f0022029a9b2c55f06ee065a6f0c03326692b761bb8de085830b0456e42d9a68a0e1c9b2839685830b641608e491ae61c64a405143870e450a9d8c54b08ae149425c536584a602ba8a1d46f0176015c0d04d498c4635c2160c30105822b761859272858333ac186830b05b20ac456e87050cae0b048848e1b00ee053c37a93bb1f0e3e047b28f8507ea352256ec30b15ba0c348a194e126ca53b475182b106de4ec472987ad0f6246b43ad94e7024e514c1608d7d02be13e46a553b19d462b4c68f8d2d024e514c3b5876d10861d6c0ad815f01da126c76f8ea727614d9616c914318262ddca54834722c60e4432b87ad235a501a56ec30b22862b746038cd326ca458c3afc75f1ca52b76185830d05b20ac4a7187050712195c160826b0e1a01dc0a786f527763d947c28f871f022f641fa8adca9c7450ca5494ed29ce0dbca7794531ae5501e1b794070ace538aa77c76b235a1d3c3d68ef31ca62d1aa76cbe10e322eaa942d2851ae153ae6da87011b6153a60fd809b2635539e569871915fd53963a69416a96302c4a585467a8ce35caa71cef71ad5) (ReplayFast.packedGroup 6 0x17fc6ff866923ba3942af0c03723d5576e8f58e449d83130476054eba61a393640186f89c833904aec8e4ca70757442ec92a6a63b00dc165816924cb53cc08f51c1867617fa30fc5b30d6217fc40c87bb07660eb430f8db09ddb20646ff43af9c1e3bd402685b3075d197e37f86fb04a2197a727cdb12bb2367a6d3d5d91cfd21963808f24906f35043248d3e9007200c41b869d2bb203e437f86fb1b0e21947138d9f0b860cec37f83390dfa0cbc0d88db3107e362c30285ad2382004487b83012a1521966cf85c306760ce419786fb08a24c746d98d9b04ca08ec638871518dd20de41b8803806e104c401950a906f1bdca75433b86763642228c5e52705113e295851908a203e422748258a32149c727433b867600dc412950b29f220dc7768f04906f0cec41294f9006e542c41b83ef1cf520de7768ef0905b19ec11d8c80904b0fa4401c30d00ed0cee1f494f10675163e29585190e6220dc22a458d8c2219ac314433babc2544c1f48dad1b4653e49b7833b0b621b3c6da433baa2636b419d95db1b4d0cee19d858d2bc2368c1f4936f092a53e41588803104a20b436282cd1b690cee0d895e11b46173c3e08d9b035a57542f78db30a420e8c28c86ff0a560cec9328db70ba60fa402295131b5a576c6d38865100636c43c986110b1e1ac44738db4abb70ff46d44803abaa17bc6d99227084e3a7410085cf2a2636b419c832710ca200c1188db12bb64b3aaf0d5e107d20feca788da8abc7366c0f38d9eabc339eca89c1b10b86544aac1c69b0cb91f0637f86fd0746560a30fc61f00061f02a6ac68d0cea3b6a6e5c6ff0cd21a343408da71b9636c2114c6ff228237b411494d4aa271bfc37e83a32a25577e01e821d22f1576635095d8abbb10c41d855d98dfe5762aedc6ff0cd219ac6d895d9843e5352aebc6e509bd3bb6aeb83ef07ea3bb2aebcf0107f63b92aeac6ff0dfa06c41d085cf0b5916de2db849708560eb2ae9c5d90bb63aa2ae8c5b30b623beaae7d36f08ee4dcaae5c47b0d2e02b4812847b015a3cc4ae7847b015a572c23d80ad03ce4062ae7c47d08f602b4ae594e503d2405aae6c04d2601539602c94e4ab971a6c80d55c98b96566aae3d2b91181293e3118627149d57161ac8186ab8719bc30882090c514cbe2a5932f09715706165928cab7f03cca5b948aab7b0d5c14c8396ab7718d435553418df64d02adcc37f0e1d539e2b2837d0349530e09394c324a91fd616694e689ff47ec261858909fe1b1441a87f489b313649dd559fab3e209aadbc05500e120de10e8e9c8bc7178c41b4da1886200b46d087e8ab6b1c8cad9c7151a3556c61048f88ab5f151c9d455ad8a8e4f5aaaec5470af9331eaae8cc6ab570d644d355a98a4a145c25855a7987e189c6ac55a58ac24f22ad1c5450af612c2ad0c0e514ad567e91283b4ab3b152c25851e7892e479aa54c01529513fc67f787011fe14b0e2a284b10a3a15f22eec5dd2585566e2a291b0ab3346ec95a8196ab2f3ac495a8e42ab2b0e24386547f8bd20f7aa05c34b02fd4df60ed81d90b224df20bec54102f94f3e2a6940a9b7301346dc419b86de066a080c101279d3c4e0fe8f12a26f14d489b54238a8a3a0219bc34b28450c9619b846f0c3a0c94118477986da1de271dd4d91c751f3602687cc8ea70e643a94e91869e3a42163c171059651fc163516583d2078c8b255939f960fe47f655919d263002ac7c5570ab215545ee558d8aae15644fa558b86d2390a50bca1713cd4f1e05993c6ab13521458e4f3b9e6a03240668f3aab0f033c79655858026002405355838bee16b2a8dcf7d2a363d02612ca9b09f63092abec03f07914b5e7de957d1e9d113622692d6ab030be426f556baad63d02abfc6cd038217427d5cfed03ce3eaa7dfc06503453ede7df8fb707de3ee2abec0c91e7955ee2928517096955e600d800d0155038e071811aaacf06c4ab341bf86b608b40df8230820f1234083410382064682ab3c1b5045952aea55828b2acd55de528845d148d55d62e083ca95a32d2c6888091147d2b3e5688acf09e63472568c4f709d62b42ab9c34f05023a42ab8d4971ef955be7d581e31f3155b62a7844e9607024458142a78792003c2d64107854e041a9c5c5c92715285e5078ef7142d519e1659466aad73df40668f82aad331745908e1d1421559e4f28281295502f60058009017903fe01d80feaa9b171c1e252d78b8e4b5aa8dc0c91e6153de7a08f8301963cc2a78c05b29cb00dc03954cf8ed2065a8fac093011e2c22163c2c723e9532e7f68f9903ca3eaaa59c1292169525e7c180cf1e612c560488b1497cb525c5f25467a44e0b3425b4eeba3a23bac19e4be5a8ce2f941418a10a92f0a2ca4b54ada9660a2ca5654b393ce09dc4f654ad84f22df2a55cb6d050627b216fc36d05bd525e13b828113ed52362aa84c8a573004c95c546784f209c44fe5461aa024ad477b542b802a0024090419b8aba04b40cd53d58d8e53c29a9c36b06d22f82984c27126110bde0b982f703514c260f78242a4ff3a740e3928d08a548ae07894bca37b04a4a618e42a15b48acaa3425985465522072cd7101ca1c8c68b41c38376326a072c30b28ce0dfc0e18359072e070c07290ad05260962856d467038603941ac837f060a3afc187826b029e2f649ea90ac9d7f4a349cc81868eff))))) (q (q (q (ReplayFast.packedGroup 6 0x11c47728f011bfe20643dd87b71c520b4c32fc7011e1916ee3dd8eec8b1339c423a84710b12368a179c5210a4e17dc3fc806725fa0bcc70145899ce211d4129866b0b5e187419d8da11b0e1fd46da83990baa0cec6d484970c3e36dc0f391f11b35161611b823b1bae366a23ac0471cd90ebe0238ee50676146429380791e1a336471484b12639094e023833b075e3b9478385c92bb23b2423a8f051b4a00dc0e582b10b0a3c2c33b807905963c341298e288b0b36949c5820101f2375401684751e0a5764764833b0d26200c213890b0f7a1d0c6ec8e091082079c7544475abb2172434e84751b4912be7138f0a88eb3b2419d8339065e00dc2098ecb08a23aa47858265047619e463743afaa260ebc2388dac875f369c1d74471881253c21d7c1b1075e1f042e49213081236c21d7ce6505f7079c73042538b66336417d87bb0b1212ba0dfd1ef1af5011e6df833b0dfe1bf437d81b1037e011c2e185e51c9e16b206dc6ff1d69011e0238253085610b406d8f2101f2377a06dc0db037e011c129842d0dfe1bf437d8475075e03e42e48dcd076236ec9378e411b710ebe0df80db008e094c21684750bb210ac238866906760eba06dc1bf008e094c215842d08e219a406d844f0676087c7908de31dfe577c2e68e0f27065732238c0db089e1bec4018f211bc611c44188efe88e311d41634253837e011c06d844f079e0cec129880308e23c842c28ed30d0e34dc20b807910c916164018f210cbe3acc2dc833b0df620c49388eff0f8a377c3dd8d7a88e3036c129844f0d12354a163c6ff06720cbc37d865d0cc617c41314253837e011c06d844f067619a412982c701f2087c6ef84711b7611d606d83cf10820ec401e84751c32366a23ac03d01b60f3c0f38e191b3d0ec66e681e71b910b1e1298669008e036c22783cf06761abc1d88471058e577c7198d86858f0ce41978dbb043a4a3416380ac88e316cc2ec92a72b990ec67908ddf1dfe173443242538cd206fc02380db06761bfc37d858507621abc23a84711e42383475985b91af6094c02987b90f86199c2f68f270bc23c62238c047067611c223ac2510be2199a1d8c0470cd200b406d844f0676172410f84711da6033c02380db089e0cec28c86fb0a4e36b403c93c10b763c9425c8e31076212743de8d5b0fbe1c5c23a4585809a032c2c2482d9c1a38040f38dfc88e3176442243d38c1a257a0dfce8301b6113c02383cf037e11c419d83d310063c8433a84151a7d200e37f953e88e3036c2278047079e06fc19d86ff0dfa146429381b10cd211c407c85c90c8220b49ee896512e6105c21693c100f212e44018de9093a261a416c04701f2036c227821f0dfe17243208201105a0cec417842d1b9a079c6c38dc9278201e401b85f5100637a40e58ded05624d82417c0db089e0f3c19d84151a6120b66ef8ed3019e0012238c0db089e011c35281bf86761bfc37e81b10b8606fc2d6896512e610ac216860d0dfe18e44cc8de30cf63bfc76b41bf8b860cec37f85eb0c0218e41e981bf1dfe378c21686051a6106fe19c832f04ca06fa1e9c42b0cde354a0dfceb7105a3b5a023c0db089e0cec37f86fd0df606c471e8ef10b86011c77a86390d223be472685ad0bce180c71a8efc808f38f477880db1dd21bfc37d80470cd219bc7138ef8808f06fc77c85df01b611c471e8ef10b863ba4227833b0dfe1bf40d884731c0a10bc4178dd10f9601fc93883d31d4a011c02885eb25b6368c7228cf9027202fa0dfc4710c3a38f477885c301b63ba422786ff06721bf419381b10bca16b400881c9037e3744118842f0d3226020dfce3d1de2170c0d886fd0dfe17942d680110396072455a80db089e0ce428c8eff1b4633e48dc81be9c0b38f477885c301b63ba4227833b0dfe1bf40d88473085e374477f8ec51c0a174c2f285eb1df23a9430892be9c0b1bfc37e85ad12ca18344cc44739aa634c44b986030b5911c671e8ef10b86036c774833b0362381472887c70fbe11cc2388ec51dfe3742728c04d0dfe1bf437d927107a64b1c75285d31df249bc727c65d1c9b18344b24473819a1bfc37e86fb0fbe20ac239864d1df217942d68e418e2e267a71ec0db1dd2113c19d85d91c7a3814ae687cb103a3904762821f05d63bd2238c42f019611c210fc6ff0b92087c3204e4186761a346d180792ba217fa71ec5fb01b60f3c7198da29c6b1c1c6a04e33806e386602a841500e516ee2d985bb1e4936fe06d8e709af700b4aee4967890e4d6ca084803885610b471980f91b7d07ce306906a81b7200c0f980db1b5907ce06d8da30dfa07cc3e4c5cd05a60b34a4c86d283e7200c73b80db079e10642ec85b306761bf428c8527096207cc30e85c9278236d47278d8d092e079c66c89671b361eec6f58819261e36ca0f9c0db1b62036c3808db481b701e44018e7b1cee149c28c84b1006e0cec2ec95d101b63bec0f987db23d639520f9c33b0f8a1eec0f984bba63a38d206dd5d10bb239dc293851909620f3c19d85211c32049426187db09c21f243e5921d103a17fc06d868b0df63b1424b84bb1af5036e19d95d10bb239dc3ed87cb103a17fc3e4921d0986149c28c84b12bb24c7433e8ef501b638ca70cce4d29d6574429385190962176401b8e7706761bfc37d95db2bc238f40f38e41263a38643db87bb1032) (ReplayFast.packedGroup 6 0x75c67686d70452033c28042f3a4c6320413b82fd1a310b1e7648ee109823b3a129c45b00064dcc2c785cf01fe4dbc10f85fb1d3a094ca6a90dd058e3b3c6b3807927823b7424d8e24858f000c74e936f043e17ec22d93730b1e094c86e94d50b9e03fc0f38eaf00f24f0475e82f31c41094e22d800326e6163c10f82531d9e079c75742538006173c22d93730b1e087c12982c727820cd2129c5210006173c07f84e70a4e57542f684df08b64dcc2c7821f01b6174ca7c82b11d3a0cec03c8252858f000c07f845b26e6163c10f849b00f20b1a19ace2503ce3882163cedd03ce3af2129c2c71e523b7431a8252858f16c4163868d04a617fc31a88171e0e3adc8a087c300a61782163cec91d423b8402986b10bc249e436242538d1a35e40f38ec11d51087e07f8003043e104473d421f80064dbc91380ff0b9e149c087c07904a503fe001810f01b6173c0d88db11b4a1cc4a8980fe821f087c1e7845b0dfe000c1d086fd0b9e043c93795d50bd6036c74e8db11b3e36b407c94d51b0e033c1638a58821f000caea85cf021e367c6e5867b1b5a17946d9410f8006575419d95e3021d0b1e31a841b244d043e19c832f1b3e366c6d685e504ca36cc11d8c690c06320207fcd9f1b5a1f041d740db843e043c06d8dad1b3e0ebc08780db1b5a19fc001861d043e116caea85cf07421bfc37e86fb24de17d43548db31b6e1c1c6ba40db8006036c74e861d06720c9c10f8231021e116c07f86af058d036e0018e9d0c3a0ce4193821f0462043c22d832f01b61aa407f82691902296413c8e6481ff000ca7c804507420cd429381b101fd0bce24d8d6681ff015403f927700de48a409b80ff01d5043e001821f2baa174ca7c833b0bf6544c2f285eb05e60ec4208936f00ee043c41243b19b4a367c6d98d9b0c2208ec960927085e71a1c3378ed30bca3b6a10fc00308b6163c10f4253a7824bd210fd3730006173c02285190a4e37da0dfd3c10969036e33f866f1e45011e33a85fe8007094c22d844f008e0cec37f86fd0362000c2e195131dca06fc06d8f07085611ca06dc0472a263b942e1825308b6113c19d86ff0dfa1bec0d880f91006036c6ea8f0b085a0f4c2d685e70c0636f478841bf808e000ca8981bf1d92094c22d844f0cd21a1c4018f06837f000c02395131b4a4e341008ee50b86094c22d844f06761bfc37d81b1043e3bfc7838dd50b7210ac6bd87bd0f2606fc334866f095d06fe37f86fd259e3c2c2f28699130216b2001c47500060bcc0df43af83ce366a179c2f31cfe0e8c129845b089e1bfc37e81b10b92087c3e085ad0bde3b6c0f38eba85e7094c22d844f03620bcc77a85c9043e1f042dd8ec485e70cec2ea82530cea16cc2ff88190f764a8422d844f036239fc07c85c9043e1f041d841bf80060e8c129845b089e1bfc19c86fd065e06c47908ef101f2172410f8ddf0f8216b4769842d1d6617bc0678f2304ca08ec5094003800606fc73d8e6905e6016c2fb91fd0a42149c97e8dce875b12fc2db42f39d06094c215867f0b5e39842ed81b10dfa1bfc1d185ef0b5a1734129833b05e61d1c92f42f3867600bc3a3833b075a1254179849709750bce98e8e2c837f000c1d1825306761bfc37e81b11b5a36cc6d185ef0b5a17346da81bf05d620643dd85b71b5106fe6d685db0bae366c8f88db68007094c19d80031b5a368c2ea81bf1b3e0bcc6c384bf25410bce1298da306763bfc2e68db50b1a36a20dfc2530006368c21583991b5a17542d7866f0c8a18741d1845b089e0cec19c832f066a149c13785851b421aa463c8d870cbe099401e806125fa4af471d87c901d636dc6da82cb0c3e1b0c657400384a619bc322861d0746116c227833b064e14640d8803700b606fc2d7800304de1aa4179842b1b42197c2c483af1bb617342c68de88cbf09bc3228339065e09a46eb8c79047a20b2179c26f00b619bc32283a306720c9c197851905e616241348dd70b77079c752458980fe49f4037802501fa4682179c26f0c3a0ce419382311ba210bc1038c2e800739a419d82530b1217340df85d505e60cec12980030b1a149c28c84b10f761edc25d458d8b7616da001c253085617542d7833b1e3a000c1d684bf8f760bca001c3990baa16bc308833b1bfe20643dd86c1000612fa2c4c1bf006e094c33786450c3a116c22781c9075e087476286a90856354a1d7c037039208042d7825306760ebc6e8842f1bfe206c2c643af806e072410085d50b5e094c19d842b0b1a2084179c81905d506fe01b82530cde184430e833b1de216e421582f31da60ebc0e48eff040206fc6ef43af8b9a3c941298ef1085619bc322861d08b6113c28c85271e3212c424b86a51ab10bce778864504a6116c22785190a4e09bc3548f1905e6173479284b1092e3562179c33b04a6116c2278d3704de191419781b10f823bbc75991db047631e2129ce7104a6011c32f95131cf61624738825305e61a0423a87df1b6619ac6cf42fb80ae4d3a179c3af0fbe36cc3358d9f05e60bea3efc40926223a0a1d7c2530b5e011c19d8da5075e1eec40c85ff0bae574c9868f108cbf1f2432f466b8dfe1bec2f795828b1339c42c487df0baa094c33585af06761fd440c87bb1cca1f246d18db51af633646c38d8d043a57023e4c6fd0f911fd612985af23811f7e12980470676)) (q (ReplayFast.packedGroup 6 0x442c3496b80224c4a4b2c0111c29257e0088e7492b7004471d49178022385a485c01127b924160088ed091ef004474c48ef8022508246ec011285d231e00892049187004493a45ad802216b2012c0110049227690c859b084921d62b386e10e1521967c083ed1efd20de01c83c68f8317ac8bf463d83c6366a2d4cd6f18fa19246b645a5906e31a22cfc4890961165e0228e9d26aa4ca22c7c07b1d85083e0dd820e895f2b3c2574177802217246f540c7802205dc063458d801a4a6a257cd1f1a4a13bc5694475988213dc54d43a79efa3e1c1d2c1e71ef5004600884af132611d44ad43a38ac61c2a1d0c5190a4215fa008c0110b4907ce1bd829323b5007e87c9145047e41b200cc37d2b79004618780110b2e0c2c0e5801900de167c00f8299060a07cc90784af13260e9c432860d122e3e8a0f9c01f060a16a42cf837b266d007e25789930b1e12bc4c983a70c7a007c0f9845b0a6a1c5c4638905282a023c5b34023869e522a00fc30f03e6116c4c684af13260e8c00c8011074214d43e083a7113a007c2a788c308f218f42a9807112de13ec2bb880d11ee1d34011869d0d420a0c7db4023874a0e8422b8089282d007e2c6830f0022007c055802300220c2c08f95c48f831f04187858d0a9e0d64011801123420c2c08f47c1895e120c0f9458d8b1a15341ac801f25b11d1e1bb8e428b1b0064187801100de07cc2a684af07460e842c6848508321bdca70458d83e612bc4c983a708f216344c946b1a052439c104913e8b4b23743a3458986fe1c320f9c1f30b4a165c1d285890742242c31d956c83e707cc358463d8e2e21d22c4c4af132618f44b2863d003200442c487c100e63fa23e0c5a50b2e19022c4c8ef0c7a16a430e86a50b121f02477c63d0b3e165c307863d10cb12bc4c983a70b1b16344b747c191de257c312896a8c7b16942cb81f30c7a21943e049998b723682432c4af10ca264a4c6c6fb095e39044c9497f867225fa4c3c3f31f8d25ce193839692d3078c0f48fac8b5316a438b896892cb25cc22e896493034b9cac549178e2e21d413c891692df1c5c4b7489d8e2e22724b4c969074e267a4adc7170e4a256a3e0c7c1224d25fe001822c8333471c0cc49698b4a167c46e865c8cbf0a4c32f490b8b4a165c1d094070c76114a479c3292991237625784751325224629b88f28b1316241d183a1221e44641f7912488eb1c844cc83a788ea0e9c48580230032053446e8891131a13cca59494ba91603cc9cf481b8712206a4a2c38b04d524a68d68ef6818b09e4062490b8046006400f856b1c920e2c6a4951e91ff03d4a6148f38aee1fc419b47698ed215da461c1710a9e470a457c3732b2d21c637a86ae90cb21944b9486b83760a8ca99486588c621aa431c3732abd21168d693c684bb000c12e44e986ce0e42251d501279a128a1d3c26b07160e8c0118019074e1bb42b386e1029613a241ad2b52a0120be129909a905b09ec7d148258c1a01d2410d511056d206e32b8268902f0e2ca0c480f871623023e4c4c721a111d623a830f129516a6257899289771a6c0574475895e11d41588725097511d625784750e4a24a223ac4af0b4a167c2cb83a30b520e841d387c908ea4f3c39287230da6268c4d586c30c1a10640b48253226511d63e484af0b4a167c2cb83a30b520e843928723118626ac306841508ea21c422d897f1007521414587f58122523a3e4c4af0b1a1c944b444af8d621f2430684ae8fbf148c2be47c98b021d1cad684af0b4a165c31c848108263e244cc862112e51e4e14991e88e8f266438a899e8b17158426f44af8d621d1c3e48999095e1c8c43144af8e8e1f241d183a1082a11dc4cc879302e21524257858a8f2716942cb86390022007c0548723128a1e4c45747c98b1a160423e89648f831f044c0862711fd1f06310862311e51e4e0488621204d1d1e1d1801900220e843588419061e01ba362c1e903c6459a239c47322dd1b062b084e08d6316344b2466f86fa4dfa32fc37b24d118a62b2861f8a9215f22f0c3872831175e28991a08ba7131c807458d802200641f480730b1916ee1ab93da8b6f159c297458f8e4226622c6cf850b1a0fb41d08f7e8b1b0e8c7c0458b9332267c38e894a8b130e8c1d08589221a0fcc889458987d60fe488e458589ce521229cc29526a914061c381a489cf024429c44bf86aa0e5a25dc871058224a2257c6fb0ac6470a23ac47920d511ce8c084c7218d113e95083f90e8d0bb62eb83fb21510ba617682e88857206441088350c52162c36243d380b24b7a1d9cfed1f3207a47de43b186b21e421d7c3591ce90cee2dc8d7a866b42d42ba90b285e741942ba9062858f0b1c85884c522410b1e26184c1217d094e1299097092e4282129c49b09324452114c3eb268e52920dfc66f0c22203a07fc0310765036e02280031d1a4de2001c0db1ce2000ca7c82cd0006173c9e085190a4e12d49b7840f1b21036e06d80ff0006173c28c852700f206fa10fc4052645036e29080030b9e03fc27385272baa094c2fa84df1d3a4dbc10f85fb08b64dcc2c786ff07421bf493790dd29aa35b406d8f0b1e56130478d40db843e000c2e780ff09ce116c9b9858f2baa094c2fa86ff07421bf493785210a4e137ca6a8e9d26de17ec86e8d6d058e1bec6ba842701b653e419d82f3046e) (ReplayFast.packedGroup 6 0xbfc2b28db5274e15f42a385830c820e544408877112603dc296439590de249445d80f10a590bfe0ce8305033a06ac1ca8021002e02ac0a5819d10ae003c00e81ab06b2029c03782ff10aa02fca8d42ff836606c42b093a90a2a148c27141ab833a02ac0d981b5002e00840db81b1060a06ac28a85130a32146c19e837d02960bfc27183930a471bd487942ff833a06d40d5851b036e146419e837d06f654ec42b800f003a216405380ab002e21541c9806f2a3506ae42b800f003a21640538021015604642d3859911ea18ec0ce83050b4206cc0da80170b5606dc0d893a927ae15f40a886ef0a42148c2b2833d017e47f4a93837b0356427c35882fe90b306742c088f5060a215c05585a10366003c0da8017004216ac0db801d02e215249ca88b713064ea496c84430a421594377815111b20cf405f91fd2a4e01c41bd81ab10ca42ec5cb888890af06742d08599036606d40db81b106ae215c0b888b70a420cf42c088590c860a64ab38d8521e521661c98872835716a416390f1216a06ac8324857833a0d5c0da81b7036223e42c088570a8e15f42908523067a0e4cab384470455215e2d38599036a06c4a71863904652156055885d10aa215c42c48f986ae003c0da81b1003a0a646ce95668a5b427485086c30a5a189c47c496181e222ea4a9c6270fb906760ce88f581560a9e00780170c8601c42d385a10b3216ac2c0847b1ba20a9c4b0886590ca3e1245bc549275205c4055800f004216ac9d3857f023e20cc24991a1064e0d7c921852e90df22ac417419d815621bc69283108157003c00b858101560c1c187819d11ea01cc204816710de158c9eb93a70a2a138445b925b015d23d66ef819d061e169c2d086f510de158c38789750e1521be47a8952833b0c3c18380ab0b02219c2d08599001e06d400b8021036e06c400e864308f6374403980a91b1e376c28a85130a3221bc0b58ddf0d46361437a822f09be0d840aa833d033a546a6efc1b3036253326edc00f0b0211ec2cc86430792005c0398307015606cc01081b11d024ea40aa816b02424b0c4abc6f72999254e4a9871512ad02ae05585490afa14749d489830b0216842cc80170b56376c6ef92ff08264f3c36986f9060e1bba6efc3e90b02055c2b681b30362533420686f71f0a3de47c68f7f0062479a055c867002e00742a48e81017e16042d085990366003c0d8864308f601cca6686a31b0a546c055835f2acd376e2d085990366003c00b81b100e6183ca664dd58a8e4cb2439c5a70b3246ac1af86392acd21be00780210a8a152409043338a8a122419991b090bf1b5c8c2485790de215c2a1959706ee0dbc4398d2510bd37462d0801708fa48625f3c6d72369266e151952e92eb0e24330492b8a8a15e2455c0f301ea22aa48cc4f912952436163911b226a131c85a48f593361c744ca48eb8ace54da46cc4770b01228e46c80b312191a66311892a8b0f486427242ff91d621f407888a2809f23d417f85a10b3206cc007801703620b5c2c38dc3202e40646e08283009e07946e882a1204a3cc48ad9157260e1a7c80f901d204208a48134587802e06c42c389191ef1161e007801d014e0c14141858706ba06ec34c81b3002e06c42fd94cd12330c1c400469992320b5c02782a1001e005c183806f1f0e1a649188719125d161e007801d014e0c14055854f02e216842cc80170b5606dc16b91a10506013c14d83810b0e36440b48800923f15642af8d729167416410490689133188c44c452d923e1b0c4ba42ff85ae23d4141804f11ea023c04980891bb60bfc181829b05420e046ea800f036a005c0db81b100e605a445984792666377c45581bb0a5a397419e452d97ce14b2459c599001e16ac0d888b3123e4b540dd86d312ea0f3412990e09bbf4ccc1b04ddb801e005c0378ddb06f20e546c88d8f23a1376e007801700de0a846eac1b3036253347bc869f2b6137461bc8dcf872a4742027c1b321da06c486c81b321e6003c00b8f7d23d601cc037915b22ae42bc88083e902d243f487d804f098642542de87529b9b0deca134177870207d4134817106be0cf415582ad02ee026404f80249b9702e49a2446788d2119c52c4a4f9e6a3cecac38f4c9413024c0488b1c9403293c5008621141137266dc94c89b7f11b45e64dbd858229126ddc26929b202e26dcc013001202a26dbd4b7237536d69d386d29b6714ec3d24da9870e469a407c56b101d369e36f865b2b2936961ac8549272636948d0495f834e51c44af46eb8922050c27146e98dd61ba42d64da5a9ce004474f417783ea098c8e781770455368e2b195b89b4312d46f784b09b1b159c38549898a924ea24c1c54927ad128e29e80f709450bc61789262926b158c33149218f12091245bc9351306262446c88b728c224826bdc06d00d6009209fc6e7027e13926adc5d90b660fbc2ff4d59840e025a008c07f0076004269bc1a7063e0632692c6e31ccd03fe2de849901fd32be03083e098f3184c2f785ac98df1acc25586d2985f03448d1818096cf121c2aa84ca959f158498c484f909e4e9a55ac559299e15da008c01123650ebe00883ae854f004415341038022040a509c0111dd5268e00893d4828300440a04137802204da4cfc0112aa1264e00891e0931b0044a8340b9802202e24b7c0112681192e008864a8b0f))) (q (q (ReplayFast.packedGroup 6 0x11e1638752806300c425e8f8f23a644d448082c68063007c88b936921d600c495990bf1f1e0f4c89a83e90816448402883d10f8a1eec93386f7228d007e00f8047227a3e3c208816900ed011e7c7804d081e44ac03a912101ba43ac02a87cb103a07a488585b507d217640d690f92656011c8a241ad81ba473202acf8f009a44d41f4807500aa448206ec01f01ba0b4c8a340dd809a0fa403a91210bb23e3c89a80dd217e1f6c3e5881d081e44ac39482eb0d1a4504398910a81bb3e3c00f804305f501d67c78dfb080a44f4026c01f005243ac0f28f8f07a643e2014c5cf2781007e7c79135009a43ac1789121003e44f42ec80750b6a00a488580dd0f9620742ff81e521f24cac8a286751bfe44ac142914081bb007c89e80558bb200e43ed805481b7484c87c40758072007c89e83e907ea448402d8072809b44d400f913d009a0fd41fe912108e244aa026d135009a4484238840501b50136014910b0eea45042e78eff205a013401c81cb05620724100801f227a16bc85185d900ea44ac33f8079228e126c215872881b700a488587750072173c0e58eff26de489c2a584550d9e55ea03ac01f227a17642e7802922163bfc81680392146103ca0994e500e641b487c8057035a1f3485f404d884e10bc913840f225500a606d8f8f009a43ac022801f0052103c895913d0d1a448489a83f50bb247ac85f8ead0f9620743948079228d01568f590be80533e3c02690eb0b9e4dbc913810f009a43ac9b7849501b6448400f913d226a0fd4014906d1f1e01542e78045094e451c2d892ed039601d485f82b102ae13fa06dcf8f009a43ac014906d080a0114a09404d803e07a489e4029803e44f401481e921d500a62e78045003e44f47438f8f0052016406d825d224217c4026914529ca0fa4980883f0f8e40b441580f90c9a4502014c01f227a079c87c401f803e44846fd8f8e803f007c88585b320da428c06e912b26d640b401481bf1d363e3a0dfd36b205a01ec064840d0b82109c22091411ab21cfc41484510c9a451206ec01f221617040df89571f1e00e41e583d721f2078c875824911e21b3c06e41bf92ae16cc00f910b20da03340df8f8f07af00e499a41bfa0da442c8a2823d04ce285206ed1410e02451a00fc5b320da170485191351f1e37ec01c84110ffa44848a2839b009a177c00f936b1d9640b487c8073005201ec0d68057217e0b1c06e83d6803f41b46fd91210b8210443fe914522560fc496387c71056007c81680cb1485007e8a282a51bc2450400f81be92af10447c74819908245122edd271224116ce7c7805522ad113e030928085e300e402d840500e5093e89a83e9222e113c890833b21f24cac8a285d90b6600d485187b70f721f0c3ed92c7217e41b412782f08b67478c8f5815702d242fc8fd849921450cee2ec81e521d600dc3ba807923d645048a390bf092e1f6c8fd87c502b21eec851833b059640b410e8734889f0fa4204912b089e43e42ed81e521d61dd403c9141075a451a227c05b0b664cac8a286750baa113c2ff902d103220043dd87b702d2428a49fc51f0a3a495ca259200927711ec2c0492f852a473a0a8c00d00120542493c54b287254d2492c653246109061b68240840b152c102491589d62d9a488c3f928f5241e2ac8ecc920300d417d46eb8ad21baa2cfc5450b3d0ce6195833891fb000c99e42498b86092247dc32712fd23d631790a691db000c6ca48bba8e24712189c313089122de95c945a848309dc120410386ba040a342c68515f922b61a08e4a91570d4c9ff42bf80060afa44cc3511dcd224e1b7945486730ce44b5470f8ace1ba4387488986fe09aa440c48d096521fe0fa8f1e90fb09d442b41b7836a06dc37d837f0679217642e887e804f009c0d5487786d24b9c77b4873a39a43e2437c8ad011e23b2432c34b1c3921764658127120d216634986a104cd215e1aa80b3238d0b6e16d905a90ab3e9c0f28fda8fbf03c46db41d381e24e92003c1d103a6001a3afd3f70af11d4611986a10455146e28d87de8d630d943af8ef28d33158ca06464183ca366a31dc55924a90e5609284ca83570c2c0d5837f01560e54480871711f50e5632081ab06f60dfc1ca863b125d0e5605581ab06f60e5438b8910872b190405583950e2e249a320c0ab03560de41bf893f0e2e24ea31dc915072b06cc0d8827103a206ec8a443558ab24f1a16ec1d105b9081623c9258835725cc0d981b1072a06ac320820506aa0d64187863b0dee43ca31dc1b3036243cc00b800f00ea1d440d8860d082218ec44c8699096e22ac4b042058c820e540da81b7067a06c472d82051cc519060da8017004206dc320830905fa0d5443e88ed067a05cc464814b1b5519060d586b10c811d46007802102d20462358c1b3001e005c0d8830f27ce01d2320c8fd01561c8447d41ab872a1c040d981b112ae06aa31dd095040a424a2c1c1e71f3506ae7cf81ab1f8514b64b48fa28a471d448a54395836206cc87985a70b32003c00b83950a46441431d830f0c1a01d47be45238b4e16640d9800f002e078c7bd90f5061e209431d4395836206cc87985a70b32003c00b90e50c763de4306830f00e9009e0da81b706ae559c013833c85ff121c25141ab83c63eca0cec3c9096502ae01080ab001e06740d583590232215c2d385990b56) (ReplayFast.packedGroup 6 0x160423e845b07320e7429f899710d2188421987d90ece5214205c98311710f5e2ae816f073e0e742778db307ad10161cf839b0dae13421fcc16f073e0e742888773032d0f5e3f782fa87a72524444898a875b05bc1cc839f073a14fc3d387d1086610d4310808912aa4e541d643d18a8e482a1e7c55f13390eb61d683af8a8614fc45a43ad82de0e7c1ce85110ece25c4434948511710cee9d687fa85f70e7c1cd812909950bae22d8580858f15a49e442bf990202cc5e642ab8d8a148a153c1f506420aac116892f007a009212eceb128ca46d212dc39d073e1e92010c3b70a9604349e7802126621234245804d01360814301841c84ab183423c841c849f018441d42498c6a1e4a11ec09303de09d43c18898846b36f46524229804a046408f8099134d089e1af818c844b07d4136421b86524752104c2b526c1003e007870e8023003c0084205801e35ea101c00f18f1078e00786e882ef003c0bb41dd801e372a0dfc00f12bd06de0078da4836b003c1d74103801e040a0d9c00f134505060078140826f003c09b41b1801e267a0d6c00f132506ae007898c8173003c05c4133801e2592097c00f122d0376007890a81b7003c4824097801e23da02cc00f11dd013600788dc8093003c4634027801e16b2012c00f004900861028525240100760c38189063e005e28981a4801f025c187800f002e01bc00e809703560d5cab3861d08de06dc02c804d0c6a036c2d385a10b32003c2d5802124fa551c6e689508043009c04b801d03560d5cab3861d08de06dc02c804d060a23e4aa3801d035606c40d9890f0cbe0d5cab3802103c63de2010c0170042052c0d9804912d21a447b48fb1047a2172024c1b30362435a013c097061e00740d9800f002e06c4013806f1f45009e00e809703560d5cab3861d08de06dc01380490099009e00e809703560d5cab385a70b4216640d985ab0d2207cc0978d9f004e0df44a880dc825f003c00b882481bb03747a340ff82b23daa07cc69d04590376451886681b700740da81b10eaa06aa067cf9d1fea07947d7405591664002028c34110ed013602685a70b4216642d589af0e2a26aa027c5611cbd0136390871713650076026809705320a5c43385a70b4216640d9800f0b56007406d8951009e014405380cf00aa21bca4188a880ab37041c98054819f013c0d988c91196227c06788ce80a3219c026809701b616ac2cc85a7052e16844a8835911460e4c02840db90ce013404b8299009e0df40b982970366003c00e80db014e015443788a903a239846e740db86fa05cc007835923a214840d291eb1b21033e04781d1203102ae151872e812f251c3928059131d01ee096904880b3013402c82a680eb159434c88c080b30c34055404d809a265202acdc31b9d01360268723128d01466f98df523a10136433872101ca012618580aa808f159472b40419d3a010425b40318ff25602015d3d328021c2a00fc6ad0c261aba002c01f222e001489e802b07d20fbc1fc912122563e3c909847110e500be2eb81a480573e3c0158005227a007c01790eb03d2093c885402f805e450402390f900b200c48a28e871d121dd407c85c9006e4e2c885902d03960974113821b0bee448415f82e9107e498c12d906c808f001489e81e503ce3e3c8758775221500c6002913d0062442c02390f903ca3e3c3ba90ea808f00c4885932b1f1d00c6002913d1d0e3a240f381e91f1e43e48758037044e0772017c005227a007c88b80312216079c0f48f8f21f243ac017902d1b5e266440c906c805f01e48a380590056001489e801f222e3a1c744822503ba45142ea804722421024017912a808f001489e85d5003e445c400913502ae059c24b91fb217d00c6015801f000a44f41278f8e80573e3c89a802b21f2001489e83d3214600c489085d9003e445c3db87b90f861f6c11a90be806300ac06d402f875a44d2015c02b21d6001489e81e72216007c88b94f122420cec89a402b800a079489e40059f1e011c851816900ee001487c803121d6078c8858f8f008e428c0b4802f003e445c209840b2256448493887c504521eec8a08eab0056109c281902c808f001487c803121d600bc7c7801f222e44d407f87b90f86011c20585da808f00bc01890eb003e445c89a849901da001487c81e322161bdc8a384b7056a3284380830b2282341434f87231a8900c67c79159224200bc00290f9003e445c9b480792146451c9a38cd8805f3e3c00f911707d244d41f692f3224100167c7801f222e00c4851802f0bd63a1c47e805922fe43ac9178237008e40b4002906d00f60124895842d01960134885932b228a014404b8209228204bc1f4840b0b1e4482028c42d0b7a1d143a188270f7a570c015914107d204ba026d06d205a44ac00f9117085a080c6ec87430f7a00ac1fb91348093104c1838076800b011c816801f222e3a1c47e90eb00b217ac966884122164514002912b08264d7c6cc9121228226641f69134800b080c00f9117019e19ec002804c808f007c88b8e8711fa43ac2de8059245e17ac8bf838105ae00c4851803300aa0124966884104aa256c8ad933500de44841f48133226a42fc028804680ab104c7474049a0da016489592b3009201369709120809342fc024801f222e3a1c47e90eb0b7a17ac8bf82d70062428c1e783eb226a)) (q (ReplayFast.packedGroup 6 0xe2c135898a83471c941878948822701fc0b5943d00660092040c5691d4612242a68171022646c48d084b303121b2c18f8327077a31bc0d2808100b1044e2b48489020a044c0d18ec700b200941ed82c6834715a4244854d02e2068c0d38d3700b20cbc97d4017802e0e6638b83ae862700440d24017802e26741e982c58e4a0eba0dac2992a8d042e44489488043194c43a4017917206d4010801708560eba00bc3951322042cae282c508660c4c434843312e21554ae2808907320e7c1cd839d08c610d43e887d50fda1e9c3f2891502de127c09286c3002e0c2446643138aaa02241cc839f07360e74436897708c610d43e887ed0f4e132c0b781250815042e18783af021a042c07684330aaa0c4c238849b8e4a2532238c399073e0e6c25087e10fda523436a87250e2e234c71f895888670e5429a853f12f90f3e24f88471d4d0c4e0b78725079d00860da83af0aaa0c4c162843300421c94430402182de0e741cf85350f4a202416287250aee1c8422d846912aa00844a1443386260b141d781010e4a234a080c10d0316556c0804313930a0ebc2aa9153124639cc18943cf929a0c4c48d4101a5aa0c8404d8101026e009418f943d03410cee1c380b903410a1e143805086270e641cf839d0a761b0c19d41b5911e22e41d78313079e06d4215c7251291102e00b88de836b049409481b4880b202c3ad8160836b0e6c46d837d03424abc20281b500c2446a202c71713490c4e20283ae85c30c4c17044058aaa14d47398470837f15ac0b1c35906fa06fa0a0c14102c50f3e1d78717079d005e1be801726750f5e18590ac879f0f5c45c8395073a14ec1e789b111ca15543908725136a25641ac837d061656f449889031d7e06ec07a86c31cb2259a1e7c8db0a760e641cf839b1c7e1b541d787210e4a52343f787e3094203b407a83cf1c9225241ffc38b0ad64d74ae243cf92aa0c2c49643af872a26421d6c125255d0b8e0e882e2872b0e544ce840b075e0e541ff855d075a10141e7842b0252226a215c42b072a0ffc1d684050aba0f3c096830312810f3e1e7853d02da11c2202c55d079e14f40b6842b0b5a368a1d6c42b079e0eb427684ef12da222c1848d25123a518449943ff88560f3c1d6840511aa0ffc277830f111510161e784ed11b60ffe1ca899d08560f3c1cd94e7024a14f41cc839f1b461b5426787ef0fc6128407980f7111e0c24491439588560f3c1cc839f075e156c1ca816d0a7a169c3f083ff080a13b42cc849b0942049436b80f729ce234417e88cc880b156c12d87ef08560f3c1d688d529ce04942cc840509de24cc9de888a87ff0ebc2ad83cf072a14f40b6825b0ed610ac1d683771c860ffc4458ef7060624ca1ffc39506ee0ebc2ad83cf0a7a05b412d876b1c86169c3f0817908560e641cf84ed0b321284096830f0b5d0e5645c83950a8e16c41d782eb08560f3c1d68399073e06dc99d80ed0866235427684a107fe1f9a219c42b072a151c99d80ed0b620ebc1e783ad07320e7c0b785a70fc212842768962872b16c41d7855b08560f3c1d6839512ba22d42768549036e132446b83d711190e562d883af0ab610ac1e783ad07320e7c2c2816f08661f443ea87ed0fca0e542a481b72676235407684ed09410e5621583cf075a0e7c1cd88b1114213b41ca94e688670bac2158399073a10cc21a86210c4e02249ca88c5114a006445045858b620ebc2ad82eb08560e641ce85a70b0a1f4421984350c3a189c0449395118a22941ab8299264a56f22d8c53b079d132621583cf07320e7c1cd933b01da0c0c25087e10fda169c264816f0dae23422d7c42b079e21e444280f705fa220a2d6c6d50935169e1cf839d0ab61e9a1e7c3cf130a4ecc4ce449b873e0e6c24d43cf88560f3c2d38565036e4e9c45e45a7875e0f3c2d383ad073e0e6c2d688d511be228475182c5119a0c1443d88d109ea04ac1b88be70f3a132a2d6c5ad0b5e0b144c245af879e22e22d6c377075e0f3c2d383ad073e0e6c44789851172258c09484f509963a8c18287f3124624dc3cf8be6875f0ebc4c545a7875e156c2af88bf036e23821e7c3af079e154c2ad93a713410f3e2c0845b0e2a265c434847b079e25c22ccc55b08e114961b68127016614921e7c541079d16161cc839f073a14fc2d3442b885625221d7c5610c3e0bac43483af0b310f3e1cc839f073a05b404883ce875f109c1d788b907320e742c245998ac216642be45ab883e009a2d3c621274511c61cf839b08e116862b092a28b33151c4b8442b8b3224ec21589708b331c8c4cb458f8a8e3a021ffc7cf07fd1496a6f80d68a470f7c1f0859100120f22281c3c90b3d129e032921888570eb42158983094d12661ef93bb093110ae4b18869085622e227fc5f32531139e94884e10dca4a62253c7191339126e12d93768857117c21544998ca60e8a245c38b255e4ae403a43ff87320e6c1ff442d868a4c0c75843ad90d20eb42c0847708b610b44b8842b0c5222e21d6c3ad11b510b6216886888e3096c3f784ca88a31d3ca42442d885a1602023c547008d10be2b285490afd10b623e847708b60eb41cc839d129225c44cb88db0a7e18840db843311721f6404887671c7110ae1cc839d2882150427343cf8f5210d21d6c58108b611dc23e842b079e26744b88719075910ae2c0847712e2) (q (ReplayFast.packedGroup 6 0x35b2069cd6d0ac6494492781ad1b460e141a980d3274e4a5c69d8a5503e2175461a41f18dea0d4c14986370de61a1403b89191eee049c67840d3976a24649d38bd0811b151c2b28e9f27ae02c49d393ab0afe116c0468d79188639ac04780d2811b150c38a8815188901c60038b57073e2954038808d0186198c2d48bc90b660c140f841f395ba35ba0f8c14f20a6049c67e871519f5023652a80710a8e158c9278da3070a16f494b85ed1b8a4eec95d86190c2e07c471c875d0ec646b43a6808b011907c6061838514aa0224047808708ae2f240f88c4317d230142928c1e83e30e141bf86fb06ae08cc015807729f201140348ddd142502365c08bdb176a09fca5040718a8e159474f94e727ae01742bf80c10cc616a423b800b00e23e2a00bc61d08de16fc1ab81f5249a07cc31685eb25b6009c37e82e8800f353c003839f16ae023452a948501221d7400b91ad17921a64077c3051ade514c674408d9a9e2954a4280910eba46b400b808d17920c141d78cfd19160dbc78b408d94aa158c1c28bc9011716cc63e8ce906e63c5200bc56506fa0c2cade93a7015a04742ff9006800f001c5ab839f002e353c52a94850eba46b4045808d17b63604a29830519f5023652a808b290a1d8c3eb875d235a02442a18715086e2f74285842a811752143b187d70eba46b404885430ac60e146b684370a162f2492a8ce8802f0e7c52a8e9f29ce4eac3268091011e30aa003ca5516ae0e7c33a80070c2602442d785b10e2a18246444007802e29542b1924f070a191433f8d5d12f631d45df8cdf04fe0dcc059812703261dac3b7874f0f0e3bcc71c91bb048a091c0f8808b011a03bc003467f8ac60e1452a8543290a02443ae8763235a1f5c5e4867f0a1635b421bc621086d19fe9e3925518ad19d652a8b57073e15941be8e9f29ce19340488613070a571a326c30502a21ffc93e8f308c27357438a8d5e8c133c2438a876b08a235722ffc0f101e632f22fac53b0d861c0a124c30b052e0d5c31a81f50492543c35740d3a346034a2f8c27503de226229cc38702e618d41ad81f5052a3b6429c913b11f6028c06d93b91b75177e1b781270bb703ccacc45d780ee3e122dec5470b791756779808f05121d8c3a694a08b7b11dc9754585a34a38e22b7ca550b0a34542de83b101862f242d98305029e15bc82445bd873e0acc076898317920c142da8d81297a33b22dac7151add16ce0598c7c8b6336046af84651b02322c6af827f0a7e18842cc45af97ba1c545ed45ad882a17cc93645a7a6ea491c8aa452584fe11ac2924599816603543a4874b235a1f4c9da93c68b0b0e7c0db8d1484ab0edc12a455b8a863ac21cfc39f1ad514f638c8d6e8a230a5443f44d18e4635b2267c36d2369132e05c94e889930294a2344a1a6c6091a1cfc39f0815126e1c5856b28e24abca068c47118111c615182de873f35ac1cf8471093639241d6449f88f20edc356865524d911c61cf849b07ae2bac63e914f061615acadc8b570daa32d42388ce889371c5c6b7447185460cdca3282de886b0a6425f439f9ad60e7c205c7251a290fe638b87251a510e7e6b583f9073e10cc1d6439f94aa0fe41cf840b086a1c5c57d443587624eac2ac8717188a2d94779875d235a10ae92a830519f90e7e1fc842b073e10ce1bd8657052e5654974832310364bbc13243f987f20eb2205c71708150fe61fc85bb14aa10cc5e48c3518fa0d64974826f06aa02cc1b981ef0ede1d343c382470c8a492c2898ee3104510ce2dd8a55179230d463e83550ed61d3ca0e8b5687f32954215843307f209bc14c8717191631141aa80b3120e1dbc6af874d1dc647b21fcc42b0e2e0fe2219caeb085614d438b8c8b16ca0d543b5874f1d620c2c662442b8e2e2f72205c7211b010ffe31a925287f329541fc8aa515f602cc1bf830501862b14a2f83d287f331f4182814f060a295405980c319d2049c13c904a87a709e430a43bd81660dcc13c8e46875f3c24a298c56875b1c846b6439f8e422f6a0ecd3f503b2018c99c439d870e36a40d2813101710e6e06e82a68733371c92a41ff86b24d142b5838b0df605cc2dd924b215a0b640ff92d107fd0e5630386a4864f07d41c48657052a386c8ed8d930d7217d406e892e808307149c0804086273afc86c42fb820a4802163c5f306250b16247802684b7172c1e241bf8d9e0512085c6090d5d005e00b83991339005e16283af002e15542ac82c711a62224470401785f60b140df810b002e05b41d78537073a0e7c288877313163bdc46d41bf858e005c0b683af0a6e096c3f78e3f0daa0e7c1cd81be862747f41f380611c150bee1628017075e14dc0b68937070a453c376855304b61fbc1d78307060a221c4a788d309e60bea0f1c6e50db6009a0dfc3ad09a1068e1be8569062619ba02cc56900b206a200bc3951322005c45c400f83c6003c6c683890bde1982050c6b3004d020604d80a10049005e00b8717034602040df832709ee13cc4d2888913410c9e44d8895111213ac44b41bf810206fc3928886837f13dc24d40818a6a1c942b881bf110e256427d84f31286253c0408326837f0c14447839f073a13ec27981bf07a6222447083bd12710f4e1cf839d11ca25041dec16f264e49520dfc1bf12da02044d4432791d6049429a894911b60da42ac83f8858f) (ReplayFast.packedGroup 6 0x3f9a2dac5150f4e4efc26f40bd95e602f408f422b8462172411545278a4e54b419e4087804a1344043458783ee16d2247d25518a91116247952d284a009a21dc1e329265092202c009253a161a007c00f0e4a28da196d1df0e050bb615180f10575061638b8d10801f003c09ac72502071c5c68d40a181ea13dc2028576801f1c940078567281a251413588750fb2030c05082f30c6a0cac18f85670df611e434d86971c3e08c483380a3088a110c21d905f0f960fbc374906100b63d02050c00f004221d432785c304d60cb4195831f0ace50344a280c30e4a1f64370856d0cfe040c2a890630d261a6c34b8231045a1be492285cd0141040e010887504d60cb4195831f0dc225142b3940d026a181c08186cd0df104d632785c30dc2159c37d8027091e030c3ec86690b6a001483184250d261a6c34b86eb0a5e08c4833905f1002061417690428207008443a864f0b8609ac195831f0ace50344a280c30fb21b843768103026a11fc3fe472787f63f22081c6330c0e418c23f869b020608b437c929d26b11c4e27d8ab48b8706cc3ed400f801e1c943908a3c801f003c2ccc7251049003e2cc8567281e1b84135831f06560cb439384890a961c4c26f85c3001d1c9e4a285992356503c39288010e4e0c34390881a8e4f1c84690881d193a20d45a445c38d961be42df85c3053e08b22ccc5990eea15b42418825128a503c3fe45998e3e1c9c6ba87270ada120c3ba8945281e0afc2cc48258e2e1c84697404b8912012a40ecc6506aa2eb240dcd2109ee2b5240cce1d19952056a428b409003030c3ec90648ffb030c83187d98fb22e9a3fdc3d90bf11bae9b983cd007e1d42368c6d10dd51fce24484df00ca4a8a3edc6e10df218343ed47ed87b2575a3f3c29104fa32023f0d44f293d1f6e24485670dc223ac6c691bf09bd1f660598c5e8faf138c26f813d25911c3e372870e8fab180434b90f68fa74dbc11744e7827615a4273446788ce11b469f47d18b3a164437287cf8da61be23e6cf7f1f020fbc7c347cb82ea5312374c6e9013a00923e3c97913ba271c0788a248f8b4dbc9ec82328f7729642308a488d6f0d7c26888c30212063a09ac6e106be50ec35b813502ca1eea3e1c23f21e11ef61af91a08f7713440c347a9816631ea35bc6e10ace1e9c27184910f51040e27181030d6d1cbe3dd872f253d1eee2ce85a3253d1ee6157859d2561089e4e684f714bd040e27287a707b6040c11347a989a2089a3d3c51526ad18be31b862f004d1ba637480248f4b01dc034479f8cce1a9a3cec42100911e0ea8594f908311dd623684631aa51dce16786f88587000c16147559fce24447e4475388d235023a2c46908c634e23a1c6050c16009a39fc48f09c51cbe15794248e5316443694713a85223d2387c4890366078c375c3bf2b391ba6461931a8d8b123c35e46b98132193609e864c89a3026426846b786be145424882272342027c08f46b388c6355234fc46315c11a160fa8295045519fe2318d0a8ceb1c5c5d746618cae4422326c1350049189638b8a8c8c27103c258460991860cf22ffc7170e4229922eac7170e422c02114c37d28e20d7c060935d001608a4ae245b58132021c28b82268207026408145b38e4a1c5c51f45b1886e506c09d84e50dd64a440308515004a01fc11345af80c200922d4c397065653b22ccc0c320c515fe00a8009023d15be09786530b1114f601a92648a4b036c355450b825e5652268c09f0049123636c81ac85f7123417d42118126189410840e78d6e039c2494315862a1342193c1f50df60e24193833c89a301d452a828b1a2902e61c381f506be10dc017833b017204dca4381a6805f04c407e802e811b36e493b4075800e0c3c2058075011a14f468a408d8d32134203ac40b09a23454285853d00ea29548a8808d1a9e0d1c981944080eb29541c5807500164d140589151015e508c32181330b020f1c303845b0d3643ec2c29101220602441fd8d348a17345429e840b13062d5a268c4d11a2903be0778d270e2a34a2250c4650b31102e18a840b1ad5122e1df8089124d10de1af89ac885715645e443ff8b662f221d7d2b528390c56187800685c3144c95b424fa92a5212124c6610e25091e39080e483e707cc0c986d50ede46b41d187870f5a191425041f386d2049c0c9876d235a1e643d682e081171d243a594630e9e0c5470e400795d6001c1cf808b0e3235bc39186991ad907c637e922c81df1c643918d8081170e7c00380ef01161c640f88d6e81170d1c38c8c7d1ade2954692827d011a2f24973808a83e3349424540ef89a2001a046c36906ce2e02003c00715d501c60488598800f15bc68a839f000e01c4046847b04921a640238a5516ae0c2c0f8875d235a03bc5e441f18a863ac47798bf8820f093c356408d800e0e7c0388a5516ae023423d804706a616f40698e5f179216cc0f9876b0e9e3bcc735893f187902361cf8b57000e01c40238a550a8602345e485b3020e07cc3b5874f1d623bcc73591bb17f230f407686cf1cbe147497a41078ac60e1461a8d570115023623d80470a8e454404640d385320ffa046c0c306ae0a6431a83050d561abc0a785e50cce0f7c0ed80770c3246740348a4f045a028c04e950d26de041c0124071873e001c5ab8071011a16f40f8408d94aa023406981f18b6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c2082c10509bd180e30186ac8d8b02c4a5146b38122024c58d46879412278c04a8a0a8cff007c52d42898e8a55da043c8c3010d08461448210866715841994613921e3d1a114c68704510bb61a582ec85a31dd43dd42c385a20b0a2b7c59b0add0dc61b886128c5b16646c142478cd2091a30bc00f0629184e0958be68c1f151442746098a6e15da284c7250a1117e63598a5a8b5316a443a45d581e25662284c5090b9b19fc51b45098e4a142408145c38e2e34222dbc7171a45142629a8509159a2e9c13583630dda33340938ab509ee21d468987211a3216a6010864f0b85149e2ac8ba68a1f564459a45098e4a2514081443b8d860a8c07a850e880b296450a864914b50c963248d18844f29243138a02803706bc3668026801f003c9d5801a818f07d406341f9a50a53220a1c527028500f623781f90649006e007830f001e0c2c2848227001e10ec14c835711120c1400d860d080a00f22b8c71714b5006e0078889003601dc7c2833f8e2e0cfa284c00f003210ea19fc9cd09f6291a113c227061e003a113c00f0616003c21d95bd06f20df419f801b2b1a089c38b89cd13ea297c51488ff1465089e38b822682334fd408c41e183c20e9a242c1672999113691b84e4888b159c376802a8877006c00788890bfd101618291f883af075c86f4119a93e522408c43d9a92618221cdc7590eb61f8c40585090aed0cfe444800e85e7489c73c822c855b076c9e985eb0d4d0aae3ad880b0aed075e8b2915d03ca45d20ead23f02bd031e0ea81d7018e0cf20bbc2930cbe07540bb421788de216c0fcc61d1d29075e15681d70735078667c90f282871bec2db4119a93e514402c410583c21382034c3db00d103e694e8db905e5006e00793ab003502de7b187011ec1028e155914d22be07948bd401f979e02cc641401b816e003c1ab8119060a2224185830f23f2007c30680f9003600f61cb832b007a1b941ec86f909ca17e4a7693510d26184a01ec2170d4e08c41168667007a164c0e5401b891218341ab8305111205cc2b4837d00361fb410b80a28037006c006953900b103e605b8119003e003c069860d061e0c2c1ab8305020a22242b687d1089a15440b9856906fa03e447d86a70146199c30b87ca81f318b431981b101ba111437c86fd0d6a14bc19e81f70849028e47d86a70cce1cbc2c9843a803f003c187830b016e0d5c08c83050ada01dc00f86070c021bd40518397080a030c195950b01f255aa051c35702e615a41be84450286138a00fc30f00ee0c2c1ab83051112007c37287d10df21224051847f0c6a16a2051c6e50d5a17bcaeb84e50ad20cfcab5401f803e11fc31a86a70cce164c0fc8231045a028c0e54467aa1e08c210bc62d036208260d986f8816f003c1ab8119060a22242b6830f23f2085c3318483090a23d410480b7072e0ca423386f50dee1b143a1446788b617542b8912d21e2079c880420991ea0514104870f0dee1fea179d5230295085e00780b705e5078e3ff9570816f003c1ab80b7023304640078299111215b433181e30b9a120c24288f504120edc387860507b217e420c84e5061e23a20f1c56d001e0a642e6848508b62224331846711ea04641ab830506160e4c18785d50c1e104c207840926a253cc3e884e529261b6c37981e30c5e17440018217043a0cf4a1c947c8c1f15c47c245cd801e0a6408c82f38186173430782f288cf0464061800f053215b424187750b9908260a288f50365050e9b384de8233003c233856906fa0694337830b1d2e0a640828209105615a40d281430ada513c08c94db09061dd47c14209801e15a41be81a50cde0824415d44f23d50826007830b1d2e041408e830508ce0fa42b4837d034a19bc0b983571182513c0fb852710561bdc37a950b000a137c201935f041215d47c24209a21e426486f8209225120ae185830523f25334473878309bb137437c4467801e3a5c14c856d00ee12142338f828ffb0a4c0fa835727961e4a3dbc1d11241183e23682be8a5314a429345e38b2a167430744c9905e44cc211c49d222109368bb8229231a19dc8c842298ce21a048c7417582ea09320cec6cb0339041600793ab001e0c2c0078229036a030c264860d05320c3c182888923f211342a68e6f0bc6184c08287830b050416737854d09120f6c1ec8401096212cc0d981050845184e306841b07b2007a2f1c4890c1a47ac037805b09ca06c437986130d5d11368fc80c30c1a0fa433484bd0a6a1f44226853d003e116c204840f0f6e178c3fe881d0ab2028438b8c508bc709e42b8916f22d6457c8bd85e3254a356a3dbc6eb04f220ac822907f20f641e483e90730f6e4aac2f1401f8d5a007c333444d889a116c41d85711f563ef22b8c4f70ae21ff41de8bc6907737c441acaa1105702cc541444d8d5e293c226841c8993003c114830f036a22249d584c88f3f13dc27d87171a8d13260078299105618d47428f1f09924f040fc93690b221e7a415c0c300ee003c14c856d104b11fcab5481d8e2e2e123b4c5590ed20d5240dc71718e1160e7d189690b063e42400cf3f03ce3cca3fec717190d1f6e38b8aca8dd71c5c55546e98e2e2b7a114c00f061646ac007856d0eea120c9d585cd018654e42b48e970451173633785cd20c5108e0fc80250846021a2e6c721057d17267dd8fa903ce) (ReplayFast.packedGroup 6 0x5dc65447ef8e42338a39ec12b169e32a4247c48f1d61141e283873c8f9704ac0948b988d8b55e4a40814c8bff17fc59580f516a117fe07880f3195514ce0bb87171aa9057ea24815e82ef1c940bb42a786820e420bbc72102ed096604880d882ef0964168856d030a05dc1cf84f30aaa17fc12c85330aee202c3ad914f047a33b20bbc72104b217fc1538d190e422f34390818502ee18fc18a8129060a053c61c8627217105de29981850ada0e7c168812909e6156437d8577156a201c1b9836f235a33b475c80b102ee118615f8a1a854f096415387211a310eb63908bac854f06141d684f30aaa14cc182830b0d8a0a9c3a788090aee11845888b910fbe2e7a153c721054d1b16279853302521fbc2aa84610d8a1dac3a784610a661f2c7588cb88fdf2ad41b787fa8bff09641c144cd8fde1332247c0f1296d0e0e39087171ae9096612c849b030a17fc18a84f304b20e0c32b8e1b24624a5c14490b4870706142ff831504b20e0c180814f0512123c4f680c30fb241221c1c31507060c42247c5ff0a66061418a82890b9a13cc2aa8577156a201c1b991ad091e285a2ffc185062a13cc22e83050bf3053c85a445d825604a41828b9a87071b8c918864f0ca62e9c094853318be32641b98e4308ba1dac68187e30c1a10d41048d12851304ac0948b9484b317e41448383020606141858305062a213c38b825908c628a4505895314bd096627985550a6615dc404880d0fc61d3412c85ff086a3b5451445ff998217fc52f425984b22ffa427c35906fa1534ad592b7116e0682144c38302060c2c0c283152b1e1c5c1828853109e118c14489f50ffe28a4306812906de3bdc3b5876d0f1a1e6415c484f89e614cc427857690a713cc2998b7b1416214c60545f98206061418a8717060a0c2c42e8b5c886b1b0caa740c7852a031a1c1c1850bf210d408140c787060d7c0b981f5018d10d629981b5060a0df418a84350aaa13cc38b885d08ea2cf423182ab855608f242ec4f310ba118c3ff8a290fbf04ac3ef485d89e615542998577112220241a9904f1451214e094836f08c62ad23b8c77110a6534a2fcc1850ada1c5c1cf810309e60614ac78533060a213c2fc8576909f13cc405875b109e08f45d0484f90161d6c423c12902bd21062b5838b269a4d123e8c0b10489123e852848e8f8727747498a048c5b04ac09489ea85bb0db416e44cf8256133a153cb111d622e420f8d42d0671031e06381f10c66037406d9458818f0a540fa838306be05c4497822d11f60264063833d04c602ec15345ff88c614cc76a82598142310211ec12b02bd073e2799516830b1c9411e81cf04b2503c0c242c383f60b0a12cc259039e222438b87c284b308f433081cf04b2120e38b8ae684b308f414b837b039e1c5c8fb8661061632c429a8b55060a003c672886b1861073e0e782d1047a073c33085f8839f15b40e787d104b22514316425991121f442b68483001e18fc2ff82590c4e449a41fc71713991f463e8823d0cc204d241dc6450ca220ea3e8c1cf047a1f4438b8661052e551c5ae8e930ec61d3476a8a5a90771c240d995568fa308f400786610fd9073e3e881cf0e8b1c5c578439b869e2b045598ae9054603dc9fc420f8506083a0e7c23d281e073c33a81cf001e0c2c19f871f08c61c5c1cd8b928e3f1c5c4fa433f8e2e2dea0e7c23d281e15b40e7862d039e0cfc41d823d0e3e118c76a874d0f661d141b48e528e731c9439c471f8e3e040a41dc00f10571c5c3928c16839f073c19f8463001e09641828ed50ab21d248d692550ff71c8467642598ada1c5c12c41cf847a0a5c19f800f07620c141bd84bf015a0e5c19187170d0e406c1418bff1816073cac4439b8c4e0e6a0e7c2a3039e1d7219fc5b30bfe08f419f85f98e2e17e219fc2970a660c141bd84bf0ff615643ff9255024e0dbc3b5876d156a1e343cc833f0c1a0ae438b8a2885730d248da82a303761b54aa982b88fff1c5c51947fb801e1c5c50547d1a81e08f2301c6550c051d163308d1a8ceb1c9433a47398e2e2d2a389c5590e251b1692a8cec8bab049c1b785d48a1b0a8c28694ae8a130db40e8930888eb1c5c4f1423d8a12222438b823d19050e6e04982831daa1ce4107423d8a6a14244448717047a355212cc247189508f600787170a1209642fc839b0c4a2a6c4e685690d8a08f21cdc5090e2e09642fc87d1073611d438b85f90a1208f4058866f179d11d6007850913c61d144fa439b801e2dec58e856902c60c2c23a8c4117fe03d4361839b02c11f46284871704b217e43e8800f02f21a1c71c87630f021fec2f8834f03de05b44fa8a330c4e0df41b687a1042609bc25f8a288ff7003c3f6c71718751f46007941f13ea2dec2f887391da90966007871704b22a6c48389cc84b31c5c00785f90a1215643e887ed06e60c143fd9255024e1dac55a84f704b2045452f890708e909660078c3b06e605bc483825914511fee519890718151fb658e890713c51f460bc86871c721d748d693c714b51f2e2308b5a8f871c846b147a19d260254a5a421386a2189c74980950eba1d8ca7787a10f02084a389c4f711fd117622e87128f7713dc051477586ea09623acc1bb04151d161ac837d0ad2058ca51944f22f20c2c0d29283030d1d0e0498b028e5f155c5e7448f891e2a82387d0650f86)) (q (ReplayFast.packedGroup 6 0x13cc1b981290a6a2ad422d84bd0602053c19a41cf9c861db43ad81ce91631c943908ad491532db45d480231609040e1858102914b09d494445098a122f3a451c6ab0d5a180402645098c922f32081c31511461a5439281030c2e14223c4c1ef04e24f92284c6ed061a21d43228c0f159a333431d87890a11228e11e81af8e4a2e9a00dc1af0dc2008443a864f0036009c30386f891431c843928d18875b1c941d6489b857e2962446c4eb11191a56626830b0d2922661b7888d825a2ad2442c3b72686548499746bb8fe2507211ec89b061608f462646958e4a317a11ec23d110a1c941878c98855f1aec157439f8122023c5f9423d910a288c1cf88850e4a22342b6823d155e02bc71f85ed0ad60e149289401155a09e40e88695048e2ae234ac29901ba1bcc34a423d815e38fc2f688990ad6228439e861709e61b542b6838524a218bc4518247192a04ac11e944905c5228e06986f300ee3fc2450c56d0936228244dc8850e4a32621cfc8851446221455988850e4a223444c838b04d615b444d839f113e228c1238bfc914714dc2798555283a1d3c404846d0aed22861238c9c913f1c84598489b8936223244cc3d719311c6e65c871b197511b62368cb8912f513cadb414182822256a349338911f1c5c55d488d910a222e38b8cba910f288c2348c9e910b0c34442410b88f2042a442d315101d220ea9c8d488347153c99d81a30319203e392880e837f1b3c0df83b70b5b16b437c480f8616040a2abc55716b9168e0fb931a8493155c61d4101a55e04c49a288170ad61bec0b9854f0202203c042852f092616542ce85a30db204cc12446dd8dba49ea43fc369130121ee2a1842c90f3195c356482185460db4410484b838e4e5c35347f78e0241da3e8c2a303a23bdc09694d68e4f1e6c3c387d1268916ae22987f7077e16aa1fbc7271f3d0c861fb884a81d70c840754877801a00240aa47279ff207947d943f787ee1c9c7f343f787ee0ff47e6484d9fce3f941fa8fd69097564c7f2483b80860f223fec06502991b4e97192d30da51c465bb81bb171d1c36388870d0a3a144c37984b481ff3ef407f8f588feb054494547b7a7864722283c45924310576078815d0a0e123a3d1c1d118fd1d5e2448da08a0f141c3ab47678f124a2232dc55d1ad5166e2cd865b0a151c0e27795be89cf139ca0d42df85461de43d187070f320b7a345c3450f6d1956533812d14d90e6e0968ac0849f1594957838b1a4a2514ae342138c0e036a045c6571c361b7c87b4007800e2bb43fe808b27562b8400c821307362a0c4e28aa1049e29c21cdc21300320c142a4830b27520c545418ac110be2aca109c019150621cc53889c5290a1d748d68aa115e24294444831481171ff457680070d160a5c1d880ad01162a4c4e18a6f011e0a0c80d408b952a1a2c1d887f506160a5c1bd8a710116084ca118a8284273a4c3b0878f06160c141cd408b9d261d9c425875d109a46b42a0816d011602b42af837715ba02c44e28ab30c4e060c381821315d21afc0f682690caa572c41d8a4f1d36568a3fac7f50d172b8434580ad0116190c433c0771e611a2e0db8867152a2714541868b1541219e433887393062bc2433c08b14e238e43b1878115422a542f889c48ffb2bb400387fd10cd21be145839090db151425a47718ee23bda319c6070c661aba434c36704ee0e42433c8671599128e36184a290cf2bb4003871910ce2a0c24d8af090cf2a840c889c50166160423e80c300ee2bc42b18d2500562b040e88f4483f70c8c0fd92d88ffb1ff456644a189420f7a42fc2a310bd1ff638c87f58d322bc23f7c71915e11ede98195008edf49346c992c50ff91a2e784944d0be119e604a949b1d2514fe29f86792a8514fe883868b2271128665784598bde484c13340718a8201c2003caed109e001c572871515ce349455f898314de158c18593a71562266c5714007909e001c31f8aef0c421c5422c8549036e260c54693a9060a2bec0a787ef1595116605690270117022c049809114d10b9e0e88a90811726dc04a89ba800f2b84577853f0c421c540039395036e260c04493ab09422a32003c0072756022c5468aab139a29dc74f827f08ca024405885848117493c1bf856301164b2c1738a671d3e539ca38914f128a4ae422c42e784de090e23287f52909022e2b189b71372453c18593a7138226fc4cd89c6800f188429f93ab000e12844e6809114ed001e927837f0c8a090c173808b04fe02cc692888914da001c3db8ef685cf29aca428d2511121d7454e89291549090e6d186d5249e19140c889bd06e634944448867138227243b7876d04f607443c3879905ce090a250caab139a09fc25048679a4a22244e08ef714a9022e059827f0122022c71140ab869a02aa427cacd0e462bba3f7c12d21710b4637083a282ef214c39e853302ee061443487ef109e0f5c433863b235a201c2ac831505a213cc29a857690d305dc182884e90cf1c845e1485382ee214c42748618c0e009a429c1770a661cf40ff8185062a0c14429485da9ba08f2429c7cb19ba2eec27994791ded1cf60bb873d109f1c94685480d8b9a15da405c129091d1cf6185873c8ff74f0c284473d8a661fec0bb856d030a0e7c279914f0a6a1cf466e47fb861615b40c2839f09e605dc18287cb0a6a1fec2478b4e8ff7) (ReplayFast.packedGroup 6 0x20ac3928ccb18a6333c13c8857021a15340448907031e0d7c600470f835e1c94265c1fd18bd0cb618a870f1c9250c470d940d0daa14743c487df05464614a5582a30aaa461429a8577100e202440891ad0efa1e343da832d08924a3c5b689ed0d7e132a3efc72519990cb629a82a31dee11245d28b6d065a2ea2224c34108911c3e38787898e4a1732387c789062a155438787df10a6203c415885d8a6a1da2429c1fd295a4402415c7251455203e3928b948e1f1e2418a85550e1e1f7e29a8577100e46b43e18ef718a91f0e3928b7c8e1f030c3ef82b122461a6c91187c30e1d1f7e14d8be522011e260b886fb056204cc2b5838b034a165442088c10262002c19e835f05362f943c447d1a51a4e640c4450b9b4e0fe428547c3a412076ca00859d0b221f3a3c4d1eb1f7916de07885b68e8743bc2ba90f08e7b1c5c60542bd869206ec15e47398c9a4ff4012472f850255cc0dd83190b351b7ea7a940a8da30a8c0f781bb27e11b361a6820c86630cc457746bb8e422e42355c72115711a465548b270cf313cc3ef420d84e2083217fc6c305fd08360dd81ef06da0a8c106870127e1170e29b8af719ea13cc2e142ff89d60bfa19ac12902560cd224fc60d093d19de38b8b128ceb1c5c59e465b8fb61894447885f03fa2aaa31dc7171535186e026861a83fb0dcc3e841aba7c207f40d546378d2e1bd42c4461b8d561abc327886086771c5c19d45f98e2e29da2e1c12b091d128e24384a28b7f0c8c87b42c7858e38fa1d6c555075a15da09cc807101246b43a78ef7027107f60fe808a865b0d2419643cf8d860f3a089c11325a90cee19d8b1c8b6f03dc57445b58c6604ca192c3251a3516ce1928c5e8b471b843eb88748b370d3c33c459986da1e2221ac53b086915be33b8006802f1a4400b41a386b2068a299c5590cb505de0ab81768a6314d4003450f8b2215ba157c695189d040e158810281d303a4157409d813a168a284c1570a650cc60ab873c83f30cc40fc443b869a10ea050c531014113de28985b4899706ec25c94bf17310cb6361862703760cb225cc349037654aa257c1e91fcd124e2848b7e88af1a54a808c60885702544fd433b83762cca161c657281a1474289850b0c0e50b435341ab8cae21e416185bf0a1504e62878cca826f06ac0574131827253f2089c10d0a9a4a3c25986cb2af904063438a5081d703ac080401d82260072075d55b01d604c4265813681d70e1c19d81a501fa00bc28e80ea87f30ce430d43af875e42921d6c807235a3bdc66642c38cae1aaa0f0c74323ea2dc20dfc5590e5d06869588266825f1f0c52540a79dee2b02011c0a700460ac408193ab116250c43a240a78602008c0bb81a1001e053c05381a10046185c1588103025e0a54a18863524a619d403b81291ec904be01180a70342185c15881030b320eb437d8389247a04a471b8f6500ee38442cd81ad11ea192a053c02305624eac08140238e4a008c215885306162b32011c42b0562040c2b680230616029c3a283890cc248f4a068e1b0a3a1b7c0268f13025e1b441614117950a13ac54340a788560ac408180230e8a0e2491e8e1b0dbe0134789812f0d9a44cc380912e804710ac1588103004613dc27d830b022e3a8c05381e10c1a11e40df4117861615b408b865710ea0b0e39284ae822f1c942db40238856008c39282b10206068418590e301da045c33a82c307f2073c1bb836f09250b0e25e83010e4a156418594c30b65045e1c486571c3648f436f804d1e2604bc30386a508f2175a011c42b0562040c011880f014f1b3c2a583890cae503470d8a41247a147428f86df009a3c4c0978607077e12e422b85d1022e0b0c05340238e4a0ac4081842b0b86008c0d0863702520c042fc46378ab20c2c68e8b450bbe0c0466840238616198441587250616198439c84bd0b6e008c3ae91ad0c760c042d9c7170b65170e0d0842b0562040c18586750a6a0e2432b9109281a386c91e835d0a3a144c36f804d1e26142c30386cd0d4a116c23c84d900ee15dc404874f0b860efc25c87cd01da2e8c8cf8b068b871c9445445b399aa1984668449386023352225c37706de2b2a215c30b11410f06279885d0c750d762aa842a83bb49ac49e41a18562040c0d081dd1c9214e4119c5330e8907760d082b102060d741c3830b0b321bec9dc817303ea0d6c89d88b90602003c11983c103b90d761858177116108ce1c3817303ea0d6c89d830b0b321bec2b580af12de38fc9dc863703821bd4249957f089608ca0f0c7250b85069e35d860883430ac408181a1061604d424d94330562040c05d8599015e38fc12f86f503c106860d082b102060c2c1508e49026906861588103070e12fc0d081770e2e22c4724872515ad06861588103070e12fc18081a106ba22fc724882b0b660a0c8a18f7c83430ac40818387097e4d140d081a70b3216cc2b488bc917f4d142cc48bd82a24ae405390ff2a3611e493043c18a960f0408b91f30972054497248b98d9a06b4057469f9fe63dcc2638fd88a4b13cc2924681870e53440d0452589d613c456d410b88f2180c026810b0a4919de34f89c48ce345f434086710cee464a340d1970d02465245bc71715f122d62ca85910ddd1e861a787a0906b20d44e241038616040a19ac7171741040e3928acd02061a5411e8725174e))) (q (q (ReplayFast.packedGroup 6 0x20740f8800f0e2e14dc55584f3101506b609b800f035a17e433b84f3025251e485241ad801e0ac429b81ad115e0c1432d41ad801e06b4312420d8e2e552458e41ffa82a540462041f18e2e2ca20afc55508d213c42bb4137801e15c208bc71714bd01ee69582f6805f05cc1af9471086e00bc1ec400f80f6003c450407b822e453c1eb800f0ada0c3c03d861703e2091c007811707ae453c187807b0c2e07c41ab80af0c8a38fc2b5837f0df60d349d5813709e606b4593815f19d906b6279833701e24e7a09bc6d505622aa453a8ac904f20744238816d0f361de43c381ed048a02c417b407b822e0c3c8a783d71112003c2b6831503e2091c007811707ae453c444831500f62d6c33c8cec80f7003c08b83d711120c54187914f015e15ac928807b035a0dfc37d8a7505fe0cc42e18137077e152cad488ba80f70c3c08b914f07ae2224007856d062a07c41238ced0d2201ec33c8b5a80f729c403d8a9883e31c844f089cb0cf228c208bc1170ada091c0f841f7825a0dbc2798535156907c61828889062a15541878117001e33b40f88a8b1b7e14d427982aa83e3003c1828ced11120c3c18a83c115dd077e1aa80b306e61d9a0cac0d5271e065208bc721022d073e02b814c822f003c52c408b89e61554448407b869605b4a0e81ef03bd003e007807b0032022a053c22d045e17440fb803f088602a2045c00f11120c5403d914f015e191471f86d51c9207fc045830f014e2c8c279815f1671029e5348a6d014e29aa045c117001e222418a807b229e02bc3228e3f0daa392429b81f1039e13cc19b86790eba1e1462a808b1805073e1068a8f153a073ca0e420d952a029c5604117801e01ec00c800f11120c5403d8e49229e02bc3228e3f0daa07fc1068157022e0b1410789ce858b01ec8a786791459083603d914f015e191471f86d51c92003c0ff820d139e2744107c0a713a9083603d8e49229e05b41a581f1138226f410689ba834f13cc0d340a78ff611c2045c0f103de0d2c13881bb091e4dc436f407b814e003c1bf807b052e4ba4191808a822f283c4de867913a101ee007888900f60dfc187945f062a045c50a81fd1459045e0a789eb13ce26e409584f303a2430a03dc07b014f0c14007407b801e143c1bf807b0cae0a5c2df92e880f7003c4448315014e07c40a78117001e16ec061837f28be01ec059905b209204a432a83af05cd045e00781f10b76222418a837f28be045a0f8c30f001d073e04787630ec21e043c784b9038b1c041074117838a2dfa053c00f06fe143c053854d060a045c70d8657281a0a5c36c86f5024614740f8808a822f003c1878889060a053c1ae831506fe045ca2f81cf16fe01ee03d83c118a901ee061883500f62a720e7c1c5278e1db43ad843b09e6211a0e2c1c5173613cc0afc2a30256057c16e41c5818620d453e8a79069a07446fc820c822f003c06180a711120c541bf830f0a1e0a64182814f28be01240bb8835154205dc21d81c4809302740698e8500920f7c3d240a7801e22241ae831506fe0c3c28781cf1c36195c9f082970daa1b6437a81230356013422d81770a6a029c2bb84eb022e4fbc56140a782ee201c8d680a70659073e007830f039e003c1828b7f18aa31ec3898aa0839f0c6c007888906ba0c541878305039e13cc27582c5022d073e1d68573079e0dcc1e9843b01ea073a21dc1fd15810f4e57483c119cd0f3e5cd8a83178e2dcc1b681ef08750eb642e832d950602845e3431b801e030c444831506fe0c3c14c830528be02940bb856f0a6a0c6c5518a9d14f613ac44c40a58532034c052852500ee4b5a18dc0c3062a05dc2b78535106a07143b484eb058b07f456141c587a629f2007c00f09361c9451b8725001e149c0e28e1b27c21b545668ccd07322e9a0e2c725001e030c0e286ed062a1f6456684f320c9071600782b1062106be14a91da82730d04437410d87560f3a007c10d001e1984370844503020a6c1588138830321d432780210ace183430382c50b4504e637c938121e50436183810d035e1c9409c8535069a0c5466680af0c8a38fc36a81330c620b1c72485550302071427884eb075a0c6c0e8847104f21c9a0e2c0af0c8a38fc36a81330b221654724857708b6317c30d81d108e209bc39341818b26164440388090f2a1d3c2388b2108ae0604a0581b3091504e618a81c5027106be086831501d61c940d781c59c361b541968ba6835f0434075872502730c546668c5f03fa2e9a086c307021a0c542aa81391c9238fc16386d5035e13c42758725075a0c6c0e28ccc863704cc303838b0ad628d418d8a38875b04cc303838b0ad6316c630831b87760c6c20c41c588e21e5c3a788151a1506be29a834d0e4a17342bb880710121e543a7956908e22cd440c882a827304e40e28e1b0daa06bc392832da7de33320e2c575038a1c9419684cb18a50cb60fe8ccc838b52b43928b05174a27b404887d90b0904e629a8555038a50c4196872502722032196c725160a27b45b685cd034d07160e287250b9a0eb20e2c555295a1f0c3c4857710221ed45d38131868213a2086c171062a1bec158832d021a3924099856b0716191c0d285950c0e2104460813100160cf41af829b038a43ca086c4eb0e1e0e2470d86570daa1f7c15191850e4a2ea4086870c8e1f13ac2ba870f101e) (ReplayFast.packedGroup 6 0x394007830f1475061613e836725ce42920bbc3ab09da420a0afc00f18fd051600780e4826f003c50c8beb18b20a0c9f441358376301a091c00f2b41045e0078a568217003c6b94103801e345a069c35f09a2473a052c3232635028e3ec8a36814307d4149876e809b02cc4ed4049a81a147c70d86d90cae0e5428540238db20132007c00f061a008a007c7250092003c64c4049861602841ab80a50092003c38d86bb05b208f2050c0a1014a0124007871b0d76028c44483d7062a227c187855508da069c35540a180920282052c0490142003c38d8889062a0c3c355846d03ee0c1400787211929028e007872117f902860078721144d0126024830900450126024800f1115012602480d306120ec408140498142003c5fa804928621a52024c00f01420c3c08b8889062a2fd411b810b0146030c069837f0a1e222418280a5029e517c0244117801e288a050c0a3001e2e34187837f001e143c05086951c36195c14b93e103561b6487b86370672048c318810b82ee2aca050c0a1061e003c483810b02ee2ac2085c0d306b2080413a81df0c8a492c28981ad0b121b640518237018602cc287800f009a042c43e845b22c2221a085c04d1165034e007830f0b76008c5fa830f0146008c050800f11120c542198695171a003c1d78b2c8147003c724823c8143003c1858a2280af1ed439d93df054d003e02b800f0705022e58a8c0c80af003c09a8057052e0dec04582b1061e034c0b883592a8e0c1408b8137062a185c0c2854f035a0284306847902161ab437e86db0df21ad419e8257014615d40eb40a185620d640d6954703aa003c0af81bf014205120afc4690389051600781ea826f022c1878057052e034caa38305022e003c09b85110a12120c29888b70c4a1f6c2258463111904de187800f0466015c14b830f01a6551c1ac8305028a022c08b800f0562153c92981ad0c3a04dc3ee81ea828b022c08b800f028a1d1208bc00f107e045c38f87130ffd034e1878057052e022c00782b10a6a07c406983150c2e0614182815f0c1a11e4085925324fe1ab430186db0c3a083437c86bf03fe17e43dd820e83ff0d2ca3a81fe82bf0ac408e800f00ee057c19d85570bf2083c07a80a11eae116c93f420f8e2e2d8a0afc53503fe1d843ad800f0e8a1e7c078816081a7015c1bd95bd061e003c119800f01a6057c02b829708f2180c30686ad056249fc0f8808b0a6a0c3c0ff87610eb60c14106800f03ae15d43a285b702c1083612f917f25625614527415f83e2022c0af41f181160c140f841ff801e1c5c0ff41f1801e11d408b899b0ffd07ae38b8d6882bf14d400781c502be20243a7871703fe2d72045c00f011604d20ecd4cb098a3d9a0eac077001e18ec0dd82831f25022e02b83b1011505160078335038a14d40a241c58e2e35020a2c4f303aa057a09bc4bd029e003c31d86250fb606ec141812d2181022e007808b026a4eac02b408b801e04d402b800f05620a5c0458315061e061409b84750bf2051419d804100ee3e647c984fb05062c5a09bc057052e06140078137041e1d8c3a7874d101205140e2871704921d4c6128608838b1c5c02b8137011e003c14b8185028a1d4ca0b414582161b1c0a240d38e2e2d72045c00f061e08cc38b8057052e071415580570a6e083c06984bd093e003c3748753011507160078475139a19e418287fe8137183423c8255076e0bec20a805b0102495c3ce950880af003c09a800f0136015c284830f0dd5034e3f8815e8137003c02b8509026e0ac404d80d306b2006475f830f090618ec04981bb202e054c0f840d38136006402b800f0a1204dc18784830bf221949bd82468137003c02b85090562026c30b8305061e196a04dc00f00ae142404d830f0c75026e00780570a1204dc1878483120e189202bc00f03d607640e280d30a9e0d6415881ad0376015c0d1933b23da06f404d81411ef1071638b8bee80af07ac0ec800f103a156415880d306b2153c0d681bb061e1bac18281c51ef201dca37805707b6139436a839918a907ae8d580d283b3034c2a78359001e0ac40d681eb2a8e068c99d91ed037a026c0a0830503b253340f886a30e7a07443a141f183763de20f5c2b101a60d642a781ad001e1fb438b830f001e06ec7bc807728d611e486f867f0aea41c20e2c1bb1ef201dca358479000106b69469399031d034e00781c503e206b40698315038a185c09b800f06fa0ac419d8279060a046433a82a306da07440f582bd041a1dda15ecd970e6a3a2a0e2c1ad01a60c5474b8617026e071474b820f0ec61e041be824701e21d843ad87630e9a09e40b0815b0aea0494a5880d6848f0d2c00782470c75034e06987170557003c5ae40d3861e04dc00782bd0556034c40d846901161baa155c2bd061e0aaa15ec30f026e0af414c830501a618d415682dd0e2e0b1216ec07728ed0b1600787db19b611a404542bd841e1d843ad87630f02003c15e863b01e213cc0b042bd8696091e13a81ef011e1d620d6c137001e0c3c0d68617048e07c4155c137038b003c10787630ec21e043c7871715562fbc078808f038a0af2123c00f0562091c33b833b0ab20ef422d857524fe4382123c00f041e1d743b18761235a1d343ad83550c4a03c413c81610aea0364047833e841f14dc0079415066e18ea0d6c00f035a)) (q (ReplayFast.packedGroup 6 0x8562469408841f0c7c99242058a923b7a0f8c00f1ae107160078b5883874e441f09323285605aa0d8c71916d5069e030934a8317003c52b8143821a0c544c4800f1a2e007608683151312043418a81090ace205c00e826b281e0e1443a831f06c601a4322829b041e02e4189413b801e531a089c00f294d04260079248814b247c83740818a9e020401280a5031903f6221937481cb003c0e18c1280d301a4069c00f25e102e600787108133003caac4087801e304c1418a3a80d7003c69e4069801e28ec503827314310076187810d062a2624007810d062a007418380b903ea10dc8d5835f00d21b840d380e503620a54497822d013221c423f806b0e7202fc479406b87b601ac3c14069801e043418a801d23560d7c034808701fa05940b481a70f4e03940c6829509a250ec1238824810f10dc1af91a1030e1ae43d34069821a0c5400e8307017207d421b835f0ace0e2488485290fae138ca1d864d01a6161a00ec00f06be062c0868315010e1b5437086e700d218a4a0d813b2a7202c408183470e3232346648d7d1a02090436182a30f160aec076801c80d3043418a8989021a0c5404386e70dc20e340a181b10dca10dc8d5835f0316030c2c3864d0dea1bcc9828069021207148d0818702d6144c2708e0710e209bc08981a680d30d7c086831502e20054a4994250cce1a9423f820500d1050e08683151312003c9394087821a0c542d880c3021a0c5421b85870c9a1e9c9d4800f021a0c542d884370b0e193427287a7042a0d7c8d080872876019c02d8307031646ac1e3847f0286069ca3981f10dee044e11e800f022507c61908248834f003c0f88a3a8287043418a84370b0e193410a835f0f4e4684043943b09ca019c02d814303021be447394cc8287043418a91ab09020a7c949956b034d034e0fa835f021a0c540b883892862442493592772436196471580d304560c1c31c854f028509260078d070e32352a123c13d00c21392122c3f70e02033a11ec00f18c6326c5d58cd31a3e074405986c320ed069e00781a71475083e007834707221eb43c28c7f19d61e8c059824482274c84a63891f022646b41a38f0e82130d7c0b8810901fa021c29583d8838b0d7c28a84910d6e14a2043c10901fa021a0dfcf03004d044e00793c718fd0436186830f041e260c08681130e3232ea089cc99021b0c3c10789830a9206fc74086430c3e160428e847b0226169c0e2823d060e092412a8257090e13b412387190219091e276911107561c646188287048d095e38c8d68821b2dec0868bc484ab1c646a0424984921c6452f4249890e09242768255021a292212ac7191415092638c8a46847b071410781bf0c86187c28e858108f6044c6898487181e340c2768d0b021b14ec08641c5841e06fc321861f0a3a160423d81130b4e154c2a48e81130600bc1af8295234203b418381c50e32091c52d823d178a2f5c5dc83ab09da0a2c8b5424799b6339467b83ab09da44420e2cd1b199a1b5c5d3816f025a344c6858d03090e071427684cc837f06fc10785491d020c1c4c1871903ee1c8c677823d14c906fe0df820e846715941ce421b867a4e243dc91d90435083e0078cb7061e003c0178103041e1c641198247049235cc00780e51c922f2a124c00f01ca092470d86d527de33aa124c00f1a020a1c6244247801e08cc07281030e32083c01780b928622f84680823d85160142119c00f02061c8c38c820f005e28bc5318a6128623924a068e1b140e27cc28e86d5025a47243cb878d09721afc361928f14b9083e007802f02061c64391820f01ca003ca1b420f801e29849f08a62805f0c3c119820f005e1c64a028c988467083c4c19405005e32ea107c00f005e075c160811683ff003c16041d7801e32da0bbd5a70c461884614402f82ee18a40078c7f001e00bc92481d681d7003c6b2402f801e045c0eb817705621bec0758665255e4d142b5838b015e0494058935d0c8a38fc96a86d5005e3594007827d06ce1b0c0ef81ef109222943db8ce083bf003c61b41a7801e1c8c5304199801e33aa0bbc1a70332077c10789830c86187c2c080c30a3a11ec08985a703fe1c645eb8bb9003e05dc5e241ff8c3e1474089898303fd083e0cc820d801e2f2a0efc199034e077c4c181f78e461c645f141df801e1c8c5ef419983be066410781f6833306640d3820d03ef003c63f819983be069c0fb8199041f190c30f85810a3a11ec0894199834e07dc0cc89830e461c6453241f7869a061408b41df834e077c0fb89830332083c32180c30e32321c638801f09da4192107c1a703be07dc0cc820d93061c8c38c8c8e83330da42ae838f016609f40cc808923524f420fbc00f18fe069c0ef834d0309077e0d381df03ee07fe39187190b02297c532847b08fa030c33f8a510b4e05dc52341f7801e077c0d381f18e32298a0f5c16f069a0a8c18e819a83bf003c4c18a56833302cc13e82eb0331069e18781d7034e190c30f85810a3a154c23d8113146e077c68986c318be342ca5d8c0e83bf11ec2d381eb0a920d7c8d080ed03bd07ae06189ed17462e945d487d902ed077e51b8c5f1a26342c243816f038a20120ebc30f020504d6007813483ab003c0598c7e838b14ec36187e3108636cc25284290be9069e18781a7037f260cad98d1883571c544fa41a7801e) (q (ReplayFast.packedGroup 6 0x40c39781c485b307fc0eb418d831a111404a82d8831b024c04782e6820308040c681008a0714ac281437594b21c8c1ba408b8d66022c0478b3e8a57167c021959a85bf32e407882de8a53025450243758e2a28fa14dc29b057e0dd415d429b86d60d9c14d44719a1a02445a14457891a115c13b84708a4f10cc214868b079d14967a88f4503ca3d0a1f9c3f107e63fb2288d0df2ac23ea21f8c84d07fa0fc47ed450f87d6354a285c5150af5142689685092312131486645098982130c86944df863e51121dec3bd0eaa24444c344cd8f96049c5df448f9eaa3e140ac8f64890f158426f85152751048690f9367002a00240b5830d02410fae6aa864918e50ef63aa8fcd07d63f6a1a4c487057e0dcc1c643258b660c9463342e186ca21ba16fccb901ea2d820aec15d0a0a123a0d1c549021a068a04ec6cf2b35016694c921907be0274004805883c355343e941b3a85206ca0cecb1b01e20b7c0ef819d16f207842a293d718960ddc2af87ab188604a4acc41e19636077c16f819d16f203c41588157023a30fc84d950109de13e43ae87611886308c8d6878f03c20b8460441e19a4a1b9c6259365024a4b747aa87a708124a4a0cec643033a2dbc58d80f10562055c2c089e508f602b40f090072046047427a87ab16e9067632182b102ae0d242a293a70f56160428e847b062a04a41de858d1b424a2c0ce43bd815a2c6c85a900909ea229c4ec434996360ac40ab811d186603c484d864309f2306a170c2a311550b7e0ef8565274e14242b282df16360d2418a8945283e0b8432183bc85c30b8461f84f918450b861588157023a2c6c0788e5f015a133427c82e11821142658d80f129ce04949d244cd983227fc245c091200d0ef661f899b18110d2627784f5187e190c60e42e18e32310216fcb1b01e24e7c8dd41978abe0ddca3c8196856f1884613427182be0a5c091420b83fe045a0e8c0f12a2a0ada0bdc0d9234605ea0dec4652ac506dea7994fe836b04344c4831483474ea452a419f811e16120c6c687011e2d520c3c6231631058e094812b173d050623d86ae826f0d240f7827103761dfc105408185461b0c9db405f8a16020402f8e970346001c2b48163283e06dc1ac81b5028a1e4416283bd08da024c313813706160aba09bc0f5026d020611b805f0cde0df42b481a502c63a5c1ac8171289e23049ae8083030e0634941851925a1017e266835906fa0e5c1378315021a0c1402f92b9036a0b84460851325b206dc0cf933b01be06f40408063104605042b585090916077c0cc81ef06a207446cb82df0616075a284c2e1036e057a266c315021a0c1402f92b905c20df40db88c10ad6042a02fc315021a06dc266805f0579133618281b70331017e18a812b26720df417081a50a26208c940805f112a06dc2668f68836b06dc28581b502890b862849546837b0c1418a810d06fa0d640a881bd26720b840d2450b836e045a284c297036e048a27dc3570532510a15bc2a301e20ada279c5c10b8e1aba114c229049a19ec346919a85d70bdc38c82ea89e30f5c4cd83948823104401c83ca89d744b4261911c89d3157409485da801f003c99044d1801e2d7a266c00f0f45001e0078006846b003c11a44cb801e331a25cc00f17b112960079352893f003caa54491801e5462246c00f28e5122e007949c890f003c8b14483801e2a2223ac00f152d11c60078a1888db003c5f54469801e2e0a231c00f154d115e0078a3a8897003c6a84445801e293221dc00f1aed10de0078c588867003c59d4429801e324a20ac00f19c10f6e0078cd287b3003c68043d7801e2f4a1e9c00f15e90f3e0078cf28783003c68f43bd801e32121dbc00f1af90ebe0078b0e875b003c5e0439d801e2e721cac00f171d0e360078baa8707003c569435d801e343a1aac00f17f50cfe0078cac8677003c55b4339801e32fa19bc00f19850cd60078c9a8663003c664432d801e2b1a18ec00f15fd0c6e0078a728627003c60342ff801e2dda17dc00f18590bde0078b4685d7003c5b442e7801e2d4a16ec00f165d0b6600789de858b003c63b42c1801e2c9215fc00f18c50af60078aec8577003c69642ab801e358214dc00f19190a1e0078c4884ff003c522427b801e31b213ac00f184107ce093836904fa02cc0f9427386a60d344e942699b5a07a46cf425f8e32348203fc07f2a39095e0fa9541239d09262a491b90285091e06d833904d1090638a8bac847b1bf437f802680e301c43068247045728dc0edc72314b1066e13d8277147901c6115860b042a076c5bf81db00e208f430582150b7a158c30685fb0482493c30f88890c8a0c54639819b057e1884591828f290a1d8c39b84650d1d066e0cd876b0e9e521459142418186183414f87d918ba319414786212102242437a870a83b701c411e8d250c0a182c10a81db0b7a183412082490166030c13c81d120e6091c14f4249842a2eb49278da303a21d9437880c3057e1fdc83a424180e208f469286050c1608540ed860d04fe0904123c6f51b450906061829f0fb21852038c9830c16183412082151a4a01c462a42419a4a33b2038c5bd045609fc6928cdd16722e6c232862100e108f6391860d0c160854640860d0c1608543f3838f053e349430281db04560afc061907303a233b2115c6f51c7d085610a8389270d) (ReplayFast.packedGroup 6 0x7420f5c36f03d507ee0fa81fa83c34dd40f0418b871e062a0cdc279033504c613b8130805f08dc01740e789ae039a11ec5c1082107e623c888483030ca40fc40a59c920c9a01ac23d0c9500ae2a49155006a20ca010c5c11075006e010940f05a2006c37087ab2752160424387a700ca4b2491086f90c861b4a010c021022e16a40a24021928a048c01586e1000a14dc08b801b0ace0084a06838504d6030c03f831f030202942bf920d241e0b6c82440a580f24684821854f000e02941ca80f507ad06061ce82a7065901e608e80f7208500ae08b85670dc2048ca0683850302030c03f802b0df24c2c03c8f408037082c2b386e11a4a251416a877300e2006c2bc850b0b4613da00dc6e105aa1dcc00d80712b5e120216ac889281e006c14f826b063e0ca4a078d250ace155c16a86f7005643ca2abc01b05a21b8416686f900e2179491c45379112040a27cc4f900d5136e36d873e83e31834209858103e111ce23984c309824322268d18b230e433c27284c50629133e8628473098a45ca266c1f506ae0dec19e40df8a8e08bcae78454816b133c48084cd01be106413a84770169037e06f8065061e0c1418584ad0296508c08e44cd861e0c1418584cc899f0c3c182830b0dee133622384ad80be26242134447823a1fd42a28756884f0c140a7441d800e160423d8aef0e2a21ca114c6a90452296220dc4d509b60b92033c5f700ce15848fe4417820230c21f8c24b270a1ab21cfc39f0aad0eae14583aa877b0a0c1458c0c87570a3c13c8c6486e305ac26843219fca3d6c0ac8f7086330c8420e806a8503000c913936f0872384a131c4ad25f2098a13fc4790b69051e1c39217099a128494c814684f703c40798bf682271c6408982ab0502189c18c427588360fc4035425580ca4d2a125c417077a01aa11ac7cd00d507ce1d5806a818b02142d7406b83e6340c1858c9f04aa01ac062855b169901ae12a806b04961d748d680c5169a08d413d830b17120d4ca739423024a1c0c6504235849608d413a830b111201ac12587630e9a03145a68ca717124ea42c0854708b61c5465c8019143e2fc41cf9416846b092c3ae91ad04ea2224182823519ad09d61858ca284971d748d6806b04ea092c12a8d3b04f73bdc3a3827a849701ac187824b000e163c540424b80d6092c13f837127f635021b8c7610fca092c035942304ea0c5438a84351a8909fe1258bb704fe1c546a0427f80d61d843f28275176a10d49d98bb284f7335c6928d4084eb0c1466b806b049603145a687610eb60c3c4448275000e03c413d827f29ce04940ad427f976e1c545dc427b8ec203145a680f10eb6049c0ad4275ab5e01aa12ac30f15b1092e182824b19ae01ac3ae91ad061e09d412a94231a621e548d6804f22a20c546a08ef706e22a0213accd705460314a978b4c84ab01ac6998047009e2ecc77b8d42849703145a6854319ae0a8ca97830f084e001c035875d0f2a092c6d1869911121b54449825528462ec212acc6b099e350a125c30f084e001c334875d235a03145a6824b1a8e514c5d9801910d60672125c30f084e001c035875d235a508c5d88235a8a6350209bd5252a610316125827f028a14dc062854f267603b44118089049646ac13a823507620c1413d8cd7054604da125c5810a6e260c18280c50a9e4ea402f8d4119ae0c5436b8005116a0d648d59395056611ec223807d04aa16941bd83970dea4f0418593ed0c3e14dc086807706b205c4290824b299909563b8913f176e188c5b740c58a6e0954062806b272a0acc01d8299290201cc02f8bb12af2152418293a919ae0c540aa812d1ec9031602f8bb10ad20d6412a879100be030c0628a428ad309541ac879118d1095669f825500d514de0f98d0284ab19a49e241f384aa15b429b806b1a4a158c2b481f3071604cc8d394710c8e1604303944f097601cc1d3456d84aa260c03543199d220c643d045698e32350403586990a6d050631a81408ab315843af455793a61acc595439f873e28822aacfb5098a3da228fc6b316a2023c61444d1891e001a18dc0ad022e063408e831a8677147c2be431ba00e03de268831b067603dc1e942a78516029416c834110fe155418a40a583fe075c0ea83690682155c153887f0f5a0c548d680a503261bb409381988aaf09f40af45558cc20422224c1ff028507ce5a68bb122a2290c6988d2519ae52143a78c690f5e09f40f98449000e0c3464f45378e4634fa296c4c3223d09361e495c9078d08a612682290d121a0c8c1406380c6524417c959527d513ee07881b685ef4f2c10742dd83ae06ec0ef42c1a55e01749a2426984f20b020dcc1b9066a0d1416e41b986820d2c17b4135826a10a203fc1d5041900f61c6833505ee51841e0401783ea0dec1ab8299037208b434284fb002e54946dc803d299201fc134833d0f7214b229ac20f04c5021e145808685f702b480d818d8d66063417d407b80f60cf2176d1e505d90d560ce835489a313440eb41b79efa06dc84a453183fe219419a452b852a480a1f9d44f28250fc642683f107e63f62266d2172431132e094812b1735111626687cb19bd0d0e2a287bf274d08469d3811c82c303d42778160840308040a18445066a0b74749957305060d0c3b1831906d20dac1b387810b360e5419882af0422392426544458286))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc2f0830f1c920c5404381f504c60c1c34080bb03161bd40d8418b860e062c137830f035a0e9c17c81b1800a0a2c15d86d707b506b6183818b121a0fa495e83a483470a0c607419b851e34620c9c28b061e344a0b4d2950a161584172954c82a7158470940c1a54a0f5202ec0c301820174a73410f8e2a2e8205ec3ed0d3d01b603684d0805f00bc05e816f0532280c14b8a15060a0c2c51686cd144502f605e802f05320a5c50a811704de280c4f78a49044e07bc02f8e9f13b602c4087877b0f0a166409ac305145902f6017811708f6160408b40b7805e190c08b409b8abe177a017c02f12760006187802f0002153c99d829900020344076809b08ea017c241816f037609c40f7834d10420c14196409b8002017c06882b1052e026c05e853d04e208340598f4081370004017809b00ee03b414c800106b20344158802f0a9e06b402f82b104e20c1410683730166559409381351ef1000600080d1056206ec14c84750cd20d52000c0d1056200bc14c8297016e49fc7bc94f300ee53fc84980f729b6484400040b781a20ac4017829908f21a8403b8f7927624e049cc80f7016d034610581d6805f054c105866905320344056802f02a6064c16c86b3037605a20c9c355029905b62c0847d07e505a680b87351e61054e14c802f01a21acc056830f02d2001a068c0d1029b0c3c00340d1829a082c138802f052e09bc0ab8153016605b402f80d101ae022422d95c52b5614f405e94f682db09c4059837305321d243a591ad0efa3c247218193062a049c0b686ed0be20a1a0b6c5f10625054e168814d80be0a649ca81b52af252040a9800713120c540a6845d1ec900be0178007037a0a6414b826f0896309c0b680ad169e0d3c047819b17763a7c9088f3082db017c9ca80c3177602cc0d1402f889606f4017829903624ef4a118309169e309c66e8d4d195205b41a7836d0d861b420d8c29701862eec14c81bd005e02b40598b4f184e023c800402f8a9200bc0d841bd852e31ca0d8d3a90629068e0ab81531e81066e05980d1185e1d24282884482d3190c0ab8866806b194401a416789f2252a087c34f27e5037e09691af10d101b622f87c9233100e618783d702ce05a401c893b0c8614c201cc3d702ce01b401c91b707fa504a01cc06d07ae059c18380df0072043c1e383cb0a8e16542c893d707c61384377855a821f0f5c0b3816906664c8c18a82591219037e1eb81690686037c1eb816702d2043c0d1819b0de60c540d2c7a72751068e0d88ba88337094c264410f80da043c293830d034612f40e1406d821e037c0d183d702ce05a4036830d09ee0c540cd88d90b02103c2048343121a1bcc0e081a504562c344f88bd5177a0d1414881bc8457094c211882e83631c8c5ea41a58aca4abc0d2823324b60dd41b1829f0a7e06c20cdc30d033627b45828bad170e0a3c1a581bd11b22e920cdc565255e08cc92d829f03360c94883410f87ae043c2098580838344cc29690bc821f0f5c0b386f5021e15f43d391d30ab5043e2b0947f0ab5037e1eb81690aae037c37b860f0479037e1eb858104560a342ab9323007214dc1eb8167050a504c2409335062a159c2218439121a14742b1854b0ad209b414f822f01be53e40e0810e84db00e40fa826d063e0e0426f87c5116a043a2b4c30700f9152e74e854a8acf08ac29b83d72aba12022abc557051a059c8e986f50ab7243418a4557851a08ac99185268a970a8487945278a4e44748968327222506c665c8d5302721ebc3a7886503610a360b383d704560a3229bc22b07ae059c0b4893b0a630a349918315121a1bcc37a860f07d220dc293c52706820fec8864527a2360ca4888428da75214543d393a10d810966379860e84874194830832720bd08ae1eb86430346090c5a081a30456090c5ad871d16b9090e1eb81a30a4e08ac121825911b2160422d828d1006354a146c345052206f438e8d5484b334641eb81a30a4e08ac12183150aba059c46c858108b61024209890d07d20a3c36a86731a360ddc38488510e9a09646854243862a2964121828d147e0c1c1868a2b10be2872146c34506d2296414683910f5a46b477b83071459090e4eb871d13c508ae11583d70ac60f440d185310a6e342c68c828f048514de1eb81a30a62158c1e8828b068a0da41c887af0e9e51043918d528a632d043918b5a8a4f0f5c0b384f78ac216042be8409287d13d68089039098640f2270c56109c214542be44ed898a4032275c26717c9135e01c83c70a8a54a219dc517067511ae81a900b098640ca22fc4c309824352219d16d22e20c9c8bd4417a2d60d048b441a387ae09240d1419b8756066c508441198c209e451c43fd82ce0f5c2b281a5070e513c8db42f786560c7c17b43e989d642da1ebc30703170c3c081818b03310c5e21484330a96149c1e781f9862e54ba0c5c7190216059c0b492af03f20c340c541f9868e048c08b81ff05c21eb43d7801b235a1d3c42183151dee0ebc1ca86b10a863874a808e3905fe0eb41eb8089286a07e4931946d08d201fc87443d587d20f52035c5fd00d50fee1fd806a87eb117c03543ef88d601aa1f6c4f500d50e16276806a86830fd4035432987de01aa193c3ed00d50b6e1fe806a80af0d0402b42d58d0e105a131d21704c50b4602f820c84d7510429841d18696) (ReplayFast.packedGroup 6 0x112c0eb815f02621ecc3d8874d0eb63b5406b80d903be02c4044835f0622527c18a816101d615340c780ed02b604947058108808311f423c844b08fa11e405380410206116c0e2820b022e08040dc80911c3a1d8c3a7874d0f5e03541c880b102f60da41b1819b0cae392429582fe83370c1c248417b8206082c08b817b0e9a0354058807f0336068c3d7874f04d6112a0d1c13903ad066e9a2829a82f71d8c3d9826b067e04c416240e58e320aaa020c47d041611e405383110c1a010407281c5000e045c10582d9012203c41ae81b70e321a6c91882aa81cb082c18880070372045c0729457022736447be8d8f043a088410c82e92999039622d901b0d3648c4175817b05b1010623e820b062211e40538117015a063418d82fb0d360104918901705d6044c072417b81e205ea0c9c0c300fe417206ec0dd037d028602f837b0141062e1538102830304240814017841644dc08b822b000e10540c582e70546005ca994115802e0742053c47d022e0454053847d0325027e3c9835911f607d404f84cd045a072c0c0859511c5064e08b93ab020d062e08b82790589059e08b811584f2057a083c28303bd029e23e80a681770a9c23440a783c2045a046c0a7258a02340f140a7a1fe515cab54073a83e0c54030c16128ba10d201ac6f512190046030801100e600d2030c5810069012e0258061098a131c84240619c5e4132025d0872116130c82b4035845602ea008c01107ea012a008c01100c2029c01a80070516343459f835302cd012e0bf804b1f0500460308311020e05fc0258263006a001c137842f0a9255c47c1820525260fd400884451ec9041e03080ba814f018405d806106221514025803528ce029c9498314814f018401a800702fe029a025c17f00c200d4003810703160c44a33804b062a029e1f6826f2ade0ecc3fc92b30dea02f2025d4670d9e1514137809d09120454025850300420b249ce80a703460ef435386b32b95062e1458035090201840c58035000e05fc1378193244e48ecaa683c70d4e0024a4885828327066c685418b8516344a0a0c7f926be1a5c133410788fe00d603080350177082c1884035817605fc137847b04c600d49c2804f020d00d6137817f006a2f9423d8263031605fc131859d25b609bc030831105521b240a0824b1d3a160a0a0c6f50a161af201ac061062209bc23d95bb0c8a05042f2817f04c601840278633062a06bc14581931b1e00d20c9c04f062a0fb40bf847b04c6064c7b9812b04f2314a01ac261006906be1458abd04f22a7c34c853915ae1dc453f418b9146084c0c541ad862a0fb47c2419b89f207ca0c9c04f008e244a0c5c3f10d5a13cc06d417f80c201da043c0ad03ea3722039c47d017501860bf806100e6021c8e5925c82ff01cc030949681933cf416d8f3e80c300e4043822b061e0924039817f00c209bc0d6866908f6062c34b869d032603240d9819b0186541411b81c31f963fbc21883bd041e06ba0e1cf7f064e00b47ee8fdf08621fa42dc8611103e209c41492250bba0ed47f184970de23f820d9c26f0ff24d7c1338f531e923d1411d81c2832709bc13687f926be099c1298f2c831705fc11a8f850316030c129819283171fe423d869904e209bc0d9818a84e34e1494c85f304860994383828b15a22002132cffb07f63f52121cfd107f63fda0f9c1f31f9508f61fd8f7e83273d241fd8f5082ff05fc0c5823d048611ec137822f03264852121c26f03461204220822e847b09bc74e922729f21d0423d9355075505fe1378285031608bc913859708f60eaa030c06100e605fc0cd823d02fe1f04293423d848608ac187823c848705fc030807304560c3c124808704de120412180c904a6099cae581b390b207d429a419b84de4b5c13680c91e960c9c7a4417f80c201cc115830f010e09bc3fc817f04a6066c244932328fe37c20cdc22b061e01cc030817f010e094c3fc8545096612c416987ab2646243a0bfc7f90a8a09bc42d84a108b2099c2b084890366167a030c22b0a8a09bc039885b010e05fc3fc938500c2030c1f080bf2436158424480830a5e0cbc132417f816201cc115830f0492021c0d6847b0186472c34c828b033609b40488ad1174a332c2a1835315ba1dac3a7817f01da4d241868489192e217c18a426d9e6e3ce41938f3c833709245a0407384560c3c124808700e60234115830f033608f623d80ba83371604115407384560c3c124819b006601cc6dc893b0175070e0e181f3051631720cdcf4104560c3c124808704de066c6dc80bb08f655aa0cdc25304de141c1458263047a066a131c26f2ad508f623d80ad047a09667c28f81064e3dfa129c28b0fb108f60fa844305e636e418f94c8846709e4141846c84570c3c0f0c28b020507060868314837756f41ab832b08cd00fe01f844324f9064e962951a82db00f41ed4087832607040dd808703c205b474f4227878e149a0f0c28b010e09e462f41c3851610420c9c1c10376190c74094230a2a064c2738315070a3e120e0c087061e0eaa062c54509124f24062852e837b0a3c13c828317d906ee1878087091906c67c084c11f09021e04381ad861e02ea0d1c28b051e0a0c60a40bb8516066a043c30f010e09bc05d818b8516068a05dc5811276190c1c39419277a07d4131942303c21f542934087870e)) (q (ReplayFast.packedGroup 6 0x7141a98349072200dc01e83a900460164187800f022e08ac3d691ad003601d48528ef7086d008e0468117032202ec0e285bb001e0d2406982bd014e008c9d2812707b50346068846281a7040c13e82a708c5034615382be81770234049d1ab00a5023608b845b03aa01ec042806102be0d440f7811708b6218c06b81ff0a661d240eb86ed0a1a0662042c11704de3794069407b822e116c0e2823300e707540cf806188da481c431405999fe0702024c469009210da02bcf791f0e07a47be4049a29e0c140c04023838a21ec16c40178416075c08180eb00ae012401180170e3201cc18e4057802e040c02b802301d6266c02081c480af1c641ec40498416045c0a181c50456005c081810b06620edc0fc868a8047082c08b8023002e01241db87190781012616c81c5002e54043a787af0206129409c40238206045c0a180170276045c00b82a70fdd005e02c801b062a01ec02b81c1022e003c030820b038a0214137803d006e02346d38e1b0092008c00b408d8692023427883530aba014406f82ae811b10a41e7839d086e54f4a804061841605b202bc08504de01ec00d83150416015c030408580f60164042803d006e045c30682bd10f2030c03f810320ba09f405d4085807a00dc08b80590456183443c819280f70dfc01784bf022e006c33492cb25d20d64187804701ee04741aa8283212900f603d8117007a08ac2eb403d80b2082c03d801b062a00f402b81c1060e071404280d100a2128c1e74085978e128c1ca405780b2082c00d8315022e0af41538bc7072a14ec361954f01ea015c3f5403d80f6045c02c803d27c2030c03f907d0002040a01ec07b00360c5402c8085066a0f041c683db0aba00f408688ff0705021603d801b062a0164017820d033204b4863830f029d01ee00d8315022e016403d8385178e0f4c1158307079e082c19c8051061e0f0203dc4f907da10ea03cc02f1bc9016624d92af024a4d1403c81170416050c00781c5045615ac1c581730df6392471f88c110824d7436a80e7010a01ec08a81030aa20c5c02c88ad055d01e6187849a80b308dc31a817900f20e2c2b5808d061e00bc925822f04fe194c71f936f00b21bd4049408d846e05e403c8635026e0234229413782f2003c11b8647041618d4a7c822f2a0604cc1dc85cb07864d14a098244811b048c11b8079015e38fc2f6838b0c6a00dc34b869b00b208bc9b78457011901e6105807f018601e401c8f4082632954023814f023a1f1c3169090820b375c08240418c520102030c33500c20e0a08ac6fb0ad614ba089c473099d0106020805f0892045a030c061078101063148117028a017c020410b8e32040a053c0a70389041e34b84808183134c9dd4013907612a42c880c100264862078d3bb263e4e448eb40318ac21fe401886c081cb4ecc37c860f116a20ea06cc623056d031e9d78d528183164c1df8424817309ec58d40b79f0a0d047c040b19f0e08f47c2400f860e003c9f08122801f1c1404c914f038a0c04081800f0a8606e437680b1085a02dc13b8468816f565c20540b1855e0e5419b827710fd029e07882d8814b0fbc4e24047800e0af40539151057a029c003804715e22bac20e8a7101622a544e28543150650543ae91ad26ca0c1405240b1800e011c541802f08f656ec3228771060a2b02053caef0e2a026204fc8ed0c7a367a04ccaf101320af404f8699000e16f49fd409f80360c54692809f014b0e6c541409f906a006c692814f2481026657882bd000e151c97582bd0036001c1c58d250a8e15ac37d8099087222ea04cc2bd07164e1c37a801b015e001c2de931f012701dc11a407b82e60d8403d408d8866105c19483fb22dd014e01b847e802f112c00b820b0372014c0e28103022e38743a787af05c20662029c30700a6005c01b860d0126045c1058007011a515ca7994ff0316045c1058007072a0ebc1d680f109150236137811704160c440468f3129ee063414a80c28127005c020408d822602b2029c017022e00dc04680418936060200bc30f016e001c00b81c5022e082c27d82d8802f01040038117002e4eac1344017860a082c08b82d9002e02440b381150331010605b8117020e026201bc479012611f41058117008202dc10b80a70cd2183401b805f060a014c04f80a181420b7486c40a1838e4e0439a8fc080a7045c03f80c320fe3d1c207840926a2498c83c907d20f6412c8398d5b0986176402980c0813f017c0508693013d00de020847908fa02dc0538099014a02241ab820b2b7a0cac17b8f7d006e1d42052c04108fa11e405380b70126082c08b82d92036515c09b80071eb203c40e2409985f6045a049c30f008311f423c8041020605c408b820b0286001c058809306be029404c80c70621026608b82a70275024e23e8479022e029c02081030416050c05880d90126082c00386570132212c3308e4921b20c5443f80b881b302c423e820b08f2010408b8143000e029c08182950d42026406c86611c92503418a851310fe1f441d682ff0172189c87240d988fa082c23c80a7020602c414a80938132116c04987b3072203561b5810a8127045c3a680d903be024c07240b188fa082c23c8041022e050c00380a7020602c403f80c320ba1a6c18882a7246204ea058c47d041611e402081170286001c053810308b6) (ReplayFast.packedGroup 6 0x741f28234803b47f420c401791da19046d64001822e005c18781ff003a0af40a280170002029c0db8145002e01241ab879102cd012600e81ff057a0514334804905060d52024c01d057a029c0ff8145002e00040db401d802e017c024807f018605140008669060a01cc00e905d2ad605fc0f8926320ce079c82d407385a2005a024c0170762051200bc1030212051400b80490dba1b8c91889250c9e009c303820880930514024801700220d1c1c887af0e9e01cc0208133038a1b2ca2091bb01da12dc1df844a80e7051400d831500220d1c02483910f5a46b40cc8ef70419012606a836906ce0d940248e4927c20e7201dc07300ea107401d8079062a02040948077095a3d92040c03b00e601d403c802f083a0c541f6898300be01dc18284ad010101ae035816281033dcc03dc12b021e058a01dc08100e64e5403d8219052601d4159803b005e0d640b883930c3e148496892ad02ea047c2c0898300be124c33182b31f16103c961830501c10206039939500f6088c1498075083a02244c1802f04de017c4c484ad0b02187c331831508b6154c0948081032a42e485d866d08c101ee182807a810302cca5c90a480f700bc14e837b00e60acc9ca803b0a92260c1ac817111b2187c8bc9579290207ec29092d1043501e64c4807280eb06d4039c02f024501a6a478e3880c30b6c7dd4057a8564862029c13500a6015c0308069061e001c1878179061601cc5e38a5f0f8e0dbc093855f2b3101ce08b8643061e01dc16b87ab14aa053c09583ed1ee501a60348a4900a6018452c830b029a055c0d581170a8a0b5c2a0817906de049c38a8a292b2e0bb412e8a550d7e1b548d884470b4101a602b8a5280c3015c08b942314a5015e0a6830b00ae29640bc80f31492150413986210102288a02bc179022e015c185849502ae04740798a490cd2006432180ad00ee01841cf8f2e80c305e40c1819c80af0c2c1878053000e29242a080570d860bb202bc9e9013628a2029c2d702f2045c6d1801b0616014c02b849500c227a4361830f0de604c2030c4950036295408b830f000e25e408e849b09de01849658a010c7e42aa030d433049d015e0a6830b00a6045c02b8bc705ae493c74f90db29ce006c0ab849b02a247ac00d924f034e368c2c086f509021e0ca664057a766045a029c05700362954096855d06de0c2c08b8da30daa158c37d82d7149215040bc8273061e001cacb8e432b3228943b5876d01da1514495874f10861e640078e9314b227e431094c10d7e12d423782e301d213340294057803629541b784e9029901563598c27011e2d3a00fc191003e02cca5e8c54807b0fb427c8a550ac21eac30f89dc8047008c00e847b00aa02b401e830f006e219a02ac023003a11ec1878007005e00dc2a4835905660c2c96c839701da55141b187ab00aa2952011c30f005e0d5c028806107620c2c1cb802306f2015c9be83a680c3007423d800f061e001c185830500c1014601b8076807b0c3c01b80770112014401e406194b6157c51689db0baa288a029c9d10baa2832028c00f14b60c2c00e847b061e001c01b8357005e0644ade832b06f2083c17b82f3145a1a7494e81271eda3dd41fd8196807b0074044939508f60c3c003800f006e0b5401e805305fa01440939453297a065c3b580ed07da13e43a78a55013a04ba02cc0e52585014e00e847b061e001c0449395073e00f400782d506ee157c017816f060a0144093922b28a60e6442f94bd16361dac3b686d514aa1f1c3ba878d0f322b3c4e881410571014621589d4807b007423d8a4880471a740dd401d861e0c14105800f00a6247c08b802f02de064422d849f057a00f43b5874f004600740f681f500fe391c02880ab04f210da028c279055d008e01181de807b49540cc4023822e0a0c105802f0141007631a83571e3e08c498b81c4801f00dc0078699007a014c00e82970f220c8c011401d801e1a64081800f0d32045c028801d0416050c0e2943103321ac40ef4051801e1a640c8801d00a2045c3828103054e0262028c699022e195c01b83b10cc2162415e81c509720c5436a82d907da0572011c62b058500769f0800f801e260c00e801b062a1574007802308f6116c028836900c201646394061801e11ec00e802300360c540288061164651043ae91ad1dee349462a406186d2157422d8059816609f4723405198be342c5a090a508a21daa011c00f1a4a276c00e8a1506e628dc516835300360c542ae80de803b003c927802f0d2e1a4c00e8303055a00e41d3401d8036003c23d8007062a04a401b83ed032200742c690b4803b003c23d8037093200749278697044d00769d9800f801e0074011809300d1008e0298023001e09bc00e8f1f03da045c0ea81ff00b20c14028405984f2045a02ac3ed237901461578437003607ac18a4023803a0214007401d801e00742dd807a803b045c11580d2801f045c0ff8059071e007400781b9022e006c18a8185055e014421b401d80b20e3c08b81ff003a008c05980d08047064408b81ff004600dc22d8053018646ac82f905d00c2073441c844300a9016602c80790205016608b845b038a040c2dd8072804700dc01e83a900460c3c02c800f011a0afc1ed811703fe0cd4115801b03fa01d2046c19100460c3c08b822b006e00f41d48059001e))) (q (q (ReplayFast.packedGroup 6 0x6418a8001001e02ec074800707da01447c240198002003c05d80ab006e03a400c802300a320dc29340238002006401b81b88033003c05d80e9009e00dc90980bf0032008c26e86a70b8a0b3403b94cc804701fc00780bb02e602ac01b804f01c2140439684ff112e513c06284e301c60dc200cc00f017600dc9c28fbf259100060008179003202240b885e70d3a02ac01b8107001e02ec303802300a10226007803726ce4d7c0704051809e01dcaaa8f7d01ba2f9200cc0370156003c05d809b01a648ec027947f00ee0962000c00f015600dc0288a4906fa12fc00c80ad0176013c003809b01a6059c3e380771eba3cbc27c852900010146007837d072e0c8c055810b021e013c01b8051020e4d9c9599403112e513c99f825880a3003c1be8397064612fc0558019021600dc02780ad017605cc003809b0a2a034c0b380510042147c27c8f8480a3225c0c581470a4d008679f8f3d1b0e0d041fd8f3900263cda007c02100a200dc00780b10d463df2007c26f0042014400780ab006e02c4083808904b1008e06a80ab006e041c04486070c02555406d4021809e00dc0558051000e008401183c701d60c54291804387da02dc896402380a2010c004800d009e02ac01b83710b1a052c17a80d502ea05c404d8519002500860558037009e48ec010933f01d60692007c185031a0684011800f0cfe1c6451b41a193de063601b804f0156001c0c2818d006e013c2eb418d87da13e40da80eb036506160c28051809e01420c2c0c31e8105566c48d8b015600dc00992211e923d441fd8f4e82270c640d1827481eb35fc3918d22817f167425384da80b306146a9404d836603cc07a8b0b009a2c7a02bc05700b2174c81b4059898213b202bd015207e130c81d404f81be013c18a80a100b202ac0c6933f001648ec0818009017e1a8c34e922726d608bc00685c1009e51fc02b8113060e0552089c6f50225015e3518697061e015c0d381a117c9069e36e8be50702091a0c6c039009e069c02cc039009e0c541868059009220f41f093bb07be4e440048591039604f6a6581b7098a099202cc3070072013c05083150156148c09e818d00b20f1a0c6c6f9244e002402192bd03860c34a6583f7070a0d047af8f9b056a04ac659413d8a461bcc2e5825b0792040c43b8509027a0d0434f413d9fb206bc2628f6e8103022c524808113f904860d582db098a3dd2065cfeb1fca13147b840c98a22032429240578bd613aa027c0d501d2013c06f830700ae20dc91d922704b60f1c1e2954d001216447c492b10e020fda02bc03901be015c06580390092037c09e818c819700e406a814501be1bd409081708193032c064418da4324bdc2ce8591061a1f3a02bc30d01aa05140748191031a05ac3728056838b116c05040a5814a2bba0e1c8551f2d05b62578fba82c7132c18a4127837e05b2077c16319f6049c5ed405f80be03ba04cc0990e322b3202fc84f0252017a05cc2df0c4602e20dfc07b1ec906ee52c86211491035e96980d7116906e605b8f86836f3dcc7b683fb1ee9009620f8421004e0f7401241b587fe29520d9c7a9178d01ee094807a82df0a84112829e82db001c055884e819f346c3918d748027148c06a801302de002c0049219113a16441e284ab02d902360678fcf1fea17042f4808d1bce0f22046c5c11b6239f4a3f921f00120f2c0a984390119033e7e78fef05b63fa46d88e7d019e450426c80c10be64eec0099219001205ba060c08f08720302067cfef05b63fa42fd8e7d242606cc06a8281019d06ce18a9391098a3dda009c013248d06be7f183411ff506ae16d8ffa834f51fc12c4197832e2d720d2c58d06e1068e0d1808d0a45068e91d83c5106e0f1c2c88de704e9067e33f871511350676047809a8337014c4ed4199811e03b20cbc6491645036e01380db07f1065628a809a812b035428b8094816702cc63941858e461c54688403d89120612000c03d000100c6018800080b30164000416982d200020c9c1b5000106462708000831f5694000418d834a00020c5c4d7000106169a4800082a7054c00040c5818a00020c1c58f0001017602e800080cf019c00040b5816a00020c0c4ad000100ae0158000813b0274000404f809e00020bfc93b000105ee436800082f30cec00041758a3600020b8c487000105be126800082db140c0004167842200020b0c5590001057e285800080e301c4000415d840a00020adc215000105364c48000828b187c0004143925600020a0c3a3000104ee1e8800082734a4c0004137a812000209acdd5000104ce740800082633494000412f9b460002096cacf000104ae3078000824b24d4000412391b2000208fc59f0001045eacd8000822b0acc000410fa9ce0002086d5cf0001042e74f80008213397c0004103a846000207bd395000103b69d4800081d71eac00040e9a74e0002073d3d7000103969e2800081c346dc00040df8c86000206bd24f000103562b0800081a7151400040d18ac6000205dc565000102ae23d8000814f11dc00040a18b02000204dc57d000102562bc800081271524000408f8a8e0002046d295000102262f492132532099a042c58b0001020604a89d680ff000429085190af901e61d0800080eb13bc86590d1093a423a039c9830001017e0fb8241175d012620c8234803b) (ReplayFast.packedGroup 6 0x103c007c05f1ec9001606a80bb029e003c17a8004801f035405d800e8053035405d86c4800b035418a81b10009003ea7981ce800700a400780030371003e007804500020f7c0218480808b003c001805100b2013c1ef804300890166028800f00b20c549c893bb00260294065405980a2003c0d64051a646003e00780a0808f03d438a825e808b120408940038026178c00180e4801f066400740438b3a000a019c0131a3100ae20480a0805300e403b4025861e011a006c00d006600aa001c12302fe0094001884f005206640d640038246023c0768025008e010c01480030dea060c18a84270179010e0148025000609d40538199008e010c18a404182da437a014c0250142029c03b402780720122012c0390142009400180a704b21bd401384e5062a11047c486f70e0201b2013c0a7011e0c1c37b816501da04cc09588772ae90096001803904ea029c0dc40038246009c012800329e202c2013c0250006484c0cc932327764e4409e8314804b0664a3f4003800651fc06a80848007009400185ef0116009c0148041011e115404a931e80830bc403c843f242608e498f80d5011e057c29740298b9e4dbc77f85aa804f4b24004931f004e04344738029022d009e335843900024b24004931f05e2484c11c81530796006c418400385e2484c00194cb03324eec9c8831500a215540f281d91f41000e0208439004a000c08685cf008a53e40e488f5004e17cc02c80d502a61fcc6e9405980020bc46579391062a0164187810b05fa011c1f68fed00d63dca02cc315272232bc00082f124260a7c0b780f12b2a0e1c18681268083009402080590b9e3bfc09a405985e2484c047806100b204e49c8406182724eea02cc51129960584046404185e2484c39885110c3a11bc15294cb05b636b40208059195e4eec064812114a9016617882db1b5a05a2020c41b272100961789213013e009430e8441087a171c2378041008a07249b7862f02a617cc02c9391062a04842e44041a4260bc4030402585e2484c01280410b920274030cfa312d201847cd409da4260bc4022936f11ce00a408b805927764e44046c1210629010602082f1242600049b6808d021a01140e488e70052165c107817b022e14746579391062a37c40d4889b0ce20fb40b58834811b01049b6843900020bc41d4808d2426027c04782391f4608bc4008207013a128413380d51c2614bc1e584d50a024b1204ecfa3037a296441689f68083484c178809f0b22173c2e592990472184c02080c10df101067d18511019a08a2012d21305e24c7c9c280d51be200942c985cf1f4602742888041019a042452c409da63e17bc000801b0cb900969648009002a4c7c06a921305e2027c1e580251b1e384a045c5c704050216084881280c3016416d85c880b33eac030917a808314447d189690d1a3e6a01dc0b31775008605080210002354c3918d0a804300840008d530e2a3552010c30f000e00ec098801b00421114020801b062a15740988085166e0c2c02c408580360c542ae813106160c3c003805903a6324202cc12f0daa0c3c00383991951010618780070262006c2228b0903a60c2c5c54021861e043c08582c100424eac441403b800200ec0398058807701040008193000e354c5248145007601cc1ac8181060a05340558396804300840498193000e027404d4021815a008452480011aa61c8c38a808b05aa0214073409d82ae29240008d5301a202ec06a8059013a00ec08a80f706b252041cb928706f202ae1bd8445024a0fac85d409d81a200046a980ad01120086000863f0042409a042c0010c7e29246a9830f000e144c04980d3015a0274042912f030e03cc84d830b02cd027631f851f02ee409a042c093015a000431f84f909de0c54042801b01131c5416a4085a04e19f48128407081a05c480e86f1092e40aa040c0391ef901860308fbc80d301a409f80d5007217ec024830d29f23e8c0ca803080d300e42fd804900d20c34a7c4069862a17ec01c80691f463ee426184c11ed60be47e2406980723ef2028d4cb1eea13147fd403780720c1c186816b062a0704a1580a1014e00d401b94cd05a64dcc37c91ff009100de95e87f9121900d62038034805f1194048948f02f900b602780ce8047013c38a87191a31008606c80c6803310040424017832e2d6a009c0010141003e2408001800201040074001806e013c03b8001005e006451b80ab009e001c000800f005e3e1401b84f907da0c5400c802101020a540b986a30d423e2438080bb08e212240828d0b086200b4009801680430064000802f168200bc137845b00d228da00cc0370156003c0b980010d461a847c48701009e001c7c283ed062a12ec38c80190092489c01082950046137c0168119293e0524226402d806e02ac3518049244e5332011c0370156489c6dc80fd2afa04b42e5872b07ed008605682d50041006601b80ab001e05cc00086a30e321a847c48701005e013c0038f8507da0c5427c84bb0d36484c0098243003200846dc80ad043a0a54227949f02aa0fb418a84f907ee005c18883fb059e02747d6823f190d0066017804f0cd20b540808295002e16e401684312b3e4b3a00bcfcd1f4a3f4c0f28f95059a239c3f083108027484c00b8012800302ac01b80010032008c99185230161008e01b804f0156)) (q (ReplayFast.packedGroup 6 0xc44010800f014200240099457010e00fc024401388d600d41ad802e801f00140988011000601c400d84bd00c648d47d1400b826200140058011001e0202005c013026200b40028011001e006400380271c16002c0114027826200140078019062200b4003802900221bec0619211015e0e2c01580ff0c324b42011ce0b0046412a00cc005026200440404013a62a0062000c0010026005600d84bd04aa0f9c0a04013800a04c4008801b097a0004163802d0026056c00790c70102132c00340138002006c25e859123fa016c7c24009805a006c25e859123fa016c0048015004a01cc08d83708003000400981312866001400891008027004c7c280390031004e098802d000a42d4009800b000d004e0018071004e000c0388131000a02842078011002601a48bd4013800600040ad8071005a0eec9b9813704a2532a005c01b097a0a243918012800300940018071005a00ec024803d015e0e2c01883cd0016000201dc03b007b030c002802320c900ee01c93148047028c3918022801b1c8c0064033ab6600ca00dc03b062a006c00680050065003638c800c8077001418a801b2b69006600d8131029d004e00980ee8023004400c40358d660062018c01325a500be00982568057004c9194029842e0062011c0131135000600088c08033001400c8a36803f000404d40198026076a00bc0131acd003e009829e800b0004187814500060c14185813b000a003c0b9810b021e0df4081947100fe059c95c8151246a03ec02e80a9003e133480380550002000c09d800f02160c141878005021e4ae402e817300fe0df4a3880fb099a051406f80070616059c0a880a9020648d400f9007073e0c5402981bb0fba2772007c00101d200041878145061604740028305029e000c09d8007091e0004002830f000604ec003830502c6000400c800f0db20c1400180df000a00a406b80970de60c54050840f061e4f8c0a2830b023a053c09d800700ea005c0d9819a802f41543809050801f00040148019000604ec0108005062a0c3c9f1814528ae0c140a7800701be01f403d800f033e008c7ff8091002d00a60008019261a1bcc00283150142000c204840f08260c3c9f1813b028a515c185811d060a053c00380df0cbe18fc39a85d102b601f403d802b2026401401484f48033000400283150142000c204830f27c604ec0a29457060a053c06f812f0096015c0cf93ab00550016000830f028a0c2c00c811d0036000c09d80df000a00bc9d580ad0056401a017c001000a0c3c0a2830b0032000c09d800701be0c143e385ff005e515c050809b2756104c28a863f0d661cd405c8031208240c40f2902e805f0064002801f80020c3c1858145000604ec00380df275618fc05c8f88800b0004187814506160064001813b000e037c182800502e6042c087837d00fe23049088083003e17fc16f86211f124e6c31f94fb06ae0cf200fc001061e00140859211028a0c2c00c811d1ea90016000801900360c3c001813b000e037c1858305028a00140cd889b009a00ec147801f005e2c2a002c0010186000c06f801b0cc60c3c0a2830b003204ec182800526a203e401a8f53002e143c0488f2c806b198c08e84050f8e411a002c0010006037c00d8663061e05141858019023a04ec0038041002e143c2028091007a515c002803503210106829908902b2411a01ecfff200605647fe40358002000c18781450616006408e813b000e102424740198002000c0a180192546063c3798401023d006600084890286034c1858003028a0c3c05a8da1007a1bcc00c402d80020672007c001028a003c52c402b85aa00ac0448a5880571acc38a8d528047008c0948bc709de067c8444025800203a2007c053001d008e0cf9052801f1c544f1400181aa0c5400980d500020094187800f07da175a007c0a101aa0004012830f01760344182830b029e00d400780230a7a102408a890d07d201f403d908d217600a633982de804702ec000830f01aa053c01280d1037d003e05d8001061e0354182814f0142003c7b280bb00020c3c06a8305029e144c28e840f081212c4379890c801f02ec00080d5004a034403d400d802635d2000c00101a200b40118000800b001c0e283208003035405d85130002019c002800d0006037c014800f029e077403287fd04aa1ccc94382ef110205bca7c8401038a0102007c001000600a406f80d50176034400740298056000a006c00500020354289851d28fe100c37b84b0800b02ec00680050052000404c80d500061ccc02294a923fa47fc02340298002019c0ae811109fa000c16580a1080e5332002c00d0002026406a80bb0e660014167848e800b0354002400d8002026406a800d023a010c05d804f0002019c06a858d00ca4e448fe8605014210249ac94cc801b026428980510f7a0624006848f0052000a006c00100b600340374051809e000406a857f23fa1674394404f8002035402780510afe47f48ff804707c10146000809901aa144c3de818900a2123c9919159043e10242d64051800203549c88029824600a2027c0010132035408e804500ca0f9c9c891fd008f181437c404581aa010e247800580564c8a000c00501aa0c5405080010086026405d80d1008e017c95440438142035418a8005121a000405d80d10a26147400186f30962) (q (ReplayFast.packedGroup 2 0x24165801f0126034c000942b00390026005800300e2056c00385cf005a00041b880150091000601c8000800f01cc012800b0012000c09b8251000201c4242801b097a00da000c001005a001400d800709de00946898723002d002600281310022020400580050262004409b838902b6000c038802d0036) (ReplayFast.packedGroup 0 0x1000a00340194001803612f400180710016056c6d380070b9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31824 : (runProg 6 (evenMask 217) (s31824,get4 s31824 0) p31824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h16 h20 h39 h62 h64 h72 h80 h84 h92 h103 h108 h124 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s31824 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3738,(R (R Z6886 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z1095,(R Z4804 u72 72),Z1095,Z1095⟩,⟨Z1845,Z5443,Z1845,Z1845⟩,⟨(R u124 Z2659 124),Z6124,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4070,Z7113,(R u65 Z227 65)⟩,⟨(R u20 Z1212 20),Z4927,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5562 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2853,(R (R Z6334 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z489,Z4366,(R (R (R Z7427 u16 16) u80 80) u108 108),Z489⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5053,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R Z2267 u60 60),Z5701,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R Z6576 u108 108),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4608,(R Z7671 u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5229,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5859,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3531,(R (R (R Z6784 u4 4) u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R (R Z6938 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z1135,(R Z4829 u72 72),Z1135,Z1135⟩,⟨(R u109 Z1906 109),Z5468,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2748 62),Z6184,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z291,Z4123,(R (R Z7199 u16 16) u80 80),Z291⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4971 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2158,Z5610,Z2158,Z2158⟩,⟨Z2882,Z6404,Z2882,Z2882⟩⟩,⟨⟨Z510,(R (R Z4438 u39 39) u103 103),(R (R Z7459 u16 16) u80 80),Z510⟩,⟨(R u93 Z1485 93),Z5104,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z5734,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6656,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4651,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5257,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5990 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3589,(R Z6804 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,Z7022,(R u65 Z69 65)⟩,⟨Z1169,(R Z4859 u72 72),Z1169,Z1169⟩,⟨Z1962,Z5493,Z1962,Z1962⟩,⟨(R Z2785 u126 126),Z6248,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4170,Z7308,(R (R Z349 u72 72) u103 103)⟩,⟨(R u92 Z1336 92),(R (R Z4994 u39 39) u103 103),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2197,Z5637,Z2197,Z2197⟩,⟨(R u62 Z2952 62),Z6444,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z550,Z4511,(R (R Z7481 u16 16) u80 80),Z550⟩,⟨(R u29 Z1501 29),(R (R Z5140 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3373,(R (R (R Z6733 u4 4) u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z927,(R Z4739 u72 72),Z927,Z927⟩,⟨Z1756,Z5280,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,(R Z6824 u4 4),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4007 u72 72),(R (R Z7073 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1194,(R Z4894 u72 72),Z1194,Z1194⟩,⟨Z2044,Z5535,Z2044,Z2044⟩,⟨(R Z2836 u103 103),(R (R Z6300 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u65 Z440 65)⟩,⟨(R Z1383 u28 28),(R (R Z5021 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2237 u108 108),Z5675,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3031 124),Z6488,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u28 28),(R (R Z4558 u39 39) u103 103),Z7573,(R (R (R Z591 u4 4) u16 16) u28 28)⟩,⟨(R Z1552 u126 126),Z5174,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2409 109),Z5810,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3454,(R Z6759 u4 4),Z3454,Z3454⟩⟩,⟨⟨Z988,(R Z4764 u72 72),Z988,Z988⟩,⟨(R Z1813 u103 103),Z5306,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2589 49),Z6082,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3707,(R Z6853 u4 4),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R (R Z6917 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z1114,(R Z4809 u72 72),Z1114,Z1114⟩,⟨Z1851,Z5450,Z1851,Z1851⟩,⟨Z2666,Z6136,Z2666,Z2666⟩⟩,⟨⟨Z247,Z4082,(R Z7154 u108 108),Z247⟩,⟨Z1217,Z4932,Z1217,Z1217⟩,⟨(R u109 Z2110 109),Z5573,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2857 64),(R (R Z6344 u16 16) u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z496,Z4382,(R (R Z7431 u16 16) u80 80),Z496⟩,⟨(R u92 Z1451 92),Z5064,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2302 45),Z5716,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3237 u61 61),Z6586,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4626 u39 39) u103 103),Z7785,(R Z719 u80 80)⟩,⟨(R u93 Z1594 93),Z5237,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R Z5958 u4 4),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3542,(R (R (R Z6788 u4 4) u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R (R Z6942 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1140,(R Z4837 u72 72),Z1140,Z1140⟩,⟨Z1930,Z5474,Z1930,Z1930⟩,⟨Z2757,Z6200,Z2757,Z2757⟩⟩,⟨⟨(R Z295 u72 72),Z4134,Z7213,(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),Z4975,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R (R Z5617 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2889,Z6416,Z2889,Z2889⟩⟩,⟨⟨Z519,Z4452,(R (R Z7465 u16 16) u80 80),Z519⟩,⟨(R u93 Z1489 93),Z5114,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z5742,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,Z6680,Z3317,Z3317⟩⟩,⟨⟨Z776,Z4691,Z776,Z776⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R u113 Z2518 113),(R (R Z6004 u4 4) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3595,(R Z6810 u4 4),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R (R Z7053 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1173,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1173,Z1173⟩,⟨Z1967,Z5502,Z1967,Z1967⟩,⟨Z2796,(R Z6266 u108 108),Z2796,Z2796⟩⟩,⟨⟨Z356,Z4194,Z7341,Z356⟩,⟨(R u92 Z1345 92),Z4998,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2210,Z5646,Z2210,Z2210⟩,⟨(R u124 Z2976 124),Z6460,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,(R (R Z4523 u39 39) u103 103),Z7489,Z557⟩,⟨(R u29 Z1505 29),Z5144,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z5774,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,(R Z6738 u4 4),Z3392,Z3392⟩⟩,⟨⟨(R Z932 u84 84),(R Z4745 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1761,(R (R Z5286 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6052,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,(R Z6840 u4 4),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7077 u16 16) u80 80),Z139⟩,⟨Z1198,Z4906,Z1198,Z1198⟩,⟨Z2048,(R (R Z5543 u39 39) u103 103),Z2048,Z2048⟩,⟨Z2840,(R (R Z6312 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R (R Z7408 u16 16) u80 80),(R u65 Z452 65)⟩,⟨(R u92 Z1388 92),(R (R Z5029 u39 39) u103 103),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2241,(R (R Z5681 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3037,Z6540,Z3037,Z3037⟩⟩,⟨⟨(R u92 Z605 92),Z4572,Z7643,(R u92 Z605 92)⟩,⟨(R u29 Z1556 29),Z5186,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),(R (R Z5822 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R Z6766 u4 4),Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4771 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3713,(R Z6858 u4 4),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z6926,(R u65 Z23 65)⟩,⟨Z1119,(R Z4815 u72 72),Z1119,Z1119⟩,⟨Z1860,Z5457,Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z6154,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z262,(R (R Z4092 u39 39) u103 103),Z7185,Z262⟩,⟨Z1221,Z4954,Z1221,Z1221⟩,⟨(R u109 Z2122 109),Z5589,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6362,Z2867,Z2867⟩⟩,⟨⟨Z502,Z4402,(R (R (R Z7446 u16 16) u80 80) u108 108),Z502⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5069,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z5724,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R Z3261 u128 128),Z6596,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z724,(R (R Z4631 u39 39) u103 103),Z7808,Z724⟩,⟨(R (R Z1627 u16 16) u28 28),Z5243,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),(R (R (R Z5972 u4 4) u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,(R Z6793 u4 4),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,Z6966,(R u1 Z45 1)⟩,⟨Z1145,(R Z4845 u72 72),Z1145,Z1145⟩,⟨Z1943,Z5480,Z1943,Z1943⟩,⟨Z2772,Z6212,Z2772,Z2772⟩⟩,⟨⟨Z300,Z4151,(R (R Z7298 u16 16) u80 80),Z300⟩,⟨Z1307,Z4982,Z1307,Z1307⟩,⟨(R Z2183 u108 108),Z5624,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),Z6426,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z539,Z4467,(R (R (R Z7470 u16 16) u80 80) u108 108),Z539⟩,⟨(R u93 Z1493 93),Z5123,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R Z5753 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,(R (R (R Z6716 u4 4) u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4707,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,(R (R Z5269 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2524 49),(R Z6012 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3616,(R Z6814 u4 4),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,Z7063,(R u1 Z103 1)⟩,⟨Z1181,(R Z4875 u72 72),Z1181,Z1181⟩,⟨Z1972,Z5520,Z1972,Z1972⟩,⟨Z2817,Z6280,Z2817,Z2817⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4207,(R Z7380 u108 108),(R (R Z374 u4 4) u16 16)⟩,⟨Z1350,Z5006,Z1350,Z1350⟩,⟨Z2215,Z5657,Z2215,Z2215⟩,⟨Z2992,Z6470,Z2992,Z2992⟩⟩,⟨⟨Z562,Z4536,(R Z7524 u108 108),Z562⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5158,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2381 u126 126),(R (R Z5791 u39 39) u103 103),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3417,(R Z6742 u4 4),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z941 20),(R Z4754 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1787 u39 39),Z5292,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,Z6064,Z2574,Z2574⟩,⟨Z3671,(R Z6844 u4 4),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4032 u72 72),(R Z7088 u108 108),(R Z189 u72 72)⟩,⟨(R u20 Z1202 20),(R (R Z4913 u39 39) u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2053 u39 39),Z5550,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2844,(R (R Z6320 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z471,Z4334,(R (R (R Z7416 u16 16) u80 80) u108 108),Z471⟩,⟨(R u92 Z1394 92),(R (R Z5035 u39 39) u103 103),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2247,Z5687,Z2247,Z2247⟩,⟨(R u124 Z3080 124),Z6548,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4591 u39 39) u103 103),Z7654,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),Z5213,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u64 Z2441 64),(R (R Z5828 u39 39) u103 103),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3465,(R Z6771 u4 4),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4777 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5433,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3722,(R (R Z6866 u4 4) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z6933 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z1124,(R Z4821 u72 72),Z1124,Z1124⟩,⟨(R Z1868 u108 108),Z5464,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),Z6172,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z281,Z4106,(R (R Z7194 u16 16) u80 80),Z281⟩,⟨Z1242,Z4962,Z1242,Z1242⟩,⟨Z2151,(R (R Z5600 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2873,Z6378,Z2873,Z2873⟩⟩,⟨⟨Z506,Z4426,(R (R Z7453 u16 16) u80 80),Z506⟩,⟨(R u29 Z1474 29),Z5093,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6632 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4636 u39 39) u103 103),(R Z7830 u108 108),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5249,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5978 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,(R (R Z6799 u4 4) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,Z7003,(R u65 Z65 65)⟩,⟨Z1154,(R Z4852 u72 72),Z1154,Z1154⟩,⟨Z1951,(R (R Z5484 u39 39) u103 103),Z1951,Z1951⟩,⟨(R Z2781 u126 126),Z6238,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z340,(R (R Z4159 u39 39) u103 103),(R (R Z7302 u16 16) u80 80),Z340⟩,⟨(R Z1329 u28 28),Z4987,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2187,(R (R Z5628 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6434,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4491,(R (R Z7475 u16 16) u80 80),Z544⟩,⟨(R u93 Z1497 93),(R (R Z5130 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z5760,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,(R Z6722 u4 4),Z3337,Z3337⟩⟩,⟨⟨Z883,(R Z4734 u72 72),Z883,Z883⟩,⟨Z1750,Z5276,Z1750,Z1750⟩,⟨(R u49 Z2528 49),Z6030,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z6820 u4 4),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u72 72),(R (R Z7068 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1190,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1190,Z1190⟩,⟨Z1976,Z5527,Z1976,Z1976⟩,⟨Z2828,(R (R Z6293 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R (R Z4222 u39 39) u103 103),(R (R Z7399 u16 16) u80 80),(R (R Z379 u4 4) u16 16)⟩,⟨Z1374,(R (R Z5013 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2232,Z5666,Z2232,Z2232⟩,⟨(R u124 Z3026 124),Z6478,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z569,Z4551,(R Z7546 u108 108),Z569⟩,⟨(R u93 Z1529 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),Z5798,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,(R Z6752 u4 4),Z3433,Z3433⟩⟩,⟨⟨(R Z983 u84 84),(R Z4758 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1799,Z5298,Z1799,Z1799⟩,⟨(R u49 Z2578 49),(R Z6074 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3679,(R (R Z6849 u4 4) u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),Z4051,Z7108,(R (R Z193 u72 72) u84 84)⟩,⟨(R u20 Z1207 20),Z4922,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2068,Z5555,Z2068,Z2068⟩,⟨(R u64 Z2849 64),(R (R Z6326 u16 16) u80 80),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z481,Z4342,(R (R Z7421 u16 16) u80 80),Z481⟩,⟨Z1406,Z5041,Z1406,Z1406⟩,⟨Z2257,Z5693,Z2257,Z2257⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6556,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z671,Z4596,Z7663,Z671⟩,⟨(R u93 Z1580 93),Z5218,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5839,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3521,(R (R (R Z6779 u4 4) u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4800 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5437,Z1830,Z1830⟩,⟨Z2626,Z6117,Z2626,Z2626⟩,⟨Z3732,(R Z6871 u4 4),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,(R Z6894 u108 108),(R u1 Z6 1)⟩,⟨Z1107,(R (R (R Z4805 u39 39) u72 72) u103 103),Z1107,Z1107⟩,⟨Z1847,(R (R Z5446 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2660,Z6130,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z4071,(R Z7130 u108 108),(R u65 Z232 65)⟩,⟨(R u20 Z1213 20),(R (R Z4929 u39 39) u103 103),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5565 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2854 64),(R (R Z6336 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z491,Z4367,(R (R Z7428 u16 16) u80 80),Z491⟩,⟨(R u92 Z1445 92),Z5058,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2268 u60 60),(R (R Z5709 u39 39) u103 103),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6578,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z696,(R (R Z4622 u39 39) u103 103),Z7673,Z696⟩,⟨(R u93 Z1591 93),Z5230,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z5865,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3533,(R (R (R Z6785 u4 4) u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u65 Z32 65)⟩,⟨Z1137,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1137,Z1137⟩,⟨(R u109 Z1917 109),Z5469,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u62 Z2749 62),Z6186,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z292,Z4130,(R (R Z7200 u16 16) u80 80),Z292⟩,⟨(R u29 Z1255 29),Z4972,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,Z5611,Z2159,Z2159⟩,⟨Z2885,Z6410,Z2885,Z2885⟩⟩,⟨⟨Z511,(R (R Z4439 u39 39) u103 103),(R (R (R Z7461 u16 16) u80 80) u108 108),Z511⟩,⟨(R u93 Z1486 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z5737,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6660,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4656,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5992 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,(R Z6806 u4 4),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R Z7038 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1170,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1170,Z1170⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨(R Z2786 u126 126),Z6254,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4172,(R Z7325 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1341,Z4995,Z1341,Z1341⟩,⟨Z2198,Z5638,Z2198,Z2198⟩,⟨(R u62 Z2965 62),Z6454,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z551,Z4515,(R (R Z7483 u16 16) u80 80),Z551⟩,⟨(R u29 Z1502 29),Z5141,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5768,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3375,(R Z6734 u4 4),Z3375,Z3375⟩⟩,⟨⟨Z928,(R Z4742 u72 72),Z928,Z928⟩,⟨Z1757,Z5281,Z1757,Z1757⟩,⟨(R u113 Z2552 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3642,(R Z6826 u4 4),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4008 u72 72),(R (R Z7074 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1195,(R Z4897 u72 72),Z1195,Z1195⟩,⟨Z2045,Z5537,Z2045,Z2045⟩,⟨(R Z2837 u103 103),(R (R Z6302 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),Z4236,(R (R Z7405 u16 16) u80 80),(R u65 Z441 65)⟩,⟨(R Z1384 u28 28),Z5022,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2238 u108 108),Z5676,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3032 124),Z6534,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z593,(R (R Z4559 u39 39) u103 103),Z7575,Z593⟩,⟨Z1553,Z5177,Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z5813,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3455,(R Z6761 u4 4),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z990 20),(R Z4767 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1814 u103 103),Z5309,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z6084,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3708,(R Z6854 u4 4),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z6920,(R u65 Z20 65)⟩,⟨Z1116,(R Z4812 u72 72),Z1116,Z1116⟩,⟨Z1854,Z5453,Z1854,Z1854⟩,⟨(R u124 Z2668 124),(R Z6142 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z249,Z4083,(R Z7156 u108 108),Z249⟩,⟨(R u20 Z1218 20),Z4933,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z5576,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2858 64),Z6349,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z497,Z4386,(R (R Z7432 u16 16) u80 80),Z497⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5065 u39 39) u103 103),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2303 45),(R (R Z5717 u39 39) u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3258 u128 128),Z6588,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4627 u39 39) u103 103),Z7794,(R Z720 u80 80)⟩,⟨(R u93 Z1595 93),Z5238,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2499 49),(R Z5960 u4 4),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3563,(R (R (R Z6789 u4 4) u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R (R Z6943 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1142,(R Z4838 u72 72),Z1142,Z1142⟩,⟨Z1936,Z5475,Z1936,Z1936⟩,⟨Z2763,(R Z6206 u108 108),Z2763,Z2763⟩⟩,⟨⟨(R Z296 u72 72),Z4138,(R Z7273 u108 108),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z4978,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2179,Z5618,Z2179,Z2179⟩,⟨(R Z2890 u128 128),Z6418,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z522,Z4454,(R (R Z7466 u16 16) u80 80),Z522⟩,⟨(R u93 Z1490 93),Z5118,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z5743,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4694,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,Z5263,Z1723,Z1723⟩,⟨(R u113 Z2519 113),(R Z6006 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,(R (R Z6811 u4 4) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3879,Z7056,(R u1 Z100 1)⟩,⟨Z1175,(R Z4869 u72 72),Z1175,Z1175⟩,⟨Z1968,Z5505,Z1968,Z1968⟩,⟨Z2809,Z6270,Z2809,Z2809⟩⟩,⟨⟨Z357,Z4198,(R Z7355 u108 108),Z357⟩,⟨(R u92 Z1347 92),Z5001,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2211,Z5654,Z2211,Z2211⟩,⟨(R u124 Z2986 124),Z6462,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z559,(R (R Z4524 u39 39) u103 103),(R Z7494 u108 108),Z559⟩,⟨(R u29 Z1506 29),Z5147,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z5782,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R Z6739 u4 4),Z3393,Z3393⟩⟩,⟨⟨(R Z933 u84 84),(R Z4747 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1762,(R (R Z5287 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6054,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,(R (R Z6841 u4 4) u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z176,(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7079 u16 16) u80 80),Z176⟩,⟨Z1199,Z4907,Z1199,Z1199⟩,⟨Z2049,Z5544,Z2049,Z2049⟩,⟨Z2841,(R (R Z6314 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z455,Z4318,(R (R Z7409 u16 16) u80 80),Z455⟩,⟨(R u92 Z1389 92),(R (R Z5030 u39 39) u103 103),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2243,(R (R Z5682 u39 39) u103 103),Z2243,Z2243⟩,⟨Z3042,(R Z6542 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4576,(R Z7645 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),Z5189,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2424 109),(R (R Z5823 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,(R Z6767 u4 4),Z3462,Z3462⟩⟩,⟨⟨(R (R u20 (R Z1010 u4 4) 20) u28 28),(R Z4772 u72 72),(R (R u20 (R Z1010 u4 4) 20) u28 28),(R (R u20 (R Z1010 u4 4) 20) u28 28)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,(R Z6861 u4 4),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3767,Z6928,(R u65 Z24 65)⟩,⟨Z1120,(R Z4817 u72 72),Z1120,Z1120⟩,⟨Z1863,Z5459,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6156,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z4094,(R (R Z7188 u16 16) u80 80),Z263⟩,⟨Z1229,Z4957,Z1229,Z1229⟩,⟨Z2133,Z5593,Z2133,Z2133⟩,⟨Z2869,Z6366,Z2869,Z2869⟩⟩,⟨⟨Z503,Z4404,(R (R Z7447 u16 16) u80 80),Z503⟩,⟨(R u29 Z1469 29),Z5072,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,Z6606,Z3263,Z3263⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4632 u39 39) u103 103),(R Z7818 u108 108),(R Z745 u16 16)⟩,⟨(R u92 Z1637 92),Z5246,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2507 113),(R Z5974 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,(R Z6794 u4 4),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,Z6973,(R u65 Z62 65)⟩,⟨Z1146,(R Z4848 u72 72),Z1146,Z1146⟩,⟨Z1945,(R (R Z5481 u39 39) u103 103),Z1945,Z1945⟩,⟨Z2773,Z6216,Z2773,Z2773⟩⟩,⟨⟨Z308,Z4154,(R (R Z7299 u16 16) u80 80),Z308⟩,⟨Z1316,(R (R Z4983 u39 39) u103 103),Z1316,Z1316⟩,⟨(R Z2184 u108 108),(R (R Z5625 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2927 113),Z6428,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,Z4475,(R (R (R Z7471 u16 16) u80 80) u108 108),Z541⟩,⟨(R u93 Z1494 93),Z5126,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z5754,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3326,(R Z6718 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5270,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R Z6016 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,(R Z6815 u4 4),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,Z7064,(R u1 Z104 1)⟩,⟨Z1184,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1184,Z1184⟩,⟨Z1973,Z5521,Z1973,Z1973⟩,⟨Z2818,Z6282,Z2818,Z2818⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z4211,Z7386,(R (R Z375 u4 4) u16 16)⟩,⟨Z1353,Z5007,Z1353,Z1353⟩,⟨Z2229,Z5658,Z2229,Z2229⟩,⟨(R Z2997 u126 126),Z6472,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z563,Z4538,Z7525,Z563⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5160,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,(R (R Z5792 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3422,(R Z6744 u4 4),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z944 20),(R Z4755 u72 72),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1788 u39 39),Z5293,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,Z6066,Z2575,Z2575⟩,⟨Z3672,(R Z6845 u4 4),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4046 u72 72),Z7095,(R (R Z190 u72 72) u84 84)⟩,⟨Z1203,Z4916,Z1203,Z1203⟩,⟨(R Z2055 u39 39),(R (R Z5551 u39 39) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u64 Z2845 64),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z472,Z4336,(R (R Z7417 u16 16) u80 80),Z472⟩,⟨(R u92 Z1395 92),Z5036,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2249,Z5688,Z2249,Z2249⟩,⟨(R u124 (R u92 Z3082 92) 124),Z6550,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4592 u39 39) u103 103),Z7658,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u64 Z2449 64),(R (R Z5831 u39 39) u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3467,(R (R Z6772 u4 4) u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1065,(R Z4779 u72 72),Z1065,Z1065⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3724,(R (R Z6867 u4 4) u108 108),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R (R Z6934 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z1128,(R Z4822 u72 72),Z1128,Z1128⟩,⟨(R Z1869 u108 108),(R (R Z5465 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2731,(R (R Z6174 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z282,Z4119,(R (R (R Z7195 u16 16) u80 80) u108 108),Z282⟩,⟨(R (R Z1248 u72 72) u84 84),Z4965,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2152,Z5603,Z2152,Z2152⟩,⟨Z2876,Z6382,Z2876,Z2876⟩⟩,⟨⟨Z507,Z4427,(R (R (R Z7454 u16 16) u80 80) u108 108),Z507⟩,⟨(R u29 Z1477 29),(R (R Z5094 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3272 64),(R Z6640 u108 108),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z750,(R (R Z4646 u39 39) u103 103),Z7833,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5250 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5980 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3577,(R Z6800 u4 4),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,Z7007,(R u65 Z66 65)⟩,⟨Z1155,(R Z4854 u72 72),Z1155,Z1155⟩,⟨Z1954,(R (R Z5487 u39 39) u103 103),Z1954,Z1954⟩,⟨(R Z2782 u126 126),Z6242,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z343,Z4162,(R (R Z7303 u16 16) u80 80),Z343⟩,⟨(R Z1330 u28 28),Z4990,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2188 u108 108),(R (R Z5631 u39 39) u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2939 113),Z6436,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,Z4494,(R (R Z7476 u16 16) u80 80),Z545⟩,⟨(R u93 Z1498 93),Z5133,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5762 u39 39) u103 103),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,(R Z6723 u4 4),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z894 20),(R Z4736 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1752,(R (R Z5277 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2530 49),Z6032,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,(R Z6821 u4 4),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3992 u72 72),(R (R Z7069 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1191,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1191,Z1191⟩,⟨Z2030,Z5532,Z2030,Z2030⟩,⟨Z2831,(R (R Z6294 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z406,(R (R Z4223 u39 39) u103 103),(R (R Z7401 u16 16) u80 80),Z406⟩,⟨Z1380,Z5014,Z1380,Z1380⟩,⟨Z2233,Z5671,Z2233,Z2233⟩,⟨(R u124 Z3028 124),Z6480,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R (R Z586 u4 4) u16 16) u28 28),Z4552,Z7558,(R (R (R Z586 u4 4) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),(R (R Z5168 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z5801,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3434,(R Z6756 u4 4),Z3434,Z3434⟩⟩,⟨⟨(R Z984 u84 84),(R (R (R Z4760 u39 39) u72 72) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1800,Z5299,Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R Z6076 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3689,(R Z6850 u4 4),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4055,Z7109,(R u1 Z195 1)⟩,⟨(R u20 Z1208 20),Z4923,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2070,(R (R Z5559 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2850,(R (R Z6328 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨Z483,Z4350,(R (R Z7424 u16 16) u80 80),Z483⟩,⟨Z1412,Z5046,Z1412,Z1412⟩,⟨Z2260,Z5694,Z2260,Z2260⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6560,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4597,(R Z7667 u108 108),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),Z5221,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5842,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3527,(R (R (R Z6780 u4 4) u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4801 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1832,Z5438,Z1832,Z1832⟩,⟨Z2628,Z6118,Z2628,Z2628⟩,⟨Z3733,(R Z6872 u4 4),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z6901,(R u1 Z8 1)⟩,⟨Z1108,(R Z4806 u72 72),Z1108,Z1108⟩,⟨Z1848,Z5448,Z1848,Z1848⟩,⟨(R u124 Z2662 124),Z6132,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4075,(R Z7138 u108 108),(R u65 Z233 65)⟩,⟨(R u20 Z1214 20),Z4930,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5567,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2855 64),(R (R Z6338 u16 16) u80 80),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z492,Z4368,(R (R Z7429 u16 16) u80 80),Z492⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5062,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2297 45),Z5710,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,Z6580,Z3211,Z3211⟩⟩,⟨⟨Z715,(R (R Z4623 u39 39) u103 103),Z7675,Z715⟩,⟨(R u93 Z1592 93),Z5234,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),(R Z5954 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3536,(R (R (R (R Z6786 u4 4) u16 16) u80 80) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3814,(R (R Z6940 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z1138,(R Z4831 u72 72),Z1138,Z1138⟩,⟨(R Z1920 u103 103),Z5472,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,Z6188,Z2750,Z2750⟩⟩,⟨⟨Z293,Z4131,Z7210,Z293⟩,⟨(R u93 Z1281 93),Z4973,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z5612,Z2161,Z2161⟩,⟨(R Z2887 u128 128),Z6412,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z512,Z4442,(R (R Z7462 u16 16) u80 80),Z512⟩,⟨(R u93 Z1487 93),Z5110,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z5738,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6664,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4671,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5259,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5996 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3593,(R Z6808 u4 4),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7041,(R u65 Z71 65)⟩,⟨Z1171,(R Z4863 u72 72),Z1171,Z1171⟩,⟨Z1965,Z5498,Z1965,Z1965⟩,⟨Z2787,Z6256,Z2787,Z2787⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4175,Z7334,(R (R Z351 u72 72) u103 103)⟩,⟨Z1343,Z4996,Z1343,Z1343⟩,⟨Z2199,Z5642,Z2199,Z2199⟩,⟨(R Z2970 u60 60),Z6456,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,Z4520,(R (R Z7484 u16 16) u80 80),Z555⟩,⟨(R u29 Z1503 29),Z5142,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),Z5770,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3378,(R Z6735 u4 4),Z3378,Z3378⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4743 u39 39) u72 72) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,Z5284,Z1759,Z1759⟩,⟨(R u113 Z2553 113),Z6046,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3644,(R Z6827 u4 4),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4016 u72 72),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u65 Z129 65)⟩,⟨Z1196,(R Z4900 u72 72),Z1196,Z1196⟩,⟨Z2046,Z5538,Z2046,Z2046⟩,⟨(R Z2838 u103 103),(R (R Z6304 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4251,(R (R Z7406 u16 16) u80 80),(R u65 Z446 65)⟩,⟨(R Z1385 u28 28),Z5025,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2239 u108 108),Z5679,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3033 124),Z6536,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4560 u39 39) u103 103),Z7606,(R u92 Z594 92)⟩,⟨(R u29 Z1554 29),Z5182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2412 109),(R (R Z5818 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R (R (R Z6764 u4 4) u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u20 Z993 20),(R Z4769 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1815,Z5420,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,(R (R Z6856 u4 4) u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z6923,(R u65 Z21 65)⟩,⟨Z1117,(R Z4813 u72 72),Z1117,Z1117⟩,⟨Z1856,Z5455,Z1856,Z1856⟩,⟨(R u124 Z2671 124),Z6148,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z258,Z4087,(R (R Z7173 u16 16) u80 80),Z258⟩,⟨(R u20 Z1219 20),Z4936,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2116 109),Z5580,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,Z6350,Z2859,Z2859⟩⟩,⟨⟨Z498,(R (R Z4390 u39 39) u103 103),(R (R Z7444 u16 16) u80 80),Z498⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5066,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2305 45),Z5718,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3259 u128 128),Z6592,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4628 u39 39) u103 103),Z7803,(R Z721 u80 80)⟩,⟨Z1604,(R (R Z5239 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u49 Z2502 49),(R Z5964 u4 4),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3564,(R (R (R Z6790 u4 4) u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R (R Z6944 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1143,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1143,Z1143⟩,⟨Z1937,Z5476,Z1937,Z1937⟩,⟨Z2764,(R Z6208 u108 108),Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z4142,(R (R Z7293 u16 16) u80 80),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),Z4979,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z5620,Z2180,Z2180⟩,⟨(R Z2891 u128 128),(R Z6422 u108 108),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z531,Z4455,(R (R (R Z7468 u16 16) u80 80) u108 108),Z531⟩,⟨(R u93 Z1491 93),(R (R Z5119 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z5746,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3320,(R Z6713 u4 4),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,Z5264,Z1733,Z1733⟩,⟨(R u113 Z2521 113),(R Z6008 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,(R Z6812 u4 4),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,Z7059,(R u1 Z101 1)⟩,⟨Z1179,(R Z4871 u72 72),Z1179,Z1179⟩,⟨Z1969,(R (R Z5513 u39 39) u103 103),Z1969,Z1969⟩,⟨(R Z2810 u39 39),Z6276,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z363,Z4203,Z7364,Z363⟩,⟨(R u92 Z1348 92),(R (R Z5004 u39 39) u103 103),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2212,(R (R Z5655 u39 39) u103 103),Z2212,Z2212⟩,⟨(R u124 Z2987 124),(R Z6466 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z560,Z4527,(R Z7505 u108 108),Z560⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5149 u39 39) u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z5789 u39 39) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3395,(R Z6740 u4 4),Z3395,Z3395⟩⟩,⟨⟨Z934,(R Z4750 u72 72),Z934,Z934⟩,⟨Z1763,(R (R Z5288 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6056,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,(R Z6842 u4 4),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z182,(R Z4023 u72 72),(R (R Z7080 u16 16) u80 80),Z182⟩,⟨Z1200,Z4909,Z1200,Z1200⟩,⟨Z2050,Z5546,Z2050,Z2050⟩,⟨(R u64 Z2842 64),(R (R Z6316 u16 16) u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z459,Z4322,(R (R Z7411 u16 16) u80 80),Z459⟩,⟨(R u92 Z1391 92),(R (R Z5031 u39 39) u103 103),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2244,(R (R Z5683 u39 39) u103 103),Z2244,Z2244⟩,⟨Z3044,(R Z6544 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4587,Z7646,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5211,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,(R (R Z5824 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3463,(R Z6769 u4 4),Z3463,Z3463⟩⟩,⟨⟨Z1042,(R Z4773 u72 72),Z1042,Z1042⟩,⟨Z1820,Z5427,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z6096,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3716,(R (R Z6863 u4 4) u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3769,Z6930,(R u65 Z25 65)⟩,⟨Z1121,(R (R (R Z4818 u39 39) u72 72) u103 103),Z1121,Z1121⟩,⟨(R Z1865 u108 108),Z5460,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2714 113),Z6162,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z267,Z4095,(R (R Z7190 u16 16) u80 80),Z267⟩,⟨Z1231,(R (R Z4958 u39 39) u103 103),Z1231,Z1231⟩,⟨Z2136,Z5594,Z2136,Z2136⟩,⟨Z2870,Z6368,Z2870,Z2870⟩⟩,⟨⟨Z504,Z4418,(R (R Z7450 u16 16) u80 80),Z504⟩,⟨(R u29 Z1470 29),Z5091,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6610,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4634 u39 39) u103 103),(R Z7819 u108 108),(R Z746 u16 16)⟩,⟨(R u92 Z1643 92),Z5247,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2508 113),(R Z5976 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z6796 u4 4),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R Z6975 u108 108),(R u65 Z63 65)⟩,⟨Z1147,(R Z4849 u72 72),Z1147,Z1147⟩,⟨Z1946,(R (R Z5482 u39 39) u103 103),Z1946,Z1946⟩,⟨Z2776,Z6224,Z2776,Z2776⟩⟩,⟨⟨(R Z322 u39 39),Z4155,(R (R (R Z7300 u16 16) u80 80) u108 108),(R Z322 u39 39)⟩,⟨Z1327,Z4984,Z1327,Z1327⟩,⟨(R Z2185 u108 108),(R (R Z5626 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2928 113),Z6430,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,(R (R Z4482 u39 39) u103 103),(R (R (R Z7472 u16 16) u80 80) u108 108),Z542⟩,⟨(R u93 Z1495 93),Z5127,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5755,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3327,(R Z6719 u4 4),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4719,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z5271,Z1737,Z1737⟩,⟨(R u49 Z2526 49),(R Z6020 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3619,(R Z6816 u4 4),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3974 u72 72),Z7065,(R u65 Z115 65)⟩,⟨Z1186,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1186,Z1186⟩,⟨Z1974,(R (R Z5524 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2820,Z6284,Z2820,Z2820⟩⟩,⟨⟨(R Z377 u16 16),Z4215,Z7395,(R Z377 u16 16)⟩,⟨Z1358,Z5008,Z1358,Z1358⟩,⟨Z2230,Z5662,Z2230,Z2230⟩,⟨Z2999,Z6474,Z2999,Z2999⟩⟩,⟨⟨Z564,Z4539,(R Z7532 u108 108),Z564⟩,⟨(R u93 Z1527 93),Z5164,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),(R (R Z5795 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3430,(R (R (R Z6749 u4 4) u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z979,(R Z4756 u72 72),Z979,Z979⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6068,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3674,(R Z6846 u4 4),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4048 u72 72),Z7102,(R Z191 u84 84)⟩,⟨Z1204,Z4917,Z1204,Z1204⟩,⟨Z2056,Z5553,Z2056,Z2056⟩,⟨Z2846,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2846,Z2846⟩⟩,⟨⟨Z475,(R (R Z4338 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),Z475⟩,⟨(R u92 Z1396 92),Z5037,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2251,Z5689,Z2251,Z2251⟩,⟨(R u124 (R u92 Z3087 92) 124),Z6552,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4594,Z7661,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),(R (R Z5834 u39 39) u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3495,(R Z6773 u4 4),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4783 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R (R Z5435 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3726,(R Z6869 u4 4),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R (R Z6936 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z1133,(R Z4827 u72 72),Z1133,Z1133⟩,⟨(R Z1870 u108 108),Z5466,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2734,Z6178,Z2734,Z2734⟩⟩,⟨⟨Z283,Z4120,(R (R Z7197 u16 16) u80 80),Z283⟩,⟨(R (R Z1250 u72 72) u84 84),Z4967,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2156,Z5604,Z2156,Z2156⟩,⟨Z2878,Z6386,Z2878,Z2878⟩⟩,⟨⟨Z508,Z4431,(R (R Z7455 u16 16) u80 80),Z508⟩,⟨(R (R u29 Z1483 29) u61 61),Z5101,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z5732,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3273 64),(R Z6644 u108 108),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z767,(R (R Z4647 u39 39) u103 103),Z767,Z767⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5982 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,(R Z6801 u4 4),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7016 u108 108),(R u65 Z67 65)⟩,⟨Z1158,(R Z4855 u72 72),Z1158,Z1158⟩,⟨Z1956,Z5488,Z1956,Z1956⟩,⟨Z2783,Z6244,Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z4163,(R (R Z7304 u16 16) u80 80),(R Z347 u72 72)⟩,⟨(R Z1333 u28 28),Z4991,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2189,Z5632,Z2189,Z2189⟩,⟨Z2942,Z6440,Z2942,Z2942⟩⟩,⟨⟨Z547,Z4496,(R (R Z7477 u16 16) u80 80),Z547⟩,⟨(R u93 Z1499 93),Z5137,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3341,(R (R Z6724 u4 4) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z908,(R Z4737 u72 72),Z908,Z908⟩,⟨Z1753,Z5278,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6034,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,(R (R Z6822 u4 4) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3998 u72 72),(R (R Z7070 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1192,(R Z4884 u72 72),Z1192,Z1192⟩,⟨Z2041,Z5533,Z2041,Z2041⟩,⟨(R Z2834 u103 103),(R (R Z6296 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4224 u39 39) u103 103),(R (R Z7402 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R Z1381 u28 28),Z5016,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2235,(R (R Z5672 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z3029 124),Z6484,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4555,Z7570,(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1532 93),(R (R Z5171 u39 39) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z5803,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3451,(R (R Z6757 u4 4) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z985 u84 84),(R Z4761 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,Z5302,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z6078,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3690,(R Z6851 u4 4),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R Z7111 u108 108),(R u1 Z207 1)⟩,⟨Z1209,Z4925,Z1209,Z1209⟩,⟨Z2073,(R (R Z5560 u39 39) u103 103),Z2073,Z2073⟩,⟨(R u64 Z2851 64),(R (R Z6330 u16 16) u80 80),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z486,Z4354,(R (R Z7425 u16 16) u80 80),Z486⟩,⟨(R u92 Z1440 92),Z5047,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R Z2263 u60 60),Z5697,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6564,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4603,(R Z7668 u108 108),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),Z5224,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5846,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3528,(R (R (R Z6781 u4 4) u16 16) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4802 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5439,Z1835,Z1835⟩,⟨(R u20 Z2647 20),Z6120,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3735,Z6884,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R (R Z6902 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z1111,(R Z4808 u72 72),Z1111,Z1111⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u124 Z2665 124),Z6134,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z244,Z4079,Z7143,Z244⟩,⟨Z1215,Z4931,Z1215,Z1215⟩,⟨(R u45 Z2084 45),Z5571,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,(R (R Z6342 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z495,Z4374,(R (R Z7430 u16 16) u80 80),Z495⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5063,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2298 45),Z5712,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3216 64),Z6584,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4624 u39 39) u103 103),(R Z7779 u108 108),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z5236,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),(R Z5956 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3540,(R (R (R Z6787 u4 4) u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3816,(R (R Z6941 u16 16) u80 80),Z35⟩,⟨Z1139,(R Z4834 u72 72),Z1139,Z1139⟩,⟨Z1924,(R (R Z5473 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u62 Z2754 62),Z6198,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,Z7212,(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z4974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,Z5616,Z2170,Z2170⟩,⟨(R Z2888 u128 128),Z6414,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z518,Z4450,(R (R Z7463 u16 16) u80 80),Z518⟩,⟨(R u93 Z1488 93),Z5111,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z5739,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3284 64),Z6668,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R Z774 u80 80),Z4676,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6000 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3594,(R Z6809 u4 4),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3876,Z7049,Z88⟩,⟨Z1172,(R Z4867 u72 72),Z1172,Z1172⟩,⟨Z1966,Z5499,Z1966,Z1966⟩,⟨Z2791,Z6258,Z2791,Z2791⟩⟩,⟨⟨(R Z352 u103 103),Z4188,(R Z7336 u108 108),(R Z352 u103 103)⟩,⟨(R u92 Z1344 92),Z4997,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2209,Z5643,Z2209,Z2209⟩,⟨(R u124 Z2975 124),Z6458,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z556,(R (R Z4522 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z556⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5143,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2357 109),Z5773,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R Z6736 u4 4),Z3385,Z3385⟩⟩,⟨⟨(R Z931 u84 84),(R Z4744 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1760,(R (R Z5285 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z6050,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3645,(R Z6839 u4 4),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R Z7076 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1197,Z4904,Z1197,Z1197⟩,⟨Z2047,Z5541,Z2047,Z2047⟩,⟨(R Z2839 u103 103),(R (R Z6310 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R (R Z7407 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1386,Z5028,Z1386,Z1386⟩,⟨(R Z2240 u108 108),(R (R Z5680 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3035 124),Z6538,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u92 Z599 92),Z4564,(R Z7612 u108 108),(R u92 Z599 92)⟩,⟨(R u29 Z1555 29),Z5183,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R (R Z5819 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,(R Z6765 u4 4),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z996 20),(R Z4770 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1817 u103 103),(R (R Z5423 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3712,(R Z6857 u4 4),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z6925 u108 108),(R u65 Z22 65)⟩,⟨Z1118,(R Z4814 u72 72),Z1118,Z1118⟩,⟨Z1857,(R (R Z5456 u39 39) u103 103),Z1857,Z1857⟩,⟨(R Z2677 u84 84),Z6152,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z261,(R (R Z4091 u39 39) u103 103),(R Z7181 u108 108),Z261⟩,⟨(R u20 Z1220 20),Z4952,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u109 Z2121 109),Z5583,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2863,Z6354,Z2863,Z2863⟩⟩,⟨⟨Z501,(R (R Z4392 u39 39) u103 103),(R (R Z7445 u16 16) u80 80),Z501⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5068,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2308 45),Z5720,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3260 u128 128),Z6594,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z722,(R (R Z4630 u39 39) u103 103),Z7804,Z722⟩,⟨Z1606,Z5242,Z1606,Z1606⟩,⟨(R u49 Z2505 49),(R (R (R Z5970 u4 4) u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R (R Z6791 u4 4) u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,Z6954,(R u1 Z44 1)⟩,⟨Z1144,(R Z4844 u72 72),Z1144,Z1144⟩,⟨Z1940,Z5477,Z1940,Z1940⟩,⟨Z2770,Z6210,Z2770,Z2770⟩⟩,⟨⟨(R Z299 u72 72),Z4148,(R (R Z7295 u16 16) u80 80),(R Z299 u72 72)⟩,⟨Z1304,Z4980,Z1304,Z1304⟩,⟨Z2182,Z5621,Z2182,Z2182⟩,⟨(R Z2892 u128 128),(R Z6424 u108 108),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z536,Z4466,(R (R (R Z7469 u16 16) u80 80) u108 108),Z536⟩,⟨(R u93 Z1492 93),Z5122,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z5749,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3321,(R Z6714 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4706,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5267,Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z6010 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3615,(R Z6813 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R Z7061 u108 108),(R u1 Z102 1)⟩,⟨Z1180,(R Z4872 u72 72),Z1180,Z1180⟩,⟨Z1971,Z5516,Z1971,Z1971⟩,⟨Z2815,Z6278,Z2815,Z2815⟩⟩,⟨⟨Z369,Z4206,Z7367,Z369⟩,⟨(R u92 Z1349 92),Z5005,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2213,Z5656,Z2213,Z2213⟩,⟨(R u124 Z2988 124),(R Z6468 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z561,Z4531,Z7522,Z561⟩,⟨(R u29 Z1508 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),(R (R Z5790 u39 39) u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3397,(R (R Z6741 u4 4) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z936,(R Z4753 u72 72),Z936,Z936⟩,⟨Z1765,(R (R Z5291 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6062,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3656,(R Z6843 u4 4),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z4026 u72 72),Z7082,(R (R Z188 u72 72) u84 84)⟩,⟨Z1201,Z4912,Z1201,Z1201⟩,⟨(R Z2052 u39 39),Z5547,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2843,(R (R Z6318 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z460,Z4332,(R (R Z7415 u16 16) u80 80),Z460⟩,⟨(R u92 Z1392 92),(R (R Z5032 u39 39) u103 103),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2246,(R (R Z5686 u39 39) u103 103),Z2246,Z2246⟩,⟨Z3051,Z6546,Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4588,(R Z7653 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),Z5212,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2440,(R (R Z5827 u39 39) u103 103),Z2440,Z2440⟩,⟨Z3464,(R Z6770 u4 4),Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z6102,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3718,(R (R Z6864 u4 4) u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z6932 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z1122,(R Z4820 u72 72),Z1122,Z1122⟩,⟨Z1867,Z5463,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6170,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z270,Z4099,(R (R Z7192 u16 16) u80 80),Z270⟩,⟨Z1236,Z4961,Z1236,Z1236⟩,⟨Z2150,Z5599,Z2150,Z2150⟩,⟨Z2872,(R Z6374 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z505,Z4420,(R (R Z7451 u16 16) u80 80),Z505⟩,⟨(R u29 Z1473 29),Z5092,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6630 u108 108),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4635 u39 39) u103 103),(R Z7823 u108 108),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5248,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2509 113),(R Z5977 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3574,(R Z6797 u4 4),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R Z7002 u108 108),(R u65 Z64 65)⟩,⟨Z1148,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1148,Z1148⟩,⟨Z1948,(R (R Z5483 u39 39) u103 103),Z1948,Z1948⟩,⟨Z2779,(R (R Z6234 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4158 u39 39) u103 103),(R (R Z7301 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1328 u28 28),Z4986,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2186 u108 108),(R (R Z5627 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2933 113),Z6432,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R (R Z4483 u39 39) u103 103),(R (R Z7474 u16 16) u80 80),Z543⟩,⟨(R u93 Z1496 93),Z5129,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z5757,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3335,(R Z6721 u4 4),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4733 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1749,Z5273,Z1749,Z1749⟩,⟨(R u49 Z2527 49),(R Z6024 u4 4),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,(R Z6819 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3978 u72 72),Z7066,(R u65 Z116 65)⟩,⟨Z1187,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1187,Z1187⟩,⟨Z1975,Z5526,Z1975,Z1975⟩,⟨Z2822,Z6286,Z2822,Z2822⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4219,(R (R Z7398 u16 16) u80 80),(R (R Z378 u4 4) u16 16)⟩,⟨Z1360,Z5011,Z1360,Z1360⟩,⟨Z2231,(R (R Z5664 u39 39) u103 103),Z2231,Z2231⟩,⟨Z3018,Z6476,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4550,Z7533,Z565⟩,⟨(R u93 Z1528 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),Z5797,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3432,(R Z6750 u4 4),Z3432,Z3432⟩⟩,⟨⟨Z980,(R Z4757 u72 72),Z980,Z980⟩,⟨(R Z1791 u39 39),Z5297,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2577 49),Z6070,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,(R Z6848 u4 4),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),Z4050,Z7104,(R (R Z192 u72 72) u84 84)⟩,⟨(R u20 Z1206 20),Z4920,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2067,Z5554,Z2067,Z2067⟩,⟨Z2847,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z478,(R (R Z4340 u39 39) u103 103),(R (R Z7420 u16 16) u80 80),Z478⟩,⟨Z1402,Z5038,Z1402,Z1402⟩,⟨Z2255,Z5692,Z2255,Z2255⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6554,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4595,Z7662,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5217,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2457 u16 16),Z5838,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3509,(R Z6774 u4 4),Z3509,Z3509⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4799 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z5436,Z1829,Z1829⟩,⟨(R u113 Z2617 113),Z6114,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,(R Z6870 u4 4),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3810,(R (R Z6937 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z1134,(R Z4828 u72 72),Z1134,Z1134⟩,⟨(R u109 Z1905 109),Z5467,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2742 62),Z6182,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,Z4122,(R (R Z7198 u16 16) u80 80),Z290⟩,⟨(R (R Z1252 u72 72) u84 84),Z4968,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2157,(R (R Z5609 u39 39) u103 103),Z2157,Z2157⟩,⟨Z2879,Z6402,Z2879,Z2879⟩⟩,⟨⟨Z509,Z4434,(R (R Z7458 u16 16) u80 80),Z509⟩,⟨(R u93 Z1484 93),Z5102,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z5733,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3274 64),Z6654,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z768,(R (R Z4648 u39 39) u103 103),Z768,Z768⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),(R Z5984 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,(R Z6803 u4 4),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7020 u108 108),(R u65 Z68 65)⟩,⟨Z1167,(R Z4858 u72 72),Z1167,Z1167⟩,⟨Z1957,Z5490,Z1957,Z1957⟩,⟨(R Z2784 u126 126),Z6246,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4167,(R (R Z7305 u16 16) u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨(R u92 Z1335 92),Z4993,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2193,Z5633,Z2193,Z2193⟩,⟨Z2946,Z6442,Z2946,Z2946⟩⟩,⟨⟨Z548,Z4510,(R (R Z7479 u16 16) u80 80),Z548⟩,⟨Z1500,Z5139,Z1500,Z1500⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5764 u39 39) u103 103),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3372,(R Z6725 u4 4),Z3372,Z3372⟩⟩,⟨⟨Z926,(R Z4738 u72 72),Z926,Z926⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6036,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3637,(R Z6823 u4 4),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u72 72),(R (R Z7072 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1193,(R Z4888 u72 72),Z1193,Z1193⟩,⟨Z2043,(R (R Z5534 u39 39) u103 103),Z2043,Z2043⟩,⟨Z2835,(R (R Z6298 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z434 65),Z4227,(R (R Z7403 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z1382 u28 28),Z5020,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2236 u108 108),Z5674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3030 124),Z6486,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u28 28),Z4556,(R Z7571 u108 108),(R (R (R Z590 u4 4) u16 16) u28 28)⟩,⟨(R u93 Z1534 93),Z5173,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2398 45),Z5806,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3452,(R Z6758 u4 4),Z3452,Z3452⟩⟩,⟨⟨(R Z986 u84 84),(R Z4763 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),Z5303,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2587 49),Z6080,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3691,(R Z6852 u4 4),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4066,Z7112,(R u65 Z221 65)⟩,⟨Z1211,Z4926,Z1211,Z1211⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5561 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2852,(R (R Z6332 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z488,Z4356,(R (R Z7426 u16 16) u80 80),Z488⟩,⟨(R u92 Z1442 92),Z5050,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R Z2266 u60 60),Z5698,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6574 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z4604,(R Z7669 u108 108),(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5849,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3530,(R (R (R Z6783 u4 4) u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z1091,(R Z4803 u72 72),Z1091,Z1091⟩,⟨(R Z1840 u4 4),Z5442,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R Z2649 u60 60),Z6122,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3737,Z6885,Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31824 ok31824)
