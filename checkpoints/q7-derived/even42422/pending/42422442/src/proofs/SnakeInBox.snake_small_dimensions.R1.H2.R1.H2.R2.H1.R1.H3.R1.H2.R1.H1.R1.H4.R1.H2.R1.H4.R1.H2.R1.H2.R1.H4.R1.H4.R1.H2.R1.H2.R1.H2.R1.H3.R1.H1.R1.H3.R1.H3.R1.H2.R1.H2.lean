import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 6509797393) (lf 7084252369413516525592) (lf 6509797393) (lf 6509797393)) (node (lf 8412670170696942895236) (lf 738675560569667598) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161865) (lf 1107962482066505740) (lf 7584161865) (lf 7584161865))) (node (node (lf 79791760533807327459983364) (lf 1008913529116033048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 8855301932278463594524) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730827) (lf 936838892849070116) (lf 16040730827) (lf 16040730827)) (node (lf 62129454063665) (lf 7674593222366639472676) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 900819985864613942) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 8265006131814288850990) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510272585) (lf 1130538759554515012) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 9445840948013237714992) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 819740897712504848) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056371) (lf 9371954913417183887446) (lf 2056371) (lf 2056371)) (node (lf 140752589668572) (lf 9445408580458776805384) (lf 140752589668572) (lf 140752589668572)) (lf 3162407))) (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 8855220865286147522584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 738675560972320788) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 9076861011850404134926) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 8855211861385427648542) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 12396716473473078722576) (lf 137999849930790) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057660081) (lf 9002893903664964468772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 918844288233209928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 112162266251316) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 140754333728838) (lf 1827037) (lf 1827037)) (node (lf 1729453183866896480) (lf 1153056753127964742) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 204821) (lf 1008893184392282128) (lf 204821) (lf 204821)) (node (lf 12684992669) (lf 1130494775062216712) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 7674638242969750470664) (lf 1876131) (lf 1876131)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 83567380201488) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 7896125281440327368728) (lf 2617548809) (lf 2617548809)) (node (lf 114362699776136) (lf 1098963531162615828) (lf 114362699776136) (lf 114362699776136)) (node (lf 1080994217999302828) (lf 9445525680646158417940) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 10940039198) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 116558836432926) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1130511270421233712) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675403390463279188) (lf 9445777891021384646692) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 99516339658901) (lf 14228676692) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282290327) (lf 8265042170506912530496) (lf 12282290327) (lf 12282290327)) (node (lf 6510321749) (lf 1130538761970434152) (lf 6510321749) (lf 6510321749)) (lf 3285391)) (node (node (lf 1946329101) (lf 1080959575597105168) (lf 1946329101) (lf 1946329101)) (node (lf 12819226783) (lf 1130537656016338952) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1071931485487415304) (lf 7315693605) (lf 7315693605)) (lf 3227975))) (node (node (node (lf 4764852231) (lf 123156241842192) (lf 4764852231) (lf 4764852231)) (node (lf 8633859947400709554314) (lf 8855148809891132719132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1062934734277804054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 70926084202605) (lf 9076545764274534137878) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671480967) (lf 11544059948) (lf 10671480967) (lf 10671480967)) (node (lf 62125695672337) (lf 8855301941074556616748) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269653250196) (lf 1130538758212337712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 882802288686039088) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327059) (lf 702645106632753168) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 116561655005256) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 6493884492663606050824) (lf 17114603743) (lf 17114603743)) (lf 3244303)) (node (node (lf 999903581552459918) (lf 1008916274136809488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 85221546967052) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 6051171644292049518604) (lf 7986815079) (lf 7986815079)) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3375473) (lf 155659) (lf 155659)) (node (lf 6510092313) (lf 85772107743256) (lf 6510092313) (lf 6510092313)) (node (lf 12027736542807803314182) (lf 1130511268139532302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 6051207674188580175886) (lf 15638257865) (lf 15638257865))) (node (node (lf 900803497552822404) (lf 1143997876692082712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 7822320292945868685340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122059750981774) (lf 1071946881670430756) (lf 122059750981774) (lf 122059750981774)) (node (lf 132507192107241) (lf 9076545771971115532324) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3288473609) (lf 12215148598) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 8855337970971087274030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510256153) (lf 138002668585030) (lf 6510256153) (lf 6510256153)) (node (lf 115457138711704186634616894) (lf 1107993268392083524) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7895918115861830975622) (lf 954848888546885648) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 139653010145376) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 7674584199774221926408) (lf 843877) (lf 843877)) (lf 3391789))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 7896026202248525037592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7047028805) (lf 1130500273425743892) (lf 7047028805) (lf 7047028805)) (node (lf 110016382146554406048989228) (lf 6493992585651732906004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 13087506460) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155303) (lf 7084369466302363254814) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206729) (lf 1130531060959739942) (lf 15101206729) (lf 15101206729)) (node (lf 141303419117745) (lf 1044925280483328036) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 46731190542357) (lf 1080973869248479267) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 123157382692916) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810587) (lf 1130533262801600592) (lf 1810587) (lf 1810587)) (node (lf 141304358772929) (lf 9076897092324469669996) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10268893333) (lf 783720896249823248) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 1130511267736879112) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 9002803816279254106120) (lf 1892515) (lf 1892515)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 89620801110032) (lf 11074117765) (lf 11074117765)) (node (lf 7046750217) (lf 116558433779736) (lf 7046750217) (lf 7046750217)) (node (lf 1044949476249731208) (lf 738675561106538518) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13503584176538450182190) (lf 9076861015148939018260) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 918828892453707914) (lf 783720904101576748) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 62125695688749) (lf 123155906297886) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 1130517867491098672) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443416757) (lf 8560081975002093977638) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670533) (lf 14362894422) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 8855392024062220468288) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1130537662727225452) (lf 15101305045) (lf 15101305045)) (lf 3482023)) (node (node (lf 846763051944411276) (lf 864791188308672528) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 1153059502443986952) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 8560226073697495678984) (lf 15906709733) (lf 15906709733)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 1597456) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416781) (lf 7527046286976412385308) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301381) (lf 1107970730551590934) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856913489) (lf 9445525681745670045718) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 864786796906020910) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446929) (lf 7822338316140471222316) (lf 62126769446929) (lf 62126769446929)) (node (lf 7986667543) (lf 138001863196740) (lf 7986667543) (lf 7986667543)) (node (lf 2023669) (lf 936845484885590064) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 819738698689216528) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558540946620442) (lf 9372026963314640552008) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14967038111) (lf 7674485120582419595272) (lf 14967038111) (lf 14967038111)) (lf 3195157)) (node (node (lf 4362330141) (lf 954875276826345488) (lf 4362330141) (lf 4362330141)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 6051207673089068548108) (lf 7449927751) (lf 7449927751)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 8264852997332330070040) (lf 352291) (lf 352291)) (node (lf 44535120453701) (lf 1130531059349127182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992019110461640) (lf 738668408912248846) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109961364447364) (lf 783715955829489692) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709974640019669132) (lf 112160655638556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1153011674963247140) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 7674638258362913259556) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 82209907429028706310520840) (lf 918841539252813888) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12148170917) (lf 8855392014166615818286) (lf 12148170917) (lf 12148170917)) (node (lf 1549285556453179416) (lf 138004547862598) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099733975230) (lf 1044949469739221062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 7896026205551422750854) (lf 10469212176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074925) (lf 1130480481410842632) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 9445471630853560107016) (lf 876647) (lf 876647)) (lf 3440943))) (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 8855301930079440338968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416009) (lf 137998641971220) (lf 5436416009) (lf 5436416009)) (node (lf 132507057823949) (lf 8560027921910960783380) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 80999653353768227677749252) (lf 864777994370547742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403519221903) (lf 8265006123018195828766) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 1130534359494672422) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464106941382832) (lf 8560226089090658467876) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 83418980840614172431630340) (lf 1144024264971190339) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512780695877238806) (lf 9371846809433940754486) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826971) (lf 1153059507275825232) (lf 1826971) (lf 1826971)) (lf 141303419248833)) (node (node (lf 1269787) (lf 918828887084204048) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 1130517864806744072) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 7674728314962298044424) (lf 1990819) (lf 1990819)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 94562496643088) (lf 13221798021) (lf 13221798021)) (node (lf 7046832137) (lf 131951596797976) (lf 7046832137) (lf 7046832137)) (node (lf 1679437) (lf 1130500273559961622) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 738672806958759958) (lf 16175194287) (lf 16175194287))) (node (node (lf 81604190059559036492267526) (lf 918841537910636588) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622097) (lf 7527055302971760164908) (lf 35737416622097) (lf 35737416622097)) (node (lf 134705007206597) (lf 1062946279485440048) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390102) (lf 936839987327451174) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957885309074) (lf 15033172035) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953510041) (lf 123158187999296) (lf 12953510041) (lf 12953510041)) (node (lf 14832803997) (lf 1130537662861443182) (lf 14832803997) (lf 14832803997)) (lf 3227913)) (node (node (lf 8117414155484147122316) (lf 954868679756480528) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559295) (lf 698140415009931276) (lf 17248559295) (lf 17248559295)) (node (lf 15906676933) (lf 8781695088973470040072) (lf 15906676933) (lf 15906676933)) (lf 3211601))) (node (node (node (lf 11208351879) (lf 783715955561054232) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292645) (lf 7527082315773431414812) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 747687708499165220) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084186217) (lf 1153003976569438230) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1140973577) (lf 1080959579020197934) (lf 1140973577) (lf 1140973577)) (node (lf 132504104607919) (lf 7896161321232462676012) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060220809366) (lf 1130531062973005892) (lf 122060220809366) (lf 122060220809366)) (node (lf 17248985321) (lf 1098975073886847024) (lf 17248985321) (lf 17248985321))) (node (node (lf 100615985504407) (lf 1008889885857349648) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 131955086458956) (lf 1548443) (lf 1548443)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (lf 3277079)) (node (node (lf 6509813785) (lf 1008923970718318608) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115941660810297348) (lf 1071941932861472780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 6493992581253686394892) (lf 6912794663) (lf 6912794663)) (lf 3178857)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 94568200896536) (lf 1400995) (lf 1400995)) (node (lf 5436416071) (lf 1130534357884059662) (lf 5436416071) (lf 5436416071)) (node (lf 15906726091) (lf 9445471634152094990350) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 878307490923020316) (lf 5033271307) (lf 5033271307)) (node (lf 61026184060967) (lf 117658213859356) (lf 61026184060967) (lf 61026184060967)) (node (lf 62127843418129) (lf 1130500274633703462) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 9076590807967389319204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 12885450816) (lf 12013707411) (lf 12013707411)) (node (lf 12685058197) (lf 139649654702126) (lf 12685058197) (lf 12685058197)) (node (lf 761931) (lf 138005084799046) (lf 761931) (lf 761931)) (node (lf 70927023743073) (lf 1071984262045827142) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1677910025) (lf 864777994168942608) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 698140414741495816) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 9002758780282980319240) (lf 1892581) (lf 1892581)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8265042148516679974936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 1062934734143586324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994218402152620) (lf 9445471637450629873684) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049483) (lf 963857187447529502) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 7896107270340352737310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 16577880243) (lf 9076734923155465437220) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 963886874261880867) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 117659958689846) (lf 16577388723) (lf 16577388723)) (node (lf 2056395) (lf 1130534363923857512) (lf 2056395) (lf 2056395)) (lf 3195139)) (node (node (lf 1302683) (lf 11543085072) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 1130533257969762312) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 9445615746041636225032) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 107215269134352) (lf 2617319431) (lf 2617319431)) (node (lf 11611234443) (lf 7084261378811794538524) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 137998776188950) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 9002749780780306956310) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879698046982) (lf 1008900885470511148) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3288702993) (lf 7896017206044386557996) (lf 3288702993) (lf 3288702993)) (node (lf 990909030104334484) (lf 1130534360165761072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783959) (lf 9445777892120896274470) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 1581237) (lf 112163608428616) (lf 1581237) (lf 1581237)) (node (lf 6376054815) (lf 1108019659154571380) (lf 6376054815) (lf 6376054815)) (lf 3244301)) (node (node (lf 105014031999119) (lf 1144019866924613648) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151792) (lf 792718755963994124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369543845) (lf 9003074032256896827400) (lf 15369543845) (lf 15369543845)) (lf 3178841))) (node (node (node (lf 1677860873) (lf 954852741401444376) (lf 1677860873) (lf 1677860873)) (node (lf 103915728511141) (lf 7379562406379015110684) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 1130500274499485732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 70926084186161) (lf 9076861016248450646038) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 5435957263) (lf 963869287243235380) (lf 5435957263) (lf 5435957263)) (node (lf 1080969475564880044) (lf 139649520484396) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553951382) (lf 1130534361507938372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134952) (lf 9445777897618454413360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 100615985488019) (lf 711654505045000208) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 131955623329876) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 6124994647185017716744) (lf 141302345490641) (lf 141302345490641)) (lf 3522845)) (node (node (lf 1946361873) (lf 15033171984) (lf 1946361873) (lf 1946361873)) (node (lf 125907840311429) (lf 1153006726154289164) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 6494001588452941152268) (lf 16577847527) (lf 16577847527)) (lf 3178861))))) (node (node (node (node (node (lf 90117) (lf 3162479) (lf 90117) (lf 90117)) (node (lf 6510092317) (lf 7379400274593406222360) (lf 6510092317) (lf 6510092317)) (node (lf 8412670172895966150788) (lf 747682759824424974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 9076861010750892507148) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415695) (lf 1044925283906158628) (lf 14027415695) (lf 14027415695)) (node (lf 70926083956785) (lf 8560036937906308562980) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 3288473613) (lf 963870386754863158) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 8855301942174068244526) (lf 12282405043) (lf 12282405043)) (node (lf 6510272537) (lf 1153029267149291588) (lf 6510272537) (lf 6510272537)) (node (lf 2089087) (lf 936856480001867844) (lf 2089087) (lf 2089087))) (node (node (lf 118209782210711) (lf 864776894657298448) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 131955757547606) (lf 1400987) (lf 1400987)) (node (lf 1153045214564942032) (lf 6125057697579801018376) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3309943) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 95667712540696) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436416069) (lf 747682760227078164) (lf 5436416069) (lf 5436416069)) (node (lf 62129722712141) (lf 9445804900524521013262) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 1080971123422527516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 94568603549726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 936839992360697894) (lf 14027432137) (lf 14027432137)) (node (lf 141303419314385) (lf 9076680879959936892964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7896161325630509187124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 1044949473161969744) (lf 1810643) (lf 1810643)) (node (lf 17249067249) (lf 9076861048134287851600) (lf 17249067249) (lf 17249067249))) (node (node (lf 1677893641) (lf 1080950779503951888) (lf 1677893641) (lf 1677893641)) (node (lf 1564735) (lf 792718755695558664) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8560081958509419560968) (lf 1925351) (lf 1925351)) (lf 3473723))) (node (node (node (lf 11074084997) (lf 89620666875920) (lf 11074084997) (lf 11074084997)) (node (lf 7046750245) (lf 8265060162915189489688) (lf 7046750245) (lf 7046750245)) (node (lf 1044949476249731208) (lf 1130537656821645332) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 8781532965983954173972) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 10603749406) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3288719405) (lf 8265105202209998159902) (lf 3288719405) (lf 3288719405)) (node (lf 7852433477) (lf 96767425691696) (lf 7852433477) (lf 7852433477)) (node (lf 13724904574675183108148) (lf 9003074047650059616292) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525703317) (lf 1008923975214694486) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577388711) (lf 109964048269376) (lf 16577388711) (lf 16577388711)) (node (lf 6241820749) (lf 1153059508886437992) (lf 6241820749) (lf 6241820749)) (lf 3318163)) (node (node (lf 33537050976269) (lf 11677319184) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325167) (lf 1107970729612066824) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1098953083654291464) (lf 7852564549) (lf 7852564549)) (lf 3260743))) (node (node (node (lf 2617434119) (lf 123158389325840) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 86871887822876) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1071941933532561430) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856946257) (lf 792716002487304214) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222791) (lf 11543273516) (lf 11745222791) (lf 11745222791)) (node (lf 4362477585) (lf 105564659515436) (lf 4362477585) (lf 4362477585)) (node (lf 1761367) (lf 1153018272033013808) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 8707746005082144538672) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447049751) (lf 711652306021711888) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 8265105225299742343240) (lf 499755) (lf 499755)) (node (lf 15101321375) (lf 7674476113383164837896) (lf 15101321375) (lf 15101321375)) (lf 3260687)) (node (node (lf 8191210140077751713934) (lf 1080973869248479248) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 137998105100300) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 7674512144379207122956) (lf 7047274567) (lf 7047274567)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6510092305) (lf 6346391613663047041048) (lf 6510092305) (lf 6510092305)) (node (lf 98531217821732469624815622) (lf 137998239318030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 6125057700878335901710) (lf 16175145189) (lf 16175145189))) (node (node (lf 109960357789828) (lf 734173611149213724) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709976289488486564) (lf 7896107269240841109532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130855844003982) (lf 1098968479434702884) (lf 130855844003982) (lf 130855844003982)) (node (lf 141303419363565) (lf 9445480653445977653284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 109962840309806) (lf 1482805) (lf 1482805)) (node (lf 5704851481) (lf 127553751547974) (lf 5704851481) (lf 5704851481)) (node (lf 115457138711704186097745982) (lf 1153029265336877124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7896026205551489900690) (lf 963856087935844368) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575925) (lf 139654083887216) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (lf 3457325))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 100065759117336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4899512329) (lf 882790749048438804) (lf 4899512329) (lf 4899512329)) (node (lf 132507057873101) (lf 7231862348601457147924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42333143965709) (lf 1144000075715338268) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 100066161770526) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948553) (lf 1062940781927301158) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 1062939679261245476) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 46732801155093) (lf 13423108168) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579116744491030) (lf 131953475846196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827027) (lf 1130534362313244752) (lf 1827027) (lf 1827027)) (node (lf 17248952545) (lf 9445840980998586548332) (lf 17248952545) (lf 17248952545))) (node (node (lf 10268893321) (lf 810742494416699408) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 85221278531592) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 9076590792574226530312) (lf 1990891) (lf 1990891)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 86865915133968) (lf 13221601413) (lf 13221601413)) (node (lf 3288637449) (lf 117657945423896) (lf 3288637449) (lf 3288637449)) (node (lf 1679563) (lf 747682760361295894) (lf 1679563) (lf 1679563)) (node (lf 16175194347) (lf 6125057705276382412822) (lf 16175194347) (lf 16175194347))) (node (node (lf 918828892453707908) (lf 878297596391964716) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4362477615) (lf 131951999451166) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 1044931880975925296) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 9002803832771928522790) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136348821) (lf 1144031961552699427) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1108015261108060268) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 12214255632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8657575985) (lf 698136016963354636) (lf 8657575985) (lf 8657575985)) (node (lf 15638241477) (lf 8707800026287440527368) (lf 15638241477) (lf 15638241477)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 7895981168451274506268) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 1130538756467507222) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913457) (lf 9445615753738217619478) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973581) (lf 864786790463569966) (lf 1140973581) (lf 1140973581)) (node (lf 91882494649641645491191824) (lf 7896125292435443646508) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65426780905495) (lf 936856485035114564) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001705) (lf 1044931877553094704) (lf 17249001705) (lf 17249001705))) (node (node (lf 87421443301523) (lf 864774695634010128) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 116561923440716) (lf 1564861) (lf 1564861)) (node (lf 2089183) (lf 5534689829625983565832) (lf 2089183) (lf 2089183)) (lf 3277077)) (node (node (lf 6509813789) (lf 963882476215304208) (lf 6509813789) (lf 6509813789)) (node (lf 46734412161093) (lf 1130531059214909452) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 6493929530858903093260) (lf 7449927719) (lf 7449927719)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 8855148807692109463576) (lf 417827) (lf 417827)) (node (lf 4899528773) (lf 1062934733740933134) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7674584203072756809742) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 819744752848519196) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488437388) (lf 7896161312436369653788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418185) (lf 1153059504323035172) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 8560081973902582349860) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 9371900848231422787630) (lf 12148170901) (lf 12148170901)) (node (lf 1549291054145536024) (lf 130852286480454) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 9445881521099197104318) (lf 1062963868517138502) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1253401) (lf 1144000075715018768) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 698136016694919176) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 6494001586253917896712) (lf 942183) (lf 942183)) (lf 3457327))) (node (node (node (lf 1409392645) (lf 3408255) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874249) (lf 1130517865612050452) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 8707601874500905631764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000833945388945089052676) (lf 878307491057238046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 8855301933377975222302) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 1098969578946330662) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818463007429755056) (lf 8707800041680603316260) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 83418980840616371656237060) (lf 1008918479804039244) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11437512784544503480342) (lf 112162400469046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1728715) (lf 1062977065811017832) (lf 1728715) (lf 1728715)) (lf 1157564758318907584)) (node (node (lf 237595) (lf 954857684640038928) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 1044920334828765192) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205))) (node (node (node (lf 1105927) (lf 95668450738192) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 882790749182656534) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 7674584207470803320854) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961376916589078724614) (lf 963864884028997667) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 62126769446959) (lf 8855220876281263800364) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510330671253) (lf 1062946277337956400) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798700558169410289718) (lf 1044926379994955814) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7822230218758660702340) (lf 15033983072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1581239) (lf 131954281152576) (lf 1581239) (lf 1581239)) (node (lf 14832738461) (lf 1108016360619688046) (lf 14832738461) (lf 14832738461)) (lf 3260681)) (node (node (lf 1302559) (lf 1008911876090232848) (lf 1302559) (lf 1302559)) (node (lf 12953559217) (lf 738675560435449868) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 9076842994153359736840) (lf 15906676901) (lf 15906676901)) (lf 3244369))) (node (node (node (lf 11208417415) (lf 864780748853870616) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 98966515908636) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1130494776941264932) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722695761) (lf 9445669796933746163734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 11678277678) (lf 26939175854089) (lf 26939175854089)) (node (lf 132504104607917) (lf 8855392013067104190508) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951382) (lf 1062957274601717828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105589) (lf 1107982273275805744) (lf 2105589) (lf 2105589))) (node (node (lf 118208171548823) (lf 1080947480969019408) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056381) (lf 139651667968076) (lf 2056381) (lf 2056381)) (node (lf 8657838161) (lf 666607516339306504) (lf 8657838161) (lf 8657838161)) (lf 3326231)) (node (node (lf 4362330129) (lf 1080981565829988368) (lf 4362330129) (lf 4362330129)) (node (lf 97926681115943859833552900) (lf 1130534357749841932) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 738667309400621068) (lf 16040927463) (lf 16040927463)) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3162487) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 1098963530759962638) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 9445480641351349747726) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 954852741669879836) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060943) (lf 8855446047466539712540) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192721) (lf 882796796832153638) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057856689) (lf 9445525689442251440164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 13087801408) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 105565196386356) (lf 12148056213) (lf 12148056213)) (node (lf 778315) (lf 138005219033158) (lf 778315) (lf 778315)) (node (lf 70927023743041) (lf 1108013059601662022) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 204823) (lf 918821190502694928) (lf 204823) (lf 204823)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 9445480638052814864392) (lf 1925349) (lf 1925349)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3211649) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 8855337958876459368472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1130533258775068692) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855504637150434525356) (lf 6494001592850987663380) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093899) (lf 963859941058854942) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 109961766567966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 1153012774474874918) (lf 16309215443) (lf 16309215443)) (node (lf 16309182643) (lf 9445669804630327558180) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 963886881576763476) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292327) (lf 9371909859828724056118) (lf 12819292327) (lf 12819292327)) (node (lf 1663131) (lf 1099005862830047336) (lf 1663131) (lf 1663131)) (lf 3219847)) (node (node (lf 1269907) (lf 864786790262095888) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 1071941932593037320) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 936823494653034504) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 4764803079) (lf 109964249595920) (lf 4764803079) (lf 4764803079)) (node (lf 15772000427) (lf 7822131141761518780444) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 1130517865746268182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372026984762366017710) (lf 9076536757075279380502) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911371) (lf 1008913530458210348) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703085) (lf 98967589650476) (lf 7583703085) (lf 7583703085)) (node (lf 1098999269653364884) (lf 1098975076504469552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783927) (lf 9076861025044543668262) (lf 17114783927) (lf 17114783927))) (node (node (lf 30238650343447) (lf 17046986878) (lf 30238650343447) (lf 30238650343447)) (node (lf 1482905) (lf 9371864833728054919240) (lf 1482905) (lf 1482905)) (node (lf 8523603999) (lf 1153059509691744372) (lf 8523603999) (lf 8523603999)) (lf 3326221)) (node (node (lf 855771350710796430) (lf 918844280247222288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 1130500272888872972) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 9076861008551869251592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211609))) (node (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 7527136358968959959068) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 882795697320525860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722499121) (lf 6494001601647080685604) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398543) (lf 1008905283517022260) (lf 44533509398543) (lf 44533509398543)) (node (lf 131954281685166) (lf 98967723868206) (lf 131954281685166) (lf 131954281685166)) (node (lf 6510272597) (lf 1098986071620747332) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 9076861030542101807152) (lf 1040507) (lf 1040507))) (node (node (lf 118208171532435) (lf 774704900767711248) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056383) (lf 139652204838996) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 6493929528659879837704) (lf 141302345474257) (lf 141302345474257)) (lf 3178789)) (node (node (lf 4362313753) (lf 16107044880) (lf 4362313753) (lf 4362313753)) (node (lf 8412670172896167502018) (lf 1153059502712422412) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 7674638245168773726220) (lf 16040911015) (lf 16040911015)) (lf 3195245))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 4362280977) (lf 7895909108658213191704) (lf 4362280977) (lf 4362280977)) (node (lf 12027736550504451858498) (lf 792718756098211854) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145191) (lf 6051198666989325418510) (lf 16175145191) (lf 16175145191))) (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 9371810766343270563868) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730767) (lf 1130531060825522212) (lf 16040730767) (lf 16040730767)) (node (lf 111225898279995991998988336) (lf 8707610890496253411364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5435957261) (lf 963877534855512118) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 105564793733166) (lf 12148170899) (lf 12148170899)) (node (lf 5839069209) (lf 1153059506470518852) (lf 5839069209) (lf 5839069209)) (node (lf 70927023792239) (lf 1044942872669372484) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 118209782145159) (lf 900805692213133328) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056363) (lf 139652339056726) (lf 2056363) (lf 2056363)) (node (lf 140752589668560) (lf 6493992579054663139336) (lf 140752589668560) (lf 140752589668560)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3342711) (lf 1335443) (lf 1335443)) (node (lf 810742502000967812) (lf 7379508360984463310872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 1130494775867523092) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662989) (lf 6051207677487115059220) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1155085) (lf 10940022812) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 95668115193886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206733) (lf 1130517866820010022) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314353) (lf 9445615761434799013924) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 46731190509587) (lf 963880282359513160) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 1810635) (lf 1130531063778312272) (lf 1810635) (lf 1810635)) (node (lf 17249067233) (lf 9076861061328427384936) (lf 17249067233) (lf 17249067233))) (node (node (lf 204809) (lf 10603446288) (lf 204809) (lf 204809)) (node (lf 4362592311) (lf 1130500272620437512) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 8707655911099364409352) (lf 1990887) (lf 1990887)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 107212852920336) (lf 13221568645) (lf 13221568645)) (node (lf 3288653833) (lf 112160387203096) (lf 3288653833) (lf 3288653833)) (node (lf 127556839309448) (lf 1107970730417373204) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826572574767) (lf 1044916484390305812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095354028164) (lf 13087522846) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704818709) (lf 138000521019440) (lf 5704818709) (lf 5704818709)) (node (lf 16443662549) (lf 9076861023945032040484) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516071190661) (lf 14362632278) (lf 99516071190661) (lf 99516071190661)) (node (lf 16577388695) (lf 9371846814931498893376) (lf 16577388695) (lf 16577388695)) (node (lf 6241820701) (lf 1130534364192292972) (lf 6241820701) (lf 6241820701)) (lf 3326211)) (node (node (lf 85837127663780156267462668) (lf 918833285130780688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 1130538755527983112) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1107960283043250184) (lf 7852564517) (lf 7852564517)) (lf 3293511))) (node (node (node (lf 4764917767) (lf 1335312) (lf 4764917767) (lf 4764917767)) (node (lf 26941055082509) (lf 9371657643955939688476) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082885) (lf 1098963531296833558) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946225) (lf 9002803823975835500566) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11745353871) (lf 13087637548) (lf 11745353871) (lf 11745353871)) (node (lf 7583834161) (lf 7527172396562072010796) (lf 7583834161) (lf 7583834161)) (node (lf 7986667591) (lf 1153059505128341552) (lf 7986667591) (lf 7986667591)) (node (lf 17249001717) (lf 9002893910262034235440) (lf 17249001717) (lf 17249001717))) (node (node (lf 84022336846697872777953286) (lf 774702701744422928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 6051171642093026263048) (lf 1827031) (lf 1827031)) (lf 3522833)) (node (node (lf 2080612377) (lf 13422362640) (lf 2080612377) (lf 2080612377)) (node (lf 1663171) (lf 936833944040112140) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8707529812508821061644) (lf 7047274535) (lf 7047274535)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7084261376612771282968) (lf 303139) (lf 303139)) (node (lf 12027736550504384708614) (lf 1130517865209397262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241481) (lf 6493992582353198022670) (lf 15638241481) (lf 15638241481))) (node (node (lf 900803497552822404) (lf 878288799225069596) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8707655931444491223180) (lf 109961632350236) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783577230) (lf 1107975678689460260) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192107217) (lf 7231916400593078714404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44533509398537) (lf 900825483422752832) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 9371846805035894243374) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510157849) (lf 138004279394374) (lf 6510157849) (lf 6510157849)) (node (lf 115457101795695841518534718) (lf 8560226106682844512324) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026202252887867526) (lf 1008892084880637968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575917) (lf 10402881606) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 8707601867903835865096) (lf 942181) (lf 942181)) (lf 3522861))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130511268542185492) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873069) (lf 738671707447132180) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217707533) (lf 783715955963707422) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 9371765731446508404766) (lf 131403519221927) (lf 131403519221927)) (node (lf 16175079633) (lf 1130533259983028262) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 1071946878650204196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 139650057355316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827019) (lf 1130537660848177232) (lf 1827019) (lf 1827019)) (lf 17248952513)) (node (node (lf 10268876937) (lf 864785690750451728) (lf 10268876937) (lf 10268876937)) (node (lf 4228309039) (lf 137997836664840) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 9445525674049088651272) (lf 1925315) (lf 1925315)) (lf 3522881))) (node (node (node (lf 11074183301) (lf 107212987154448) (lf 11074183301) (lf 11074183301)) (node (lf 7046832165) (lf 8855446045267516456984) (lf 7046832165) (lf 7046832165)) (node (lf 1925323) (lf 1130494776001740822) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 6493992586751244533782) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 3288719377) (lf 139648580960286) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 1130531061630828592) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 9445525690541763067942) (lf 2023543) (lf 2023543))) (node (node (lf 6641530511650192507012) (lf 1144031966183538774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405017) (lf 117660629778496) (lf 12282405017) (lf 12282405017)) (node (lf 15101304989) (lf 1130538762238869612) (lf 15101304989) (lf 15101304989)) (lf 3178761)) (node (node (lf 990895282651873428) (lf 900825483422728208) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601584) (lf 1130481581190922252) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638241445) (lf 9445669789237164769288) (lf 15638241445) (lf 15638241445)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 702645109250031640) (lf 11208302727) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 94568469331996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 1153006726825377814) (lf 114912724033677) (lf 114912724033677)) (node (lf 70926084202545) (lf 1044917583901933590) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 26939175854093) (lf 954870335063883822) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783085) (lf 8855355984270085161004) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038389123694614) (lf 1130517868833275972) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105591) (lf 1062946276331012144) (lf 2105591) (lf 2105591))) (node (node (lf 118207768879251) (lf 900803493189845008) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 8265105227498765598796) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 6051198663690790535176) (lf 1826975) (lf 1826975)) (lf 3326229)) (node (node (lf 2080579601) (lf 13690830864) (lf 2080579601) (lf 2080579601)) (node (lf 97926090784102505085681668) (lf 1062934733606715404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798663) (lf 675616914617319436) (lf 7986798663) (lf 7986798663)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 86871619387416) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 1130533258372415502) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 8560027918612425900046) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 864780749122306076) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 44535388905489) (lf 792724797103849499) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507191877809) (lf 8707655926492527198244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 1080969471201927232) (lf 1543675923) (lf 1543675923)) (node (lf 16443154611) (lf 117659421818926) (lf 16443154611) (lf 16443154611)) (node (lf 1549291054011318296) (lf 138004682096710) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9408965512754617893054) (lf 1153035862406725702) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 810734797835190288) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 698139315229851656) (lf 4094009373) (lf 4094009373)) (node (lf 843811) (lf 8560036922513145774088) (lf 843811) (lf 843811)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3441023) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 7822320290746845429784) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047028745) (lf 1044920335634071572) (lf 7047028745) (lf 7047028745)) (node (lf 132507057627309) (lf 9002749779680795328532) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81000834017446539126980612) (lf 900806791725080606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 105563719991326) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069898653896) (lf 1130537658029604902) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7986913395) (lf 8781587017975575740452) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657363) (lf 1080976073842098252) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282388647) (lf 7896161326730020814902) (lf 12282388647) (lf 12282388647)) (node (lf 2056403) (lf 1130533264412213352) (lf 2056403) (lf 2056403)) (lf 3162371)) (node (node (lf 253979) (lf 963864884028997648) (lf 253979) (lf 253979)) (node (lf 12953575599) (lf 1130531058946473992) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (lf 3227973))) (node (node (node (lf 1006706695) (lf 98966985670672) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 6641539521041959993372) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 1130511268676403222) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 8560027923010472411158) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 963864889196724268) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 7527082324569524437036) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 1130533260654116912) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213249465437307715638) (lf 1062940778772873254) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 7822230220957683957892) (lf 1144037461594194016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499289) (lf 139650862661696) (lf 1499289) (lf 1499289)) (node (lf 8523620447) (lf 1130538762373087342) (lf 8523620447) (lf 8523620447)) (lf 3326217)) (node (node (lf 2080563215) (lf 1080969471201902608) (lf 2080563215) (lf 2080563215)) (node (lf 17248559293) (lf 747682759690207244) (lf 17248559293) (lf 17248559293)) (node (lf 16443547845) (lf 9445777875628221857800) (lf 16443547845) (lf 16443547845)) (lf 3342673))) (node (node (node (lf 747680011046158471) (lf 864774695835664408) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 95119232770189) (lf 7822239228152575868956) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 792723697592205339) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695729) (lf 9076843001849941131286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 11677491246) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995961004) (lf 117659287601196) (lf 105564995961004) (lf 105564995961004)) (node (lf 135254360342678) (lf 1130533261996294212) (lf 135254360342678) (lf 135254360342678)) (node (lf 2007273) (lf 1153018270220599344) (lf 2007273) (lf 2007273))) (node (node (lf 118207768879239) (lf 10200743952) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 8855401042256591503444) (lf 1564851) (lf 1564851)) (node (lf 794705) (lf 8559955857719852957704) (lf 794705) (lf 794705)) (lf 3375389)) (node (node (lf 6509813777) (lf 14362001424) (lf 6509813777) (lf 6509813777)) (node (lf 112713432342661) (lf 1098963530625744908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 7674584201973245181964) (lf 16577798375) (lf 16577798375)) (lf 3228009)))) (node (node (node (node (lf 1597575) (lf 3211639) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7379481339386699038744) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 698140415546802196) (lf 7047028807) (lf 7047028807)) (node (lf 16040943787) (lf 8707655914397899292686) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 963856087935901724) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 123155772080156) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632368042000) (lf 1130511269750145062) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419347153) (lf 882795691616272420) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013723795) (lf 1144019866924638272) (lf 12013723795) (lf 12013723795)) (node (lf 16443154597) (lf 7527172400960118521908) (lf 16443154597) (lf 16443154597)) (node (lf 778267) (lf 140746078863387) (lf 778267) (lf 778267)) (node (lf 70927023611969) (lf 1153049056546455622) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1677910025) (lf 954849988058529808) (lf 1677910025) (lf 1677910025)) (node (lf 12685058221) (lf 1130493675550572552) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 7231916385199915925512) (lf 1990885) (lf 1990885)) (lf 3473719))) (node (node (node (lf 4630814725) (lf 83565232717840) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 109961363914776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 1071941933398343700) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080994218401956012) (lf 8560081965106489327636) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 95118293049477) (lf 963877533244899358) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651726) (lf 112160789856286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1153059504457252902) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 9003056033251550101540) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525670547) (lf 14228414548) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819292311) (lf 123157516910646) (lf 12819292311) (lf 12819292311)) (node (lf 9224371956932425629850) (lf 1130537662458789992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227907)) (node (node (lf 1269899) (lf 900815587817930768) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 1130534357481406472) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 1044909887320539144) (lf 7047258149) (lf 7047258149)) (lf 3162439))) (node (node (node (lf 1543626759) (lf 112163272884240) (lf 1543626759) (lf 1543626759)) (node (lf 11745452171) (lf 7895918118056491204636) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 1044920335768289302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 9445471638550141501462) (lf 1974385) (lf 1974385))) (node (node (lf 10671480971) (lf 1080958479508570156) (lf 10671480971) (lf 10671480971)) (node (lf 35737416605713) (lf 100067101294636) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098995421161226388) (lf 1130537658700693552) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781975) (lf 9445804913718660546598) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830836387863) (lf 17046683715) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581209) (lf 7896161336625625464904) (lf 1581209) (lf 1581209)) (node (lf 15101321431) (lf 1153059509825962102) (lf 15101321431) (lf 15101321431)) (lf 3162383)) (node (node (lf 999886538786652302) (lf 954873077803057168) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 882790748511567884) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 9445795890026731372552) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 4899086345) (lf 1008895936929988632) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577765) (lf 7822284264148849655836) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 90170355925028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 70926084153425) (lf 7231871364596804927524) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1140957193) (lf 12080930868) (lf 1140957193) (lf 1140957193)) (node (lf 131954281685164) (lf 7896026214343152943150) (lf 131954281685164) (lf 131954281685164)) (node (lf 5839167561) (lf 1130537660042870852) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 9445804919216218685488) (lf 2089211) (lf 2089211))) (node (node (lf 118209782145171) (lf 783712100156669968) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466539) (lf 8855446079352376918102) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942032) (lf 675614715594063880) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227941)) (node (node (lf 6509797401) (lf 17046683664) (lf 6509797401) (lf 6509797401)) (node (lf 7822338331541218279556) (lf 698139315632504846) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 8560081960708442816524) (lf 16577781927) (lf 16577781927)) (lf 3244397))))) (node (node (node (node (node (lf 548871) (lf 3285391) (lf 548871) (lf 548871)) (node (lf 6509764625) (lf 8264843990133075312664) (lf 6509764625) (lf 6509764625)) (node (lf 12027664485213765386246) (lf 882790748645785614) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 132506789404873) (lf 666610814874189838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 83572078723204) (lf 13087473688) (lf 83572078723204) (lf 83572078723204)) (node (lf 130303739076749) (lf 7527172387765978988572) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577290) (lf 1062939682415673380) (lf 130856783577290) (lf 130856783577290)) (node (lf 111225898279995991730552880) (lf 9002758795676143108132) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44533509398541) (lf 1008906383028650038) (lf 44533509398541) (lf 44533509398541)) (node (lf 16308953267) (lf 7822320302841473335342) (lf 16308953267) (lf 16308953267)) (node (lf 6510256201) (lf 114354578571291) (lf 6510256201) (lf 6510256201)) (node (lf 115457138711704186634747966) (lf 1062957271447289924) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6715326495144419672198) (lf 918820090991050768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056347) (lf 131956428636256) (lf 2056347) (lf 2056347)) (node (lf 140752589652176) (lf 738665110377365512) (lf 140752589652176) (lf 140752589652176)) (lf 3375405))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682631049378) (lf 98966247473176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 792718756500865044) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 6125057704176870785044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888523) (lf 10469531676) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510375) (lf 98966650126366) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948557) (lf 1044926383417786406) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 936838887815823396) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 29139004497941) (lf 963880284506996808) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 117659824472116) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056413) (lf 1062963871671484496) (lf 2056413) (lf 2056413)) (node (lf 17249067201) (lf 9076870070726705397868) (lf 17249067201) (lf 17249067201))) (node (node (lf 84122774184073) (lf 1144001175226662928) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362592303) (lf 882790748243132424) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 8781442887394336833544) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 86863767650320) (lf 10000375941) (lf 10000375941)) (node (lf 7046832167) (lf 7896161310237346398232) (lf 7046832167) (lf 7046832167)) (node (lf 127557309112456) (lf 1153059503249293332) (lf 127557309112456) (lf 127557309112456)) (node (lf 13503521126143666995246) (lf 1107966880113016852) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891447050372) (lf 1144001175226966046) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365777) (lf 8855446048566051340318) (lf 26941189365777) (lf 26941189365777)) (node (lf 7852433429) (lf 936845489918836784) (lf 7852433429) (lf 7852433429)) (node (lf 16443547861) (lf 9445831934216913190948) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968418967) (lf 112163071557696) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 1099008061853302892) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 121506572181645) (lf 12080021520) (lf 121506572181645) (lf 121506572181645)) (node (lf 9371810785588483047582) (lf 1153006725885853704) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6778560549) (lf 1152996279988043784) (lf 6778560549) (lf 6778560549)) (lf 3342663))) (node (node (node (lf 4765048839) (lf 548880) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416805) (lf 7379472334386467536924) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 1130537656955863062) (lf 114912724082829) (lf 114912724082829)) (node (lf 70926084202601) (lf 9076590800270807924758) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 783713206178758790) (lf 819750800632234030) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583703057) (lf 109962706092076) (lf 7583703057) (lf 7583703057)) (node (lf 5839052823) (lf 107762541969476) (lf 5839052823) (lf 5839052823)) (node (lf 16577896681) (lf 9445615768031868780592) (lf 16577896681) (lf 16577896681))) (node (node (lf 84023517438318590189256710) (lf 783709901133381648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 516139) (lf 131954818023496) (lf 516139) (lf 516139)) (node (lf 17114587351) (lf 6124958618387998687240) (lf 17114587351) (lf 17114587351)) (lf 3178773)) (node (node (lf 2080612369) (lf 1144024264971190288) (lf 2080612369) (lf 2080612369)) (node (lf 1728707) (lf 1130517865075179532) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 8781316788803793485836) (lf 7986864231) (lf 7986864231)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7895918115857467949080) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1044920335231418382) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 7231862345302922264590) (lf 16175145161) (lf 16175145161))) (node (node (lf 109961364447366) (lf 774708756574732316) (lf 109961364447366) (lf 109961364447366)) (node (lf 8707709976289488486540) (lf 7822338307344378200092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783528078) (lf 1130538757407031332) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192074449) (lf 792723699068698660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219409) (lf 918839882200670272) (lf 5436219409) (lf 5436219409)) (node (lf 64324987297813) (lf 7896161322331974303790) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549291054145634376) (lf 129752774836294) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 9445881521099734106334) (lf 9076861041537218084932) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026205551489900678) (lf 1080949679992307728) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575901) (lf 698134917183275016) (lf 4362575901) (lf 4362575901)) (node (lf 827427) (lf 9002749773083725561864) (lf 827427) (lf 827427)) (lf 3359023))) (node (node (node (lf 2483101701) (lf 3359103) (lf 2483101701) (lf 2483101701)) (node (lf 3691372583) (lf 8265006119719660945432) (lf 3691372583) (lf 3691372583)) (node (lf 7047094345) (lf 85222083837972) (lf 7047094345) (lf 7047094345)) (node (lf 130307900154029) (lf 7674584206371291693076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 7822284265248361283614) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 1071947981182058534) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107209818288) (lf 1107975676206039076) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83418980732527781374738436) (lf 13423370312) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578646) (lf 105565330604086) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056415) (lf 1130538760359821392) (lf 2056415) (lf 2056415)) (lf 17248821441)) (node (node (lf 84122707067016) (lf 900814488306286608) (lf 84122707067016) (lf 84122707067016)) (node (lf 8523341879) (lf 936833943771676680) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 882780298453483528) (lf 1925283) (lf 1925283)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 94568939094032) (lf 13221666949) (lf 13221666949)) (node (lf 7046733833) (lf 123155503644696) (lf 7046733833) (lf 7046733833)) (node (lf 1663115) (lf 792718756635082774) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 7231862349700968775702) (lf 17114734831) (lf 17114734831))) (node (node (lf 25840603766799) (lf 918828892922937388) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703087) (lf 7084333445201925619756) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 1062946276330831899) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975031351) (lf 882796791127900198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822122132367603810436) (lf 15033720928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499317) (lf 8855446067257749012544) (lf 1499317) (lf 1499317)) (node (lf 14832804045) (lf 1099009161364930670) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 990895282651873420) (lf 918839882200645648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575601) (lf 698139315498287116) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413)) (lf 3178833))) (node (node (node (lf 10134610055) (lf 734173610880778264) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 7379508363183486566428) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 1153059503383511062) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856716849) (lf 1062931982679851030) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898509) (lf 1008901984982138926) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030849709) (lf 112161729380396) (lf 132503030849709) (lf 132503030849709)) (node (lf 135254830145746) (lf 1044942876092203076) (lf 135254830145746) (lf 135254830145746)) (node (lf 2023657) (lf 1071953475719970864) (lf 2023657) (lf 2023657))) (node (node (lf 87421443301511) (lf 963853888912556048) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 123158993305676) (lf 1548459) (lf 1548459)) (node (lf 17114587295) (lf 6124985639985762959368) (lf 17114587295) (lf 17114587295)) (lf 3162391)) (node (node (lf 4362330137) (lf 14227767312) (lf 4362330137) (lf 4362330137)) (node (lf 97926681079912863791333380) (lf 1130533258238197772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 6125057699778824273932) (lf 7986798631) (lf 7986798631)) (lf 3260771)))) (node (node (node (node (lf 1138823) (lf 3309941) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 7895981166252251250712) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 1071941932995690510) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 9076536752677232869390) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 864776894858919964) (lf 2885787659) (lf 2885787659)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 792724804284579878) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 9002803831672416895012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 12685058213) (lf 123156980039726) (lf 12685058213) (lf 12685058213)) (node (lf 778333) (lf 134150821412934) (lf 778333) (lf 778333)) (node (lf 2105473) (lf 1062977062656868422) (lf 2105473) (lf 2105473))) (node (node (lf 1677910037) (lf 819741997224149008) (lf 1677910037) (lf 1677910037)) (node (lf 12953559221) (lf 1130484879457419272) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 8781397851398063046664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419))) (node (node (node (lf 4630618117) (lf 3473791) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652258) (lf 7896107267041817853976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107132035269) (lf 1130531059751780372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080994218402152652) (lf 9076536755975767752724) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000834017453136398098436) (lf 918841536971112478) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 9371810767442782191646) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1107976778201088038) (lf 14430150867) (lf 14430150867)) (node (lf 16443662547) (lf 9002947946860493013028) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388631) (lf 8855401025763917086774) (lf 12282388631) (lf 12282388631)) (node (lf 1728667) (lf 1071984265065775208) (lf 1728667) (lf 1728667)) (lf 3187075)) (node (node (lf 1286299) (lf 1080958476085461008) (lf 1286299) (lf 1286299)) (node (lf 12953575583) (lf 1062934733338279944) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 9076680864566774104072) (lf 7315726437) (lf 7315726437)) (lf 3260741))) (node (node (node (lf 1543577607) (lf 105564055535632) (lf 1543577607) (lf 1543577607)) (node (lf 11745468587) (lf 6715326497336932417564) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 85222218055702) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 8707601875600417259542) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448981879765196806) (lf 963877534184423468) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362477613) (lf 7822230229749414133804) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269653364932) (lf 1071953478740197424) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 1107976775717666854) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822230220957885309060) (lf 16107462768) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953493657) (lf 8855355999663247949896) (lf 12953493657) (lf 12953493657)) (node (lf 8523604055) (lf 1153059509289091182) (lf 8523604055) (lf 8523604055)) (lf 3195149)) (node (node (lf 34636696838159) (lf 12885426192) (lf 34636696838159) (lf 34636696838159)) (node (lf 17248559281) (lf 1130494775330652172) (lf 17248559281) (lf 17248559281)) (node (lf 16443547813) (lf 8781713103371979554824) (lf 16443547813) (lf 16443547813)) (lf 3408215))) (node (node (node (lf 1122313) (lf 900803493190197272) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 100066027552796) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 792723704772952100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 70926084186193) (lf 9445777883324803252246) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3288473615) (lf 864790095440904244) (lf 3288473615) (lf 3288473615)) (node (lf 131953275027628) (lf 123156845821996) (lf 131953275027628) (lf 131953275027628)) (node (lf 135254830145686) (lf 1071964473856475204) (lf 135254830145686) (lf 135254830145686)) (node (lf 2105577) (lf 9003056039848619868208) (lf 2105577) (lf 2105577))) (node (node (lf 118209782161559) (lf 1143997876691730448) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 117661971955796) (lf 1564843) (lf 1564843)) (node (lf 1056865) (lf 8707529810309797806088) (lf 1056865) (lf 1056865)) (lf 3391773)) (node (node (lf 6510092319) (lf 1080987063388209168) (lf 6510092319) (lf 6510092319)) (node (lf 117111478853765) (lf 1107970729880502284) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 8560027917512914272268) (lf 15638257831) (lf 15638257831)) (lf 3309929)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 8264925054926368129048) (lf 3557138469) (lf 3557138469)) (node (lf 4899528713) (lf 1130485979774369812) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 9445525677347623534606) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 963877533110681628) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 139648446742556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226405969936) (lf 91269867552806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419347121) (lf 7674728330355460833316) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 918844280247222307) (lf 14161207443) (lf 14161207443)) (node (lf 16443154581) (lf 7822320306140008218676) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608356753915930) (lf 140747891277894) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 70926084087873) (lf 1108015258624950342) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1677893641) (lf 963857187447488528) (lf 1677893641) (lf 1677893641)) (node (lf 12685058205) (lf 747682759421771784) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 792708305905909768) (lf 1876163) (lf 1876163)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 89620398407696) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 9371846792941266337816) (lf 3288653861) (lf 3288653861)) (node (lf 127557309112516) (lf 1130534358286712852) (lf 127557309112516) (lf 127557309112516)) (node (lf 1067481769849749676) (lf 8707655917696434176020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093893) (lf 1008895937332641822) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 7896161313535881281566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1744981) (lf 882802294390292528) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 9076843009546522525732) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 14227767363) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577454263) (lf 131953610063926) (lf 16577454263) (lf 16577454263)) (node (lf 1810525) (lf 1108013062084804712) (lf 1810525) (lf 1810525)) (lf 3260675)) (node (node (lf 1286173) (lf 1008901980485435408) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1098963530357309448) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1062924286098456584) (lf 7315693637) (lf 7315693637)) (lf 3211591))) (node (node (node (lf 2617368583) (lf 117653515821072) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 8264852999531353325596) (lf 15772016811) (lf 15772016811)) (node (lf 100344827885064449117683724) (lf 1130531059885998102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 747680006213517334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 1080971124496269356) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446957) (lf 8265006130714777223212) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 1107982275759226928) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 9445831935316424818726) (lf 16577650871) (lf 16577650871))) (node (node (lf 47832447000599) (lf 17047249022) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565331554456) (lf 8855392028460266979400) (lf 105565331554456) (lf 105565331554456)) (node (lf 1843423) (lf 6051162634893771505672) (lf 1843423) (lf 1843423)) (lf 3211535)) (node (node (lf 999903581552459926) (lf 963880277192015888) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 1130511268005314572) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 9445831918823750402056) (lf 7449944167) (lf 7449944167)) (lf 3342681))) (node (node (node (lf 4899151881) (lf 1008889885857701912) (lf 4899151881) (lf 4899151881)) (node (lf 103915728511117) (lf 8265006121918684200988) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 137999715713060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 70926084153393) (lf 747687702794911780) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 26939175837705) (lf 864791194952532022) (lf 26939175837705) (lf 26939175837705)) (node (lf 3691421747) (lf 100067235512366) (lf 3691421747) (lf 3691421747)) (node (lf 5839167513) (lf 1107993270875504708) (lf 5839167513) (lf 5839167513)) (node (lf 2056435) (lf 9445831940813982957616) (lf 2056435) (lf 2056435))) (node (node (lf 100615985488007) (lf 810733698323546128) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466523) (lf 123159664394326) (lf 1466523) (lf 1466523)) (node (lf 123709958095056) (lf 7674521149379438624776) (lf 123709958095056) (lf 123709958095056)) (lf 3326245)) (node (node (lf 4362313745) (lf 5829873772398985314328) (lf 4362313745) (lf 4362313745)) (node (lf 8412634141899923931268) (lf 698140415144149006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 8707655913298387664908) (lf 1908841) (lf 1908841)) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p25396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c81350378e0a1b42412c7a710491fb641587ed0b2d1b562f683dd201613ac3e286d50f731f9c41147438e861ee240dc829103540d60d28080a0671efc7e15031868608ea7c6c1a91f193ee67dc87b2a05f00c427b502d8bee1342815ce810bee40a610b823aa04f0f742f684e5081540961568f8e9da33b4420e8ea69da33acc02990251b1201ac03680691d4e394c7408ed11c260f7407b8e9109ce102c3e287e70f061fdc30190218ce240841eb8ebaa04b03c4709807104923a02811c3c50ade1462810c20f0cba19c417d8ebb052a08c419486ed1d71407e13f8273071140767ae87bea0331f1480c86028e6f1cdc3d843ef8506031c22884731d3e00c41f7501b801a005c2db8eb30b760a0c74f8473018d40663f387f6a02f3ebc3f844f787b6170c26183f089eb13d429584f6a02b12dc2795013808a022a808c4c507e1403e1ee840b02ce403680087c2946f06742738a36a01717b4275840aa01300fc563500780ba07540b35005903e1d82801c011001a061a800c8070ee13ffe2b284ee9ffb15247fdc55d0afd3fe60b9856909e53fde0a1855109b53fd6256855f0b0520762cb86d10fda20ac40e4ff38ad6193c3874f6387863d8a7f8cb1b07160e3456d418f807e021c00b80c68317063c00c818a9fdf085402482249fdb045c0a6480f89661cac2c24641803e02ec7a3463d8c82166c31e478b901e1e2a3c6c7af0f193fae52781f915393fa6267853c9fcf3f9c5048201149d3f9e0fc8207153907861b8836b0ac6078219fc0dd004d0ce619f833907113f96321848690e73f9443981f310dd3f960f68205115d3f8e08b81889fc316642cd865a9fbf1cbc2c24f438a5e1222526c2a30df63d0a3c4ca4d0f113b462f185e51da13f7608b81529fb7026c0734f518aca14f2563c09b018d29364168832945f06e47a8853c827b04f45174a13958e29340fa8a12958f07b41038ac69fb3085c11ec5fd04793f562908fd49faf157c2bf8fd58a4a121a7cec20b040e28ca503c20710e520d6102887c83bf15b40ef45879f3a281a2c2c5870a421612413c54d1f450cbe19788350f37209c3cd4a079faa281c0f38a109fab07b40fc8a5e945f15447984a0d9faa28bc10581f5141928be7ea8a1103e628ba7eac1ed040e08145584fd38e561c9432d8f6587823d92500c207040a2d420e7c1b7039d055e0ab820b040e08045004fd18ac615fa4ffcfd1040a07cc0ff89fe9fa33f4450081e714193f460f681f914b13f3e04d80c49f9b06f40db80c49f971efc41588129f93086412c80269f8f258c4b081eb12e11cde39b87bd08113f1600d85b29f8717c4204c3dd08113f061ee80670815205640388149f7f085c2fd85b29f7b17ec03682389f7701a47d04fb990561d3a3cac81f0f293ede7d787ce9f6b1ef4414874c9537095c15c49f7953627dc0f38ac69f670e9c1e64fb187b60fba202c3dd08093ebe41487bc9bf714a429d8476946307fc0fc8a30821703f408581091bf53eb64b181e912d53eae03484889f5325bc4b4816312c51ade37f86b69f4f0f6c2dd842507dd3e9622584769f47157c2bf46b78d6e14f27d0c257013e039a065c56f078a1c4a064c0c9001e032a0b8c3bd02e11b8637e85670dc21c4228cc1b903bd118e2b08fa088bf117c28c84629f431bf439483b90e253e7e103820114113e76103820103ea27fa7cdcb51170e1c6c5c4415782ae281c0ff8a2e82af07e41028a7e82a3054400881568123085402185d7063a08aa047c091001a023a7bdc06b011d1cee02783fc8e73002c39d873888cf027423380c6800f001c0008f7a9f330f0c38a4f978b960fea7cac5cd0c213e4e7bc87529f23085c11c44d1842e0d0411d44cd899a134429e4f8f842e17dc11c4307860e0e223eec04f02a51d063a087dd0a213dde0db8f769f1b045c0c647158dfa1c527c5c21704693e161f18f849f130f8c10a8051004d3e1e25b853c9f0b100c2518400983312fc28844718ba211c4201476990561da2401c82910051d0e3a18816982f306460b853c9f07176402883fe9f031f9c3dc4f7f8d4e0bea7bec4e30a211dfe08c83888e8f1d1c3bf47df8fbe04bc3b6c7470ed9028e0de80a2854f0aa415383889ef714447ab83f09ef3201c3ee4f778a7a0dcc0e84f758bfa08ea7b9c21704793dc608b81869edf12bc2bf4f338a9a3cca7b6c0e505793dae1d081cc9ed3052409e80269ecf039412b82bc839b15440e64f658ada06e407281e09ec71bf42b586590e253d863da8759903e1d627acc1b71eb13d7e3db876b900e1daa3fec81f0ff93d7641587b29eb71ff440f87b49eb30e6c0e74f578f6620ac3ed4f358aa63cd2417c7b310561fca404c8090d09203612b82ba901320bc41888088e931d244064f55817e073a7a9c21904360e227a2c3a51e891dde41687769ea3047c0ef4f4f87ca0f9c29e430386063d3612b839d07113d2e1cf81411e613d267a481fb040a26127a4c96d03fe280a7a3c1cf03960e7c0a94f4585fe0cba0b8c1b902e2077a3c0c8290f011eb641c83cd0e971d2c3d647eb8e6e1fac2cb4f438e163d0641b8793901e1e4a3c7c8310f1d3cfe08b80269e7b06e40f04f3b896e136a79cc831105d3cde41788310f513cd60db80c11e670e840e741cd836e050c0e64f31836e0732797c61f070614f2796c44d090d) (q (ReplayFast.packedGroup 6 0x1cc2684eb58bee3e52759c1b71e6504860dd81208d7b1bfc35e426184320982387c6fd0e1d1c4637e87108e271bf43894237842e08da0e4c1b70391072e0db81ca83a306dc0e8422b842a08aa113c215044d08a610a822887fb0f8c1fe440387c6100a30fc7010c3d0c2610d8308844b085411241dd837207720f1c1b903c5076e0dc81da87ff0f8c1ff43fb87c60fea154c07305513ac62b58eb09d4f01cc8164e8180e2411a370c3bf0dc1032e37e80ca99030f8c7c1448d80c2019c705423b88da0ffa002c005047601ac740848d0bfe3dec64080869d2312dc2774e81800a06ac11d4e5382d6009a717c06b03560232709c1ab1ef50a4e1a982fa847301b410b82ab04710a36146836f052537d6036808a8477394c11d80651d4d1f9632f86028f0b147c1b487850fc9362621490108f4b00ec808423b84761e9482f4c81808a10fa3d2c7a51ca60014020806b047620960c980868fd314843dec52509111e960cd823a88e71744239430387760c0a3c2c7e90f491e0e0ea80d28ee719ac301477180da40c2238c7a70f0908ee11d8005035a1dc42468ea7083a001411d80410bc60f742ff8c81104a394c273840b0f8a1ef43f388290f061fdc3ec8511097e1dcc748808f010e10fc00e801902a6053c18f83591d6e16e4301865d20420bf4759828308e23d1a412c00504760104411c06b010d1ece29184ee8ee33a04002806d20d208ea3b0c335071108ee11d8e811c5e3a9c00287711ca606ac3b04771891a10742f183dd09ce102c3de87c31052201c3ec87710a223a7c263832921051d862468ea7083a38bc00285ff00d61d8475c86e91d6e131c3d98045010d1ece21f84dd14691dce123848c8ec3123420e84e5204e1ef441487d90a22131c75b86f320763aea368c44b08f50d2619483488ccf074c204900d02c908ee717848d1d4e178c002806d20623ae420e84e5204e1f143de87c30fce20a440387f710461f643b88511098e3adc11d832506823a7c729423b800a01b48188eb9042e123411d85fb1d6a421433387050c06163436843ef80da021a1a4c1690da620943b942a9842e0d247ba42358e721efa002cd89000a016c75340059b1206942468ea70bc60f746c48421000a138c20587c1103e1d843de88290e9a1efc41587b304923a04154807300e208d427a8e1301024184001829501a90aa62468d8904923a0410b90871d2240c427a8341203508d62468d8904923a04006807107de37d2002c48d1b123a9c21082491d02085c8438e91000a0d040398f8d046a38bc1558ed1005a384c3de87c11052207c3a687610552064c83842a9a10e3a442468d8904923a040398217068208d41558e13052a062c0e980f101ad00162468d891d4e10842f183dd04923a0472982a900e2384c0ce84e708161ef441481d501e21d3480780050101418610b83430bfa08da154ce53091a3624753842104923a0410b90871d2217fc8188eb909d6111c51b8355046a0aa41559060a11f15b4846c44b090d422e10b823b04720cd415346418aa61902818c217206140461ed85bb2021420e75c86e91d6d41061ee90829fd3046c29e44d389a63fa21f8c3db07e1406e26882350bf60aac245423d80e6085c1a4823c9da30ab482043efa10e3a446c4848d002e406c1f78ed0a113178c2045087891a09446c450858de63aea841c4e70815420604e853ca06317f4818507b8c3214f27ccc6170c6d3ac632c8f989d3f04540cb816889c3153c26d448d9d623a9c1ee848d00a613846c4806b00da394c74085f10dde1bd475c8eb709ce0ca435a86d320f62082270cea7083e13823fdc82b0ff5123675384e108263a7c207841f20263622245c48b0a5a123283fc5c309961b0a83ec1d3031141ee40387c3081941e606a875d90521d72402c81f100941de13485bf08b2412281ec1d501ad1e7e418879f06d1138627080531d623a9c81e806b00da394c74085f10dde1bd475c8eb709ce409c35a83290631416e0cd905aa0eb04540cb84c5007604c281eceb11d4e362437b86ef1d763ae481c84e50f7a20a43ec903ca0e7068c2638510a0e303c4040506fa0ae40fa409c813010141b62e4906b8c2e1a2431d502b8b121022409c7550f4e1f1c203c3dd080d1ee60d3808c89c31ee46c48eb11d4e1bbc37a8eb91d6e139435a84e11ca606ac8168e8100ce409c3df882b0f66204c815808d08763a7c2e184c30d8140ae014804509ee3a7a270c5ed07ba019480587c50fce208c3698325065240aa26ec4dd0a461382834c041010d419e1cc8288a0cb010404650638082022a830ce531902384c0ed81d51571417e0d08e2e81a303443e0501da03a13da82ec037022a13140e0812ea0b701841ee84e703aa102c80787c10012034640f876101a110061f18400a0b3102482bc0d5200a1f0282ac5510395414e299852d09dd40ce3d9882b00ce40ca828c36f0571413e01d84c5022a0fc40b487b10edf20a43b747b99d6206943dc504d8a6613ba3dccea700b64132239c3e3009611ca18cc7c50f721b4a189c31906260e22826c6ef1d721bdc75d902709ca1ef441487d9207537d670980e91be9412e3d984c510561f6c28a50498c2a18a20efc1df1fb5411e1558f8ea08b169c2d4802688e711cc1ff50438bd2191a820ceb5207f17a4204503d834a40ee2bb8512a073) (ReplayFast.packedGroup 6 0x20b23adc61b01661f5473f843b1cfa001407c857513e6103c03587e11bde411c04a803720423d543ad49f380c2103c0c987831c4e069c725905509ce41744cf47838076131428a87db0fb23d747d7902b07e102ce3ea80b3000a03e43c1482d8aea066c2894783800a186c2078eb90f821e843e18f790f0637cc719849d08a2114c416861b087627cc0c7828312de395a4f9c40f000a37a40cd89f29be7103c75c87c31ef2064c6f981a71c6a139c8424e358aea145428984c321321b9c72c49f3881e00146f484e70a261fa43078fa513e537a66f4857508aa12726f9c5750a2a144c26184c509ca38d43738e368f0710ec20780f90aea1e0c4168e4f12df066c273896e905b01ac41647838326145428984e709ca393c75181a71c56131c3738ea08167186c3ea843b1d3a103c00280b30aea03e43c18e5d0fc11e0e0c981ad1c5a00ec26285150fb63d741f883ed0b7e1144755869b215902ce30d87d508763a7420780051be6115404a80ef0aea02cc3c18041010e39760358e510336075472e47839be6115401b805f0f0502ce6f980371c5a404c26280b31ec20fb23c1cdf3012a03bc3ad849d20261f3c0d3875d0f063942761c3d705f91f5630d843f0faa382c70890a1091a186c20780050aea3b0c704819b09ce425a81dcf790f853b0e0228ebd80d63a160d580869bef409c272903a8fab186c21f840f000a1f547418e7f00c2178c20487c10f863ebc3d08f790fe242bc74285d1008a03e42ba849d08a2100c25f85150a1e066c0d084e51c96389c744806b068a3e323eac61b087e103c002820f00be1f547548eb90f821f0c3e390050f423de41ee80f90aea3af46fb8ec31ca937de03587e11bee025406981d303123f8c0898e3100661d127f9c5d10c6d1f5600280f90fa939764b8907712c51f56002861b081e38943ea80451c6638e475c87c10f861e847bc84a1093a19f433984511cba3b0e0cd84e70a25397672e8e570ba2100c25f90a70a1d38e672881d5033641743de8a109c6715d400247d5808a01ac3f08ff30faa3ae43e087c30f423de42ba84a1093a19f43398451204238cc28a850f0342139471c86ed1c6d38ce25f84030ba2175471984c71d851f567f990211be602542ba805f041e404c71681a100661f543ad907d08a2115c3ec8eab0a2a174425f84029c4b186c0d581ad1c4942ae2dc86029c4b001407c8193081e00144368e511c4a3ae42ba87c10f861e847bc84a10a26145433e9099098e42aa75ec193008a03e42ba849d0a26145422884e7097e395420181a70baa38c42638ebca15f16dc339860293e727cc24b89ea90ff0c7c26b482d905a021a436c1d520ba26923eac86d201621fa3adc49d01661d6c3ea47df8fbe1452856c2830c79412e82587a4a0fb1d7439a80d3022641f2855ce590dca397281cc037207142a62e183f0a14f1bb484c50a589d23a62851c0450b960ffa850c5e50be23aa230dc61b011d427e1e081daa10f076c1de83c11f153e0e1cd8f3093bb0edc0ed461b9f0638444ee8e0909ce186c843509d807613da84dc6f71cb942662728e5aa12f102c81dc7c31ef2144a7c1c61b000a1ef407c903a860b0c140904829807e022a30dc0051f0606b430d803f000a20a42e5840107fe153c80d90958dea136a841c5891f611cde2f187368c3700147f9861b1f06420a849c05d1d3a37cc7168e7f07b600dc04a81150fde083c418509189ce13a47574ed1855a3b42843c0050aea1ef45b150858aea144a841c7bd2075186e3de861aa0ef158c0ee50139be60704716461b800a3fcc81d90130036011483b85cb08020ffc2a783e3091617cc308868908f614cc30d85b30d8a06b426d507790520012838cc7d18fe14f282fc1d51ca941762b681dca0ab0754725504fa0563ec24eed04f1c5e010401f804513ba0012827ce2f008a3e0c002482d802220b24efcea91cfe091c74749dd9fe6277c3f4901b0f7a13644f084fb13b9411e6f784551cf940fe75c8fb7094140ee2ba89e0a07311547d3502d8ba20ffa810c1171059406e29585330911404608b8fe3031a0ef4807c5631e7940363928584a01715340e54ff381f204146f04fd189ca3a627e1c52b09b53ef62458f97855a3e562fd8f909f07108c20c8e9c9eab389c0e08dee9e5f0c940c54a378ada0f1479e48318ed6002a416c189031a0ef4415c56d1e7920a621784191d51208607c810f1c191ef67d1855f0f79207e0cb904e900f019480747ef8342417236ac0650da91f9e20f8a368fc71c04797423b87c608ea3f0c03f010d1f4e33290768f5f0f7480547a78aa63d52110c20d044107160d981c487db0f6c1f643f387b60fca118c20f0461102e1ee840a8e0f1bec383470d8df61c32384c6fb0e1110361ee840c8e171bec38547a588521e923bcc7af0ef11d963d787648e8b1e9c3a2475b8f4e1d6a3aac7a70ea91f163f387c48f2f20b43cb47cb905a1f2a28fc8310a3d1e6641887988f47201c41047a1903e1f4a3abc82b0ead0c0641483008e6b20a439a45978fde165a28fc7e10a3d1e5e3f1851e86d31e841b4473f8f460da2180c7970601002e39f800a8e7b1cf400547358e6a002a3a2c74500153dee0db90549eeb018481f4f478a9a3f42799c41f20713b4610b8fbc9d771bf47f94eb980ce3f0a39dc3e30e753ade1f18f9689a3))) (q (ReplayFast.packedGroup 6 0x44e01d83db022a20c483a405f82263c8c353840f08e2388402f820f0012392402285cb143e08ec308806b1c06177478f8e79012a00cc1ee811509ce1d143e3840c8227106478f40098082002473c80d980d6069c043400990da3c8c0048f25087a034e0d6808e80133c7c273815909ea21b479184711c4207540cd805d008210742f18781100e1f043e187c5022600248028f790fee220421c8f0f0b76262c4f8905d01b222ec50788bd15860a5404182f7004e034c0758e03040202e452e49f18ae2144a4c5c65d0c05220682e8ab890db11c440fce210fdf15d407c849103aa0564440447180d21fbc7878045143e022c0438f25081e10e44368f231e3e11c472481a71cf2139c4f9878088e301a43f78f0f143e3c942388e03008a022c78f84391e46207c73c84f509ce048c0828575038227c4805898a903f01a43f78f0f008a3a123f7c0691bc2103c40f8edb1bde021c0d58e790fde1efc78f85f10f011fbe0348def010e06ac73c81ad1c9237842078f5d0ed228443f78e029bdf207c76d8de1081e00a402180411d8a39242e38f1f098a40cc1f8481f9bc2103c0348e8105563c947c585bb1e3e0c941a0833b1cf2207c043800f01ce37a62b68518903f01941ed81ad1c92139c40f413382661eda6f0c069011600a40218041007e3b147248e030b8e290c7098e79098a1fbc7af83f09487104c78f41338ed607040994a1f808a10ec0454a11807613141f683f108a2171c804827b1d8921b62ee85e504723b6a238c09b007e01a423880871d8a09ec7f780c7018605041cf882d8aa63cc2238c069007e021c6a582431db606ac155847088ff06b4043447988f2149423f47f58c6a1ab215bc2b71f291ef6273909888e33e2c7ed83bd03bd024e2388093000a122c76888208f030194820448d8d6a13dc36987a30f6d11c6238848d1c123844002857509ce1ef2246c4711c22024c00282a9091a385a3b1c03708aa19f624f87d10f9e3d747d7904e8c3701847ba829b20ad097e12f85b28b171fcc301452d8a6214ec24444d589aa100a238c09308e2186c2c583e9087e19f4753877100da00142fb8f91052a018420785750a5a396c84c90270f863de428784c30dea396233ec0f9000914b6273867d0a59162e00280f9000a186c2c58575012611c4030806d081e1dc43b185f708763a9c7c88ea31c9e0a542f6905a8ec73afc6fb819b0342395471883411f1919f63b18f791059162e2388061000a186c20785e308121f043e187a11ef203e4002861b081e277c04987710c3601b420780050d02122c2fd8f9720523f441a0882d1c9912862d18636891b13942ba87bc88e3024c2388ea91d4e1232238c67d0c36024c002847101f61a04036840f0ee23abc2f080050aea128471c87cf0f420d0440187f520523e2c30185fb052a162c3238eac8cfb001423880fb000a15d404987bd0ee206ac2c4d0911ca114b602e903c88e33a3c049823180da3ef2059c82f0c05024e00280b31042024a06bc3b707b1024e002861b081e024c70580b31c1a384406b8575207d035e34086831c2a1bdc70c40938f02018400280930166186c20780f901ae39ec1188e83087639f42ba847109421f443e78f5d0eba3ebc2048407204e162474484e71c9601ac030852d03a6034c00183f1098a4084713452d868a062a238c0050d061bdc745423180c2103c2f1868108121f043d089de81af001405980f90f02024c30d840f0cfa10ec29680610be23ae43e090050f8e11c414b823101ae1e8443689df8aea1282436c68303aa426a296ce8d0aea21b472684e703360754296486d80c201ac8108e2903421e0a33ec61b081e1e040028eb90f8e11c43e090050be203e403080930cfa0a5c06b8231048e417a118c23101ad19f60598e930c36103c3c080051d721f0c7bc87c10f4203e42ba843f1bd2128402284510ce619f474a8e9b0ba2100c25f850f0dda3f42415c5bf012a00dc13480b51ec23ec23c0ce7f0166024c4ef8e8f052e00142ba87811ca2066c0ea882b0dee1612415ca11213e287a3c0c61b0166024c4ef8e8f052e00142ba80f900d610ec74e840f0f02068441547818f0220ae8108e2c8f03017c3c047df876e20aa3c0c4c5007614543ed87d91eba1d743c083f101ae1624118c1d31e5e08c2246c00501f239442ba8a428127001407c8093035621b472540938126001407c861b081e3ae43e190011ef206ac0d6848d087600140c9840f1bc221b471a448d835a06ac2f881930c36103c712848c812739fc30d80850326103c002820f00be06ac0d689df087615d47288e2d1d3a424c08a84c500760f6c3ef8def0a2a06fc22887db018a024c39c49df8166277a3dec7bd13e137867278e2b09ce2db608a900694870754440d05d0f7a26823eac4531f4d14b682e8a0e891b395482f8e3109ce045440340b38faa02cc7058e11091a17c4296475b898a065c288452d8c36384420780050a5a3824273882d2076102a296c0050c3615d421d8e0f1c22103c035875b0fc2378401b8455110206847028f8d067a3f8c80883451e7a385c290852d09ca11dc5b6488180d630046f784bf098a38140209011022e053c43e8881148619040134def8a2a3d5c1f64de99d723edc24e475b8326069c3c18e048167186c0598e7f00c20014207875b1c96139c20389f3a076) (q (ReplayFast.packedGroup 6 0x6fe21b861080673c9c0048ddb1a9a352c019800d005206fc79288310462380c0258049008e3c3c7628e490482092c2e38edb1df617dc740908b1d4e38841e9827f1cf201542cd85eb1e4603d4040874f1eba017a2f5c6a705f908c60df8f25005200340048ddb04623bec122824b01fe3b6c76285f71d4e01348148e791c920c9402b8195022a02043a6876f0b6a05a2118c1bf1e4a00a400680091bb6199c76d82411d8a013472488410cce3b6c78f85eb0012376c02c81a30461210600480fd1bb5199e0048ddb1d023e3c710829500aa02540748667010241e43a64667801221046ed41bf801a003c0048ddb0492177c128824f1db63bec7628051009a01247878e491c0610b478f805b037e39e41a08f8b052a0aac710809501d241ba0dfc0091bb6016c0ca81150e7a38841558f8b01ce0c9433340339e4e00cc70181bf10633c7c004841f1bb506fe0048ddb106206fc79282a71d8a090476d88419d4e066473c42a78b9a08ac0048ddb0636068c72441bf8012376c4188079032600ac6a68d4b049209441278edb1df63b14153801900e601c478f8e791c42065404a8f751c921efc18d8757044a053413181bf01610a9e41e908b0b3208ac114831104e20a9c1c4833b1f1520c64188f1e907b09e418b8224906300246ed8d4d1a961fbc791873d1c420f3c792824904a2093c76d8efb1d8a01c41558f8b1f220cd419d8599045608a418b881f84e20e221e7c0091bb635346a5881f1df63a0476d82411d8a1734115822904f209c41888389055e0f3c7bf481f8012376c6a68d4b048a092c76d8ec500e2103239ec02b01d21cf23f7c5e900b600ac08082318cd21022019cf270012376c0198ec5049e0904125802f1e4a3b6c77d8e811d4e388473c8f1f0462166c078873c846300246ed840f0836105c118473d80aa1cf22cdc0090332376a019c0091bb600cc76d8249048a3bec792827b07e100ce0048ddb1a9a352c019859b1df6094479285cd081a3a9c2fb822b045201c473c831b062209d47108e49071203cc0ca833b046e0f041ad8e7909ea3ea22cdc03304f608a47f785990b360c4484582a7002e08dc130833b07111cf67ba86699f6a0202019c317006511c62eb822a87e3173411442b3896e3d42005c52b0afd0026004800a850b07044bd405f898a0fc2004c0091df6017c762816780863af202fc24d047e3c947538eda8017002c78f4033850a0892005ce7900be38840058e03007e059c0198df51db500ce273805d007e002477d85f1048e3c9401987c32002023c0c981ad16da3922019c4e7081600cc20982319e463c3c2e5823a82cf002477d81671e4a08c41238eda8463103c73c84e71c4201740b38f250bc6102c3df8f5d00da08c479184391e1e1e9423f8e488463207c73c41679cf2388421e87ef1e45017e0058e03007e39e40048efb00d2022c043840f02ce3b6c0318f1f09ce17c420587bf0f8a3d743fb81ad1c9208fc02f8ec51e4a024421d8f29213a3c3a0b3cf1f00d20adc793800b1c0600fc045840f013639e40048d4d1a96019427385e908161efc3e28f5d0fee017c792843b081a17dc7878ec51f22171c01e8fb1056611440638fcf07420a2a068c4851e4500ce27384190815002e0058e21006601a405280091df6022c02280431e1e3b1414682651486040c4d740339e3e39e40058e210066103c03284e709ea034479285e300be405c20540d1814a10ec21e8f0f1e4611e422a89ea80bf01a40048efb048e093476d8ec5056e02447938f290cd642aa019c00902063bea005ce7900123bec04a80ed00be103c11881d3001600cc020847e806701740048efb00da3c7c76d84e70be20a5c068840a8017074c0048efb01da025473c8e49022a065c019847100ba20f4420800b2002059c2dac4e71e3d11c672480091df603b406680a50106421c0ed81c11db60dac1e08297039225f2118ce79046206b472481150066064c0048efb01da025402e80a5035a39240ea81c1108e212c4bc800b20163dec80089a1133a13ec803440d8bee17348148f9104560c0c114423180123bec0768e791e3e13d44b7412f8bb208aa02fc08f00be06b4724405f8326002477d80ed012a39e402e80a5022a00cc0e0805f1d8a0a34106826510a202c43ac873c80bf39e408a80911e52131c78f84f5025e0f74273885f1061002602f8edb00da0024118898b081903e60ea899a8013017c76d8ed11e4e01b42388e211e3e01847ba87c1200a1e8445e8e03012a002479180ef01aa0a547c78f250cd203e2004c05f1db601b44c58f0f0012392445e8e03006611c47108ed11e4e3c7c7ba87bf1eba13146c483f11e4a16d42fb843d13bf1a9c308498b808a10e404548bd88e2388402f8edb1da23c9c78f8f750f7e3d7403680091c9200fc0458231087a10e479287a51e1d22062ec822881f303e44ef423188e2017c1188eda80bf017c0048e4911023c9445e806b143e3c3c01d84c5131610f47918f1f1d721efc7ae83f107da16d42e384551d8a380c02189f184f608a24c5ce13117b39e478f80091c92065c08a805f08e238842f888bb89ce0754403488180be002472485e504863b1404880431e52131c78f8ebd1cf2065c436c78109ce1d063a087c2846b045404a803307ba08d43c0405f80be3c9420e8f1e80bf017c206ca431e1d) (ReplayFast.packedGroup 6 0x17dc1288cee837f0dc41c1828f11a206fc1b88383051e06ec1bc81bd1192233c78782bb042e23940134f0f9196237e29d8531091d233e4678f0f17d9233e1328269190d232e0de81b901cd23260df837107060a3c29d81bb06f214a40de81b919a22f6466b8c77119e09ac23e83e3004e085c15d8c9711920a740738c04837f0dc41c1828f0a7606ec29481bd119633445ec88df18ee233c23d847d07c6009c10b8c970b5216841218ccb0d1e06fa467cc7704d606ec0de88cf08ae11646638cbf07c6009c10b85a1192e0ffc21c8efb84822e8a46fc37107060a3c46848cb86e20e0c1478efb1e560de446582b9119614ec0dd8529037a3ca413488c9059e234478f88df004e2374347847b1e4d237e29d853111be1a3c24448d1837606f44684f2b9df60dc41c1828f119614ec294848508f63c9c794cbd5047e091c5e983f117d13c9e0dd81bd04d2233c79284571f12328c11f800491a308a410a859f004d233e0dd81bd119e23440134f259e4a115c2298bdc9e4b2f9422c8cea9e473c8c11f824b173d3c8e638824517353c7e78f824d048e31c278fcc83047e329a77dc37107060a3c46581bb037a32ac77d8027042a3c7a77dc37107060a3c4658cab1df63c7e11f8c86919714ec0dd8529037a085c01383e30b3e11f44658bed1e3e08a46434f1f87c633cc2cf85fb04ca234422a8d27049a34cc347824b0c2210f45db48cb8a5214ec1f1847d1196099c47248cb8b3e0f8c465826911a211641148c7a919708a45e948c9837606f446588c9004d3c3e1338bd29df7167c114474189ca1d048134e8584163a1276dc31d044d18ae31586310b653b261f384f08b9f17442e784d69d8b086410b82b881431544050809b0a7a0dcc0e74ebf840608244b04ead82f606040134ea9877a15a40c185189d4715a40b981dc9d4315a40b985189d133a144c181eb13313a1610081f514b109be1c682c504dd3a0e36c85670e2139fe0a18f7a9cfb1c8c36c8eba84df09541374e798286136272ec54d1e95396e398880a8bfb17f411b4e59897a0482394c72f1571156e2a687291cb10ece1d9855b0e1539662b085809caf113c0514e558ba608a2728c34100e63dc23c3c2c91c0509b63cf878704d9393e2a68ff49c9315247fa4e398a922ae271bc3b505e20f6271ac255059209ba704c5610e4a1602319c54d1c2d18b6319862d0b652aee395880b895a161228dce09157511863e586850a3611844054e3385ca0f32718c6450e1538b62e884009c1338240f989e49c1338245a14e2b8a9a3acc7988047017204d40134e258baa0ffa710c5fb046d386603882bc9c2f157c256857e9c2b194415d44b989720482708c2411d91383e2a68dee9c1338244f281f516c935361cc82ed1a99383625b84f0865b08bc1964e099be627940f38a8c9c0b01c40134e038c8a1f2a4f9c59d13e537ce2a6872f1bdf157c2c0479d8f261e72404c54d1bdd1f2e404870a88c31f2c2304def8e623fd26f0c56302e11cfe17f822f0e7e1e4c14f4ddb896e135a6c4c14b1e6135361da83d896db1b3c3844ac38e5e290a55cc55d0b01297609681c4948715242c04a1184b618da507c04f205927ce2d5863693d70134112496f8b9a089a45ec54d1eb1217e11382250b3200347c848518a9a073a420c3bb0ec20afa418cfb50815145626285151ef200ec3db805e8ccf17341e7c04304510ade0378f3e8233046418442318ad21462068c5610e2100ce26590a8801308c401980091bb60a4c76d824101a23b12149c071056d034611880091bb60924792883d0b9a392441886f71e56068c06883cf04563c8c1ad85730b0a293a068c6f51e5220f472484c70012376c0d186f71e5608c401980511e1e21043db8f790a2a15cc06842318012376c1498edb04620904333804d1d8921060048ddb00621bd427b8f288ea71e7c3c3826e8ccf08c41498edb0012376c12082491d8a166c792461d8d1e18422f5c02d0856017a2dac5f30c2108c672482311e4a0a4c76d80090492376a153c5d9108108c61498edb0012376c11882411d8908c601985f30012376c0168e2100aa17341538efb10621bdc37a8f2b1e52068c26385b501021d3c3a98f5d1ef213dc28a8f0f0ae608c479145b5801203c46ed42a785263b6c00482451bb50a4e0048ddb1c4201541498efb01e60a9c3338f250bd63a9c37a8e791e521874724819504963b1475a840f01021d4c2638f790b6a144230ec6671e4a0a4c77d80091bb6187441ec04d0b351da62b48f3c8ccf00246ed829304a23bea190c04d0bae0c84115447980960ff219ac5d900a2100a153c65d0012376c71082931df600cc19a8f250d1e3c8c15384790c3b092c76244799a9a352c79180091bb638841498efb01e6103433380491e1e11e4701845513d90a9e7538e790bd600246ed80f300aa003478f841b04963b1415385cd0b3608ac0408e4906160c743a78751022a3ca43b487a10262127c25f84cb08a2100c7874335801209446ed4293806617ec0048ddb1a9a352c1568f91046e005c00682930d223c941278ec506760cd441e838904e2098630e8260852700cc15685fb052608da425c1170636054a423c31d0455210602884008477172c21b823a8ccf0144206423b809608ea2f5c0091bb600a4017802d1d8a39242cdc5cd04ff0c6c11542318d4e)))) (q (q (ReplayFast.packedGroup 6 0x90464b41bf837606f4822410797b200a40df8107174632fc2158cc300b61d1c0d2877b81fa02023a3c42b0e9e1d347ae8faf205e3ccc66d86e719bd0fce251861087d31a247cc434d8e0a2d6a083c1bf016232fc0218041184e0dc41c1828917b206dc2948537098a13641a68cc71bf611541f98106869b172429885370d3210f430885f51986337c277841309ca2d72110ccc70d3218420dfc0b117b20e0c1b880510512013c61380451746068c0df80451746172420783f5086e331c66187ef20d6335a0dfc045174606fc34c846b0c7906fe66384310cf102c61c18371051e06fc0588cd117b2088465f80451746013c61381a300a231dc13581b70a6214dc127824107d2332c64b90311d4e17dc66f84f3189e40a42748a6b142e2bc4096834d15b10fa60228ba300a231dc02785290a6e136c12786f5199508860588bd919a206fc29d81b70a5214dc1f4845908fa08841358c77009a309c26c84c507e72a3c05489e8844314a429d83e908fa02c45ec8cd108b20dc41c1828f15dd041e0db8a690082070461340b1837e0dc41c1828f0a7614a40588bed044211f467983f3176e010c4678c870e8e041c693843d049a34ca083c10708aa26c23a3cd0f036e104c4d78a6701562b9233cc1b90a350fce058837107060a3c1f982511a650fce1258c870b9a09141138cab0bee0d0e1a79028844301440228c8704962eda058c1bf06e20e0c147853b0a520d0c3a383f304d21f4c022847d016219e47948221087a0934677467984d211644d882cd05ce2b443288aec816314a402280410a7611f41f982690162116433c882b185d02c629b8529008a010426c826900523ca461580b1044333ac79287e281631704106826919ce093467780b104420c3c37a8cfa81630f743bd877d0eb21214603809501da018405889b3024a1cd23e9c37107060a3c0df83430e8e0fcc3ff87d308b23ca45d3804f100611442948537212a3ada3e9c747068606fc1b88383051e0fcc3fc87ff175609a4014882b1e522e9c0278b950fa61df43ac88c9090a2e4a464c09501da02d2415c53b0a520fa4209847d15c91ffe0df83430e8e0dc41c1828f07e61fe429d852910560fa422c847d0ffd20ae7948ba7086e200e1268bb28fff06fc1a1874706e20e0c14783f30ff209a42428b9301da26c23fcc26906e20e0c147853b0a5211ec5d784570fc7041c4d847d38b8209a4110824d061e2ecc378c6f5177d19e60db8f2687e714ec2948b8f008a010c020847d119e2f4c1268be907e619e47928bcf17ba14a429b84d9098a2ba233ccbcf17ba14a429b843d0d1e2f843788bf909b219e420984c516bd0fce5e78bd317ba0dc4294837f0a6e2fd419184df07e51d1e3a3834304a22fa42f98be906e20e0c147824504962f545e987e320511d1e1a181bf0e8e1fe43ff87d304a2121460747d384a21f4c67780511003092c64147d381fe105c3e947ff84a2342a3fcc53b0a5211ec3a380ff04d20dc41c1828f1362115c1288d228e8f092c3a380771e4609a40df837107060a3c29d81bb0a5214dc0de8f89009a173423e8edb09be091464d8c23196611642658ae88e8f0d0c2f9826906e20e0c14790290e8e1f8e1a7896e8fa7116441547478be640a41b88383051e14c429b8ea72062312464684f309d206741aa8a168c8f0dfc29b90310ff10d0e0df8013002a0dc41c1828f0a7614c41bc852906fe14dc3f188c905760d0c12582510fa6191c64487471a6d1f4e1bf853717a62fa43a3c5cd0bee40c440046478a5214ec0df85310a6e1f8c1c1837911920aec1a1824b04a2191c23e8029002600541b8828f01fe1d1c3e9845919cd1f4e13489b08e8f1d1c67785bf0fa6116420b87ff1f023ec23a3c2690bee0dfc29b8ea720621d1c2e688018b661fe676d86bc8e8f14c429b84f918f63124646845909d62baa323c013002a0dfc29b80510e8e320a1a1c38306f2232415d85290a6214ec29b87e3037e004c00a837f0686191c1f48f29049a2ecc3a3c5f70b9640c42d986f50d79191e1a18b8f06e20e0c14781bf11923cbc3328615052a2e9c3e987f91006410c5d54343837e010c46785290a76011423e837107060a3c1bc88c905763cbc0db85310a6e0d0c7948bdd049a33bc3b88ea719fe314c27984e914d62bac05589b486870e0c1bc88c9037e010c46785290a76011423e80410cca185415d829500520dc414785310a6e0d0c5e987d30ff2200c32385e920e10d0e33283710a520dfc29b824d068611645f48bcf0dea2fd426d832307e7132c1878ad6868716fc30a81b714d218a43fc87ff1002200c7c087470c8e0fcc11085dd0bce04b4814834318893cbe29d81b70a522fc45dd8269008a010423e8cf7187a11647934f299e5201440228b9a9e532e9c0218c7a9e1f0d0480148e5837606e40c9819518920d040c348c9919223947878f289e57013c6104f2997363c8c1288f910bee320a787c8e511923c8c125824d1f2217dc5d948e5919223945e9824d047e2fa47c78bd491cb14a429d81bf008a11f41b88383051e2324467804511ca3c3c63d48e5808a093411f88e508b233bc7c78c9a9e4f070453448c98a5214ec0de81bb1f1211f40df804306e20e0c14788c9171e09145ea8f910bee09445f448c984d22324787c45911cb2b4416689b091932e9c1228c9b1f22) (q (ReplayFast.packedGroup 6 0x14dc838805b05d63a9c8188c490f5e32321f6c61706031a2431c42eb9d7231c20e1c2630a7606ec2988529037a3e2423b8169a0da121a0b2c03501fe1f8c04c816500b6016402b8c9f1d4e315a0b2c03504ca00ac07f810d0fc60264040824502ca327c63e8ea7107a315c0ca8c2e82cb00d416d824504ca03fc08687e3013202c40dd81bd093e1f3c7d784090bba17a40b283e31f1231c44e08c8882cb00d413282630fc603fc04c80b10a7614a423b906d03460496644883d1879029e7538c62813314ec0dd81b70a5206f40dc8be91766348c685802b021a106c1ee805b013205941328c83042a3e2423b844319de2a1c48f8921014e009c0268c35024a1d3c0408245032606545208ca6824b3d7439c812507d905965f48bb31a46342c086809900b6106c015853b037606dc29481bd0496320c10a8f8908ee110c6778a8715ca2484013804d044630d458e8127025a02047dc83ec813306ec0de845511be33ba04bc057022a0654040874f0e9a1d447ae87570ede1e547d883ed016a02dc0b4816505d616342c784c9098204b404c8097038615641d483010f09270610b84338b920dfc29b86170b661bd437786bc87e71a2431b40ff8fc60fcc5d9803517d210cc1c181bb06f206f468589c10576237c69b8d0b0bd22ecc07f802b19de105c02d81b908121f1c3aa80810326067c0cc8c351ca23172520cf0f18b927063f183f3176610cc69b8be9006a2704677841701da232c60749c1806a06ec0de88df9f1220021f9c433006a02c41c183710b921a641f9828911be2e3c4e08bab177617a40de81bb1f122e9c01b838306f2184420780ed1726232c15d9029064a29043778bc29483184420784e50de3123437849c1977606f40dd8f8907060de42fb85f5037e2e7c15d804d05322e545e18bab174e14c4294853709de136426284e5161d237e4e0843311bd27061b8838307e60a24058869908660de44e0840f1d6a0aec4654a178b92128430849c1837a06ec1b8838307e60a247c48a05086600d41bc88cb057617dc37a89c100b6015c2688c56938327043a68faf142e33dc67385e9204e1e0467f82a918a5285e4e0874d1f5e1d3c7ae902f1a2e40bc8138d4f1ab217a4154878118c92816015803117b9270608490348b6b16d44db89ad059227524dbc2c505a626da2dac9a913820b7c4dd43f38162172434c863d0c72168c1f944338162185c34684330b6a172431c49b1883e10ac6734647805e00ac5e945b5816210cc3f180351766185c122824b194e320c10b85fb0ba6234432380150b6510ce05887e307060dc414485b50d1a174c21981bd03763e24493c1b9088a146a415c485057116d62f980b10c2e1a341b883830512174c1f98636886706f40dd8f89081e10b42da8bb2885b103c21684170b6a342a216c40f0b6a33ba212c425085a10cc6754425975e10945d347e3806a09443f1883100691f8e3f181bb037a3e244158ba7082a2eaa086c10d01fe2f9230dc53b0a62121a076c09501da186a44fc06120b11f8e01a81bb037a1f8c4158ba71f1220c61268b9a9057094401a4803809e3fb23f1c03504a21f8a3fcc1bb036e01340a747e38b762e3c01b824d048e2e6c5cf87e30f4a13dc5ca8321177d1f8e8188bc30bc21ec47ae8faf0fe6180c3358bbb0bf613445cc878117550fd630b8fbe806b00d46658bd9016206ec0db81bd07ea1f8c40187f919be20c4627892713621dc40d68c97184e07044158027113e139c661482b842a20aa4d8c0b1006a332c3f188030372146c5ec83f50ff2337c41881bb037a2e8c0d789b1004e16843be49b187c61112493cbd9006a332c1fa80b10fc6200c3fc8cdf106214c429b84f09063064c0dd81b903560d145d18191005603f42718cc30bc6016c41880808ff306ec298853703721b343fc835513611fe63668ccb037614c429b81bd189e13cc27487f9124e009c10a8217136b31dc1218c96924f064c1f18cbf198611140328741035a131461347f9837606f44928927004d1f8e1fa803519961fe464b903119be26d462787e3083a330a3f1c4e903721f8c5d180850a351f8e3f181bb037a093c63b8f89009a32fc61385eb1eae1d6a4dac1bb0a6214dc0dc89b3868226c6277819087eb06ec0dc83f5119f06240c3887b868a21e629b8ffe87eb06ec0de8c4f07ea21e41f188cf004e085c64b4879837614a429b81bd197e21fc61384d9098a065c43d8879004d21fe0dd81b70a5214dc0a7887f0299233e01a8ccb037606f47c4882b848631da401c40f085210bc65f8cc70fff174408343f5806a0fd45ec47f98486092463b804317450fd61fa8cc28fcf093c63b43f58052313c66581b70a6214dc2f1841d09ce1e0403284f10f7e1f1c7ae87550ff22e8c0ce87e7140a020422283f5015629023fcc045008232fc3d28c268fc716ec2de8cbf00a231da3e9c05b19851df6127827f18ed041e23583fe806b06f40dd8107006a0884013474789861d02110ccc307c632fc29885290a6e1bd43778cdb09ae337c27784c309ca24ea01accc3020e06fc05885c9006a103c20c8220806b1d1c5d18bd9042a31dc01a8107016217243be87b10fa632fc27b86f519b51f4e294853708761bd4200906309b51df610b8c9700ce17c40dd81b91f5e1e04813840b189e337c271834503211d1e10a8c77042e) (ReplayFast.packedGroup 6 0x228e2e689de90c7104c687478b8f1634cc4318cf3085219e2431c78b1a6606f40dd8f89190e0f8c4318027042e090c6554863837a06ec7c48c870f1634cc022824f176d02be4d580af13892166025846d1f99105e20b84088f17343c0dc878b0a3520be20f8bb68f17107c5db8a1f082633ca116c53b0a623a04812848e816314ec29884910162122205bcd470dce352a058c0b119a202dc6438491020201a45db807110c5040629d8531037a06e442c80e6816302dc0588bed09220e0c1b882c1051614ec0db8529037a0324061804b08e902de0588bed092214ec0dd8529037a012405b8f8908ea3f3205bc4910a7614c424480b117da01240db81bd016e334413d80c2816f01a45db80b7048a32aa05bc4910a7614c424484910a7614c4149848681631244052882f1826228c05b80b1195502de3c58bb700b208b4465802b020220bc6098795107a30e405b806f1a1e31840ca80810e9a3ebc3d788d78dde352a05bc8cb107a30e42e6878b176e00ac08081bb037a3e2467984550382067c040874f1eba1d5c01980b71a8e098c76d48cb8f162edc64388cb11a3093c69940b180e202c40388f970c35232e4178c13014a232c6558e8100e200d2465cc870f1609045db48a38f1610c45db4863848232aa3c5c82f1826124429d80a50a6201a43c580b110b30ac4243484d819a1222422c3411f1520be06684910a591f8e423822b0636136a3caccab049234ca3c5c1bd037201a407347858c0620bc81c476f84862e6a260c243000907ae0db81b9098206dc0dc81ea8bd3338c1228cba8b37335c1228cae8843332c2108cc28b1f025c083458d8f161eaa2acd03109e51326644824f1a6d1306260897903ee2632260c20303d2268224ec49d192e0944653449d848a09246654427961a2d141658c97080f08bc59843ed806a00345d183ed172601c421383710706101c14783f11e45101e213803507da2e4c038806f173e2e8c1c18379085a2eec15d82990dde101a216c01b003a17cc2194427806a0fb45c98071173e2e8c1238bb2880f2e645cf8bab0a620de41bf853717860d2c27c84eb06522bf21f6cbab019a2e3c5d180fd006a00341c181b706f20fa40398b9f05720a5c4be8f23048e07045d9859b17290fa6298853703722e6427881d509ce267a175c5fb13810b6e2e48610850b1b6427740fd806a0a145ec80fd01d62e8c0348c04850b042408180f7171e01a45e54265836e06e4422884d03d221620f5ce8913a5070e28d8107838610a408341c399ce107467741078826342a07fc59f0b42009a04bc5d1008a10e40834035838600d4142809705b6010402181eb006a09345e98c2106e20e0c04b8043051200d408181c101fe00d40588371036e0de4132897b0d3a0b5c1ec898285b7070c04b8035037606dc0de81b9004e167c04382eb05c60b6c44c81e711650c06273893a85d7021c0dc884d036e21142cf81e910b20b6e0df835706a208ac8148f1e83d707ac0e18035050b085410b8f1e84cb025c01a838303760dc40db81bd131e211416d802712f6010c14441eb83862fa407f8097006a06ec0db81bd03720994013808b094612ac2548285108a21340f58862850b0b9c45180ab1269099604b81c317d200d41c18371008601041448c83186a099408181b70509070e07f8097016214ec1c1853106f2172434c843d0c2217cc2fb82bb1196123a086c293091103fe07f861b052614b207fc0ff006a3c7c086861a82d306ec0de83e3008a009a0b2c9db130a02bc4d7410d8162185c1b8838301fe0a242e4830081ff025c05880430ba6021c1ad822a8133010c468409781fe025c5d780350a7614c42438489048a0a4c6514097816200d43f180ff0132172429d838303760dc429881bd012e11440b2810d0386121c244868920da0a247c4842d052605a422a8245193505a65f08bd50be205a20e1c1bb037a191c7c48a0482d3016c204824504961f1c5ea8bd30eaa20f47538081179e06545e84165812e114401a87e301fe0264058853b070606ec1b88531037a2e3c22a8ba71f120a240b44097816200d43f180ff0132172429d81bb0a5206f404b816517363e2423b83e90c35059607f853b0a62121c1b88383043a0a2401a80b10fc603fc04c85c907d9025e05880350fc603fc04c85c9070606ec1b881bd012e106c2138ce71f120a240b283ed1a25059629d85311fc9025e01a80ff021a1f8c04c81bb037a025c5f0805b048a092c5ea8bd31f12101c5028bdd0cba19f204bc03504960594015803501fe04343f180990a760e0c0dd83710a6214a429b81bd012e0a24838805b1e460bac10b8ea720621f1c62484f9191a1d54275808111ae2bac47280271e5637ea04bc165006a03fc08687e30132070c0de81bb1f12339c5c6802b0362091464f85f71f2240a4753883d080e0a541928c57185e197404b41c381fe00d408687e30132070c3e087a1048a127c341853b0a62121c24482930dee32ea0e1c0ff006a04343f180990162016c0de81bb1f1200ac0e1849d1d7210248418c9a893b20f402d81bd03763e2475384070cba1a243b18cf71856314c0ca87ee8387016c3dd875501021ed43d081c2880f110475a41c3893a140c2034165806a03fc05887e3013209940b2874d1f5e070c175444399ee04940198edb1a9d0bae29d85310a52))) (q (q (ReplayFast.packedGroup 6 0x93c04181bf0b1e100c61081a3086a00b4006804b1f2e2f4c2648c7d0e7a041c600402d80ae093c04181bf0b1e100c61081a3005a0f8c21a82170a7606ec29885290a6e06f4013907100e2178c11c87810f8e1d5404080e902022f4a201c5d107c610d410b853b037614c42948537037a013c013907100e6178c624819d09ce1e043e18f79183238b4201846b088d163e21a89268ab31314099452d8d3e3b0a080c1b7037a0402180ccaf048232220e1cc91048232ea0dfc1c3037e2eca132c74320fd08e6607824f180108ce62e824f189107ae13e86388387070c65382411905070e124824f18e106fe3b78b9e82d31a6c2fb82da820f06f40dc82ab01cd040614180c281ff174c1438228816306ec0de8903120a009a049c43f0115020e0dc80b10106024c10b816901fe070c10b81bb036e06f40dc8085037e009c814835104ca040445981ff111904060f381f3113103fe2fb809986aa40a204bc8a103ce22fa049c083037606f4049809901fe025c7c481010ef503fe04180b101260264083808501fe20bc20781bd0372039c0d68193070606dc1bc843f090a128c25584a9057618ec42382ed03d63a1411c82330ff108e633c8c9a846708cc653904b184508ce18080670f05041e0dc808b0a36011408340998106024c05880990dde06dc2988529037a06e40458a1f01ce00fc75880350d361bdc1ae85810a3607ac7428f9b1a3e104c68140998126020c05885310a5206f40dc843d0afe0404073861b0ca2196437b835d036e06e40f58e8513ee3e6c1738ce28127020c058853b0a62024c24485c907060de421e86991052184401a85f306ba0afc17d4093810602c40d581ad0326024c20780850a5a025c11980f1013200d2119c53b0a6214a429b8233189230046419071184231c408a81d509ce179440342338a6e14a426c853109e21e541198ca71896327c61185e3022a22ea119c1b90e9e0c04121867918ba13140ea84e7157d024e05881ab0a6214dc2788083037606f40dc82390a36041c04b8f8901261d3c20c878a810702c40dc80830a3601a4119858f0a5908e60dc8ca7193e107428d42338a6214ec11c40b18a7614c4058823310b201a4036806b1896313c123855890b308cc3f0803481330a1c04c4233816206ec0dc88470466312403588ce846708cc058853b0a6201a4036806b1896090c2accc5d047310b4247423381622164119855910f614c429b82388ab306ec29885370372061c11ccc5d0486156462542338fc206ec0dc818918ba2f441218c4b042e3b44818816918c631a462985e718ae08cc20a8f8b052a0aac4318bfe8467085c0b48c531da2315c20a823304723e445ff829510c70254075889e846714ec29881bd037208cc073848e90b306ec0dc86ef10f2062462b8c690a6214a437b8c6d0b0215dc2728b7e908f010c078458793fe211a058c0b1001a00fc01a85310a5221641eb85810336161a42cc1b7037227fc0cd88479f5a25822c3c1b9036e161c7e340ff837606f407f482f837606f42d685af004d1fe63a78c9e8f2b303c1218c028f17328c1218d22816302c4043853b0a623eaa3bdcf1f136a332a11ac5a30c7102c604b81590a6214a429b808f010e103c21e805300d201b4278887f09b202dc3bd85d301e208a4143823519de30d40588d0a846b083c2f28247180a2f646618235184d1dee29b852909b214c40ac84f1060219e4058874f9a16090c63e467998f6090c6774301986a090c61040f184fa395205bc5370a521364298815909e2327c64d8c230163139c2628197148d00ce0dc80b11a4e19e4207878b19e600cc643803d0b8e02dc5db843d1a66343c2f18243195603c463087810f7e3d7402f8c39008206b443f40f183563c3c75e40b79a1e016c03b878b19e600cc643803d0cf2103c222830118c2067405b80810482092c6558cd11d0203c460940b78cf201dc3c584451a1e33cc207874f0e9a3d747d7902f1e6602da180c67900ee1e2c2228033190e09047538caa8067343c1808043176e016c0268c3900922fb40148679081e068c3bd83010cf2010c3c5844519e6013461c84c5176e068c02d8029081e1d3c7ae80330ff2351a180c795064219e420783011a6602c46938d0f087a2edc02d87951872068c3c58cf3098a1fe6373874100111e560588d270cf20c04699843d176e343c3c58cf3081e351c81787b11f5e3ccc46b4301842a1e2c6798679037614c42948537037a1e545db8d0f105e351c26b84c3108e1fe404181a7004e31847648300908f19e43ca8bb70f1633cc68785e30b76085420781bb037a06e461c803b00be1ec47d7878118c201ac013859f045606ac1a78186905f1e540488bb68f2b1e2c03b85ff088a19e23c5c0b11a4e1e2c42c8bec8f1702c469386791a1e10e45db805b086e34cc2f1840f037614c42948537037a1e2c6438f8900a217644178c390f2a01c40398c1318c213c442384e7046a351c26d84c7127120be3c58c870bb2014413f478b8162349c33c8439176e10dc46846798f1619e44318c1300d220ba431c6790f16218c630806b105d218e4658bb711be218c67980b11a4e06dc0dc8859011e2fb40ea8979038206b461c48df90c633cc0588d2710b203ac5f648cb919605643c580cd00ee01d2465c6790f1601b4417c82f1a1d218e0dc88630a35) (ReplayFast.packedGroup 6 0x14dc24e85fb09a20154128824b1a16303c62e8c8307ba016c07985d3007a00d45f4801d001a00ac04a8fbf045608a418d831d04c630d435e8195022a418414a80d50ebe40143ab87390f821d444648595082e02042288cef081e320202ac02f0842313c6618ccb0fa6093c2f18c770812174c01e87c7006a03f45ec8755001a00ac040877d032a309a017c6ef014e00bc01e8035001a1724115808307da017466f8245196e10b42fb834f00a9029e017803d006a10b401a853b0a6201bc247405d810600bc01e83ed006a01746278bd1048a312c216807118c6315c5ff841f01d9017602e837f06f217dc1a585310be61c5401785c9007a00d4006822b01060fb42fb831d107a17cc2cd838306f20aec29485370c121bdc1ac84db1c5a17a44d88705084d0176017803d006a00341f885c90456007404183ed042a14c41bc852906fe14dc27986f7107a10b418e871109b61af42d9862f066a0d3c1ad80550b3617a438280b7048a0ca466184eb167501561c1837900e20af411b403d809203fa017c083005a17dc0178ba317363a9c04186f7178e2e6429883790a5214dc37a86ef09e62efc5e1871109d200f434c8689175e15f45dd85730e0a2e0201ec08309d21bdc5e385310a520b6c01e805d175d00f6207843717562e9c03287af007a4072017c083005a17dc29d85310a5214dc0178c771d4e312402b86f70dea1bbc2798c8b191a0674274805505b6103c053843720e21d1c63d40a7992214c4294800500bb15f4341857316f9015664885310a521a6430780050afa10c42b98b62805f092c02a805d0dee00ba02ec38306f2418470c9030805f0de429880550e26338c66b8ea7189e08342fb82170b920dfc29b8cdf0dea179c3828cc309f2336c35e83dd09d61ad42e2802e80ab17dc10b8221086500be40e894d0c2616ca016cf23192e3bec63b4029806600b4017805500ba0de429886ef0052190c38a869b0dee070c2bb85290a62029c1ae8581034a293a053c529038614c42c08f9a80bb172413e869b046a09f4078813300921a6c16d863d094637ea014c69b0b9214ec29883790052185c2f982db0dee1c4432d86370562128c244402980aa00bc2e48caf0602354c12080f104fa04cc0928029044e33dc76d830b0856353c089844280ab1bbc05880e91a26020c0b4805d0a7603d429485310a6e305c207802f0202191c02a819d014d03a67cb801d05d5015602a8bf11aa603a43349026820317242fb80f104fa00341a18226816303d429d85310c86123a02ec1b705060404064804b08de1102017c5c901060dfc29b802f042e03d40b485f71726103c3778ea70dea1bdc5e18b990d7a2f1c02e80b1064a40a411b8bab003a10b414a85ed0f5e16cc5dd87c10c261c1440286488163020c3778bc3005e1bd45df86b50dee2f1c7538b9902d2103c116842d17562eec38286d4805f020c083802f17322e540cb8b9f0a620de41bf85370dde13cc1a58bc3065213a40d78a28805f020c0838b99173e1a6c1c1853106f20dfc29b86ef09e60d2c5e185ef065213a459b802f016210b45dd87151676191457e80e3057d00be04186ef178600a40278ba7005e1bc2083c083173e041c04181bb03721bbc41e81a917862e6c2f78161064a062c5d3887f005e00f4006818909c61bc20c5c1bb036e013c1a7814c82c314c429b81b909de062a083c08306e214a41bf8537172a041c0998b9b0dea0c8c5df84db098e0c3c592413380a203c2083c083174e1bd40178083172a00ec1ed8b9f041e1a6c2e48bbf0b8613dc3d887b7102a1bbc5e185ef0d6a41fc3f5830f0c2607ac5cd402f8106104c5d5402d8066020c0dd81b9005a08742e980f104fa01340248edb001a00a40288227061600bc0838f2917662e545df85bb0852017c26287b70ed63de440a907520fe2e6435a8bc3068a061c0c881931ef9041e0838c3517d234ec67781a3098a170c09985ea820f092421a8bd5184632cc64d902f03461562017c033005a174c13e822706163b6c0788051009a1374014800d0092087416080830a620de429b81bd01ea40c47cb871509e600bc0d88107181e2ff460d8c07086a058481741b198ba314c60e8c6904663192083c10709d234fc67f8c450b7617ac0b0cf5f20e9041e0d881b70372041c108821311a6227445c894b072a075c37d826c820f0584622810717ed058602a84dd037208e461a8c4118562f3c21a85e1205e130c24683db012a1eec55f81610e8908e60838be917ea2f74119c435205e044e35a8264820f067402a80e9012a044c6778cfb086a41cc7c98080805f14c429b84f300523ca45ca8b8f17322e4c5e183db20ea131408a809500ba13a43b389390e6900b604181bf005a2ecc5cd85bd005e020c0de80f517260fa45d5402f810600bc5c980f580e2041a017c083037a2e640db802f050604040648047009614b42378b95174e2f1c5d78425032e15cc28a402f81d62e3a016c083037e06f4119802d01ea00340388239005e03a40808be8805f020c0df81bd046600b468584e7083e320c017819d00ae204a07ac083037e06f4119802d190600bc0ce8057206234fc07a84030e9a020420f8d0a88073ebc7998d0a81eb020c0df81bd046600b40db8107047203a407a8be91a460a0c23780c8837b06ec2988537037201cc15489b2805b)) (q (ReplayFast.packedGroup 6 0x154411c40238ec6008c2d9407380e63dca150c1f3159103a6364832b0202032c1e28a370ade190c3e380d70a3217a40ac80cd0d9a3d8c59e86d10a3a2c5c15080e90f211f1e3f287c68fcf02f409f81c88f5b0f142f48e8303190d1e1a387ac8fcb0cac3648359013f04041cd83c50ade14641a2864f146e032c0db86fd0f5a0e2404f901f03923a0c7c647d38dde1aba3e5c10b1ac6040c6d047c786561d1c17d461b8e8a186a3e0c043010d1eee00f801901cd008e01a802301cd1ebe10d8025003606241a547ad823a1ae2364c6c90f3b2a740ff8b508d731ae418446c986ba3faa195c32b17110e4e1c9854514b90cae1958b8716a20ba410281f3149e2b247b28b871f362c5c322835505f61474364478b8aa604fc3c5436786ce07fc0f98a5e86cf29fc0f38ab0865f1eb40c5432b970e0d9c6a68b1705aa0cac1ae87a68657353458b8645076e0d4c59e851d065e0cac1ae8a4e865f2cf417f835916510cae1d8832f16fe15a428c8f3d02b20334195879d05411e7e7a082a086cf0d743cf87a682c7058c1b347a7949e07b4564479f8f3e3faa210c3a108411e7e06b8f6505ed1e561db8de885730ebc15c429d853a3b323c5c0bf03951e1e7b28ac88f07012c563477d8dae12ec277477b9b4610746cf476f8dae1b74316416f867e05bc013476b897a04841c0853c81af0e6c06b400f801e007c0a947678ba618da3b1c0210036039a35dc6bb097a0c22355c6510d551d7e1dd880c865f0ebc15c86cf02be0cba3abc3c101ca3b123aac01f0022031215cc55705711d4635984850d551d3e01f80c48e9b057c1b3474781960ac451b42b58e4e1c4204fc2b5013d0d9e1d786cf065e062a152c28b00920882150c2a506ce0a820bbc6df02ee13d2097c051025d1d160088019010d1d0e36385b288e30124238473d8042004c06245fd8e7217f406346198c32123a39cc017001a031a39ac03f1be915ce2b285728d7b086410b82ba8c731134159454f8ba618e215cc6cf0e1905fe0bf8179004d05860728161057a01cc15c42bd8d7a0af2130c54f1f0d027e04f82608e2b12f429e452d8ada3d3c29647139e6e062a089c3b10f1e044a151c3b10c8a0a8a378c3b71e7905c62b681708a5312ac29446d58a6a149c26c446189320b541d8864508c11b4617182e7169d05be0b7905c8d5f1abc7498e111b451abe3578249049e39ea364cefd1c423b3235ec65720520ae2358c2e3059a2c02143c28703a10c466d68ecd04823a6a13bc39d062209da357cd850486364a34fc5fb0cb51a6e05c80a28d071b247c24679867e4172212c62d084a16ca334c0cb0dda0e0a32cc527068509de13b838880bb0174144464f8a3201bc79e4649873a051c05e81c883bf021c3f080410391076e0dc81df03b5191e2908525091d190601f80888a7714ec6cd463b80d2021c00780e68c5f400c411461f8b8e14520b5c56d0a3205ac79e461b80d60632074c79b01d117f6008818c8bd701b481445e98db604022cdc55705b516561e08f4c8a630f0429843338c9e0cca0a5c4b70295163e06085530da103862b4860f0956111c21f8045010e01ac0708573a03613c22acc5fd1f1601cc27a453b9b22090c6ea451d8a3a2cf2298c6511ed914b619f8f3c8a53183c223416b82d60cfa28ec22f162d1356034806f035d0a7e0b981608227044c14f44c982de394a25cc06901151086060842089630bd4357449d82d612e219fc0e1067d123625b8ff68447088c7e744739fb60034563446f8d6a0992221c2910d3e0a2221bc56f02e110ce7ad8628885b04ec0a3802684cb099484e442791b2236c2d94425889a187a210c55303a1106e798841b039d097e7a9825f0711106e02380c6882f073c7988047158d03fe39180fe86f30de419143e587ca121a201c39d0622207a1f6c01f03190fa60368f8a872b0c441c443838ade0f1438a41958aa206521bfc04913e1089e1cf822686fb14cc23a437986fa0a421b8c28d0522095c17d43658c9619342d94343873e3cc2199c4ab0d610cc61d88786864f10443b141078e36041a05bc039016d02ce21a80b2860310f46fa40a1836e0282175c00f0c810b6e1d88e30829715440a540a78bbe029a15fc2d1136d09b602d8416847312dc73c423784163afa02fc41b0fdd00ee01d805e83170ebc0c541178abe045a11ac5d71db508ce215902e845b06a472842278aa23622110c5cd0455087603287ae84270edc8074211836e1e9a0f5c39b039905862b681608163175405841d780a222020e1c43b214506f61db8ea08363158c2c041a7990211cc14441959e62073c04d8f688317155c5b641698a9612c42be4161878203940f1414b829604c636484da824b0e8471541178a9612942be41139e721c2c383851d064e1e7a083c3ab0c8a0b4c3e541018ade0f1438840ff8c9e032a07ecf3d0a3503d615d82bd01363812079c4ad0af903c60388fd881d30ccc1b28330816f131c1878130816716ec059902e8163013c26a40a78b6e1f92041c06b022e069c0c640819ace08fc6b2405d8c6a031202ac6990c6d00d600e8fc4806710dc3ff402f8b763ec2015c46b190100a60198029005e015402e803d006a1274038802a80bb01743f38cca80bb0944400402b80aa14ec298802b091d0156017808307da2e8c5d9803d106100ae30b802f06fe) (ReplayFast.packedGroup 6 0x1a540038bc10167130c5b040078bc603e4003839d1aa1001e2f180b30cba19c432f82ad1aae1bb41104001812204c4293853509ae00046788d3d0b8603e43c88c3700761edc7bc816718be139c3ad40018a6a149c26b804301f2178c45d800119fa001c3c08ebd18cd001e07c87bf1eba00ec3c88c42800322ec2f185350a4e135c07c852f000e0004288815909ce1e0427887c50fee180c37684070bd6091c33f8cbc8bd733042618b76880f03e445d85e30f021f143fb86030f863de43df8f5d09ce14d429384d70a9e1e44203867119ea1d6c61d4511800e14d429384d7008603e42888167189a019c3c88c1f0e6e1e92000c0070a6a149c26b85eb0002130c2638c55185a06ac4254001800e17ac02181310f460004288cebd18a9000627280f90a221f6c3ec8f5d1f5e13dc00090268a2303e436985108f473af4635474189ca32e2288c04301f2209428846d38dfa01ac6358c4d048e1394628850f0df215c41eb86a90e6517ae297853509de178c29384d7008603e41bd8381042a0564273878106961f0c3d185eb098621b449d8741166a056c00c8679157d17ae6808c9d0d6a0ca436940078bc603e40368771000e1e043e187a30e82130c2638d01185a1ad436983250bd6166413f4741808603e4412886c800f22ec3b8806d008603e475e8c6b18aa130c41284e5000e1d0234ac6950559216e0fa8974905f22ec2f190188f23010c18d81ad0d3f1d140a9461da0320872156c7010dfa0ab434f44099772153c5d244079ab6341446d8c4684ff013413f426d849232d2119c2330f623ebc136422181f233e46a28d55006216fc79987bf1eba13dc01d8d51064230fa098c4070262173438086ff042a18242d98015044221a403c835b110d101e09885cd01f214e429784770812101c353848f0dfa1874072851a8c3b0bec1ae882f0c3a19144f38079147d18764de80791439101e2e6847701f20e141bd861d0dde3ad415d8b0b0dfa1e445b489e705ce01e464c8a3f06aa101a3c8c64513c60b3467086f70e0a1e4230ec6050c391e4665e824519c918762e680f90e021bfc10a892f0b65102609885cd08ee33e4018805b01f2085428d861d19b2153c35388a31a8a17742df8f6508120bdc3df827b1eba23645f9461d8e021bfc084885b048a16cc2fb8cb0826304c42e685390a5e10f423b8317091d04c637a8bc11752173438086ff0a4e14d410a8131178a17d42d984d709862502098cbc11752173407c87010dfe14bc2938535042a1b3426b84ef098613945ae893b0c1216ca02ac70100a903e607c8791025e103c153883d026111de2f9861c88eb14e42938477007a11d2098c5270a6a04c207cc91f01f22ed420f8d0c923f03e421a841d17591e4607c88d688fb1e44506897113a607bc4d0423782ae08dc4b889d303f6263207cc0431272088409780f911a2343207cc939025e010c110891f00da03e4209892719e103e649c812f0086088411585d3044a0dec48f80690a5e01ac0f185390a4e09ec23e894b082a34d46088c5f01f22faa4a5c8d119e124e6207835b011d249e64e82471981247e021840f0115241621784191a19240e1c28373044a08ac2e9828e90c714e4293813310c611ea472c6150cbe18a246fcba1048e2e9207cc45901d603e23eac0310fa9212e026884a91b7105484e46a1809209ec563454f8d42153a46cc4591f61153e380827d0a9d235e46b8ba9083e33a246bc41308562eb2469c6dd09dd234620e842919d1233e65280671a11232e38086ff042a0f8c2ec85b28bcb178c2f28ca0917716ec2dc8cfc9173175439f48b393f6189c4f6489f87360722369c4e50bda1b4a208c41108a616fc20480011f6122762a58ff491330e6417983d8911b146428d42b587720ad2440c563076e1462238c31d08e11ee603580410f7121fe43f8dc708563c2a43fc413083e36e243dc069011121e60c9808e90c709ec0eb45f18be23f0242ccea509863b1a423c4131b7520c66ce84131b3d20be417807f00f2278a417c97300fa28ea3a6c5491bb51cfe2a48f3a8b9f173c31b870120f51af617f874c893b12a47d1428785be0f3213bc1b704ee149c14342eb836e0baa09cc139093919f62a481b0875b0eb439f40f58d7a03d232cc4110cf905160db831b0cb205123f2c5650fc920a62b284f08a6714ac299481f958a13ec560442580960ffa1cec0a7202e09b21bcc37907f9096e2d9825b08490a1e1ce831b050d201610a880484470e741458223051d204e3578145199a2e941248c98900f14bc29c8486885b10b4798480584320a2a400c5d30c7d1ffe31080288ff3172c20047cb8f9629242818b768f97142427d8a4a86f301441bc410b8f96042c082810f1ac108f611e84ee8fdf0ffc00985b2879f174c1e747e5a09a121a1cac5d107f50c5e02184b8828b0c5c1ca4137828a04dc19f42378ae208dc0ab898303fa25aa1bcc39d0096013c1bc47a782e613c23a1c7890e862b3c16c89ba8f130b8c3c4458f8c6a129c2c7432d875a0cb23c8c571141a1e9c3c847c78a4604823d3c1f1041226623c8c96303ee25aa299c533091d1e2616582d713510fb600b83ec8e870b3416189ac8d8b1b143a146d19c6a1e2416d46c986d61c4204fc09f01ad0cae4fc80e9865603a41508b508adf3fbc4f581c886570d7407487a68473))))) (q (q (q (ReplayFast.packedGroup 6 0x24e1288cc480ab153c66285d300aa1a640498bad048a32842518eb48127331407c838506f6010c21e830108ee328468a82bb05322c2433686f71a4100d60008d08800f1c0440040038b7642741328f5d0b26162a000c0f9000211d40038003006a34942f185bb012634b405a8d29012a03545f38fef063630cc46d8f5d0fe603b466486750c0503b629c852f064d03560008475000e000c01a8d25012634b405a80951a52035418d89ea81ab116469685270a6a30cc26f846e816b03e401e85d304fa3324128824717623294021877104fe240c69782231865025613180070002000c01a8d250b7603e469480951a56185432f80b517ce11642198130816b000c0008d29006a349404a8d2b0cbe185423a8007012634b42dd85e307ba03e413d8cc90d5a09441238bb1194a1dc469786b5014e1fcc3f6843f1251025600180011a52001c01a8d250b76178c07c809517ce09ec6648251048e19d45d88ca50ee217ec69784d10c3a316a04ac003000234a41318007006a34942dd80f90a7214bc01b845902621ed40868759194a09245d8839d181a025407580b4812716ec07c85390a5e175c06a8cc904fa0dfc6948be708b204c43da87fd046a098c4728d2b021a3294124809281ab0944049c091176100d637a8001000603e423a85cd006a0184695827d199200f45f380ed181a1c0437f8215012617dc03890290b6600541a7822a8127000c0008d2d08ea173401a80611a561c0431b86971a6209f46648621000e03e41c2837b0a4e1bf429a8ca505760a6441e8c3309be132c5898b0711da1c1411040358002201c00180010b9a1c041c286ff06e608542f985b3002a0fc411580350d220a3c00180070002149c29a883d08e230cc26f8d2d0996250201ac7010dfe17cc01a85390a5e1bf432d848905260ac46528cc9048a03bc5d84003800e000423a80f90e0214e437f852f0dfa085411480030b9a17cc01a85b3002a0fc411580610126196c24482930562039406a8cd5195a09145dc80ef86b6021a06ac453126a217445b86770cf6126c0f98ce512661cbc4884093870a0dcc348828f0126114c11240938d2200542938cd5080e0a4c656824517721f847a58fce80c31c041f94003800e000c229845500c234d401e8bea80c301841148007000611542e140618452001c001845308aa018432e800108ea03e413e8d3517de0dfc35085d7182a20bc1904061800211d429c852f07ea34d45f783270b85000e1148007000211d400183f500c234d40498ccd0cf62dc2049c3f51a6a16fc07c82ad1952101c350851117d50186001800108ea03e4030843f16ad0186114800300c20ab4000847507ea14e42978673195a09245dc839d09110186000847500060fd4114800701f2101c149809320721ec43da8faf0f42041475c849f0ce632b2001c229000211d40778003007a09f45f585eb01262f32001c65d0452001c00080f9028a1a4c31f8d35199a000c6088293195209141ce8bb4800716fc03080fb093e19643e887cf00061fec7ae8faf0eba104406a8591058618a231fc229028a1a4c07785c3800214e429784890127000414985c3009218fc64c825101262e8231fc0490002092412380931749170e5ed824717ad05160778229000211d429c852f0d6604342e185eb028a1a845eb8249073a2e420a2c38506f62f3413d8fef028a03222f5c5390a5e21322e1c5390a5e2fac193c04904f62b1c24440ef8cba08a4003800101f214e429780ef021a0c9c69a8ca90b7e14468198130864f001c07c832681df001c32e80ef0452000423a80f90ba609f41938ccd0a2230441498ca88a23001c00084750a4e14d41228bb5012209fc69e84df186e11be2658b6a864f178c2dd878481df0184077832688af14e4297810c844b183c490418f84f6063c1128f4b01910fd6380876684470c2c2374007800211d438083f519e21734111800719e9088e1fa8cf1000233b438085390a5e1bf4111865d0cc619ec67c8cc1081317cc32d82b10911088e11182298002201a111c4090c420fd467885cd000233b423a8701070a1bfc1b982150be616cc00a822904462f7c14784570d2224d2111c3f519e2173410a86ff0e0217cc2d98015045608a41498c9d006a000423a83850a4e0dfc660824517521f047a5822288130004203c5391e850fd60008ced08ea03e42f183f518120c843e287f7080e330413e90af19e909f638085d304fa18fa203c0f904a21a045d480911176180a1fac5ff00020e745d48249193a0a4c403439d8086024e034809286430184844426d8be6201a119cfbf100d088638086ff042a17342d985f50c0e18dc004418f84f6063a098c03711b1001e31b8689100d000637f81670262001c6788001088a03e4293853509ae02cc69e40078bc6000407c8007175209241288c9d19821a542a78cf919ea029c3f88faf1e661e0468082a918a9001e37f800702cf175c190831d0daa1b2a003c131000211142f185bb01f21bfc293853509ae001c31085d30a9e09fc0b38bc108122e5c2618247213a248c5d08f5d07ea1fcc3b98bbc82cf09440598cdc800f14d429384d70262000422280f9000e02cc5e0825119b9001e2f18001000e35241198bb8800f14d429384d702620004222800702ce09b45e0416781f202ca003c5350a4e135c098844501f2) (q (ReplayFast.packedGroup 6 0x21a202ac5ad0952161402a85a71fa502d645481e7118902ce2428584802b005449740a78aba13c2049c3b70ed101461da8a9a806f158c00ec54d0b01005600a801d081e022c1f1805100c2103c2d3859f0c220144215841f07c601844d8803711ae007400a86a71dc209141258ecf081a3a72030c41f086a10ac7824051806e018402886a307c6024c02fc413083a36ca028c05f12a60f8c43f80a712361c744af850100a1029e286835d110d02562b582b480a301444a440618b3e169c20780950826018204ac3e3081e169c2cf8daf083a18446d940518ace014202fc05f0826107c1f1841d1b66103c2cf85a70c2212b401b40939b5e02462148dbc80bf00dc25683e3081e169c2cf805f1b5e018621486111b79017e1f1840f0b4e167c21a842b0c223c1202ac55f07c900de01b83e300aa36bc20c8db080ab108c4234037885600da028c3e7050900de1f18431083e3c0a01ac60f011500c619d8760805f0e6c71b400389b2389426d4001800600bc000812f0616232c2ec81d701f2149c29a831d04fe34b426d8c33066a131c4318cc9006234942dc80351a5619ac3fa8b78806b17ec2fc8d09119e00dc6974031805e0254000402f800204bc01785d900a21a0a017c0010bb209fc293853509b601447c24007978a13945d64003800e000c00085d90a4e14d40488030800f124400085d907c61c0437f82330922201c00085d909220cd4431802f000e015413f805e800f14bc00080030a6a232c2fc84ef09220cd4431802f000e1774097830b03ae03e4048803480ab00040018491066a218c01784c70122015202fcc29048e309202accdd048e32d201ac0551a92337431a803480ab16e402a8681006a180c31a87f11a2232b40048faf00ce409a02accc51932338401ec067006f1ad48138fcb0d8500d63408b75048e1d04650402f8006001c00088cb025e17640eb83e30a5e0dec2938535005e10ec69a8d0d007a04cc5f5809104fe09dc69e84db186e0cd42638635006a00dc2fc8d4109de13940e08a92806f32a4666838506f60aec69c866f05322c4201ac4910e021bfc119402f80020a9c64080030bb214d404880548007001c001802f006a00044658d111a1a04cc2fb8cc5048a328201ac02f0002000c0038d110266024a017cbad000700dc248870100020f8c37f85d90466001c00088cb005e00d40018cd5199a00f42f98bdb19b2017c41e81a31851000e00088cb005e00d403085f3000501860038245195232b4658803d17ae017c41e81a3184900d6248826d176900be2ff8001025e00bc46f40078922000446585390a5e018401b80a7000e2ed45d284870bf600d2003c00103ae18841c28373006e0a3c24880070002232c097805107c614e429783810a6a0854244865700d2026c07380871f1204dc2648120814f0004248809584da232a01bc0010922218c01b833480c301dc31084910002232c04a844700c102562f9800680c300042ec85390a4e14d464082a708f611c402ac27f09c100de00085d900a2149c29a87e2806309fc26d402f80ee0e141c3837b04a2204a003c491100d000e1228ca88003001c001849108ea00040178d0d0062344413e809280630004674802f1a1a000c248800701f214e429787d51eba09243f98ca1021a029c68a402f800e0004674803100ee000c248847501f21c0437f82150b9a00dc68885bf08a63ec43da87fd005e098c02a8d150be616cc220892080ab198c824402f800233a400180371a22114c003803101f216fc7d887b10b9a0f6c38086ff042a25bc1f880150b66025418e8d18800f000c2488475000203e410a80070b9a33a401780371a22114c40387010dfe17cc2d98225126900de0008ce90b9a000c248847501f21c0437f86fd042a00f41fa806117c61a5c68a84551a4208942d985f50c0e0d3468d402f800200bc6628003092211d432e867b07ea3442017c00700022eb4333826319d21734001849108ea03e438085390a5e1bf410a827d06fe34445f185bf08a604c43da87fd005e197433184091a2900be38086ff209234542f98691126a16ca003c003000203e46748bad1a1a001c68884530ce600dc5f190390f6a1e840174037806e010c001849108ea149c0c740378002343466280b50006124440380030922115a003c00119d216ec001849108ea03e401e827d07ea001c5f18cc50cba098c01b845520721ed47ae87590fe6232460580b5052634542ef8602806b091c5d0402f820a127a001c02f006a000c00080f90e021bfc2938535042a33a468683db0b7e173441e80551862137c68c909d09961ec404a89410b6502562ee85f30bea17dc68a8d1b1942185435a820f0fd500be0008ce9006a0254001802f0cea19c432e85b7000203e429386fd0a6a2eb46908cc5008601541eb8ebd09ae1ccc62c87910ae2066c28a8c30805f000c2db800101f22eb40178f5d0fe6180c2f085e50ee2346a04ac5ff000203e403b80551a32149c29a844509ae02ca02ac6ff02cd00be0008ce901f2149c29a80911a32427461884d70f21000e00080f919d234442e9854f198a01546868095175a010c115830b005e34543358091063634640018c30805f02545d683cf04c600f45f1803700aa34342a78cc501f21a341fa8451005e1ed43ac88c918160a4c05ac2471941025602a8d0d0a9e) (ReplayFast.packedGroup 6 0x91c6c540d581aa10b476582411b51063e10b8215031d11661218dfc88a7086410d8399100a1ffc1c4442d849608fc6cc40c7818e114c407888308b210b449e44598a1624aa229c0c708a6220a22bc0130036021a229c0c7037e10b4009802502a611042d485a10026006c308808d042e0854228c1a1034a35b46ba82431add11062548fde885b06fc208c55f158510360d081a5033635aa02ec3990026086410a802105e6017440241bf837e2192112c54d093906fe0638883040a245a0aac40d12b5031e009801b018e1c5c2c281550952022a0aac44108220d741aa81bf018e1c5c43285af0b52168400985b1042a00842168225036219f42a581550d9618dc06281af0df20a340b982fb0e8e1b8a220c411018e1c5c2c285a90b4212a43084411818e1c5c4054225880e104445741bf818e1c5c70740c788a212b40638451088216a42d082170026006c2d882150abe015425485811486022c30883ff0a9a1b2c44d822510b1031e228844110ca16a42d0801300361cbc2bd849d0116184421688a5042e08542d485a10c22004c00d808b037e00ec10d84331d660bec80f8295122e07cc063442d90ca085c10a82fd122e10b435744518882209c452444190ca07fc1ae8916886716bc2d08f35074218dc402442d85ba0ba446e44158abe290a208c1ff1115055600980250a9215340aa440d8e36255a086c725021910263de8588880f101c0f481f31085101e44a81e710ad0fd62af84a90af9031e46083c111e5030e0098021018620b406343f3916626e209bc05f1b5d03d60008385026e0a2434580f487e3005c00680c487cf0f0480743e58ac21b643d98e0887c70f041b242c5858a3eca1c3c39b0a9a21441c38f30879f15b40cacf3d0c9e06521cec4bd02f613ca1c3c881064e084a1bfc2570172037c72b43658ac6403c00a8518869b12a42c2433f8caa194c07e433b91aa087c47c43358bc616ec20a8602864f026c023801486433cf41b581ce863b1adc26686ca863712947a343198aba3a4215bcfc31485087610e84eb0631005600a82b6860300543f742c3802a10b212dc01504b50ad600a86c482ff00540bf416f802a05ba158c01509910ab600a876e8557005433c429d802a0d920b5c01502d50a4e00a833e84bf005412f4195802a065207ac01501e9049600a812484fb00543164277802a3ab2127c0150c55092600a8f6883a300547e440fd802a16ca013c015004d034e54681f913c901c67a48a2d139a07e453c406d808a0ff202ccb2115b6189c595403b8076000429785270a6a034c1248059190a01b45da8d0d011e384c0d68c5f09e21bcc1ad8c3709ce34f426d830f098e2c8a036c6fd00da33341eb86a90e661bb42b88d41034a343402dc05b083e37da036c0010496321202cc05904da0164124806d03a10166124803b00e209dc64c8059174a01b6036808f11a203f2036c06d13150166127805884ef090c02c40fd8a5e0dec0d5888c80e300ec1248059048600ec124805900e2107421a8ca1175a01b44c588d080e314bc1bd888d00e2384c1278ba080b3000437e8c7907ae1aa439986ed0ae203f4038805918e503f6000841d18fd01660008c8f0a5e0dec4468e13173a069402c827680e314bc1bd80fd111a01c4155884484ef37dc63f424984ee09f414980010492093c639427784ee0a4c13e80011742090c5ce427784ee14bc1bd829c852709dc069852f06f60a4c5da829d9c262232149c0d304fa00046428241195109de0698277120a349213bc27d04ee000421784c0850b31e41218c9884fb115c4034251849a094213bc42f194909b61238001049a31ca128c23f195107461288001049a2e72069c6f7007501960008c9918f209045d2403b8002324c69081d11a86034c62380651a0a171c209803b0f623ebc1368cbd04fa17c2136cd2103a2350c0698c470002324c0328d050b8e104c01d87b11f5e0a145e484c50a6a149c26c8ea704ee1dc4637826d16b90a1679986ef1ab9019600a8d2103a2350c2e586ef1aba17b40698c470002324c38086ff0a5e14d427784e5050a019449287c30b6640042fb8cbd0482019c5e480451c5e31bc1948e9e850b07446a185cb01a634842938535083e2f240229095080109f637784e51ab909de29785351d4e13c2032c5f1081632f40328ea718dd074613b8d211aba139420e85350a5e13bc0008c9306e6149c0698243049e311c65e8bc90e6a2fec0e881c1151509de0008c9304ee2f243b88243197909de000824f1925034e00a800119261c0437f852f0a4e14d40698bc9049e09046a18cbd042e3a9c2fb8c6f0b661bd42e58d5b1a0a135c37784c30856357427984e916b9051608d8a2f06d63cc2098c38b1c65005600a895302620512136c4eb1ab905160a2891a84cb0b541d88e02846b155416d42339c3e0a7477e422b876a0bb44064229876e22620a2c35d002a05144a942258a7609041278ed88447189c1984137870a04da110c24b047e09346ca41d78e5a22620c7ce9b1d82091c745416785b2087c6f8414590d2081c443413780020a2a099c001070a0dcc176828a80a30bb40284131841621a2086c3c51d0503ee7638eff047e3b7a07cc21f1b0503b6307808c81cf0f1475040d59d2e3a1c1228d8e816b15a43d340558a9612947d14015802a12742a68055016a))) (q (ReplayFast.packedGroup 6 0x1bbc83180fb1e02103c77a85ef0d6a0872031c03500c6023405b902302aa2aec17840b7812e085c10a8311007a06b41af408d812e085c10d834f0bd20ef4063834b05e21bbc0c74063806a025c009801b004a08540d487ad00c60d3c19e83450306053406382f119ca3a6c78083510676022e2728ef480c7009400d803503521eb40098f8d06be15a418f803d02aa0bc40b480370602053a01ec31f0616025c10b801b042a3a6c766818f06221bbc07d85c520c610ec780840f1dce3bd4261803c806b025c10b801b004a085401c803500c6109c178802f01160dac7418191031a04040d587d2811700bc00d8025053239f40c84063806a006c01280c706b60d3c0c38037049900d601a8215042e025c35780130036018c07780c680c700e41789023093d00d601c8097042e004c00d821500c638a471d82411ae21bd437780350119018e04b82150116393403186f51d2d018e0cb81150dde085404b82171cf6018c8528e990bde1ad41a4408b812e085c10a808b016e0c8c37a80d486470c3c441835b11f902de0cb81a31af5023610d8215084e055406385610d920c8a045c039011610ec04686bf098e137449e408d811610ec20780970dea183c7328ee507a6065c30f408b8026006c0454039812e085c009801b042a390474d818f062200e437a86ef01f63c0418784c70b8a1ad43618819102e1db47c08475011a38bc0c98e69022a02da23ac40f087613dc77343bf87622932017c3bf005d086604b8219042a419c016442d84aa0a8a017c6e10db617a401741bf837e253a213c3d3129d0f5646081f7129d0f4e48b871f12ad0d460db83a11ea50bc61ea894e837f256c38c8956812f06fc216872d08ea21941e9809705e2222c0fc886f018e0d5c21642f190ca06fc21682f107a6138426285b10b4216bc2d4802305e6085c10a81ed03ce033c435888f06a2109c449822f1c15138644881e7115911d62168865037e0f4c46081f51012253a213c42d043e137c1ac88fa87a710b41db88650ada14641e98201040e22941db81b907363d4c2938f310352220a1e9c1bf085a0bcc2d785a90b4216c41e984df084d0f4e21683b710ca06fc2b685190372004c1e9839b1c9e3d4c75e85271e6206a41ac887d11f601e410f847487a706fc216886507a60edc0dc8f530a4e3fd445081f906ba21f222bc9130756115c24f83550782241c75083cd0e26250a216c4e110ca10b448b44e1957606fe0df895688e307fc452442d8416253a0dfc42d10ca245c1058205129e11c44418e5d037d10b643284df129e10b417b81f51eca2302216c4df129e13844ad871910ca0e6427581f5085a2302270c86509be253c27081b905da0e6c10088a489d70edc270c1f5118110b61eb842c89bf0d64063442d842e004c0dc8f530a5e32f4216851904823af45e443d587aa245a26dc4b70aca234a268c5491c2d132e3958ab889930044006818c80bf107c02f42358e3208d2259c54907e9036602080d8873b15a41ce447580022e72219c00118f110b60008c92880f06e4296440387da17f21bcc39506f10b0e1cf82c284b70a7412d4161878205821dcc00108050d9e7428366826712dc41440c587721c9c741402f842e10b2010c0210966085c10c82c1018a00bc1b583990742385409940f588e2215a017c02f01e908ce429887103da081c45688ef0e62035a017c02f11e503d6160823301ea23a44298205041621c420388ee81eb0b04119843308ae15340638457058220143108029042e004c10c8025043611d442b883f03de21241e085630b2a0aec07a868d0b0511d616088050c4200a40098025043621cc1e085630b2a03d42c0445788ae215c503891288670b0410c84330a62127a219c2c10466101e72e80c68467201431a8219042a1cf414440c5804212cc1608433018a11d447882e710a503160998757018904ce23888e88043008425940c5880e11c4457402180420b2c48b40218582085410c8399100a0a24099863505820a5410b80130042031439680d70ec608cc344818e82670b04219813284670b041198e23052e3b72176c21904361bf41dc83888267017443282d512ad00be1768133042e08ac02e868b005d12ce160802d0966213a126c471122d05560aa8916847f0bfc0b1415b82b621c20c7c217031e08fc76682431df108fe11f824d1db1114e229802c812f131404b42ed876a0bb422944c5840207d444544c18aaa0992259c2e305b223320adc8ad02b6239a137c0ad04dd128e0b984f4893f127c4578849041622fa24fc49f03ee07d442b449f922607cc430447b835613ca23ac2ed076a35341368452885b0d543d7410d80360094086818709e90c062d785a90b4216c42a48ddb085a12cc1804471914a07fc432446f91f6082c42a445788ae20d443044578412220a14cc1b9053110b62ae857c82271bec12a864502250f5638e895a85331bf41e28f52850b085c10c8e14805b0d6401683b71182031c1ae888303e2253a119c64304660a6c14c8e1a805b00b41b983d9005a09b637b8251842e085412882851999094610b821504da0944642402d805a0d7422b40fb842e085407d402d805a0e6c1cb83d506ba23f4452812711050f56009802506ba05344708217042a23f410f8e291c4e09146b6402d87b2085c10c821b042a0f540168388848f) (q (ReplayFast.packedGroup 6 0x89c25b8551036e028479d8f3109b2072c363836b06e60fdc18e8519013a00d2050c569096e05240e280a1006a05a20e2c569096e15440db81dd1e7a0c8401a837b210104a606e81288367082c433418f83ee082446180e71109062607e851882df1924028413b928e031448c41238e5a0bcc06b4111897a05ec09d830481e71ccc07440ef87360edc07740b380ee2542052c3b700523e0a03bc077128e02940e9812302de13f428d40a5814a0444079816f031e24c445a84630166084a052c12303b602940d98545038a13f42ab86fb02aa1f5c079812302de22d44408159031213fc4808de110ed07160b781d30a36076c0c7c4fd024502960888117042a076c0e280f307b60f7c49b88a7117a03b405288c308ba06d40c787c8842b044429f8dee83b701dc4a341c581e61cbc2488584831f0f841ef86fb0aae147a091c0f3082224fa03bc55d00ee15342c081118e5e03ce079891880ef0154079816f07b60f7c0ed8867031e085444b890d121e07e40f38495015621d4458845d02e63a8475187c90f9a0f04066878f0eca1de447580771576245203bc2d5054604441b180770246071210ac867114e07e40f38885037a230a0c7c86701e6085406288ab031e079c0de88c6842b225c48e81f903ce21d407388b083b7229c2a38936831f063c45541d58aba40520dfc03520ed066601d853c81e703cc02a893682d70ffc3a640f587423acc05c8f31017a03d2079cabb12b205ac0794197826a025a079c197114e03cc0cc8543127e05bc4968493037e238c7b58867040a22120dfc3db0c4e117c056886681e7230c0cb88a70f921f3479c878d01e6238c3138f6511ea09bc43340f38a9a0e8475980b91e6202f407a80f311ea0e8c1e2895d0e3619142cd8707128e1b3401a839d010106660b7892d09260f6c1ef845b08ba189c0528eb311c5065e0ff886682df12a40b7417f8a9a0e8475980fd1e6105be0bf816f11863d1c453416f90ce07fc0b741958a4620a20b7c4a902dd063e0fc888883130f841ee86cf09d9061e2a58f6e82ff219c24e854d03ce229a0b7cfdf1231048e09181ae82d707cc43341698ad238320adc4651fd21f720aac3df07c21e5a0a7c563016e14620a6c46b072905161c68286825315b4225855300a204a41bd83730a3200547984129836e051429e41278742073a092c55f094a423208ac115024a280c0968a34824b049c0958a88822b29bc5128129163d043630b8618820300fc0348fcf004a1902009c013079d03f6009832681f7004c19f40f580260f8a079c01306c903be009819481db004c1c340158026005206ac0130585031e009825a8187004c15a40b7802605fa04bc01302dd023600982b0810f004c156408180260aaa032c0130539018e009816a80bb004c203405180260a4a01ec01304f900d60098276805f004c127402780260922012c0130249008e00980fc8043004c013401b939e261c0f4899a8027085400d8013042e025c01180250042021c0174021806a008c38b8020804b0d6c01a80230e2e0094010c021122d00d6011809704da0142012c0230dee009447b80230de600d404b8217042a1abc01e81ab00ba0c3c37683551cf6393474c832911fd017604b8217042a3a5c76582431ded0146011809707a2114a01ac023012e085c10a81ad005d00960118097042e0854012802f8dee1aba012c3c9004a11c407a4025804606b40d586f7018e0094391809704a20d5437683c90e2e006c24f846f071600b401780c306d6076c432820b08ae2552017c1ad00461c5c1d083511e620e8c2918521079a11ec3d48f391212256c0c58944805b07240e5836b0053148428c40258792008c399902307a9008616b8020804700bc1ae80130036021c04b802f005a0e64402862100520bb401a8065037e18d410c85af0b52168400985b1004a3f3c06b8023076a0a1201cc22f1b05009601c802f012e00b41cc88050c4200a4176803500ca06fc1a9805d01ae025c016805d042a085c03180510732201401282970465009600d8025030e085c040822104961a246bc8d970536056a040c217042a392c6c18109033207544b1406589be00ba031c081048a092c7054039805e0d7404b82170026006c10a8039010e1aba01ec097042e08547148e3b048638f201cc035012e00bc0168399100a188401482ed0072137c0df4039812e00bc0168399100a16bc2d485a1042e16c43448699045600e40328453076e008c24540398026006c0764035812e00bc0168263042e004c00d821500420c4423f8038805f245c01782d707960082017c063006a00f401780b7011a1b6401780c706b6043201ec063006a025c2d485a1042e004c012821501de03540aa818f062200f437a8611087605340a985511bb503be01a835506b602dc06382f081ab00d404b82170036085406a86af031e418c40782f081ab018c01a8097042e004c00d8025042a1bd4307906306220bc42ae81690602053c2a680f280c7018c01a80d5016e0d6c063808c81ab018c01a80970b52168410b80130036009410a80b7011a03bc83186af0c22134406a8e1681df004c01283f5096603562a6814e811b00d404b82170036085417884271d761bbc357833320c5018e0318035012e085c00d8025042a0c94017835503120d3c06382f11d9a063c1888e690dea) (ReplayFast.packedGroup 6 0x259215fcf0d08563722129c493093225b209bc061026d06161298a1b030a259a129c2d305aa25aa126c21704f241da11aca5302bf294438d8a3282bb057c0ae8aa884470b4c16889fa84130afc2da4153848e054a077c0390a06044a06dc62716a500e601c8f6501dd033618e8a148187136c06140398412031401c8a45040e27b201cc2d70072082412680db01260334529809f14a208d441b87930592286206dc24d14a6093401c82530aaa093401c809f0642088c2b88a1301b5093601c824d040e27f2126c207049a1554103809f07e627ec24b83311371088e24b8222807300e416bca23040e270a01cc209013e03bc754835906460c441cd82d70ab2023c2b78a3d143228ac513803912e90c8e10480ef06b23aa404f81fd040e26441cd82d70ab2023c2b789cb13ca271c4dc822f00fe03e2190c96503ea282a18ec1f1040e2692188ca09060f08044ba430590b6285216bc0e105ad00e610f807d00710b5e25585290c5e0b5a163c627143109fe3138aa283a30e8413f40a383a2028a0ddc1bb0ed504060809008832f04fc0cb42bf857e0b1a044c3a101110b26164842c852f0ea414b430180d21f82178c5d506390ade2a482b684571ad411542db8c4e0b6a083c627020d08261368209041625d2176c0350a310b161c682c484db28cc103826c85b70b2434242c7858e2c0c1708ace858f0b541638ae083af3cf41bb81d706410afe17482bf05ba2b4a16bc63b0ae50b0e37684f4856b1bb4829423d847a20a2158c5590aca41841a084f882331ae408c428b8e0218e20d3cc81034e0a2a13fc421018209fa09ec16d1051022609e814480d712dc158806b01110ac6022804109b101ae0358e0c854b159428c817b00a10a3e152828e855b148c29088d28557166425042598a6e0962151c59d0b4a1842123c1bb0efd088603c86af0442091c6c1406f9fb601bc27a427f851209fc14785d30511096629a86bb0711028e01081450145078e12c81e280e71bac2fb807309e90a7e21a84291b610a76291837c85270194149429b87f617541bc429985d22b2a14bc3ab074a2ab2149c44b094e121a143c38f13210a160dd871484fb1cec23c81c8830b0b441748a2082fb06140be8020842f02e410b427980a212f441442778c121834011426f80020a4210bc0bd0069075e29280a282db05d40b64145817205120b6c16d004103be0eb821681b7268c0f88972813f027c07780db042f25d40f889a483af07d41038a14823307441c440ef83ea081c04f8a1501b70d7404f80db13ae07dc4d240db8416027c0fa8ab4813f06e42b48ea903ae0e8479a809f0782095c79e851901b600d405e86490392049c026852705120a441c482ef13e6046204fc1d7042e027c077424d8e3227ea0b7c289051a172450840ef8ad203bc0b7850913dd05be0de8974813f085c1db81bd03ae081c1268717113205bc04f8a5304a71c64528424d840e085c12681bd018a294a126c207042e09340eb416f82de024a126c569076e14640bd8093037a048c2aa80cd07422944511849b0982191416a8621077e094c02880bd113e01341484217849a085c136c9d704c708244ba41498742154409381491e61093610b8f9c82df04440b7421783ae048404bcea106ea3a8c0b980dd012e065c72c41d79eca075c10b82010497082c54142179322075c10189d683af3aa40de8093076e03340628f9f03ae092c0fe897712d2259c10b8972849725f44c08993131e085e11782cf0c8a1e7c11a41db80821a7a0a2c0bd0041044e0ed835d0226092c4fa411382262aec126411383b6044c1ae8b4c8227044c54c81ff13e9044e0ed835d042e2bd40ed824d1cba2c9c1c88b8313ea2d340f98ac51bc22ce41d281c5170a1c6c0a287a91eca044c58a424d83b60d74131421783b60d745a6824d03b627d410b81f31589085e012821684c72dfc13189f4849b2dfc4fa824d03ea2b12126c9f504da2dfc1268201153109b65bf826384162d3212dcfdf090a118a012c54d02420e840128f31002e065a090c3a10fcd023605c8523012e023409041778ada1e2c2a9812920ba05dc190425184e209e41c4424f8a42105a126c3b703b6018c09f80bd113d092e1718b4c842f07fc54c41db93ea292c10b8a4b03b627d40fc81ed153203b456242498e5e3532115c6c3102a08aa119c6ff060d03d62a680f480ef01dc3f6422b80ee165a10ec0770fd5086e03b881c829f0e840a7421988f21cec8054217840a2d320f1c44f0d35076e5bf89f5040e292a0e2c54d1c11053e2a688511e62011c1de814f0136403a0dac72f022d06ce39581b083130f047b34177817602320b4c7251ec502ce2ea83fa80ef01dc059820110cd04ee1db85690312024a03bc077027625420a4c149038a03f40b441558ad200d40f1413b914e06cc09d8867127e1504284850709f62214496894702ee155438186fb0956256438c81b502aa20cc16d88f503ea0a7c46141b580ee0f740da8d1d118606f439941778aaa1bec1f083dd07be05dc48583af0aee076c41987970aea341a09dc1b30275063e05d80bf004104ee4ae893f09f6251c0c7813a8367085c46181b303e2221210bc217128e140c44281b383d606cc48c4217813a24b42868885039a0dac7504215813606bc26a803f0041076e384870b0d9a190c3f2409d8ad2)))) (q (q (ReplayFast.packedGroup 6 0x24412e82fd013e050c0e68e7f09ba0dac39c804b158e0af204fc107012204ec38b8355038a05640d9809f020d0246083871706aa071404680f503d606c414b84e302ee04c43d48f3903e602420f5c107011a03d40f541b382ee06cc0f98145025907ae0e28158836707cc555413182ee04c40f98aca8363041c04680f50e2e0d540e28b55165e08fc55a4177939608fc4d2416796a62b8c3138b4682b32b345aa81f313f904ee7b2808c820f0d7407fc013011a025c4fc81f30f0d023607f8e5d011a2bec07f8df3020e03fc0e2854d1cba023409d81b1036600945968ff115b61c5c59582d305ad04ee08380ff1cba023455381f31635041e07f8e5d011a271a07fc35b0026023459440ef80262ca206dc0130541033e1b58416811b023406780db1bc203b42a681b1038a06cc0128aff160a1c5c58c82090259036e0098b17019f033c04680ef1bc203b42a681b1038a06cc38b8f470922036c012817705a203fc2ab812d167e2b740838b3281ff2e2c57c8b73015a03fa06dcb5516a6155c13280db02ee2d1a06dc0db002e2b8a07fc627049903be00980cf011a03bc07f82d11712005c57b83a7079205c459e8167025903fe00980cf011a03bc0bb8b6f01fe004c21b8b3d2046056416883a7071603a45c3871709320f343d487ab0f321d247a286cd0706190c16d801715ed03be009835d16a1033e4e1808d019a15340d980cf019a15340468de1036207144e582230e2e04b44fe40cf811a033407689d6819b004c4fc408d819a18cc04640cd8026033c066408d819a02344e181f315490236066808d03d603bc2ab81f31596191438d813b0e1503be06680ef03e2071456641f183d607cc06641eb819a03bc4d289fb038a27f4322871b076604ee41c874b027503be00980cf854227e2066c35d019a015404b40cd819a004c3198b50819b025c55a89d7160a2d1c5a980cf05aa027c7b58e7f0c7a0be42398ae30c4e387204fcb4b044a13f45a1409780262d4201cc32b0027004c10582630026082c1018991012e0c9c009c013007207f4183403986ba00e202ec171139500e61868013819a081c009831106ba2a0a009c05d04da081c1828039076e0e6c103830500261f2a02ec57700ba3dac04f809703ea207a066c99113ae07ac4ba80ef03e20c7406641eb8aee01740f5809f05bd065e10e825a8317129c8474039837a00e20a2c2dd05d22a8204bc577002e0172046c3a9012d018e17b83d8802f018c09a81970316005c0a240638242018c1ba83a103920234798418b8ada04fc09a819700a2075a0b3c25507220c2c17a822f043e08a463a885f192902a6054816682b729b410f8a7282770e2c1658fb2827312f409e4061844e018201cc39b007100060008250826f0e6c09d40ef832603ba06ac46902b501761ae805c816b0c2412f405d816a017419140b583ee0174192408b828612dc0458f7a812f0e9c552405d812e017408984b70169022e0a185511fee1364363842480bb035404b8e7f039a0db409c837306d6050c2a881eb1eca017402584dd0de61ba43a182f5011504b61c5812c812f0d7409b809704162d2a09bc9ef012f13ec08980d5005b3a8c0b98097002204fc10a802c81ab0354100820306ba275a06ac35d04962642048caab159a062c56240618aa60bac06a405f826e018402f80908117022c780432783ee0c9610589a486472ad40fa89d6864302ac0548ad4863b15b41cd821102521bc2186c20113ad00e601c813b8aa63e0c09d81ce85ff0b2c09642df822613ec4f742d782ee2c82164c4a70ad2112c0288488857f004400681908197032c3758382853f0b2414f82be8593108c21784311b650b1e6e4841d1b750b1602783fe84b720443604155889e0552126c38d058908a617f86fb075a0da4382879b0659058e0b18361025b0eac1974049949e012472d8a450452093412d821301da3d944ba872f1c720d642c284a9090a05445048a51144629245138a3d0156191409683eb1bce11e4721425b8426096c5294253895208d2126c25304990ae62a6872884a71534394822984a61cc47248a4504a60ae44ba8a491412093405582290192203c1ac8a3d02a2289c24a812d095a378a15cc80904a729142088a5104a60ae41ac80ed0226155c4ba8a491412289c05583930eea3ce47b28a2307621914386835305bd0ae66f9824c84a7094c076872f06b205442b183b70c9e220410989751492294c5048a270932118c3d680ab025a1d542428de284a709342ad8a52849b25d450a81e7141108d67ea8ffa830b15342654049946601245278633058d01265228a33149e0124528831d1eca288c18e8f65030a0b5c1648235061a0b1c322854d1d66127405e8253049a153424e8a3d1456044c15c88370e921804343430d85ae294a164c563077a403c164851885af28dc81182c982fe0b1e50481ff12e90126527831d14a229145198a19058e25d40ff80ad14120124529823505ae3d9451140498a9a28dc20b839f14660b2451b9023144e3d945198a19071a18f417c8a23199e334c6ff83a704aa1d4c07e8ac71c7e01241868e9485af126416b42c5858a38d218eca33142a07cc4ba42c58b1a0b12176c56905d90b7e51586cf149508a6398822884bb0dbc12e841a85a702b431382d30da10b5e13282d38a2e1182164c2df05d2) (q (ReplayFast.packedGroup 6 0x1bdc02f40878a920aca031c235001d00be0178807001e12a401d8527010d00be00781250ad2403c28c825301ba01940178063046a003c7b2802d002602842b4851903720e24291857b09de08f41ec83471c260ee418986ef08a1018e0078125201e15a428c80dd00ca00bc7b280ad1faa15ec2568062815b003c092900f0ad2146406e8065005e02863978075801e15a42c040658a9a05fc20d402f801e094c7548f6503720e24092802d0ad201c4047835f06260c5439f8fd7095a0bec01786f70dde00d2017c05f005e024a01ac7b30b0100be14d8208801f3d940074023802a025a007c0cd005a003c0098075002a2802007c06500ea00542b481b90896154c253858f005e1c5c007853d004612ec05684b0801f01d42a9844b00ca003c2b485351eee02ec05f803503760b22011c0650c9a192c25380750aa6112c2b481b9050a008c29e402f80ca129c03a8553089600b40708569037200ec0c582850a7a192c3268023897600bc01180f90591019603a8015019a03cc36c84f503020e74007856909de148c032818f0395019603a8015019a025c01682050025003e01680cd009a0284032836b00ea15a4007801503ba04741088128801f0dac0078015006a084408e4065805a01d400a80cd0ad203b4020804f00ca0384222877d01d2183439980fb0195019607a80ed009e010402f8065019a1bdc074406581da013c0208075002a15a43be805f0c0a182c0118065089a123c79680e50d4e03bc05240ed805a0134050800f05d902860508074815b18c41494075819a00b47f34061815602b4536404d80c2031403083c5005a15a404b80cd040a08dc026801280c30334030802d002a3f9a030c02d0ad206e4066815701fa04440918147010201440c080351e7a018422781d706f6004c0e382050a7a03b480d853302ce12ac03a86410d1e017c0b64123805a055c1a18553023b280400940fd844e08da07cc3f9053903be0e68187059606c2016c17309ea1bb40b9802d032a2ae2016c02d019a06f408340ed830e197407940d781ae10c421784191b79035e1638435083e3c42005c5230015030627284e71ce902de009805502b100a62a6808d00510296418842b083e3b82049c77b083e10d477540878e2e2ae2026c64f00c100a655c89f4802b005407680cc803338fc0cf8da4802b006400a809301da039407f4019802a024c1db80ed054a00a400c804f009a021c17983d701d1021e1db80150ad2146410b8093054a029409b80ed0736035c146810b0d3a05bc22284b4805303b40148086814b010401f889e80f306946d2402986b20e6c00a81370126105c2918295037a004c2b483b70c9e3aa407682b103be15bc03c81b301f203ba00ac113011a0d4c3ca83ed005202941cd831d0ada100c00a81c8803303b400c889e80530edc6f4839b076e0d4c01480ed0fbe03f400c80cc814b0d4c089808d076e0e6c264821113ba093c28c4029839e00a4290864e805307240e78f8d005100561db86f1002a146200cc0c101720edc05e82ed022602347c180a50a4202dc327818d023a09cc13a812302f2095c089808d0032004c07486f71f161d14110411d876e0e6c0db81eb0de2146408e80150712149c7c141eb876e0e6c290852f048e3e0a0f1cf35046d012621d80450801004e009804881e7004c079405b8026016a074c01301d1073600986b08367004c28e41b1802626fa0c3c01313a50616009872082ef004c28941758026143a0b6c0131681059e0098b4e82b3004c5274145802628e20a1c01313c1028e0518f3a827f269c53281ff156d04f604d874e82772ad409cc01313ae2d440f681e714662a0c09ac54d1e96030a098c55d030d04861fe8479008a358a08cc2cf05962752068c3c301a1041e009879c81ff004c58b40c78dde3a62061c08b00aa041a045c08d0226041c2ae854d1f46030c063808a8187023408981070a9a007c06781850186089410c851b0c7a2d1c5a58ae316a6059c1f582e101fd041e0618096819f02340898ea3019e3a82061c08d0226007c061855d0a9a16043958055044a00b404582190a3607cc0a2863d157a2b04565827f07d603fe17e8ee2818f007c0468113036e12340e68e7f04720fdc1b9846705e1030e0468113005a036a051c28b0185027e0098ac8810f004c57b407588da11e2037c01315be0b644e9401f86ba000200bc01f02710006037808d0226153409080010262005a037c01300020234089806f0db2033407982ef010e1bb437786aa80df023408980010242005e1bf81068003005c046811300de1b7c36c83c70232021c36b86dd02423cd41d081cd036e031c03a87bb0d72027c0ba80a307fa000204fc7bb1f4203fa03ac08d022601bc36f81210742078c0b6906100ea3cc4291813c80eb027c0d6807482330234089806f0db204642a681318aca049e37685808233004c07980cc80df023408984a30232159403787b3024d046604681130242078c083c16d09e903fe7ed826f023103d60098b6480031bbc37686e90ea200042ed40a3905214a47dd8258813f0e840db813f026a027c29c8118813f04fc09a80a2811b02341ab8091811a397407f408d86ba024404f808d020e3d9407a41078122271a07ac1f3154d027e58d809186ba041c2a68e17020e383c083805506aa041c2a6808d0de6) (ReplayFast.packedGroup 6 0x12426787b9014e39342738112823b1bbc74940a5868a3932050cfaf02a9018605080d6808715340468ab9022500a61ae802580c606ac0308025032a1272012c029004a010c0528029008600944bc811300c2018c25485850e2e0d541ad900d023a25fc11f811a8087009408f81e70085047e01280eb934a07a44eb40a594c607cc09c4061804a00a403181ab00c203ac05280ac81d703ac052c141014a044a075c081023e2672040c1e7010102b653e8a5b03e62622052c55d09e20b0c291858080c3018c0d6854900c2136426e852b0de61602030c0630a9203ac02a8025005206ac0d68045015a070c4c584b90006044c1f8852b0b021c5c1aa835b1c121cac37680c1014a01840a889fa814b04fc0ad812b014a38042748dec82b726544cb899913f60b9409640eb8356018c00580a7004a00a408985850e2e40341aa872b01d6056c030811d13f6046c172816282b7298c0ff89a481d7275c030804314b1000e2a4800280ab015403140af83e602a61738114814b03ac0818e070382296452b8a5514c21c6c096408183fe2aba030c1f303ce2a0a021c1ff156900a603181350356023401482c30225009603181ab0ac641dc28c836b008615340128055082d010e0d681ab00c641dc03080430101021607a80a51375010e0d580630ac614641e0837706d6010c01f80a905121d0c04240a985f60bd425684430b0902161ad80430356018c2b1851906d600fc1bb8289078200b408980551bc20fa405780a880c306b40d580631bc2158c28c83c107d20ddc1b5830b15760bec042816b008600fc1448055005a1e2431e81130152018471f8e950382056a054cdeb0152139c27486ef1de505ae03181ab20ee06b4040c081097101861f981ff00c22a42054cdf908b237c2042c0630356158c28c83c106ee0dac83b808509720c5c01f8abb13ae0bec1448a8301522b8a042c063035606b404280818ac614641ba849d0f8e02020b3c40f02ed0596207817482af103c2054155881e1012038c42b00e105463008070828f10a4038407d80fa01c20a2c43100e1050e2828070828313f40384137883e01c2095c41d00e104a620c80708233104c03840f9886a01c2062c42f00e1030606080f880b31bf402c40a5859a0462024c5cb0091024e2e582c480f301c40528eb7012501362118070801f0f9400780cd018a01e4066804d018a030c23e404d87ca031402680cd02520d0c2a98097040a0d6c009404d818a0f94095804d08f904ae1f280c5028204a603c80cc8247142c038411f931207a44e8411d939207a44c0411b932607a44ec41159502079c559411183fe07cc531410789ce139473341019cc613a477940f99cda13a478d40358aba00d203dc07b00e103760da801281b70d5c06e80f901b6025a07cc08d009a044a06ec357020d02be05780dc81eb0b8c07a40bb93fe02ec4cc81e5130503d617382cd160503ce08d811f019102ce26680b2819306bc06440d7853e112403840398e2e00e203fc07f00e1034e22380d700e1017e02f807081230fac038c07101a60244546835d028a07e40a140d386ba1cbc073809101a503c6395889c81db12dc2e7409180e2005428d40719686146c048802d079201c407680f501e2146a048c51b01ea0f24048807113ca0814078c31b002502461e4811301222a340ff89e481db08144f240e7822e004a06ec97f00c229c2057c321015d032620680128003397400040bf83d2264205dc1ef03f625e2056c3ff11720ff2050c43f011d027e1ad801e80eb15348058f310c8201a40f04063819a01d40ac835d06b6018a037c2e300dd01d603a80a1013e064c00a8fe7019902860f680cc80f3055c073836680eb025c10280cc80e708140ac40638186041a02cc04700750146028816a808f27ec017c9d70e3627f200cc00f0032191c2b4848f056a2ae200cc02f001e006412981d9005a0494009808f081900be007801904a6076401783b706d60104027804710a213d407980ec805f00bc0078569091e113c0df402f8032076413c401980320a9400c856902aa123a00cc00f046a00347b2800f005e15a428c900f095a094c031802d024a0164039807502fe18f400c4075801e094c0764073802600541cb839902a2045431e807303f22a32039c0c907e605946f2405980b200b40078253011d0166754800d1eca01647b9800f0ad2094c016812500e602ec01a40739d5200347b280591ee6003c1298125005a02b202cc00f005e15a428c900f095a094c7b28063001a00b4092859907f60ab403a872f0556006404780a08033004c076839f02fe082417c801920ca01e45b38b590c4e2b9a00cd00b0202006402c807302562d82039c1a51ae1018e0178373001e06e4043900f09063ff2028c74d009e1cfa017c00f201e003c03184ad095208c40bd8183005e0e14092802d0ad206e406e80e500a2120c032808700e600d4078808f017e02ee05d804f01e71bbc02f40bb80261bbc05d40bf81ca03c4016801300e20d641ec81510dde0bdc138845080e706e400783850906021c09280dd00ca05ec02880e5095206040c1802d0e5e02fc7b980730b320fec076808f00bd03b64f28b4303fe2a3205fc72f0952049405f84a9011d03860fd8990819708140fc8a82817f01c4056c013015a1bdc05dc05f19021142056c04f0143))) (q (q (ReplayFast.packedGroup 6 0x21e043806280eb01d40314103a01a018a068c0d100c5040609a806281ff086403140fd838a018a00ec01d00c503de0b4806281e3049403140ef8632018a075c2b700c503a61f3806281cf045c03140dd8cfa018a06dce5d00c503664288062819b2ae403140c79486018a060d00b00c502f67d180628173157403140b18abe018a057c54900c502b63958062811b129403140898e5e018a041c58500c501962c0806280c3153403140498a96018a018c15f0091007e2568062800f018c00f8007015a0d7c03183a104ae06dc01885390a5e14d42a6857f0b021274046400780c6007c056835f00c60e842a680071e61017e55a8083159500f6222805e800f018c05780630776007c1d082570a9a06dc79a8013000e00f4032838906720cdc0ea811301121bdc03081cf01621024060819b0172090c73040b989ca090c72f40b184ae09ec41582ba8113018c0db801f074200f420a8064807b018c00383bb003e153429a852f007a135c3798a42807b0e040ed8fdd06961bbc376805f07ea018a003c0630776007c1d0854d036e001c0328fdd070214bc093834a800f018c0978f350776095c01e852f000e1bb4521400780c606dc1d082330e0202242978381099e02c400f80130a9a0d2c06c86f90e56173c14880b902fa044c0d28006811309dc049403d80c63cd40db825707760e8411980bd011200f42e88f990ebe0a0c759408980c6095c1d081b70672133c09780b10a9a0a4404480c71f46018c1d082570a9a06dc2bc80e30a7a120442040c780c61be411d85848187127403140bd80c615342cc849d07fd02be05e8eb2815b0924031403f815a00fc77040ad807e01c46cf40a981f23baa053c1430225005e00b89fa81430334397841513de02841ae80128143033405082130e5e13fc4fa8585014b121400c40a186ba004c0f289a480e739c42748f2080a702ec009403784d2357a00fce5d003d008e0838100802b00dc0118015019a014c0394085810a0b944fd409b81d6264201cc36f06d60aec2428038812f025c09b80711e15025e6e381191b7102461358d60811b1c5c2bd819881071c6c566407780ee04ac07c8dbe81031bdc37a8093056e3ada03bcdcf026e3c5a037c06f1b7e04646da406f80e204dc783406781ba0562032c25707760c0c0a9405b88ca134a024ca5302b21c94073403f826e04646ce403986d64142010c4a900c5006e02d801b101e008200dc01b06be01240338077007200fc040801300f60b04081810f040a042c0fc81211b62026c037854d073e3fec0328f47022605746bf406f94fa024453d40678036019c07e835e80cf152401c80671ff6044a033c01b0102050c00940398036020400982c100de00e407a825702c207b4033406f895a006c04082c101de01bc25a865103122832040c01b0102078c037408181e200e407a8257058207440b0801b13fd01de00d808e80cf0a64033403f821203dc0878d688037016c1ae8135007e2aec00d40699baa04ac6e3406785ce2aca02dc35d0091015e0468112802f04540f980168097012c2368fce80a7036c061404985c6025a022c081015900fe0228abb007d01161ae8f6501e900fe1ae803f05a2025a01fcf6501fd00e617182e705b22b82019cdc5023236da010c2e3004204d404b4021810a3d9400dc0af01520ba400bc1ff14c1002e00b801b026e04646ce800b0066013c0a686990dee1bd46d682b70071006e00b8137001604646ce85cb000a08346d285c10dde1bdc37a8dab1b5a36a427285ed0d6a11dc6d386150e0a086a00bc00b1b3e1bbc0388ee1002e11ac34c8a16802f3bcc0388ee10b9600141068eed0b821bdc77a86f51de21ad423b8eef0bce1854382866100ee20ec0c2400b8016368409b8ee8801704a40a28d9e800b3a3c0028d850016393402b819d026e139c02d81671d321f647d781570bc60472005c00b1d263a3c06380051b0a069402d400b800a36142ff86af0552002c74c805b1d1d002e00281a51b09001600581510016064c00280451045002e02480051d1e10ec74985e300ce059c05087d8800b002c6f8803f00ce014c002801b104201a418081130136005c010401b80ce014c02480cd13ea04c47fd854d027a1fa2005ce8d00ce014c0028049020a115406689f50b0a002c0988ffb1ffa15344f48fdf130e130c00d89cf1d2e07ec3728ff90025019e08f8e8e80a7014c7148e8f014a020c0248e8f0052014c0338e288107138c273808280a701240148053095e068400940a5809200a402984af002602940d08e28814b012474780a50052019e21e8e930bc610e4746804107de39ec03381570f863de40b284bf0986029a041c0831c99014e024802908723a34747843d1d26047c02980e90cba0cd20a8c19b1c9903a60248e8f023e033421e8e930bc610e474680e9022605543df8f5d0f4a38a406c82c280a7012421e8e931d1e178c21c8e8d0fe61fc47ae8faf0f4a055c714805320d1047e01484e309ce047c052c4e509ce029474c411f8c363932053ce97063e076a024ce8f02563a4c08c8e8d038604a400284a71d1e04ac749804900721bdc74d40499d1e04ac74981191d1a070c0248129000a11942198c77023e029c089411f8aba0982053c0a71d1e04ac74981191d1a01242728e990dd61b9c15b40a79d1e04ac74981191d1a) (ReplayFast.packedGroup 6 0x240098001017d00260538019032601544f780af0012272c0fd899103de269400a810907e60032004c0e1003a00644f7801b014e03f44fe81b70326015411389c70d7a044c0a480ed013a0fcc0358008803b02c400c802513dd00660fd80191321006e0f789a4803301840618122801b030c00680410011004602e89a480170d745a5400186ba0004053804300aa040403080c30052008a003c1050005001601480d28007002c00180d300da0132001c11b011a0014001800b003e00c400981430226003c01b803d000e028c077804f0dda01ca003c03d07f63f8400c80ff00a5001600f80030062004c0a180b1001600dc01e808906b2007403a811300f6001439d81a100dd001605188030265000e0018089000a02c400e835d00263d940504005800602241ae8049019a019a001c08d0006002c05880f7000a004c0a181230226001c07786ed018d001e01e801f00ca00ec074805b01350016005803d000600d403b80e90115000e0058037007a007c0468483090a000c003802b000a0d5400d805913f6021c0a68080800b00f40198013000a095c1d081a6800b048c00f80df01c603942428483007a320401b878300220dcc01c80870c7a026403c8077000a2bca008c1c9004e09f2003c003011a002c01e801f05fa004401980070742052c13e4011803e039404880628007007c04680e301ca121407b84830162002c01e8c81006e044c0a1801306aa0d6c02b804b007e0abc17e801106e20dcc05d80030191004600f85d1205a18dc14080110b561c042d180b4807f007c0588037007a00ac00d805913f602cc04085d1001a18dc37c85ab0b461b8a01ac01f016204347f9403381ca014a018c00b06ba0bec042802a804b1c5c0634023801a0fcc004400b8dee1bbc01a8025014e1bdc0738a1706ba00cc377835b0052002c023807d06aa006c089803f0b963adc1ff861101ba0afc011803109ca02b201fc025014e1bdc0738a1706ba00cc377835b0052002c021803f1eca017a005c0b105461c4438780d106d60ddc07d82fb051e17343a1800a80bf0d74053801700be043a019c02500521bdc37a8069035203ac0738eb7012d009637b8071004a00ca032cb7b16f21c6c5a5403381ce004c058806500c2032a012c6f701ce01c400986ef006602c40798353012a0074063812300fe1f7c052802480ff024c009407180e2044c0a180b680e31bdc03f810701b601c203fc6f7017201fc007804680ff023c37b86f50dde01a40548ea7003e27ec05b8083006627b450b807f0012366c6ef86250c46048c10785ef0d6a065a041c6f701b501a608d806880e7045c1fe406980e601a407c81371e3901ce039808309ce03140894073818a044c37780728107020c739808d010639cc01080c11cee04ac73840c1810639cc060843d038639ac08c8e708183020c73980211b0204dc73840838922020a02dc0ff036e11b406c80c1073e016c06a409186ba027c17e4037812204ac01b4091976604dc685403781f22eaa002c00504ce0242002c0370009036e02480cc807f0d7405382fb010a00a401f408581ea0212051c0af0145035e38b8082817b050408940bb89a61cea045c35d014e018c06d808b013e0fca02fc35d014e017a05cc01f010501d6044801d00e1010603a80410f7221ec82e40a7803e029a011c6ef004502b62748d7c814f02b4041406d80aa02ec03640a18142026a012c1f900490286038809383da07e4531407181422642037cd75025635ca012c025152d0026037813700de00240a28f1280df00246df81291b95002603b806f00121bac2e580b1018e029c0324009801220f404986f70dea03aa004c071026e002404980ef022613a47378eab04823a9c76a40938b9602341fd40719b7e01bc03b85cb0dee1bd43778ddd1bb2002403886b50bda139415387f91b1a013c2e28d77098e0c3c361881108ee206c81b8dd680e3002407784e5022500ce0a1887900e204dc0198eb701de044a038cdc5034601c472380931e1102a60548dc702523732054c145026e3c52040c081005501e675b806d010201e204cc1370346067407c8e45045a39b2015c02b026e02a2015cd9f0256368a012ca930d9e29d2006c0ad01120034012802a80a328c41028a808057023c006c6f7007a1bdc05c86f30dda0aac044802b029a283c81685d1097e0144064800d0c6e3e640898613017a050c009835501320afc7b282fb01ae139409b8dd281af36f476982451dd502f607c812b1b8237146c38dc31ae6179c10685bd061e08aa05cc0d701760e52035c0b9015e01aa05dc0af0179026e05d858680bf017c38d813880c7026c088813a806300c42f980f100c5029e02483fa80cf029c03340318bea00c4019811b8052023a08ac1ff152900c608a85f70bea01c409b8ed700623c2208bc0b1018d00c603f82411d5e04bc37b835b06b200c479041158d4a1a9c041410f821e04fc0f981e71509031637784f4809b01340628114809b045c094804d1e09045e78681191e21045609581471e0503b605c80af01d9043e08d89a6817f02fc4d240f38dee020a001c2bf03220ff40798002810301dc33a86651e3204dc6e840638102018a021c04300c5000e001806282170d340314109829e018a083c2b900c504162208062806b00d403140018002018a028c05100c5)) (q (ReplayFast.packedGroup 3 0x18408a8b48800b00b408981410042042c37b80048013000400680af00c2002400581ff153e000400a8103001e011401080bc801700245aa801502750026000800d00c2002c0ff81f314c6000400680490016081400982e903fe00b40898171001a0184004400b801a0124008800b0025004600081f90021002e000813b1eca00340578049168e00b40058113002202ac582859b10661ddc1c9835b163500460308a82801b030c001400994ee04b41ad8a728003001c4eb80a700aa00240098001005a27d40e98011001a0a1c1e489fb1eca00544e1802f05fe27f200aca370cd21214081400d80c2027c067400180aa) (ReplayFast.packedGroup 1 0x80030042035a000c007014e00240068061002e002c0028001014e018402480510025002e0538001015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25396 : (runProg 6 (evenMask 217) (s25396,get4 s25396 0) p25396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h92 h99 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z792 16),Z4910,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1762,Z6114,Z1762,Z1762⟩,⟨(R u20 Z2647 20),(R Z7007 u99 99),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z163,Z4104,Z163,Z163⟩,⟨Z1136,Z5144,Z1136,Z1136⟩,⟨(R u103 Z2006 103),Z6370,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2859,Z7493,Z2859,Z2859⟩⟩,⟨⟨Z366,Z4475,Z366,Z366⟩,⟨Z1278,Z5537,Z1278,Z1278⟩,⟨(R u44 Z2247 44),Z6564,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7687,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R Z4756 u72 72),Z556,Z556⟩,⟨(R u93 Z1495 93),Z5856,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6778,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z908,Z4975,Z908,Z908⟩,⟨Z1828,Z6178,Z1828,Z1828⟩,⟨Z2734,Z7165,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z4170,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,Z5218,Z1171,Z1171⟩,⟨(R Z2055 u39 39),(R Z6416 u99 99),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2882,Z7528,Z2882,Z2882⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨Z1353,(R (R Z5623 u62 62) u126 126),Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z6600 u99 99),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3285 u60 60) u62 62),(R Z7796 u99 99),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R Z4779 u72 72),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1534 93),Z5980,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6821,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3975 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z992 20),Z5023,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6222,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2786 u126 126),Z7237,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z293,(R (R Z4246 u62 62) u126 126),Z293,Z293⟩,⟨Z1201,(R (R Z5296 u62 62) u126 126),Z1201,Z1201⟩,⟨Z2145,Z6456,Z2145,Z2145⟩,⟨(R (R Z2967 u60 60) u62 62),Z7556,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z497,(R (R Z4668 u62 62) u126 126),Z497,Z497⟩,⟨(R u92 Z1394 92),Z5712,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2330 45),Z6668,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3324⟩,⟨⟨(R u16 Z682 16),(R Z4822 u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1593 93),Z6020,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z6852 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4030 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1091,Z5069,Z1091,Z1091⟩,⟨Z1948,Z6274,Z1948,Z1948⟩,⟨Z2842,Z7330,Z2842,Z2842⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4362 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1217,Z5460,Z1217,Z1217⟩,⟨(R Z2188 u108 108),Z6488,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,(R Z7643 u99 99),Z3044,Z3044⟩⟩,⟨⟨Z524,(R Z4733 u72 72),Z524,Z524⟩,⟨(R u29 Z1469 29),(R (R Z5772 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z6719,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3385⟩,⟨⟨(R Z774 u80 80),(R Z4863 u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6066 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6887,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z796 16),(R (R Z4919 u62 62) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1788 u39 39),Z6132,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2662 124),Z7054,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z189 u72 72),Z4119,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1142,Z5150,Z1142,Z1142⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6386,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2867,Z7499,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4506 u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,Z5547,Z1304,Z1304⟩,⟨(R u44 Z2255 44),(R Z6572 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3234,(R Z7739 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z560,(R Z4761 u72 72),Z560,Z560⟩,⟨(R u93 Z1499 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),Z6798,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R Z932 u84 84),Z4996,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u44 Z1832 44),Z6188,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2757,Z7203,Z2757,Z2757⟩⟩,⟨⟨Z261,(R (R Z4184 u62 62) u126 126),Z261,Z261⟩,⟨Z1179,Z5247,Z1179,Z1179⟩,⟨(R u103 Z2061 103),Z6428,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2886,(R Z7533 u99 99),Z2886,Z2886⟩⟩,⟨⟨Z472,Z4573,Z472,Z472⟩,⟨Z1380,(R (R Z5645 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u109 Z2317 109),Z6612,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3300,Z7846,Z3300,Z3300⟩⟩,⟨⟨(R u92 Z594 92),(R Z4799 u72 72),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1556 29),Z5992,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),Z6826,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z999 20),(R (R Z5040 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1870 u108 108),Z6238,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2813 u39 39),Z7285,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z297 u72 72),Z4314,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1205,(R (R Z5305 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2154,Z6464,Z2154,Z2154⟩,⟨(R u124 Z2988 124),Z7572,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z503,(R (R Z4688 u62 62) u126 126),Z503,Z503⟩,⟨Z1406,Z5734,Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6680,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3335⟩,⟨⟨(R Z718 u80 80),(R Z4838 u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,Z6028,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z6857,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4044 u62 62) u72 72) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1111,Z5093,Z1111,Z1111⟩,⟨Z1961,Z6286,Z1961,Z1961⟩,⟨Z2846,Z7342,Z2846,Z2846⟩⟩,⟨⟨Z354,Z4378,Z354,Z354⟩,⟨Z1221,Z5474,Z1221,Z1221⟩,⟨(R u44 Z2199 44),(R Z6536 u99 99),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7652 u99 99),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z536,(R Z4739 u72 72),Z536,Z536⟩,⟨(R u29 Z1483 29),Z5785,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2421 109),Z6740,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3413⟩,⟨⟨(R u16 Z780 16),(R Z4869 u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u49 Z2587 49),Z6918,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4932,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,⟨(R Z2677 u84 84),(R Z7086 u99 99),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4134,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1146,(R (R Z5163 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2030,Z6398,Z2030,Z2030⟩,⟨Z2873,Z7504,Z2873,Z2873⟩⟩,⟨⟨Z376,Z4520,Z376,Z376⟩,⟨(R u92 Z1335 92),Z5568,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6584 u99 99),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3260,(R Z7770 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z564,(R (R (R Z4766 u62 62) u72 72) u126 126),Z564,Z564⟩,⟨(R u29 Z1505 29),Z5956,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),Z6805,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z962,Z5008,Z962,Z962⟩,⟨(R u44 Z1836 44),(R Z6200 u99 99),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2772,Z7209,Z2772,Z2772⟩⟩,⟨⟨Z268,Z4211,Z268,Z268⟩,⟨Z1184,Z5263,Z1184,Z1184⟩,⟨Z2070,Z6436,Z2070,Z2070⟩,⟨Z2891,Z7540,Z2891,Z2891⟩⟩,⟨⟨Z483,Z4587,Z483,Z483⟩,⟨(R Z1384 u28 28),Z5671,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2321 109),Z6628,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3310⟩,⟨⟨Z618,(R Z4804 u72 72),Z618,Z618⟩,⟨(R u29 Z1568 29),Z6000,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6840,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3991 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R (R Z5052 u62 62) u126 126),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1924,Z6248,Z1924,Z1924⟩,⟨(R u103 Z2823 103),(R Z7311 u99 99),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z321,Z4336,Z321,Z321⟩,⟨Z1209,Z5422,Z1209,Z1209⟩,⟨Z2179,Z6474,Z2179,Z2179⟩,⟨(R Z3020 u60 60),(R Z7597 u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z508,(R (R Z4703 u62 62) u126 126),Z508,Z508⟩,⟨(R u92 Z1445 92),(R (R Z5745 u62 62) u126 126),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2362 109),Z6692,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3353⟩,⟨⟨Z722,(R Z4852 u72 72),Z722,Z722⟩,⟨(R u92 Z1639 92),Z6038,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2554 113),Z6870,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1122,Z5118,Z1122,Z1122⟩,⟨Z1967,Z6350,Z1967,Z1967⟩,⟨Z2851,(R Z7369 u99 99),Z2851,Z2851⟩⟩,⟨⟨(R u16 Z358 16),Z4406,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1236,Z5488,Z1236,Z1236⟩,⟨(R (R Z2237 u99 99) u108 108),Z6548,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u124 Z3089 124),(R Z7657 u99 99),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z544,(R Z4746 u72 72),Z544,Z544⟩,⟨(R u93 Z1487 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6752,Z2435,Z2435⟩,Z3427⟩,⟨⟨(R u16 Z784 16),(R Z4889 u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1736,Z6086,Z1736,Z1736⟩,⟨(R u49 Z2591 49),Z6947,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4964 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1823 44),Z6156,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2713 113),Z7094,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4148,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1155,(R (R Z5181 u62 62) u126 126),Z1155,Z1155⟩,⟨Z2046,Z6404,Z2046,Z2046⟩,⟨Z2878,Z7510,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4547 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1345 92),(R (R Z5586 u62 62) u126 126),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 Z2299 45),(R Z6592 u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3272,(R Z7783 u99 99),Z3272,Z3272⟩⟩,⟨⟨(R u16 Z570 16),(R Z4773 u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),Z5966,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),Z6815,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z985 u84 84),Z5016,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1857,Z6214,Z1857,Z1857⟩,⟨(R Z2782 u126 126),Z7214,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z281,Z4229,Z281,Z281⟩,⟨Z1195,Z5271,Z1195,Z1195⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2934 113),Z7544,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,Z4649,Z489,Z489⟩,⟨(R u92 Z1390 92),(R (R Z5696 u62 62) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 Z2325 109),Z6660,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z6012,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6847,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4008 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5062,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z6260 u99 99),Z1943,Z1943⟩,⟨(R u103 Z2833 103),Z7317,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z326 u39 39),Z4350,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u20 Z1213 20),Z5437,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2184 u108 108),Z6480,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3031 124),Z7622,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z512,(R (R Z4715 u62 62) u126 126),Z512,Z512⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5759 u62 62) u126 126),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2395 45),Z6702,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3375⟩,⟨⟨Z767,(R Z4858 u72 72),Z767,Z767⟩,⟨(R Z1656 u80 80),Z6054,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2558 113),Z6875,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4094,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1132,Z5138,Z1132,Z1132⟩,⟨Z1973,Z6356,Z1973,Z1973⟩,⟨Z2855,Z7390,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z362 16),Z4446,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1251 u72 72),(R (R Z5508 u62 62) u126 126),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2241 u99 99),Z6556,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7677,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z550,(R Z4751 u72 72),Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,Z6766,Z2469,Z2469⟩,Z3458⟩,⟨⟨(R u16 Z788 16),(R (R (R Z4896 u62 62) u72 72) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1757,Z6098,Z1757,Z1757⟩,⟨(R u113 Z2612 113),Z6959,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 Z793 16),Z4911,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1763,Z6118,Z1763,Z1763⟩,⟨(R Z2649 u60 60),Z7029,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z176,(R (R Z4114 u62 62) u126 126),Z176,Z176⟩,⟨Z1137,(R (R Z5146 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u103 Z2007 103),Z6378,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2860,Z7495,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z367 16),Z4490,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u93 Z1281 93),Z5538,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2249 44),Z6566,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,(R Z7733 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z557,(R Z4757 u72 72),Z557,Z557⟩,⟨(R u93 Z1496 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2485 u80 80),Z6793,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3856,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z926,(R (R Z4977 u62 62) u126 126),Z926,Z926⟩,⟨(R u44 Z1829 44),Z6182,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2737,Z7169,Z2737,Z2737⟩⟩,⟨⟨Z244,Z4176,Z244,Z244⟩,⟨Z1172,(R (R Z5220 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u103 Z2057 103),Z6418,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2883,Z7529,Z2883,Z2883⟩⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨Z1358,Z5632,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6606,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3295 124),Z7810,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4780 u72 72),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R u113 Z2511 113),Z6823,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3978 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z993 20),Z5024,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1867 u99 99),Z6224,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2787,Z7253,Z2787,Z2787⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4247 u62 62) u126 126),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u20 Z1202 20),Z5298,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u44 Z2150 44),(R Z6458 u99 99),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2970 u60 60),Z7558,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z498,Z4674,Z498,Z498⟩,⟨(R u92 Z1395 92),(R (R Z5715 u62 62) u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2334 45),Z6672,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3326⟩,⟨⟨Z688,(R (R (R Z4824 u62 62) u72 72) u126 126),Z688,Z688⟩,⟨(R u93 Z1594 93),Z6022,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),(R Z6853 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4032 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R (R Z5071 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1950,Z6278,Z1950,Z1950⟩,⟨Z2843,(R Z7334 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4363 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u20 Z1218 20),(R (R Z5462 u62 62) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2189,Z6490,Z2189,Z2189⟩,⟨Z3051,Z7647,Z3051,Z3051⟩⟩,⟨⟨Z531,(R Z4734 u72 72),Z531,Z531⟩,⟨(R u29 Z1470 29),Z5774,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2412 109),Z6723,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3386⟩,⟨⟨Z776,(R Z4864 u72 72),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6068 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6909,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z797 16),Z4922,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1789,(R Z6136 u99 99),Z1789,Z1789⟩,⟨(R u124 Z2665 124),Z7082,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4122,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1143,Z5151,Z1143,Z1143⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6390,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2868,Z7500,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4507 u62 62) u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1307,(R (R Z5549 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2257 44),(R Z6578 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3235,(R Z7740 u99 99),Z3235,Z3235⟩⟩,⟨⟨Z561,(R Z4762 u72 72),Z561,Z561⟩,⟨(R u29 Z1501 29),(R (R Z5871 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),Z6800,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z933 u84 84),(R (R Z5000 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1833 44),Z6194,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2763,Z7205,Z2763,Z2763⟩⟩,⟨⟨Z262,Z4187,Z262,Z262⟩,⟨Z1180,(R (R Z5256 u62 62) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2062 103),Z6430,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2888,(R Z7534 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z475,(R (R Z4582 u62 62) u126 126),Z475,Z475⟩,⟨(R Z1381 u28 28),(R (R Z5648 u62 62) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2318 109),Z6616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3307 124),Z7848,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4800 u72 72),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 Z1557 29),(R Z5994 u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z6827,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3983 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1001 20),(R (R Z5045 u62 62) u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6242,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2816 103),Z7307,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z299 u72 72),Z4316,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1206 20),(R (R Z5308 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,Z6470,Z2156,Z2156⟩,⟨(R Z2997 u126 126),Z7575,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z504,Z4689,Z504,Z504⟩,⟨Z1412,(R (R Z5736 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z6682,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3339⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4847 u62 62) u72 72) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u16 Z1626 16),Z6030,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2551 113),Z6858,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5096,Z1114,Z1114⟩,⟨Z1962,Z6288,Z1962,Z1962⟩,⟨Z2847,Z7361,Z2847,Z2847⟩⟩,⟨⟨(R u16 Z355 16),Z4379,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1225,Z5475,Z1225,Z1225⟩,⟨Z2209,Z6538,Z2209,Z2209⟩,⟨(R u124 Z3083 124),(R Z7654 u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z539,(R Z4740 u72 72),Z539,Z539⟩,⟨(R u93 Z1484 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6748,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3417⟩,⟨⟨(R u16 Z781 16),(R Z4870 u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1723,Z6080,Z1723,Z1723⟩,⟨(R u49 Z2588 49),Z6920,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4933,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1820 44),Z6150,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2681,Z7087,Z2681,Z2681⟩⟩,⟨⟨Z194,Z4142,Z194,Z194⟩,⟨Z1147,Z5172,Z1147,Z1147⟩,⟨Z2042,Z6400,Z2042,Z2042⟩,⟨Z2875,Z7506,Z2875,Z2875⟩⟩,⟨⟨Z406,Z4534,Z406,Z406⟩,⟨(R u92 Z1336 92),Z5571,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6586 u99 99),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3261,(R Z7771 u99 99),Z3261,Z3261⟩⟩,⟨⟨Z565,(R Z4767 u72 72),Z565,Z565⟩,⟨(R u29 Z1506 29),Z5958,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2496 49),Z6806,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5010 u62 62) u126 126),Z980,Z980⟩,⟨Z1837,Z6204,Z1837,Z1837⟩,⟨Z2773,Z7210,Z2773,Z2773⟩⟩,⟨⟨Z269,Z4212,Z269,Z269⟩,⟨Z1186,Z5264,Z1186,Z1186⟩,⟨Z2073,Z6438,Z2073,Z2073⟩,⟨Z2892,Z7541,Z2892,Z2892⟩⟩,⟨⟨Z485,Z4604,Z485,Z485⟩,⟨(R Z1385 u28 28),(R (R Z5678 u62 62) u126 126),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2322 109),Z6654,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3314 u126 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4806 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6006,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z6842,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R Z3994 u72 72),Z88,Z88⟩,⟨Z1042,(R (R Z5056 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1936,Z6254,Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z7312,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4345,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1210,Z5427,Z1210,Z1210⟩,⟨Z2180,Z6475,Z2180,Z2180⟩,⟨(R Z3023 u60 60),(R Z7599 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4704 u62 62) u126 126),Z509,Z509⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5748 u62 62) u126 126),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2364 109),Z6694,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3355⟩,⟨⟨Z724,(R Z4854 u72 72),Z724,Z724⟩,⟨(R u92 Z1643 92),Z6046,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u113 Z2555 113),Z6872,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4078,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R (R Z5125 u62 62) u126 126),Z1124,Z1124⟩,⟨Z1969,Z6352,Z1969,Z1969⟩,⟨Z2852,Z7376,Z2852,Z2852⟩⟩,⟨⟨Z359,(R (R Z4414 u62 62) u126 126),Z359,Z359⟩,⟨Z1242,Z5490,Z1242,Z1242⟩,⟨(R Z2238 u108 108),Z6550,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7658 u99 99),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z545,(R Z4747 u72 72),Z545,Z545⟩,⟨(R u93 Z1488 93),(R (R Z5816 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2452 44),(R Z6755 u99 99),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3430⟩,⟨⟨(R u16 Z785 16),(R Z4890 u72 72),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1737,Z6088,Z1737,Z1737⟩,⟨(R u113 Z2602 113),(R Z6950 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z6158,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7106,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4162,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1158,Z5183,Z1158,Z1158⟩,⟨Z2050,Z6410,Z2050,Z2050⟩,⟨Z2879,Z7511,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4548 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1347 92),(R (R Z5606 u62 62) u126 126),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 Z2303 45),(R Z6596 u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3273,(R Z7785 u99 99),Z3273,Z3273⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4775 u72 72),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),Z6817,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3888,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u84 84),Z5017,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,Z6216,Z1860,Z1860⟩,⟨Z2783,Z7215,Z2783,Z2783⟩⟩,⟨⟨Z282,Z4230,Z282,Z282⟩,⟨Z1196,(R (R Z5275 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z6446,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2939 113),Z7545,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨(R u92 Z1391 92),Z5697,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2326 109),Z6662,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4815 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z6014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z6848 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4012 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z5066,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z6264,Z1945,Z1945⟩,⟨Z2835,Z7318,Z2835,Z2835⟩⟩,⟨⟨Z340,Z4352,Z340,Z340⟩,⟨(R u20 Z1214 20),(R (R Z5441 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R Z2185 u108 108),Z6482,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3032 124),Z7625,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z518,(R (R Z4730 u62 62) u126 126),Z518,Z518⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5760,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2398 45),Z6708,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3380⟩,⟨⟨(R Z771 u80 80),(R Z4859 u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6056,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z6876,Z2574,Z2574⟩,Z3726⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,⟨Z1133,Z5139,Z1133,Z1133⟩,⟨Z1974,Z6362,Z1974,Z1974⟩,⟨Z2856,Z7489,Z2856,Z2856⟩⟩,⟨⟨Z363,Z4450,Z363,Z363⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5519 u62 62) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u44 Z2243 44),Z6558,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7680,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z551,(R Z4753 u72 72),Z551,Z551⟩,⟨(R u93 Z1492 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,Z6767,Z2475,Z2475⟩,Z3488⟩,⟨⟨(R u16 Z789 16),(R (R (R Z4899 u62 62) u72 72) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1759,Z6100,Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6974,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z794 16),Z4915,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1786 u39 39),Z6122,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u124 Z2659 124),Z7039,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z182,(R (R Z4115 u62 62) u126 126),Z182,Z182⟩,⟨Z1138,Z5147,Z1138,Z1138⟩,⟨(R u103 Z2013 103),Z6380,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2864,Z7496,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z368 16),Z4492,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u93 Z1286 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2251 44),Z6568,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3216,(R Z7735 u99 99),Z3216,Z3216⟩⟩,⟨⟨Z558,(R Z4758 u72 72),Z558,Z558⟩,⟨(R u93 Z1497 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6794,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3857,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z930 u84 84),Z4981,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,Z6184,Z1830,Z1830⟩,⟨Z2746,Z7174,Z2746,Z2746⟩⟩,⟨⟨Z247,(R (R Z4182 u62 62) u126 126),Z247,Z247⟩,⟨Z1173,(R (R Z5233 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u103 Z2058 103),Z6420,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2884,Z7530,Z2884,Z2884⟩⟩,⟨⟨Z466,Z4566,Z466,Z466⟩,⟨Z1360,(R (R Z5636 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2315 109),Z6608,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3296 124),Z7835,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u29 Z1554 29),Z5984,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),Z6824,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3980 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z995 20),(R (R Z5027 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6226,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2796,(R Z7259 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4248 u62 62) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1203,(R (R Z5301 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u44 Z2151 44),(R Z6460 u99 99),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2975 124),Z7559,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z499,(R (R Z4686 u62 62) u126 126),Z499,Z499⟩,⟨(R u92 Z1396 92),Z5716,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2336 45),Z6676,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3327⟩,⟨⟨Z696,(R Z4829 u72 72),Z696,Z696⟩,⟨(R u93 Z1595 93),Z6024,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),(R Z6854 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4042 u62 62) u72 72) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1107,Z5072,Z1107,Z1107⟩,⟨Z1951,Z6282,Z1951,Z1951⟩,⟨Z2844,Z7340,Z2844,Z2844⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4364 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u20 Z1219 20),Z5464,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u44 Z2197 44),Z6492,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3079 124),Z7649,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z533,(R Z4736 u72 72),Z533,Z533⟩,⟨(R u29 Z1473 29),(R (R Z5781 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6734,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3399⟩,⟨⟨(R u16 Z778 16),(R (R (R Z4866 u62 62) u72 72) u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6070,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6912,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4926,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1791 u39 39),Z6140,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2668 124),Z7083,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z191 u84 84),Z4124,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1144,(R (R Z5155 u62 62) u126 126),Z1144,Z1144⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6394,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2869,Z7502,Z2869,Z2869⟩⟩,⟨⟨Z372,Z4515,Z372,Z372⟩,⟨Z1315,Z5550,Z1315,Z1315⟩,⟨(R u44 Z2260 44),(R Z6580 u99 99),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3237,Z7742,Z3237,Z3237⟩⟩,⟨⟨Z562,(R Z4763 u72 72),Z562,Z562⟩,⟨(R u29 Z1502 29),(R Z5919 u99 99),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6801,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z5002,Z936,Z936⟩,⟨Z1834,Z6196,Z1834,Z1834⟩,⟨Z2764,(R Z7206 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z263,Z4198,Z263,Z263⟩,⟨Z1181,Z5257,Z1181,Z1181⟩,⟨(R u103 Z2064 103),Z6432,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2889,(R Z7535 u99 99),Z2889,Z2889⟩⟩,⟨⟨Z478,(R (R Z4583 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1382 u28 28),(R (R Z5652 u62 62) u126 126),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2319 109),Z6620,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u92 Z605 92),(R Z4802 u72 72),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1564 29),(R Z5996 u99 99),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),Z6828,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3984 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1002 20),Z5047,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6244,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),Z7308,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨(R u20 Z1207 20),(R (R Z5312 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2170,Z6472,Z2170,Z2170⟩,⟨Z2999,Z7577,Z2999,Z2999⟩⟩,⟨⟨Z506,Z4692,Z506,Z506⟩,⟨(R u92 Z1442 92),(R (R Z5741 u62 62) u126 126),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2359 109),Z6684,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3351⟩,⟨⟨(R Z720 u80 80),(R Z4849 u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u28 28),Z6032,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2552 113),Z6862,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4051,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1117,(R (R Z5100 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1963,Z6290,Z1963,Z1963⟩,⟨Z2849,(R Z7364 u99 99),Z2849,Z2849⟩⟩,⟨⟨Z356,Z4396,Z356,Z356⟩,⟨Z1229,Z5477,Z1229,Z1229⟩,⟨Z2215,Z6540,Z2215,Z2215⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7655 u99 99),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z542,(R Z4741 u72 72),Z542,Z542⟩,⟨(R u93 Z1485 93),Z5802,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6750,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3420⟩,⟨⟨(R u16 Z782 16),(R (R (R Z4874 u62 62) u72 72) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1734,Z6082,Z1734,Z1734⟩,⟨(R u49 Z2589 49),(R Z6923 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4935 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6152,Z1821,Z1821⟩,⟨(R u49 Z2682 49),Z7089,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4146,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z5174,Z1148,Z1148⟩,⟨Z2043,Z6401,Z2043,Z2043⟩,⟨Z2876,Z7507,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z408 1),Z4539,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1337 92),(R (R Z5575 u62 62) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z6588 u99 99),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3263,(R Z7775 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z567,(R Z4771 u72 72),Z567,Z567⟩,⟨(R u29 Z1508 29),Z5962,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2498 49),Z6812,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z983 u84 84),Z5014,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u44 Z1838 44),Z6210,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2776,Z7212,Z2776,Z2776⟩⟩,⟨⟨Z270,Z4215,Z270,Z270⟩,⟨Z1190,(R (R Z5266 u62 62) u126 126),Z1190,Z1190⟩,⟨(R Z2082 u72 72),Z6440,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u49 Z2895 49),Z7542,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z486,Z4608,Z486,Z486⟩,⟨(R u92 Z1388 92),Z5687,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2323 109),Z6656,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4807 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z6008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3998 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5060,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1937,Z6256,Z1937,Z1937⟩,⟨(R u103 Z2830 103),Z7314,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4346,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1211,Z5434,Z1211,Z1211⟩,⟨Z2182,Z6476,Z2182,Z2182⟩,⟨Z3025,(R Z7600 u99 99),Z3025,Z3025⟩⟩,⟨⟨Z510,Z4706,Z510,Z510⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5752 u62 62) u126 126),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2385 45),Z6696,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3359⟩,⟨⟨(R u16 Z729 16),(R Z4855 u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u92 Z1645 92),Z6050,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2556 113),Z6873,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3696⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4079,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1127,Z5131,Z1127,Z1127⟩,⟨Z1971,Z6353,Z1971,Z1971⟩,⟨Z2853,Z7386,Z2853,Z2853⟩⟩,⟨⟨Z360,(R (R Z4415 u62 62) u126 126),Z360,Z360⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5497 u62 62) u126 126),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6552,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7659 u99 99),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z547,(R (R (R Z4749 u62 62) u72 72) u126 126),Z547,Z547⟩,⟨(R u93 Z1489 93),Z5839,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6758,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3451⟩,⟨⟨(R u16 Z786 16),(R (R (R Z4892 u62 62) u72 72) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1751,Z6090,Z1751,Z1751⟩,⟨(R u113 Z2603 113),Z6951,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3852,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z4969,Z883,Z883⟩,⟨(R u44 Z1826 44),Z6170,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2720 113),Z7113,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z5185 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z2052 u39 39),Z6412,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2880,(R Z7522 u99 99),Z2880,Z2880⟩⟩,⟨⟨(R u65 Z446 65),Z4551,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1348 92),Z5608,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2305 45),(R Z6597 u99 99),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3274,(R Z7786 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u44 Z574 44),(R Z4777 u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1531 93),Z5976,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6819,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3973 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,(R (R Z5019 u62 62) u126 126),Z988,Z988⟩,⟨Z1863,Z6218,Z1863,Z1863⟩,⟨(R Z2784 u126 126),Z7232,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨Z1198,(R (R Z5283 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u109 Z2122 109),Z6448,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,Z7554,Z2942,Z2942⟩⟩,⟨⟨Z492,(R (R Z4666 u62 62) u126 126),Z492,Z492⟩,⟨(R u92 Z1392 92),(R (R Z5700 u62 62) u126 126),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2328 109),Z6664,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4816 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z6016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6850 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4016 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1082 93),Z5067,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1946,Z6270,Z1946,Z1946⟩,⟨Z2840,Z7319,Z2840,Z2840⟩⟩,⟨⟨(R u103 Z341 103),Z4354,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1215,(R (R Z5452 u62 62) u126 126),Z1215,Z1215⟩,⟨(R Z2186 u108 108),Z6484,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3033 124),Z7629,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z519,(R (R Z4731 u62 62) u126 126),Z519,Z519⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5768,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2409 109),Z6712,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3382⟩,⟨⟨(R Z772 u80 80),(R Z4861 u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6062,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6877,Z2575,Z2575⟩,Z3729⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4102,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1134,Z5141,Z1134,Z1134⟩,⟨Z1975,(R Z6366 u99 99),Z1975,Z1975⟩,⟨Z2857,Z7491,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4462 u62 62) u126 126),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5526,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u44 Z2244 44),Z6560,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7684,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z554,(R Z4754 u72 72),Z554,Z554⟩,⟨(R u93 Z1493 93),Z5853,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2482 u108 108),(R Z6770 u99 99),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3491⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4903 u62 62) u72 72) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1760,Z6102,Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z6976,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3823,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z795 16),Z4916,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1787 u39 39),Z6130,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2660,(R Z7044 u99 99),Z2660,Z2660⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4116 u62 62) u126 126),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1140,Z5148,Z1140,Z1140⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6382,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2865,Z7498,Z2865,Z2865⟩⟩,⟨⟨Z369,Z4494,Z369,Z369⟩,⟨(R u93 Z1293 93),Z5544,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2253 44),(R Z6569 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3233,(R Z7736 u99 99),Z3233,Z3233⟩⟩,⟨⟨Z559,(R Z4759 u72 72),Z559,Z559⟩,⟨(R u93 Z1498 93),(R (R Z5864 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6797 u99 99),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z931 u84 84),(R (R Z4989 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,Z6186,Z1831,Z1831⟩,⟨Z2750,Z7202,Z2750,Z2750⟩⟩,⟨⟨Z255,(R (R Z4183 u62 62) u126 126),Z255,Z255⟩,⟨Z1175,(R (R Z5245 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u103 Z2059 103),Z6426,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2885,(R Z7531 u99 99),Z2885,Z2885⟩⟩,⟨⟨Z471,Z4568,Z471,Z471⟩,⟨Z1375,(R (R Z5641 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u109 Z2316 109),Z6610,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3297 124),Z7844,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z593,(R Z4783 u72 72),Z593,Z593⟩,⟨(R u29 Z1555 29),Z5990,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),Z6825,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3981 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z996 20),Z5036,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6232,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2810 u39 39),(R Z7263 u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z296 u72 72),Z4251,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1204,Z5303,Z1204,Z1204⟩,⟨(R u44 Z2152 44),Z6462,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2986 124),Z7565,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z502,(R (R Z4687 u62 62) u126 126),Z502,Z502⟩,⟨Z1402,(R (R Z5723 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2338 45),Z6678,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨Z715,(R (R (R Z4836 u62 62) u72 72) u126 126),Z715,Z715⟩,⟨Z1604,Z6026,Z1604,Z1604⟩,⟨(R u49 Z2532 49),(R Z6855 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4043 u62 62) u72 72) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1108,Z5092,Z1108,Z1108⟩,⟨Z1954,Z6284,Z1954,Z1954⟩,⟨Z2845,Z7341,Z2845,Z2845⟩⟩,⟨⟨(R Z347 u72 72),Z4374,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u20 Z1220 20),(R (R Z5471 u62 62) u126 126),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u44 Z2198 44),(R Z6534 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3080 124),Z7651,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z534,(R Z4737 u72 72),Z534,Z534⟩,⟨(R u29 Z1474 29),(R (R Z5784 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2420 109),Z6735,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3412⟩,⟨⟨(R u16 Z779 16),(R Z4867 u72 72),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6913,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4931,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨(R u124 Z2671 124),Z7085,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4130,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1145,Z5158,Z1145,Z1145⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6396,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2872,(R Z7503 u99 99),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z373 16),Z4519,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1327,Z5566,Z1327,Z1327⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6582 u99 99),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3258,Z7761,Z3258,Z3258⟩⟩,⟨⟨Z563,(R Z4764 u72 72),Z563,Z563⟩,⟨(R u29 Z1503 29),Z5954,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2494 49),Z6803,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z941 20),Z5007,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u44 Z1835 44),(R Z6198 u99 99),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2770,Z7207,Z2770,Z2770⟩⟩,⟨⟨Z267,Z4210,Z267,Z267⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,⟨Z2890,(R Z7537 u99 99),Z2890,Z2890⟩⟩,⟨⟨Z481,(R (R Z4584 u62 62) u126 126),Z481,Z481⟩,⟨(R Z1383 u28 28),(R (R Z5661 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4803 u72 72),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1566 29),Z5998,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),(R Z6839 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3990 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1005 20),(R (R Z5049 u62 62) u126 126),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6246,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2821 103),Z7310,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z308,Z4334,Z308,Z308⟩,⟨(R u20 Z1208 20),Z5420,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2171,Z6473,Z2171,Z2171⟩,⟨Z3018,(R Z7588 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z507,(R (R Z4702 u62 62) u126 126),Z507,Z507⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5743,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2360 109),Z6690,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R Z721 u80 80),(R Z4850 u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u92 Z1637 92),Z6034,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u113 Z2553 113),Z6869,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1119,Z5117,Z1119,Z1119⟩,⟨Z1966,Z6292,Z1966,Z1966⟩,⟨Z2850,(R Z7365 u99 99),Z2850,Z2850⟩⟩,⟨⟨Z357,Z4402,Z357,Z357⟩,⟨Z1231,(R (R Z5479 u62 62) u126 126),Z1231,Z1231⟩,⟨(R (R Z2236 u99 99) u108 108),Z6546,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7656 u99 99),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z543,(R Z4745 u72 72),Z543,Z543⟩,⟨(R u93 Z1486 93),(R (R Z5809 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2424 109),Z6751,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3422⟩,⟨⟨(R u16 Z783 16),(R (R (R Z4887 u62 62) u72 72) u126 126),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1735,Z6084,Z1735,Z1735⟩,⟨(R u49 Z2590 49),Z6946,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3848,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4960,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,Z6154,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z7093,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4147,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1154,Z5177,Z1154,Z1154⟩,⟨Z2044,Z6402,Z2044,Z2044⟩,⟨Z2877,Z7509,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4546 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1344 92),(R (R Z5579 u62 62) u126 126),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 Z2297 45),(R Z6590 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3264,(R Z7782 u99 99),Z3264,Z3264⟩⟩,⟨⟨(R u44 Z569 44),(R Z4772 u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1527 93),Z5964,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),Z6814,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z984 u84 84),Z5015,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1856,Z6212,Z1856,Z1856⟩,⟨(R Z2781 u126 126),Z7213,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z273,Z4220,Z273,Z273⟩,⟨Z1193,Z5267,Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z6442,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2927 113),Z7543,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,(R (R Z4615 u62 62) u126 126),Z488,Z488⟩,⟨(R u92 Z1389 92),Z5694,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3318⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4809 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z6010,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6846,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4006 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z5061,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z6258 u99 99),Z1940,Z1940⟩,⟨(R u103 Z2832 103),Z7315,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z325 u39 39),Z4348,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1212 20),Z5436,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R Z2183 u108 108),Z6478,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),(R Z7603 u99 99),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z511,(R (R Z4714 u62 62) u126 126),Z511,Z511⟩,⟨(R u92 Z1451 92),Z5757,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u45 Z2394 45),Z6700,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3373⟩,⟨⟨Z741,(R (R (R Z4857 u62 62) u72 72) u126 126),Z741,Z741⟩,⟨(R u92 Z1650 92),Z6052,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u113 Z2557 113),Z6874,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3718⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,⟨Z1128,(R (R Z5136 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1972,Z6354,Z1972,Z1972⟩,⟨Z2854,Z7387,Z2854,Z2854⟩⟩,⟨⟨(R u16 Z361 16),Z4426,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5501 u62 62) u126 126),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2240 u99 99) u108 108),Z6554,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7675,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z548,(R Z4750 u72 72),Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6759,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3452⟩,⟨⟨(R u16 Z787 16),(R Z4894 u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1753,Z6094,Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z6953,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z894 20),Z4974,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u44 Z1827 44),Z6172,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2731,Z7117,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z4168,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,(R (R Z5192 u62 62) u126 126),Z1170,Z1170⟩,⟨(R Z2053 u39 39),(R Z6414 u99 99),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2881,Z7523,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),Z4553,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1349 92),Z5610,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2312 45),(R Z6598 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3284,(R Z7789 u99 99),Z3284,Z3284⟩⟩,⟨⟨(R u16 Z576 16),(R Z4778 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1532 93),Z5978,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R Z6820 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),Z5020,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6220,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2785 u126 126),Z7233,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z291,Z4234,Z291,Z291⟩,⟨Z1200,Z5292,Z1200,Z1200⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨Z2946,Z7555,Z2946,Z2946⟩⟩,⟨⟨Z496,(R (R Z4667 u62 62) u126 126),Z496,Z496⟩,⟨(R u92 Z1393 92),(R (R Z5703 u62 62) u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2329,Z6666,Z2329,Z2329⟩,Z3323⟩,⟨⟨Z671,(R Z4821 u72 72),Z671,Z671⟩,⟨(R u93 Z1592 93),Z6018,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),(R Z6851 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4025 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1083 93),Z5068,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1947,Z6272,Z1947,Z1947⟩,⟨Z2841,(R Z7323 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z342 103),Z4356,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1216,Z5459,Z1216,Z1216⟩,⟨Z2187,Z6486,Z2187,Z2187⟩,⟨(R u124 Z3035 124),Z7631,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z522,(R (R Z4732 u62 62) u126 126),Z522,Z522⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5770,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6717,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3384⟩,⟨⟨(R Z773 u80 80),(R Z4862 u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6064,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6882,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3732⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4103,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1135,Z5143,Z1135,Z1135⟩,⟨Z1976,(R Z6368 u99 99),Z1976,Z1976⟩,⟨Z2858,(R Z7492 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z365,Z4470,Z365,Z365⟩,⟨(R u29 Z1255 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2246 44),Z6562,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7686,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z555,(R Z4755 u72 72),Z555,Z555⟩,⟨(R u93 Z1494 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6771,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3496⟩,⟨⟨(R u16 Z791 16),Z4904,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1761,Z6106,Z1761,Z1761⟩,⟨Z2628,Z6977,Z2628,Z2628⟩,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25396 ok25396)
