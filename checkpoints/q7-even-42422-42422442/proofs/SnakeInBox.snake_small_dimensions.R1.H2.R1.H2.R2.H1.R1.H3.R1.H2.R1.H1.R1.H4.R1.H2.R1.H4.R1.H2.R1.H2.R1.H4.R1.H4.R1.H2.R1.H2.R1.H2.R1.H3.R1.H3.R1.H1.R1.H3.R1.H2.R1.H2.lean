import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1008892088102420496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295834821) (lf 8265105214304626065460) (lf 14295834821) (lf 14295834821)) (node (lf 1892455) (lf 1153030367398641702) (lf 1892455) (lf 1892455))) (node (node (lf 40133315338247) (lf 3457393) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 94568469332008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832771269) (lf 78074452492296) (lf 14832771269) (lf 14832771269)) (lf 132507192090799)) (node (node (lf 44531361898505) (lf 116558702215235) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 8264916051025648255006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307415701) (lf 107761669537806) (lf 119311307415701) (lf 119311307415701)) (lf 16577880247)) (node (node (lf 7896026205551422750854) (lf 963865988708352046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855787295240175770) (lf 7822203208151649861676) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14832803997) (lf 16510222454) (lf 14832803997) (lf 14832803997)) (lf 3285391))) (node (node (node (lf 1335435) (lf 3260743) (lf 1335435) (lf 1335435)) (node (lf 57728185999397) (lf 6420241635954756255760) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 7896107289032050409536) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 972891880533196880) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783085) (lf 1080958479038808108) (lf 106114751783085) (lf 106114751783085)) (node (lf 15973613766) (lf 9002749773083725561864) (lf 15973613766) (lf 15973613766)) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 783715955963707422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717107957927) (lf 8264961087021922041886) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 135249863294996) (lf 119311441748167) (lf 119311441748167)) (lf 16577798361)) (node (node (lf 1286299) (lf 864791194952532022) (lf 1286299) (lf 1286299)) (node (lf 4362592311) (lf 8265006130714777223212) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214430691536) (lf 17181474884) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3244303))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 7822230214356251344912) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745221) (lf 10403086356) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 1153051259327840312) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537279629) (lf 900799095143686160) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 864791194482769974) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 7969885227341442498568) (lf 14027399313) (lf 14027399313)) (lf 141303419347121)) (node (node (lf 12147925139) (lf 1008913529518686238) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 810742494416699432) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 140749300744214) (lf 53332287348809) (lf 53332287348809)) (lf 1108019664322756792)) (node (node (lf 10551960982613777399830) (lf 1008911876090257472) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 8855247898978539700270) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 130857453863016) (lf 1876163) (lf 1876163)) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3342691) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 7896161305839299887120) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311039013061) (lf 15973179502) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175177963) (lf 7969930297422576746566) (lf 16175177963) (lf 16175177963))) (node (node (lf 96216999387271) (lf 13087506472) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 1008922875233304660) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 101164465455116) (lf 16309182611) (lf 16309182611)) (lf 7852679253)) (node (node (lf 47832447049751) (lf 783720897659125804) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 963875879145439272) (lf 499755) (lf 499755)) (node (lf 778333) (lf 11812519974) (lf 778333) (lf 778333)) (lf 17181819070)) (node (node (lf 88255274414894044227608610) (lf 1008923975214694486) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231119024) (lf 8265105211006091182126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315693637) (lf 9002902910864219226148) (lf 7315693637) (lf 7315693637)) (lf 3408175)))) (node (node (node (node (lf 548883) (lf 3506497) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 6420178585559972954128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295801989) (lf 7822284278442500816950) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 1153049059096592422) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318524477583) (lf 116558702215208) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832771213) (lf 90169080578056) (lf 14832771213) (lf 14832771213)) (lf 1974511)) (node (node (lf 1225023080250851336) (lf 117658213859395) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 34638441930791) (lf 7084333437505344225310) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 130851414065166) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577781975)) (node (node (lf 14563860617) (lf 1080959575597277230) (lf 14563860617) (lf 14563860617)) (node (lf 532541) (lf 7084360466799689891884) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 127555697705016) (lf 6376054815) (lf 6376054815)) (lf 3449251))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 7822194185559232315408) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8855392024062220468288) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 1044953872617767000) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206973497100812292) (lf 89620667826192) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132504104607919) (lf 900815593455288366) (lf 132504104607919) (lf 132504104607919)) (node (lf 15973531790) (lf 882802293115224072) (lf 15973531790) (lf 15973531790)) (lf 1657386792662171728)) (node (node (lf 1543675923) (lf 878300893987373086) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 7896071241543333707806) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415255) (lf 1153029266679037972) (lf 135804250415255) (lf 135804250415255)) (lf 17248985305)) (node (node (lf 103914386137229) (lf 1008906383028650038) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309023) (lf 8265042159511796252716) (lf 4228309023) (lf 4228309023)) (node (lf 140752589619408) (lf 135253218738246) (lf 140752589619408) (lf 140752589619408)) (lf 3277077))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 7084369458605781860368) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852041) (lf 11141341222) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 7969885260326791331908) (lf 1925227) (lf 1925227))) (node (node (lf 11610988677) (lf 963849490866135056) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 1008906382558887990) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 7969930263337716285448) (lf 16174948553) (lf 16174948553)) (lf 132506789224625)) (node (node (lf 10537312389) (lf 98966985670696) (lf 10537312389) (lf 10537312389)) (node (lf 1405158271937331240) (lf 1008900880973791272) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 119311441764553) (lf 1153035863883120662) (lf 119311441764553) (lf 119311441764553)) (lf 7852630077)) (node (node (lf 104464276209814) (lf 954873085252239432) (lf 104464276209814) (lf 104464276209814)) (node (lf 175926223028284) (lf 8264961095818015064110) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892515) (lf 17181802604) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 8855401004873196158992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119310502109321) (lf 2097179) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823917) (lf 1153040265150922822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745239183) (lf 95667981148206) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 1080987066341130336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 140749300662284) (lf 48933972254741) (lf 48933972254741)) (lf 13724904574675183108148)) (node (node (lf 12282159251) (lf 864785697394393132) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 963880277192015912) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 127554489745446) (lf 1810643) (lf 1810643)) (lf 2105537)) (node (node (lf 99517413499013) (lf 1080981571400237142) (lf 99517413499013) (lf 99517413499013)) (node (lf 581699) (lf 7379517383576880857140) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1153051257985663012) (lf 6778560549) (lf 6778560549)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 7379409277394614468624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 7896107283534492270646) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 936849889374634040) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907719) (lf 3342711) (lf 9731907719) (lf 9731907719)) (node (lf 131403519221903) (lf 783720903631814700) (lf 131403519221903) (lf 131403519221903)) (node (lf 120960239304844) (lf 107761266884616) (lf 120960239304844) (lf 120960239304844)) (lf 16040943791)) (node (node (lf 97316511015049) (lf 123155772080195) (lf 97316511015049) (lf 97316511015049)) (node (lf 30239992635415) (lf 8264925058224903012382) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 1153022669206519822) (lf 1761367) (lf 1761367)) (lf 16577781975)) (node (node (lf 14564139145) (lf 878307492533633076) (lf 14564139145) (lf 14564139145)) (node (lf 12953559221) (lf 7084369473998944649260) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 135252279214136) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 6641611572038928285712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 8855392028460266979400) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040680) (lf 7305793459875714990136) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9731940491) (lf 711647910458277904) (lf 9731940491) (lf 9731940491)) (node (lf 132503030833297) (lf 1080959578550435886) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 9002839845076273135624) (lf 62127843385361) (lf 62127843385361)) (lf 141303419363565)) (node (node (lf 12013707411) (lf 864777994370547742) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 8265042151815214858270) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068102) (lf 108861718052886) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16443449529)) (node (node (lf 990895282651873428) (lf 900825483422728227) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 135253889826896) (lf 942183) (lf 942183)) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 8855256889685120040976) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125765) (lf 13153894427) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 8560226106682844512324) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603766799) (lf 1008885487811190800) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 963875883843240000) (lf 16308920467) (lf 16308920467)) (node (lf 16174948497) (lf 1153040260990173192) (lf 16174948497) (lf 16174948497)) (lf 9445818464106941382832)) (node (node (lf 14295408773) (lf 109955995164712) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 1008901980485435432) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 101166076067876) (lf 14564384969) (lf 14564384969)) (lf 1711431637323710524)) (node (node (lf 352291) (lf 1080973869248479299) (lf 352291) (lf 352291)) (node (lf 141300197744817) (lf 7896071250339426730030) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 135256305746036) (lf 1990819) (lf 1990819)) (lf 3326247))) (node (node (node (lf 10134610055) (lf 3178861) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 810734804814692382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 891820488761327684) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8707836094666878156880) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911367) (lf 100066027659318) (lf 96217938911367) (lf 96217938911367)) (node (lf 103916265447589) (lf 1008893184392364062) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 7969930265536739541004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547829)) (node (node (lf 14429708439) (lf 1008900885470511148) (lf 14429708439) (lf 14429708439)) (node (lf 1548459) (lf 1080980466318344232) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 12349472824) (lf 1810525) (lf 1810525)) (lf 17248952545)) (node (node (lf 1026915284114751620) (lf 711654512695427088) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 882802295128490022) (lf 15638241445) (lf 15638241445)) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 8855148803294062952464) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 8265105215404137693238) (lf 14430052551) (lf 14430052551)) (node (lf 16577798375) (lf 972885283463430212) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490069641) (lf 3375485) (lf 13490069641) (lf 13490069641)) (node (lf 7010555477762724118670) (lf 900814493943660588) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730823) (lf 129751499767816) (lf 16040730823) (lf 16040730823)) (lf 16040911023)) (node (node (lf 114908697043081) (lf 131954482839664) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730989123407855654) (lf 8264952079822667284510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 107762072190996) (lf 65426780905495) (lf 65426780905495)) (lf 16577896633)) (node (node (lf 972878684649324680) (lf 963877534721294388) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685058205) (lf 8855256905078282829868) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 118760409858116) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3211609) (lf 2483200005) (lf 2483200005)) (node (lf 11745452171) (lf 7895990169053459496976) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 8855446078252865290324) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960214593576) (lf 1153030368606601272) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 86321394720901) (lf 810737552788455440) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080961229026328720) (lf 954862087518715956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1843409) (lf 7969876220142187741192) (lf 1843409) (lf 1843409)) (lf 141303419363505)) (node (node (lf 7748434236364146507923) (lf 963857187447791646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 8855392005370522796062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 1153011674626949142) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 15638143161)) (node (node (lf 34636696838159) (lf 963875879145439267) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564855) (lf 7379508373079091216430) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 130856380121176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 8265006115321614434320) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 13959913552) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584194667) (lf 1153049061109858372) (lf 7584194667) (lf 7584194667))) (node (node (lf 87420906365067) (lf 89620802142238) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864371) (lf 963880281889751112) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 1153055654153191432) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 117110136348821) (lf 123156241842216) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 900819985864507432) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 130852890460196) (lf 14564368585) (lf 14564368585)) (lf 16577847487)) (node (node (lf 1466531) (lf 1008922871206674499) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 8265042160611307880494) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852597349) (lf 140749300858916) (lf 7852597349) (lf 7852597349)) (lf 3391789))) (node (node (node (lf 13355901063) (lf 3162479) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 954849992890810398) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262138234951729288) (lf 1044943975603830854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503521126143666995246) (lf 1153051261475323992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6420178585566483398790) (lf 107215269888064) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936804533563976614036) (lf 7084324430306089467934) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 90169483231246) (lf 117112149942421) (lf 117112149942421)) (lf 1684411689229664342)) (node (node (lf 118208171532435) (lf 819750794189783086) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 14496956504) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 30239724216359) (lf 864776900026302480) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953868501719538221060) (lf 8265042163909842763828) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16443547845) (lf 140749300875302) (lf 16443547845) (lf 16443547845)) (lf 3391803))))) (node (node (node (node (node (lf 286727) (lf 3408193) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 1080949682140479504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 8855401024664405458996) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 1153035864956862502) (lf 7449944167) (lf 7449944167))) (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 11142328850567594819598) (lf 95667980976168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906513093) (lf 6789041405042750504968) (lf 15906513093) (lf 15906513093)) (lf 16175194343)) (node (node (lf 44531361882121) (lf 116561320050772) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424645268) (lf 8855211861385427648542) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 108861181181966) (lf 121510330671253) (lf 121510330671253)) (lf 2023655)) (node (node (lf 10134659209) (lf 963865983540813870) (lf 10134659209) (lf 10134659209)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 1810589) (lf 2097328) (lf 1810589) (lf 1810589)) (lf 3326211))) (node (node (node (lf 1597579) (lf 3293511) (lf 1597579) (lf 1597579)) (node (lf 57727112224777) (lf 6641602564839673528336) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 8265042170506912530496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1098992670099800144) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 810743600907714606) (lf 97318524526737) (lf 97318524526737)) (node (lf 13960265870) (lf 1153011673687425032) (lf 13960265870) (lf 13960265870)) (lf 62129856913489)) (node (node (lf 936845489248256140) (lf 783713201077731358) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015777091751) (lf 8855256897381701435422) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 17181081620) (lf 119311441748119) (lf 119311441748119)) (lf 16577798329)) (node (node (lf 1302683) (lf 900827140072210486) (lf 1302683) (lf 1302683)) (node (lf 4362592303) (lf 8855301941074556616748) (lf 4362592303) (lf 4362592303)) (node (lf 123709823844560) (lf 114362497499206) (lf 123709823844560) (lf 123709823844560)) (lf 3375377))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 7896017190651223769104) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933166948361) (lf 96766955577364) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 1153052358839484472) (lf 15638241481) (lf 15638241481))) (node (node (lf 11611021453) (lf 900827137522073616) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 900819991501799478) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 8560181037701221892104) (lf 16175079633) (lf 16175079633)) (lf 132507057660081)) (node (node (lf 14295408787) (lf 1080950779504255006) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 900814488306286632) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1153022669743390742) (lf 53332287332425) (lf 53332287332425)) (lf 1153056760108089528)) (node (node (lf 10551960982613777399822) (lf 1008913531800387648) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 7084369475098456277038) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 135255500439656) (lf 1876131) (lf 1876131)) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 8265096187314162008080) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 16375513115) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873069) (lf 8560226107782356140102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 94568940011564) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 1080980469271363668) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 135249326424076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7852679221)) (node (node (lf 47832446984199) (lf 810742501865848876) (lf 47832446984199) (lf 47832446984199)) (node (lf 516147) (lf 1008911876090232872) (lf 516147) (lf 516147)) (node (lf 761931) (lf 101166210285606) (lf 761931) (lf 761931)) (lf 16510730430)) (node (node (lf 88255274378863047984037892) (lf 1008923970718318659) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620096901296) (lf 8855401021365870575662) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7315693605) (lf 1153030367264423972) (lf 7315693605) (lf 7315693605)) (lf 3457327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 6641539514444890226704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369543813) (lf 7896071254737473241142) (lf 15369543813) (lf 15369543813)) (node (lf 7986864231) (lf 1153051258119880742) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205152082650513412) (lf 3211639) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221927) (lf 117658213859368) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832672909) (lf 91268592222216) (lf 14832672909) (lf 14832672909)) (lf 16175194287)) (node (node (lf 1225023080250834952) (lf 117660831678550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 31339772698647) (lf 7379481342685233922078) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 135249460641806) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943)) (node (node (lf 12416360585) (lf 819754099167117364) (lf 12416360585) (lf 12416360585)) (node (lf 4094074925) (lf 7822230229749414133804) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 129754720993336) (lf 1843297) (lf 1843297)) (lf 3482023))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 7895981161854204739600) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 8265105220901695832128) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1098997068146311256) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 85771571191824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849681) (lf 954858788983832622) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 936845488643768328) (lf 1712209) (lf 1712209)) (lf 1657386792662138960)) (node (node (lf 3422740499) (lf 819744752982736926) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 8265006123018195828766) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 1153030366190682132) (lf 135804116164807) (lf 135804116164807)) (lf 17248985273)) (node (node (lf 121506572181645) (lf 1008906378532118582) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 17181491270) (lf 843877) (lf 843877)) (lf 3162391))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 7822239221555506102288) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874249) (lf 1441819) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 8560181070686570725444) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611119757) (lf 963849490866397200) (lf 11611119757) (lf 11611119757)) (node (lf 16308936883) (lf 1080963976596946998) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 8560226073697495678984) (lf 14027399313) (lf 14027399313)) (lf 141303419117745)) (node (node (lf 12147990677) (lf 100066497314856) (lf 12147990677) (lf 12147990677)) (node (lf 1405158271937314856) (lf 864786790262095912) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 14564384981) (lf 1153040261929697302) (lf 14564384981) (lf 14564384981)) (lf 208914994790460)) (node (node (lf 104464276209806) (lf 963880284506996808) (lf 104464276209806) (lf 104464276209806)) (node (lf 175926223028280) (lf 8855256906177794457646) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 134156391448686) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 8855446040869469945872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 2097307) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177901) (lf 1153051260267364422) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938911371) (lf 98966986522676) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740197) (lf 774706000279437342) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 1153022669072302092) (lf 64327403610133) (lf 64327403610133)) (lf 16443662549)) (node (node (lf 14429642899) (lf 864785690951942188) (lf 14429642899) (lf 14429642899)) (node (lf 11584834534455200006170) (lf 1008916274136809512) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 130853024677926) (lf 1810587) (lf 1810587)) (lf 17248952545)) (node (node (lf 125906229502117) (lf 1080987066810892384) (lf 125906229502117) (lf 125906229502117)) (node (lf 614467) (lf 7822239241346715402292) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1153052357497307172) (lf 15906709733) (lf 15906709733)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 7822131135164449013776) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 8265042165009354391606) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 972878686393663544) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3449251) (lf 13490004103) (lf 13490004103)) (node (lf 96218744414351) (lf 810742501396086828) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756332327052) (lf 108860778528776) (lf 129756332327052) (lf 129756332327052)) (lf 16040943791)) (node (node (lf 114908697059465) (lf 123158389817440) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 8855220868584682405918) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426915254343) (lf 1153029266276384782) (lf 65426915254343) (lf 65426915254343)) (lf 16577650871)) (node (node (lf 101165137297544) (lf 900827139937992756) (lf 101165137297544) (lf 101165137297544)) (node (lf 12953559213) (lf 7379517379178834346028) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 17181376568) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260681))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1409392645) (lf 1409392645)) (node (lf 11745468587) (lf 6715398548333900709904) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 8855401035659521736776) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 9002893914660080746552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049483) (lf 89619861667856) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607889) (lf 819754098697355316) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192721) (lf 1153022668803866632) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107185)) (node (node (lf 14161191059) (lf 878307491057238046) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 8855337962174994251806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 972895731106496662) (lf 114359276273686) (lf 972895731106496662) (lf 972895731106496662)) (lf 17248887001)) (node (node (lf 990895282651873420) (lf 900825483422752832) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581247) (lf 8855446056262632734764) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 17181573200) (lf 843843) (lf 843843)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 7379562399781945344016) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 13154607172) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1153035866970128452) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603750411) (lf 1008913528579162128) (lf 25840603750411) (lf 25840603750411)) (node (lf 8929043885775664726162) (lf 1008911880117026880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178546321) (lf 1153049057083326472) (lf 132505178546321) (lf 132505178546321)) (lf 1990771)) (node (node (lf 14295670933) (lf 116561319460904) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 900818886352863272) (lf 12953526455) (lf 12953526455)) (node (lf 1777879) (lf 108862657576996) (lf 1777879) (lf 1777879)) (lf 17249001711)) (node (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 106115557171377) (lf 8265006131814288850990) (lf 106115557171377) (lf 106115557171377)) (node (lf 8929278100447367282850) (lf 17181868148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 819742004069449758) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 972885282054144068) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856929839) (lf 1153040265822011472) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10671480967) (lf 107214598799414) (lf 10671480967) (lf 10671480967)) (node (lf 101716973625493) (lf 6420241643651337650206) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726246480931749908) (lf 82472901722126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443416757)) (node (node (lf 12282159239) (lf 1008900880973979692) (lf 12282159239) (lf 12282159239)) (node (lf 1548443) (lf 1008923970718318632) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 13154779204) (lf 6510321749) (lf 6510321749)) (lf 17248952513)) (node (node (lf 1026919682161262724) (lf 774704907478728720) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 936845490657034278) (lf 16443613413) (lf 16443613413)) (lf 3211577)))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 57728185999399) (lf 774698303698042896) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512007) (lf 8855401025763917086774) (lf 13490512007) (lf 13490512007)) (node (lf 15638257863) (lf 140750643134532) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 954857689472204844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027382927) (lf 130851011411976) (lf 14027382927) (lf 14027382927)) (lf 1958063)) (node (node (lf 114910844559501) (lf 89620801191966) (lf 114910844559501) (lf 114910844559501)) (node (lf 93696104730989123407855638) (lf 8855247890182446678046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 118757188632596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001705)) (node (node (lf 118759605059720) (lf 1008905279020490804) (lf 118759605059720) (lf 118759605059720)) (node (lf 12684992669) (lf 7379562415175108132908) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 127556503011396) (lf 123709890961617) (lf 123709890961617)) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 15772016811) (lf 8264925050528321617936) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 8855446079352376918102) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175145191) (lf 1153035866164822072) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743109) (lf 819744752043212816) (lf 95117487743109) (lf 95117487743109)) (node (lf 8855301943827497320592) (lf 963869286773473332) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1974481) (lf 8560172030501967134728) (lf 1974481) (lf 1974481)) (lf 141303419347177)) (node (node (lf 1220629) (lf 963877533244899358) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 8265105202209998159902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 792724803948953622) (lf 1777753) (lf 1777753)) (lf 1153056760913527000)) (node (node (lf 52228882882575) (lf 963875884313002048) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819226783) (lf 7822230230848925761582) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 135254426697816) (lf 1892581) (lf 1892581)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 8855301925681393827856) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906183) (lf 14496235547) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742765) (lf 1153051260133146692) (lf 7315742765) (lf 7315742765))) (node (node (lf 96216999387275) (lf 86871888125982) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412517) (lf 1008916278163537992) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 90169349013516) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 117110136283269) (lf 123151745310760) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515701) (lf 1008906378532012072) (lf 1515701) (lf 1515701)) (node (lf 1777877) (lf 134151425392676) (lf 1777877) (lf 1777877)) (lf 17181884654)) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545776) (lf 7896161322331974303790) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047258181) (lf 1153022670682914852) (lf 7047258181) (lf 7047258181)) (lf 3440941))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 963857192145567774) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262142083443769480) (lf 140750776483867) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648378493627318318) (lf 1153052360986968152) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1187857) (lf 109961632350275) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 7379472335485979164702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237829) (lf 91268994875406) (lf 121510599237829) (lf 121510599237829)) (lf 13798700558169410289718)) (node (node (lf 100615985488007) (lf 878301994572759086) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 6715398563727063498796) (lf 1466539) (lf 1466539)) (node (lf 1843421) (lf 15570698344) (lf 1843421) (lf 1843421)) (lf 3195139)) (node (node (lf 56628540153895) (lf 900805697045331984) (lf 56628540153895) (lf 56628540153895)) (node (lf 11953940559313576148996) (lf 8855337974269622157364) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547813) (lf 1153022670817132582) (lf 16443547813) (lf 16443547813)) (lf 3473723))))) (node (node (node (node (node (lf 548871) (lf 3440961) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 711647908646338576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495621) (lf 8855446060660679245876) (lf 13490495621) (lf 13490495621)) (node (lf 7986815079) (lf 9076770953051996094502) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740061023700435124228) (lf 3539313) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318524510375) (lf 105563585773608) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027366541) (lf 9076437670186895654920) (lf 14027366541) (lf 14027366541)) (lf 16175194343)) (node (node (lf 1224988445433233416) (lf 117658213859363) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499191) (lf 6641611579735509680158) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 114358739402766) (lf 134704470204565) (lf 134704470204565)) (lf 2023639)) (node (node (lf 12416376981) (lf 963877534318641198) (lf 12416376981) (lf 12416376981)) (node (lf 4362575925) (lf 8264925065921484406828) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 108863999754296) (lf 6510338135) (lf 6510338135)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 57728185999369) (lf 7084324422609508073488) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8855337980866691924032) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1107999869354557520) (lf 16577781959) (lf 16577781959))) (node (node (lf 765696608578928779) (lf 3539325) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 132503030849709) (lf 819750800162471982) (lf 132503030849709) (lf 132503030849709)) (node (lf 130855843971214) (lf 9002758780282980319240) (lf 130855843971214) (lf 130855843971214)) (lf 62129722695761)) (node (node (lf 936845489248256136) (lf 878297595452440606) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 101717107859607) (lf 7379562407478526738462) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415303) (lf 7674674278363839266836) (lf 135804250415303) (lf 135804250415303)) (lf 16577667257)) (node (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 7822320301741961707564) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 118760544075846) (lf 140752589652184) (lf 140752589652184)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 8264952072126085890064) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259970569) (lf 10403102742) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 1153055657374416952) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049477) (lf 954852740864573456) (lf 95118293049477) (lf 95118293049477)) (node (lf 7717969971) (lf 954863187030343734) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 9002902895471056437256) (lf 15101206673) (lf 15101206673)) (lf 141303419314385)) (node (node (lf 117108525670547) (lf 94568939094056) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953542185) (lf 954857684640038952) (lf 35737953542185) (lf 35737953542185)) (node (lf 1549287205854937160) (lf 1153029266813255702) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1153055660596461752)) (node (node (lf 855771350710796430) (lf 1080969471201927232) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 7822239238048180518958) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 17181769832) (lf 1925351) (lf 1925351)) (lf 3260709))) (node (node (node (lf 4764917767) (lf 3211625) (lf 4764917767) (lf 4764917767)) (node (lf 130303739076749) (lf 8855391997673941401616) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 16509747227) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726061) (lf 1153035867104346182) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938927759) (lf 107213927710764) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 1008923974744932438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 17181016076) (lf 1744981) (lf 1744981)) (lf 7852564533)) (node (node (lf 10256777044238822162438) (lf 810742495423397932) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 516139) (lf 1080969471201902632) (lf 516139) (lf 516139)) (node (lf 761883) (lf 108862791794726) (lf 761883) (lf 761883)) (lf 2105585)) (node (node (lf 88255274414891845003001860) (lf 1008923977362178134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 8855446057362144362542) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 1153040262869221412) (lf 7852564549) (lf 7852564549)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 6715326490739862650896) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670170696942895236) (lf 8265006136212335362102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1153055656166457382) (lf 7449927751) (lf 7449927751))) (node (node (lf 9740205152083120300038) (lf 3252619) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 105015240155279) (lf 123155772080168) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906414733) (lf 11812274184) (lf 15906414733) (lf 15906414733)) (lf 16175194287)) (node (node (lf 79724190736521) (lf 123155772080163) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 7822203200455068467230) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 17181032462) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577650871)) (node (node (lf 14563844233) (lf 864790095440904244) (lf 14563844233) (lf 14563844233)) (node (lf 499765) (lf 8264952087519248678956) (lf 499765) (lf 499765)) (node (lf 53332690018385) (lf 130854232637496) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3424597) (lf 1409359877) (lf 1409359877)) (node (lf 7181017131) (lf 8264916043329066860560) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 8855401031261475225664) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 140751985311832) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 107212853870608) (lf 86321394720907) (lf 86321394720907)) (node (lf 106114751766673) (lf 963865988238589998) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 972874285662797832) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792527921232)) (node (node (lf 5570224147) (lf 878301993499017246) (lf 5570224147) (lf 5570224147)) (node (lf 135801968418967) (lf 8855301933377975222302) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1153040261795479572) (lf 118211661586583) (lf 118211661586583)) (lf 16443580633)) (node (node (lf 846763051944411276) (lf 1008913531129298998) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 8265096202707324796972) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 118761215164496) (lf 942181) (lf 942181)) (lf 3211543))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 7896026197850478526480) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745161) (lf 1441947) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 1153030369411907652) (lf 7315742763) (lf 7315742763))) (node (node (lf 6346382602072256233604) (lf 963877532305375248) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 900825489059938368) (lf 12282388627) (lf 12282388627)) (node (lf 16175079633) (lf 1153035862943596552) (lf 16175079633) (lf 16175079633)) (lf 9445818464107210014928)) (node (node (lf 14295474325) (lf 105564055535656) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 954858784151683112) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 91270471270436) (lf 14564384981) (lf 14564384981)) (lf 208914994659388)) (node (node (lf 303139) (lf 1008916274136809539) (lf 303139) (lf 303139)) (node (lf 175926223011896) (lf 7379562416274619760686) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925315) (lf 135255903092846) (lf 1925315) (lf 1925315)) (lf 3260711))) (node (node (node (lf 11208302727) (lf 3391851) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 774706007795662878) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128107668971721) (lf 140748495478820) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676909) (lf 1153055658313941062) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480971) (lf 107214464581684) (lf 10671480971) (lf 10671480971)) (node (lf 99517816152213) (lf 783713199668396062) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 1153029266142167052) (lf 64327135043605) (lf 64327135043605)) (lf 16443662517)) (node (node (lf 10671546503) (lf 954857684640227372) (lf 10671546503) (lf 10671546503)) (node (lf 1564861) (lf 1080973869248479272) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 135251071254566) (lf 1728667) (lf 1728667)) (lf 17248952513)) (node (node (lf 810742502000967812) (lf 1080987063388209219) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 680003) (lf 8264961099116549947444) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1153055656032239652) (lf 16443580645) (lf 16443580645)) (lf 3424567)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 7895918111459421437968) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 8855337975369133785142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 1107986675215024184) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971407) (lf 819749700650844204) (lf 131403384971407) (lf 131403384971407)) (node (lf 129757137731724) (lf 118756383326216) (lf 129757137731724) (lf 129757137731724)) (lf 1958119)) (node (node (lf 114910844559503) (lf 131952335356016) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424633159703) (lf 7084360459103108497438) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 11812372500) (lf 48934106488855) (lf 48934106488855)) (lf 17249001717)) (node (node (lf 118757323341960) (lf 954862082686738484) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559197) (lf 7822239236948668891180) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348688) (lf 108864805060676) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 11611234443) (lf 7084333429808762830864) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 8265105231896812109908) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 1153029269094957112) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10537246859) (lf 774708755769425936) (lf 10537246859) (lf 10537246859)) (node (lf 864788446912544912) (lf 864790094971142196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513271052884049936) (lf 7305793433487435923464) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 132507192074449)) (node (node (lf 12013723795) (lf 900806791725080606) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 7896161313535881281566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270019068054) (lf 135249997512726) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 17248886969)) (node (node (lf 8117414155484147122316) (lf 900827140743299136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 127557845188696) (lf 942187) (lf 942187)) (lf 3408159))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 7822284257551779889168) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 13288128539) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857723322538) (lf 8560262135479863541828) (lf 130857723322538) (lf 130857723322538))) (node (node (lf 9961448974183116652550) (lf 1080953530431176720) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 1080969474155085888) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1153051256106614792) (lf 5839167571) (lf 5839167571)) (lf 7986913395)) (node (node (lf 99516339626117) (lf 117653516083240) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 1008905279020367912) (lf 1515703) (lf 1515703)) (node (lf 15101272277) (lf 114360215797796) (lf 15101272277) (lf 15101272277)) (lf 17249001663)) (node (node (lf 1368227) (lf 963886874261880899) (lf 1368227) (lf 1368227)) (node (lf 141300197728433) (lf 8855301942174068244526) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876069) (lf 17181884534) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 864778000343236638) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443769540) (lf 1044942876092203076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856897071) (lf 1153049061915164752) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11745222791) (lf 105564056289344) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025317) (lf 6641602572536254922782) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 6789077437138304417806) (lf 119311307530437) (lf 119311307530437)) (lf 1103514964915290292)) (node (node (lf 14429642887) (lf 878300895061114926) (lf 14429642887) (lf 14429642887)) (node (lf 1564851) (lf 1080981565829988392) (lf 1564851) (lf 1564851)) (node (lf 794717) (lf 13288996934) (lf 794717) (lf 794717)) (lf 17248821441)) (node (node (lf 8412526040113556504708) (lf 810733704497758224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 972874287676063782) (lf 15906676933) (lf 15906676933)) (lf 3277113)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 900799095143464976) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 8855446061760190873654) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257831) (lf 972886382975057990) (lf 15638257831) (lf 15638257831))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 8781505959783715651726) (lf 963864888726962220) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730767) (lf 135249057988616) (lf 16040730767) (lf 16040730767)) (lf 1974385)) (node (node (lf 114910844559497) (lf 774708756708950046) (lf 114910844559497) (lf 114910844559497)) (node (lf 93696104703966975552176150) (lf 7084369466302363254814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 130851816718356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17249001689)) (node (node (lf 118759605043336) (lf 1008913530995081268) (lf 118759605043336) (lf 118759605043336)) (node (lf 864795044384964764) (lf 7822284272944942678060) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345474265) (lf 134153572876356) (lf 141302345474265) (lf 141302345474265)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3293529) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 6715425569931664982032) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 10402988040) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1153040264211398712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940485) (lf 864780748316999696) (lf 9731940485) (lf 9731940485)) (node (lf 1080969475564880016) (lf 1008905283047260212) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1712273) (lf 1153029265873731592) (lf 1712273) (lf 1712273)) (lf 132507057856721)) (node (node (lf 10182981059645083369476) (lf 1008893184392323102) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1515577) (lf 8855401012569777553438) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 828759098526203926) (lf 53332287348821) (lf 53332287348821)) (lf 1153056760913526968)) (node (node (lf 10551816850382935736334) (lf 963875879145463872) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564847) (lf 7896017207143898185774) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 17181638744) (lf 1925349) (lf 1925349)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 103915728511117) (lf 8265042144118633463824) (lf 103915728511117) (lf 103915728511117)) (node (lf 119310502125705) (lf 14496784472) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194605) (lf 1153052359644790852) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956875) (lf 107212988186654) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 1080973872201597000) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 91268860657676) (lf 16309215443) (lf 16309215443)) (lf 1108019665060905138)) (node (node (lf 7822230220957683957892) (lf 123158389325864) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581241) (lf 1080963973643681832) (lf 1581241) (lf 1581241)) (node (lf 1843417) (lf 135250937036836) (lf 1843417) (lf 1843417)) (lf 140753999085758)) (node (node (lf 29140078370853) (lf 1080980466318344259) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8265096203806836424750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258149) (lf 7305793448880598712356) (lf 7047258149) (lf 7047258149)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852390) (lf 1008893188419354654) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8560262142083443753096) (lf 1044953871208480856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175194347) (lf 1153055659521900632) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 109964250284104) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 7822194193255813709854) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237781) (lf 11812323342) (lf 121510599237781) (lf 121510599237781)) (lf 2023667)) (node (node (lf 118208171532423) (lf 878307492130979886) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 7084333445201925619756) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 15839133804) (lf 15101304989) (lf 15101304989)) (lf 3219847)) (node (node (lf 56628540203047) (lf 954848892573876240) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 8265096207105371308084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 1153029267886997542) (lf 15369543845) (lf 15369543845)) (lf 3506491))))) (node (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 100617059360903) (lf 6346391609265000529936) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 7379562420672666271798) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1153040263003439142) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 3195253) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015240155303) (lf 109961632350248) (lf 105015240155303) (lf 105015240155303)) (node (lf 15906611409) (lf 1153003977105915912) (lf 15906611409) (lf 15906611409)) (lf 132507192058031)) (node (node (lf 1225023080250851340) (lf 117658684194902) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796967) (lf 6715398556030482104350) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 127552879132686) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023607)) (node (node (lf 12416376969) (lf 1008901980485607470) (lf 12416376969) (lf 12416376969)) (node (lf 4362575917) (lf 8855220876281263800364) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 114361557975096) (lf 6510338079) (lf 6510338079)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786378424328) (lf 7379472327789397770256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 8265096213702441074752) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 140751448440912) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 106114751783057) (lf 864786796436258862) (lf 106114751783057) (lf 106114751783057)) (node (lf 15973613710) (lf 1153012773199069192) (lf 15973613710) (lf 15973613710)) (lf 1657386792662171752)) (node (node (lf 936845489248239752) (lf 810734798842003486) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441649815) (lf 1153022669609173012) (lf 119311441649815) (lf 119311441649815)) (lf 17248985321)) (node (node (lf 1269899) (lf 963877534855512118) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 127556637229126) (lf 140752589652176) (lf 140752589652176)) (lf 3522833))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 8855247882485865283600) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333810761) (lf 11007123492) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 7674737355146901635140) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10537246853) (lf 954870333050617872) (lf 10537246853) (lf 10537246853)) (node (lf 12282405043) (lf 963870386285101110) (lf 12282405043) (lf 12282405043)) (node (lf 16174948497) (lf 1153030365385375752) (lf 16174948497) (lf 16174948497)) (lf 141303419314353)) (node (node (lf 117110136283283) (lf 95668450738216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405154423445291048) (lf 963864884028997672) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549291054346960968) (lf 1153030366324899862) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 7852630109)) (node (node (lf 87421510402190) (lf 954873077803057219) (lf 87421510402190) (lf 87421510402190)) (node (lf 1441187619047702584) (lf 7896026214343152943150) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 135255768875116) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 8265105194513416765456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906181) (lf 16510050422) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177957) (lf 8560262136579375169606) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671497359) (lf 95668451639342) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337380) (lf 1080981568782991446) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 1153011673955860492) (lf 64327403610181) (lf 64327403610181)) (lf 7852433461)) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 516123) (lf 954873077803057192) (lf 516123) (lf 516123)) (node (lf 12765570287955020955674) (lf 114360350015526) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 2105569)) (node (node (lf 88255274414894044026257412) (lf 1080981565829988419) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 7084369478396991160372) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1153049058962374692) (lf 7852564517) (lf 7852564517)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 7084261372214724771856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 8855301946572114755638) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 882806693846089784) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152083120300036) (lf 3309943) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131404458762415) (lf 131951865233448) (lf 131404458762415) (lf 131404458762415)) (node (lf 129757137731780) (lf 101164197019656) (lf 129757137731780) (lf 129757137731780)) (lf 1958123)) (node (node (lf 97316511015053) (lf 123156242333792) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508503) (lf 7895990176750040891422) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 1153011674090078222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577880279)) (node (node (lf 14564139157) (lf 864790088998453300) (lf 14564139157) (lf 14564139157)) (node (lf 499757) (lf 8855247897879028072492) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 134152767569976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 7181033515) (lf 8855211853688846254096) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852103) (lf 8855446067257749012544) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960349040712) (lf 140753864360052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95117487743115) (lf 734173610343907344) (lf 95117487743115) (lf 95117487743115)) (node (lf 132504104607917) (lf 1008901984512376878) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 140749300629512) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107241)) (node (node (lf 10134659219) (lf 864780749256523806) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 7822320294045380313118) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 11812388886) (lf 135804116066455) (lf 135804116066455)) (lf 16443580601)) (node (node (lf 990878240020267148) (lf 1080963977066709046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 8855392013067104190508) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 130855843250256) (lf 827427) (lf 827427)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 8264961079325340647440) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 12349300792) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535279146) (lf 7969930296323065118788) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 954868684588482624) (lf 16308953267) (lf 16308953267)) (node (lf 15101206673) (lf 8560262102494514708488) (lf 15101206673) (lf 15101206673)) (lf 9445818464107209818288)) (node (node (lf 12147925125) (lf 109962102112296) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 963865983540641832) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 11812503588) (lf 15101272279) (lf 15101272279)) (lf 208914457788476)) (node (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 106115691389105) (lf 7822284274044454305838) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925283) (lf 17181818990) (lf 1925283) (lf 1925283)) (lf 3309863))) (node (node (node (lf 13355786375) (lf 3457387) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 783713207050420254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 17181311131) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080994218402152620) (lf 8560262142076933308496) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222795) (lf 100066498150454) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573477) (lf 864777994169024542) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 1153030365653811212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443547861)) (node (node (lf 12282224791) (lf 963864884029186092) (lf 12282224791) (lf 12282224791)) (node (lf 1548467) (lf 963886874261880872) (lf 1548467) (lf 1548467)) (node (lf 14765670554) (lf 17181229094) (lf 14765670554) (lf 14765670554)) (lf 17248821441)) (node (node (lf 1026919682631049378) (lf 1080987068958376032) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 8855256909476329340980) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 828759099599945766) (lf 15638241477) (lf 15638241477)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 8264852992934283558928) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 8855392018564662329398) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 140749837828152) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004101) (lf 3219847) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 864785696924631084) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137633420) (lf 127552476479496) (lf 129757137633420) (lf 129757137633420)) (lf 16040911023)) (node (node (lf 97316510998665) (lf 131951865233475) (lf 97316510998665) (lf 97316510998665)) (node (lf 93694038668630720082395158) (lf 7896017198347805163550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 101165002326036) (lf 65426915254295) (lf 65426915254295)) (lf 16577896681)) (node (node (lf 118759605059732) (lf 963869282075697204) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685058221) (lf 8264961094718503436332) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 114362363281476) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (node (lf 15772000427) (lf 7822203192758487072784) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 8855401042256591503444) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960348811304) (lf 9002902921859335503928) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11610988683) (lf 783715955024183312) (lf 11610988683) (lf 11610988683)) (node (lf 1080969475564880044) (lf 900818891990171700) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712329) (lf 7674728314962298044424) (lf 1712329) (lf 1712329)) (lf 132507192074417)) (node (node (lf 14161207443) (lf 954849988058832926) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 8265096195010743402526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004270018969750) (lf 17181098006) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 17248755897)) (node (node (lf 1302559) (lf 954868679756505152) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7084360467899201519662) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 129756868477016) (lf 942147) (lf 942147)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 7896071233846752313360) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 13288824902) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 1153040265016705092) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 1080971122617221136) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579237) (lf 954873082634993736) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430150867) (lf 1153052355618258952) (lf 14430150867) (lf 14430150867)) (lf 7852679219)) (node (node (lf 117108525670533) (lf 117660831105064) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 1080962874132037672) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 127554355527716) (lf 14564368585) (lf 14564368585)) (lf 17248936127)) (node (node (lf 1400995) (lf 963886881576763476) (lf 1400995) (lf 1400995)) (node (lf 141300197695665) (lf 7822320302841473335342) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315726437) (lf 1153012775078117412) (lf 7315726437) (lf 7315726437)) (lf 3375405))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 900806797362266142) (lf 61026049810471) (lf 61026049810471)) (node (lf 7969930299079227113608) (lf 972886381565771846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648379043718709350) (lf 1153055658985029712) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 11745353871) (lf 105563585798208) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 6715389548831227346974) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 8559964868217642598414) (lf 119311307530389) (lf 119311307530389)) (lf 2023543)) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 1564843) (lf 1080987063388209192) (lf 1564843) (lf 1564843)) (node (lf 761941) (lf 13960085584) (lf 761941) (lf 761941)) (lf 3162371)) (node (node (lf 1368103) (lf 819740903752515600) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266882) (lf 7896107282434980642868) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906676901) (lf 1107982276497424422) (lf 15906676901) (lf 15906676901)) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 31338833158153) (lf 1008885487810969616) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 7822320312737077985344) (lf 15503909063) (lf 15503909063)) (node (lf 16577847527) (lf 140750777352262) (lf 16577847527) (lf 16577847527))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1008900885000749100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040648847) (lf 17180983304) (lf 16040648847) (lf 16040648847)) (lf 62129856946281)) (node (node (lf 936828446616682632) (lf 774706001822973982) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 7896026205547059920926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 134150351650836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249001657)) (node (node (lf 253979) (lf 1080971125033140276) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 7896071249239915102252) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 135253084520516) (lf 141302345441489) (lf 141302345441489)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 7084360451406527102992) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 10403037198) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1153049060304551992) (lf 15638257865) (lf 15638257865))) (node (node (lf 95118293082253) (lf 864770297789153296) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564863632) (lf 1080962877085319220) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16174948553) (lf 7674737322161552801800) (lf 16174948553) (lf 16174948553)) (lf 132507057856689)) (node (node (lf 10537312403) (lf 1008893184392585246) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 8855446048566051340318) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1107982275423682582) (lf 48934106603593) (lf 48934106603593)) (lf 1153056760913395896)) (node (node (lf 10551960965571011592206) (lf 1008911880586788928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564831) (lf 8264952088618760306734) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 129757942218856) (lf 1990885) (lf 1990885)) (lf 3178789))) (node (node (node (lf 1543626759) (lf 3260771) (lf 1543626759) (lf 1543626759)) (node (lf 130304812916909) (lf 8855337954478412857360) (lf 130304812916909) (lf 130304812916909)) (node (lf 128106595147913) (lf 15570526312) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429734148749317144620) (lf 1153055658179723332) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365063) (lf 10940022824) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864357) (lf 963886878959517780) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 11812306956) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 1237015) (lf 131952334995496) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 900825483422728232) (lf 516157) (lf 516157)) (node (lf 1777865) (lf 17181212708) (lf 1777865) (lf 1777865)) (lf 17181884606)) (node (node (lf 29140078338053) (lf 1080980471888609364) (lf 29140078338053) (lf 29140078338053)) (node (lf 1153027620231151792) (lf 8855392014166615818286) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852630117) (lf 1153029267752779812) (lf 7852630117) (lf 7852630117)) (lf 3359023))) (node (node (node (lf 22541129293831) (lf 3408241) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328842320922066958) (lf 1080950782457413662) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1486246156182241290) (lf 5534662808028219293704) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175194347) (lf 1153055660864077932) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 116559172567124) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 7895981169550786134046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 101164599672846) (lf 134704738771141) (lf 134704738771141)) (lf 16577880279)) (node (node (lf 118209782210711) (lf 900827139535339566) (lf 118209782210711) (lf 118209782210711)) (node (lf 1400987) (lf 7379481350381815316524) (lf 1400987) (lf 1400987)) (node (lf 1810645) (lf 15973351534) (lf 1810645) (lf 1810645)) (lf 3227907)) (node (node (lf 88858040197222780681601030) (lf 963856091828633616) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11953940565910645915652) (lf 8855392017465150701620) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003074085041038983332) (lf 9002902911963730853926) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p27882 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34127bec46708193dee4118f7104013de63cb87ff104a3cc2308c3e90c22144c20a4f7785163c2a7bac3bf03911fc643486348f9b0c2c17087f10f990976006801d0bf213fc206425384ba094c1c04f739d9a20727b8c84b0f9d3dbe2eb86349edb18d47b5cf0f10c53da61f385e509ce0ff278bc3f108aa3c5a7b3c54d1ecb135c29a4f6389d20ff278cc5f909fe3c6274dc3ef1d353d867a6805d1d3b21a43cac08b0677212c3ca433986720dd419d488d839a3a723e6c1cf0f991e8644687a090fb149c21147cd8c12018c10147af839e04a4185820302ca1f3443e87ae860713142d142ff86060dbc17f4f5f883214c2765c07b1d953d760a685810a153d6e26185a69eb316e437c885d112e222a7abc6890eb53b5e1de8ed69eab1c1c7864f5383a601240f64f51874a161c1f14f4f91421f7644187dc9e9b181c31a4f4b84560a027a4c5fd03e913e627c856e9e8712cc2ba8f429e8f02840664f4581da009a7a1c65d10fd3d061da833290d71ffc4354f3f8bea220279ec6b90e89078e0e68035048a078a79dc0a101f13ad60d18eb50add08460ea862704213ce626f85308fdb224c3f641cb8776072a0d9c1a103653cde26c86dc910f225c4434f3583ae08d40134f2180ba3c8240dc30d04051de63c787791036104a799c01b0ba53cc630a841387d2104a797c3e900ce1052796c7c5111321f44444f2b858e0e02291c1d50c46174a09bc1370a46138a794c62300da0832793c0691b5d1f063e08f25912e1e42791ce9710c53c861f4841301123c7e40d88950f1d3c762778f1b913e20b6449882c9e330fbc2348f17808a103278ac36b1002229c3fb4f13839a3b140f3489b87460f123c3c89b0f0e213c2c94f1187121d2a1fdc3e707f53c3e44a881a9e0b353c6bd82171ac13bf62b584909df307340f14ef7871a1d2a760c3e70bb610f41fd4e9d85ba177401c81e49d07176c22086348fe30d1c3e5c7cb112a1fc26d7c233014603e26c2c3bf0ec135961db8e9c87c70f8c2c94d538afe10042484d338e261d7a684c3b30dfa340e3b4875e8efb0e8c780477b871215d42c286cb8b2a0f8e1e483e190aa215c40441c9834607221a4c3b30ec10cbe28f87890f6d0cae347876106ee1952150c1d3008617ec17a81f284130f8c1b683e08103002c3be877a80ff0a847414055877a1d8a001c05900b6017402b80fb00fe040c77c80811b46340c6988d751aca01541448f0b1b4e07541048325065e0cac6c280030d9636aa001cc570006000415e82b9078208fc1c9834907021fcc128877d1aa61f04683c5dd03c533ce0ea820c8103040c02c8057010234cc24d8cf29a0b075478740818206017402b80811a0e341476f8dae9a0f020402b849b09323422040c10300b6015c02a80811aee34146b382891a030754314820c8103016c02b80551dee020477e8d011e16126c6834d0183aa18a41448d071d823c12040c05b00ae020477e867100aa3b54198832f0ec5020677b807f0102016c02b8d011df93c3e192820e9a030a2431481d507e2015468084231d8305dc1074d01889e3b046804f0d87721d72785c1d50c3a0832784c0a3052603e2783c57f09293c161f884570c36108a781c2c706693c061c483c890771f243f947818f0220ec2a247f590fa1fd277ccef9060a016c02e805700aa340c6ba8d6505123bfe0ea82089df3040c02d80571df2359c77ec49b19f53bee240856e9df3015418281d51d953bde081805d00ae3b6a77ac4d70add3bce2bf856e9de33bc431a4879912a21e2778c7c910c9205e42588169ddf1b2415e47c9912e1f023c2c7850f9102960d380a4850b0a1c14283808f6721f441d478d8f7a16543c6885882af055c3d94eed909a1652775c2110c46189c3b14ee98c4e083a773c1d50421387620c8e1c879b15f41e64ee5873606c20abc8a7109905160ab8145004d3b8e0a18151004d06c62c081b09dc315fc2844edf893a127c6d14edd906a165276dcd7719fa126c6ba4ed9896e35da0e5c1a301ee072a764c1a11d913b5e34d87609dab075431482109da712dc2484ed18cae09223cdc88d0f353b063018ec09d8f06847634ecf827a20543d4c87d0f5121d644688748fd31e343f44ecd912e2042765c629041d20c645388308fb322743ec48359d16213a3c4c78910693b262c18ec7872a06ca762c81710961f1a761c811112e20e2740c5831d013b0600280010bb60fec31a8ebf9022225c43248818ca219ba0adc15b0812143a3c5c78b11013a0e1c983d886af0d5c7414ebd83ae07641c04ebb846609b275cc7cb112a203a75bc2171ab93a7e1d08e9e8fab3a941e242318ef21f541184eb5826e07223f2c89d0fc93ace1f9856e9d63135428f4eaf819207a41374ead8cba0932755c65d0e9d3aa61638ea784660e5c1c04ea59d16200a751c39902960f2a750c1f91ac13a7e161831a9d3b068c0b781c89d3717e42064e998f7e3a5e44a87ca9d2b029c0834e9381a233f2405c78d1015216e3bc885b0b711f8e44187e28fbf229c3ef4e91825e009a747c1a303953a3626b850a90ff1aa43a7887f1d17227444d4e89833e0e941e481c31d0f2004742c8a70f651eee42b87ba9d070e441ec4e818342032c1e6c39b036506c60d0814d03610f2e0d081b086bf0f341af83ca8b33067c2c383a50381165e2cc85610b2d) (q (ReplayFast.packedGroup 6 0x4e280dc1691e694066021806d2025405e2f881f0a02b00f42f483fd05ba20643c281e487fb13a41fe4fd59faa18ca809c61d0be240467c48cf303e63aa40f8500f8bfa07ca005c79b00154036238900b8d92191a804c5fd03e1401e12c81f0904320f428a87818f0220827dbc129013e00cc1f48fb71079401644685dd1de1400e022809a8f071e0c4128416a00301bc22f809a9fff1ea43e24ffd808a11ac04d4ffb82960e647fcc58307953fde31988651feb3b341fd4ff38bba18d27f8c82310d23fbe3048fd09fdb1efc0f24eeb8c1208741004ecb80b608747d643f980760fe214bc2970c463b9a44ac297112913f67758ec089ef13f427b483d80ca3b2a25ac037096920ae2c988298ff6213a25ac4b5105620a47668f0f10793fae16382f89fd3189c6794fe7859e3cda7f2c23b0ba53dce7b98f92913b01b444e4fe39d7e18ba7f0c3b107bd3f7e1eb86b905793f761b881b29fb717643174fd98bae1a943174f9f80c63e7a7ebc3af07b9151e2a3880c9ed7104c3518f6a9fab218c7e9cf0f1e613db630384130bb63db27e8c5db0c693b0e76183f69f9f15ec2474147828e04e27e6c5d90c693b0601b8ec09f9717941fe4fc9806e0fea7e3c39507953f161db81c49f8700fc04d4f2980da026a31cc583035d18de1458f288b5718e42d586369f8317d424a4e9b8a0a3a6a7d3c06f10dd3dee42584a4907b20f41fd4f638d5e191a775cebf1dd53d8674281c09dd7176c31946218c42108a774c3311a990fe627483f89d5b1ae415b4e9f815a009a683c57b0b4d229e3e88200913b129444bc28b112b188c6794893877e3a3a441c629084521be30d842290db10e47b048618c1a3dea42fc1d51dd5215e1c78eac90ab01cc774484b8c2e3e9a047c30d011d16be03185ae90930734683415b8afe056a0dec19f0379070e0cf81c283c307340f041e7839a079a0f2c1cd03c90fde1f383f687f30f9c1fc43ff87ce0ffa422c33f1d3d07060cf81c0837f067c0df4205839e08120ffc1cf03fd10561f484148403073c100441787d2105a406c4411ec51ef640687bc8f4f20343d347ff90ae21523c1c7ff0f051e5e3ff87969047212c411479d90961e72327c8830c9d1f4e44187d28f4b220c3d247e791261f9a421c89d10851fee44e87fa8eff22743bf47fd914e1ff23f5c8a70fd51e6644b879888ff225423f4777912a1dda327c86f0c9d210e436864e8b7321842dc484190be16e22b3c8490acd209e42285668ffb21042b347fb9086159a23fc82708fd0dae3fe836a8ff31fec1b5477f8ff20daa005c77f00151dde3bb800a8f071e0c0054fa383423e8a7c9c0611f25168e2be85a29eff019c7bf4f4983a63d22794c1d51e51078e2f181e2826f0fcc09b4f3180ce3cc2446c221111901fe1d7807e9e1301cc78443cd83420f3209cc1a5027108f60eb823c8417075410541ad834206b20d7c1a1035d06d60d081b483eb074c0fa41f383a607ca0f7c1d303dd07c60e981f088470fc421142d383b20b4a271c3f309c507b60e981ec838f068c0e341c583460712198c07706611ec631287b09a0b01dc6824f9980e63e62699c3b91a653b5603d8ed49e47059c0134ee98222026a138c4411e45080e30481cf1dd2080a106c06d03aa0a24106426b84d60dc41384fbd8d3e18ba423c56706d63ef44234f6380763d8a7dfc2bd1d4e0afa754c3b51d513ef642b87fc9f7701b47c247d18ffe1f427cfc21b1f3d3ee619083809e4700ec7418ebf1ec51f3610d87cc9dd33c8c31a433183aa0cc47744f6b9ed618ca7dbc08110390c9e0ea83270c4e082a107c1d5041e083419082849f0b07547c24f6387ce176c7b14fb580b618d47d48fac9d970fa47654503826615ba27cc50309f10ff61f383fc9f67073c1014f9f839e18247cf4f7b839e3e4c13c8f7a8ef3181c3bc4fb181fa02227d7c60708250c960ea83249f5b00b40454fab81de009a765c51508290c961928eca9f0b189c7c2486b8f2e21ac3194fa990d61e5a445c69b00a921f6792808a90bb01e443e44f789ee15ba3d8c3f100f214bc21147af80c61eba047c21900b6023a37dc70d1021001e305864b0df6222c44888970ffe21743d885b9000e05927d3c6b70c8d21ce44b88728f3f22543cf4f7d8bde3df206ac09d01a93e963b585a69efb14047be47f7914e1fdc1b547a18f423e4a7c6c839010d223e3ff87b0907b16ac20948398f2e1ffc412841187d210422d6c3e70b5920460ea8eca8c27154c0cb408f8c26023c36a86fb1f1a1f42287c70d0671143628685690a1d16b6274803b0a8a20e441e88971096204444783fd0b5a1bea41fc12909d205942a287b10ffe20fa40fc70d0a6d10361f7840c8f4303543d0881e9f4716040d74f879022225c0338f869f4300ec274812907fa059440787ab912a1eaa2d7c5af0b563e7e18582029ef301747bc808a811f073c0474547902213a444b88390a8d3e76325865e9f3704a40b2487d8c360fc422d887c9f330a247854f978b8e17240134f719ee2208a7cac48b0add3e4e30684129f231bf42e94f8f88a6191a7c6c7ff11213e2e44b885d0b713e260ea820e9f0f2074798481b9ef2021a047c613103502360468001011d3e16193820e9efb0fbc7be4f259e4a20427c1c1a902b93e060188f689efb013c7be4f7f839e18541014d058c3a) (ReplayFast.packedGroup 6 0x75489381870322062c0d281a7084a025c7cb80271f120fc41828c4518ae31040328c5318ba145441f50b98c3a0d547c44505830e06442b690b90a0a448c7d350b98a0a233485c913f0222313289fc723030e06440c58ffd188a312462b8c5d1882314c63380630852184285cc505094617ac1bf837908e21af43238c4d0c2e0d7408e829f05792336034806d00de2334282cc4d0a0a40e462348cd919a12a281cc0430375211e35f85eb20711416624821718bd06ee12d90b8837306e40dd884685eb17ec17a42f78a0a0bda7ffc5e705c63ffa805c5f120153f0e3e0888c9d333a6477c411982323f0a89ec1a5034e075403d8026a277069c0d1913981f20a442505137834215ac0d380cd0096123a89ac225011944ce10a8088a24b06940d39124a263175c10e8632a25f31343608c6aa25b3a1c1e34d0180f63402839c803078521ae22585dd044621aa81dc7dd100d3d8e219903a919b006c00e8617119931f62f586171ec531e62f5864698eb1c142984c738a2a41ca638cc7118f210ac2208c7698e331c463a843518e531e663c842918f944ae1f884a2a2530fc42505127834a069c1f78045004d44960e98043004d1abe2f586510d5e19ba891c7230a6923362f5837d0ada19442e9872f0e461b72308c4e90c2107d602681f4918f233429e88c68d631ac433742f785ee0572291c6510a4544862608126a23f0cec434911d8c0a18d288dc1e904cd446602e9117843e022a88ac21901153e5e0d281a71f2d444e35e86468c631a7c318510fa21e078a888cf1307f5443e3e3833b0005443637682fca217161c87b4f9b8a220c1402c8f9a8a4b149419b5109893a12523c0c3a5078d184628987810c21414e314807b20a5441e33086670ba544161d08317100b0f1c3f6c7ed1009440e0bc817d004d07d617b81f4a2030edc0b781c4a1ff05c40e350fd82e207220bdc3b702f6071287dc7a710b143e606381b4a1ef070c127c1570b25092e1278361049543d62a690d8a1e712ec25350f19ca2332c2168e62a1df10fc21e8cd29cb3394c65e844b1cb1129607184210949411e82384a2a1db1c1c1dc875ea1d7052c17f50e9870e42b2873c4bd092107d62fd81f4a1cb0ef4871c7050ebd43860b585530a693e8e0a68fa2a1770e6485d50df8eca1c147ab50dd8e0a222a86dc76b21af1a2c86b50bf8e2642fa86cc14d0a110c0e2ae8302a1af0ef43b050d58afa3a8a869c0c1035d43463ef827aa19f189c10550cd87660f62865c4df027143261d782b8a18f108425150b186ba42c284dc57d072a0f2c1d9876f21360f72862c391216d430e0398efea18307e413e44f189e2227a85fc177066d42f60538246a177052c0d650b98bee07c21abc3af06ad0c0e2be8302a0bb08ac82e46d98db2138a098c6db02611f5e3fb87d7049142de1ac83dc9f4b17dc0f744cd899a15ec7d250b58ed23b5a859c4bd024542c61ca83dc9d93030476450af875e0aa41ef4357854e0d5a856c22b049916963b385a48b5315f42d447db8fce1f6a7adc7650d163d52278c82d09e1081e1038f408cc719a433185d28ee30d1444d45a98ee23d6a261c771098616a2853c38d0dce1d3205dc0bb214d42ae11982a301d21a6c1de829ca1530d141e250a7815e009a852c0dd0149428e24885f58bea1032417c7d50e991fa63f4882ea1430f1484fcea50e9d42760a9850aa137063c2d247b78fda1eda84cc6230415425e26d8138a12b0ecc3b4839306ba0f72849c5f703e542460a582fca11f135c299508d83f20c62845c77321130d7410444c5898a169a843c15305f9421603980268eeb1dd42ae85a48b1f228c3ff858ea1071da41ef508186f609a283fc4d70a0d41f60ac83ca89df20b4277454f8a9e16922aac5550af315e42d2507b817e06ca83cc57d036541de1d6835107b941d63d287b8a0e7016c21b861501163c7c20a50718be2010c0f8506f82ee3e9e22f8fa6a0db410416f883aa0d7409c3e0808ca0d300f48208ec51ed11fe6023815d034206ac2b7430986121fe2748c0711d21419e30a8200826304c4169429780e60a5a832c5dd005e1e443c787c91d2e21240f28eeb071608ac83240038116000c04650658c12016c7758fb305860e9c3fcc2810fc61fe2831c03110fa3da27e5c4ed1f95418607d8f20912b01cc44a505f8c1218d27c1c0471f06057475e8e9ea0bb1fdc3eb824c8d6b1ad4323505b8fee22643a5505988a2103282bc3d107013e3e2f78f8ea09317f482450558f820792821c04d20853e0e0238f82a0a717f40289010a0a301342fd82f703e5413e419851aa09b00b443646538ca608f27d8c02b00ae3ec2825c52708a2220a17ac2f503e54126028840c90d700ac30181030d4621ac04450478a4215ba7ffcfff03c91fc619d87f09ed7180c7b5504580a2404a74dc04f1d35410e2f882f385e607ca820c2df0bce079281fc5e907f540ee306903aa07b1b242318646a07700ac0818f20a073186c3235037858e0cda41dc83b068d3ffe7ff813ca06b3f4c3c7503386720c2c5ac503180ee404a817d02d041e16ec0f981f105d60944142838106463bfa816c25705e207b2777c25107010a3614683cf1ddd40ae01580fd2053015c7c98f1f010d409e01d82dd03c94096031830b1f65408e2af809aa0430b1c1da8336a03f030c249501d82d6))) (q (q (ReplayFast.packedGroup 6 0x6f2180d17f06011f0e43a87c2a36f0e0475e82370ba546d60f5826aa3670e5c1758eee8fa732346b0822780da3bfa085c7a50fa6042c11380a703b609ba8d8c2bf1b054696051823ca3270efc3b14eab8aee3aaa8c8c1590369463e34b85d2863b464c18e4ed38afe462a18ecbf3063a463c5df865717e60e243be88030fb23a2c3a785710aee2af45fe84011d022e3485680a71da5463e32b8389157a222c3838bed07420f244018e8b0e9e1d2c2bb86df17fa155e2ab8401029a143218ecbf3071246945f9918f0c8a1d948d68bbf0abe1d0c37b87050e0e30045f68b5503f20d0c1e188010fd60c740b09190a35f1c1c7ab51ad8eca3b5a8d2d1a5180a2e3432e82bf1af945ae2ab916aa3571c1c44551a387421f5286cc55921b1466e2c481c2a3272fcc1c4919b0eca464a8cdc33d17e60e241af88030fb23a2c8cd86570e9e15dc55e8bfd1d022e348d18bbf215a46a605391a7896e354a8d1c88b0e3e3b5a8cdcbf30712301419e835f10063a2c403878b0fb2466c38f91a3171a19743a785710aee2ff42008497091e029c25590ad0d522efc3388054a34b3a0455e51a3957a160c8d0c0cb233f12dc24a519d8736032c136519b9dae466615e8d82a32f033c74751958d2219528c9cbf3067a463c7ab870717da1c1460083c310023a148429189163146468428b18a31f0e8c1d28bbf22c22c628c6c2370ca9401e0249006a3171004247507d873241f28c4c1610b1207028c3c0cb036946160a9850ca307100c2ff51818cba37228bfc37b04dd092e0ed824a8e171c0438585d28d0b1f7c400467f8cfe1a142e9517d872e0a940f5823304d145ae200850c847708ec32a4687883214da340c6810d0e174a89ec33d078512d621384b4827b00e409e506b88e241aa7b8c6151ee144c63049130a22b016c88a5119886e4462887c035221d1e8603087a09ed710c47b544fd887a13f22a3c4410a8d3db62158f6ca24716048b54eb18b0a3ac27dec6031f79447689e9122a1eb176488e4f978bce3e5a85fc3b9217d438626f90e0a123135c87a503f87324242001c02b00053b2e2268ecaa07b17bc81e43fd806a40fa118c03b07f907460e8823088ff0fac23f514180de45028bdc03d207d419e0339066a14f15dc8534f8f8c363e3a7c0c4431f013f2e01d8fcaa0f70e6c83d507d8b0241f2825c079209545e61d88e8ea2ef1f5477b5175872a06c289ec3f1227940260289008910701ec4414f4980a23d228b9c3b121f945c6405877ca2df1c043859106a2db0e1c1e14625877603dc0e2452b8c4a14ac211516b82b21bcc2854fc19f8212428b4c0bf2175459e0608fa2a2cb0edc163816f069a458e3838336a2c31a2c7e2c7651b0905fe0bf8fc48b4315ec25c85a0865f0cbc0e05075838641d408443df855a0f7a8afc0cf038545760738e8e9d6314f4758515b877e1d7a84ec6f3213945660b783b7066542163448d84a1030a6c14e80a12109162e1cb908105f50de634a87030eb5041e1d9858b18460ef45e683bf164a294c068839f22b2456c610858903861ee43d2915f06f2169c255810686f3457c1df83b3164a0e7c1de8bcd14a603448ad8c210b12070c3dc87a522b20de43ab915ca2bf0ecc8ac83790b16308c05384b90929456e1d9858b18461d9c8ad515d979a2c9452980d1020e12ac8a58494a2b745641d9858b0a9e308a8acc3b30b1615ec61151578e0a1cfa8a9c7050eb5411e039821086f30ecc2c58c23077a0efc2bd84b9208e0de4248914b0eae169a8a5d14b094d0de61bc856f0bea13d43b385a0a08f12e42bd83bd077e0de4007800d01f2129c25187570c42411c2d05149809e13e42fa458b877e0db42c59153229245562c181b2a2a70ecc566431f892a01442bf831ea2a31a3c2e9514f897612528a4c3b3164a0e7c1de8bcd14a60344611858703861ee43d291490766294c1de84ab096630948a6c68921e6452e79d80750941452605383b3020e294a8a3c3bd0d161d727c8c7031f2145161df8d850ebe1a0c7c8436b874208ac1e1836b06c70c1c13d431f8bfa103218ec31f06c60c728a1c02f0bba21b209ec4eb05c604f2775c05b1dd5450622c81189f7b175c7de513f9f4e17bc893d0b91e2d448e2f7845300f6103443790b98afe3bd2835c61d1e52409e26886469ee320f47b890249f2f0b8c0f242038616080a7c2c5e9007a3e12430c06710c13be601e85e91df13cce00e8f329f0b0fec7628ef89dbb31c43ca87c698f317a48354c718bd2409a35ec6bd18f131863df87ab02c9317e2ed83fa98bb3b743a74c57906a1d3a622c4b709450996024826498830a2c25448cd809a06ea41fc051037516b603985ac8c2305dc0cb460b8d7e187463c45ad834e068c14480f884cb17dc13281f08a0b313441f850500d61afc30881d50662187431b912718ce3e2463c8c6118a6182c182842508e6117c62e8c570306144c2d68c408a0b20fc62688cd0a0a3114308c6111891311681c8041034a0dcc0d083790ad60df42b681d500da18748938f89066e1c5c39082fb0a0e0572466c50506f20df441f8611189201b430e8f89066e1c840cb46118a0a313c1098610907f14146278c5f044218466239039189914162b6818b0322061c466850503aa3e148938535217220fc4418c71188a315c62e8c4118a6319c0328610907f) (ReplayFast.packedGroup 6 0xdec17e429781f609dc8df82d508f20e2414b8be517b212c41e488070f4a04240418b50852f3fec07d8277208e0efc14b867101f60b5423c91bf07120f2440088070fbe1e2c14082291f89411e6c291930e2a0efc0d182bd23d53f1607d82bd23c2480c32b86a909622b6a13bc68904ed1a161d182830d0a1df2768c2cb221927961cb838105f207a479a47bb83d61bc417f427784ee1e8e3b28f548ea71c1c8c9427784ee033c879432b8dbe40fa13bc7531f8a46fc1c4827702960cac5e48b97164208ac0cf87a30f6a475c86f8c188f470e643ec877f05820be42c1875183b642f40da432b8f4646fc1c483c91f8a46fc4008e850e0a0cac588887517c10cae382876510063a2c3ec88011d0a052c1cc8fc5237e0e243b08375207e0be436f86f103a6076c3dd81c323ae15844f287511f22195c19547bb92822c047c8822b1da20caa13bc27715910dae15a86ce84ef1d4c7e282770eca1d6a13bcaaf237e0e2413b83c306861c1453e819f242e1ee43dd87e306d62d2213bd1bf0712200474287df14fa067c0de91d704ee0c2c13d870504562ec213bc7eb0dee33fc6c6904704ee358c84bc3110fed3d160b3909681e703cc7a247538ea61e8e3b28f568ea73f148df83890e061c1410587530f462f245888be123fa05842c4907587863a1c0e047a381a22c84578834323851d4e37e87050e061d9437b80fb05aa11e47e291bf071241d40a591ff072e46fc1c4921b0f4620041e191df0ea6304c5ad8083020a487605381ac8ea70e241e1839706862564331832b0ec2174c1ba8752a4373a1490e920b1642475c60c520b8fd61f7c0fc8343241541d638280fb05aa11e47e291bf071241d48ffcbc916222f848fe816123fe0f0a83ac6fd0e0a1c0c3b28fc5237e0e2490d83c323be487c60989a9164230645ad86630b12020c83a84ab0d9a19041958f90a43f0d0c546521d95e2475c5b9521b8e0a3f1490cc8011d0a485e53e91d715c9485636f854d09ae3d728c3c571230d0da62b081c314f909de1b4827706310c7623c8fab0639484e1d581c2a4233a2c3a74fab9ff62b4a07ac0f51f55483e0d282c91d4d03c632186f10e8103ae07880eaa41b07a40a782fe9a93380c6a4830b1c7543e60aa90f8a3ab48348ea51d781a20eac8cd51c383f2358a23cc47923ae470c23c920d8d1219143b284c90cd61b32905d08d06d209ea904c06f0331481e36f874ca40b0e5c33481eb04dd48061d1877d045643468688800a3ff3a1c0de51fb9d0e0f228f9d0090a1947be74381c2a3af46b423c51a187460e945884ed981a22cfa3a9c1eb05f111e623c91d7063a1d4c8cc91a10e360af476c51eb8e0e1c0c1058397071246fc1e488031d163af48f7858b240607ac1bd8237207e244c7c84ed9a3421c1c3818ed923d547be32b866d0cca47ca8f5c2bd23d5217e42f80731d1d47ae10591e0a3430e248c991a123de46fc1e488031d161d8c1ba837723ea0db415d91eb05f60bf402690171db147d61c491bf0792200c74582bd071247d481f91dd9592477454651f58dbe47a43a5865723393b666bd8d7f0d463b628f7c3b90ec546865f28b3f07461df406888011d0a06f40e1815f0b1230ec343c5510d0d4306378864303d647ba3a9c31d23ae11e48cc87570ea619c41c490c1057647ec8df83c9100e1e2c8d091f50c561a9c84c865d170a2e5c8948b48a3eb0e248df83c910063a2c8f591fe852f0a5c42f80770389138e271856ea34346840fb91e0a3432ecc5f283a304561df4342827ca1831d5c3a98671071247d48fd91bf0792200440188070fbe3a2c3c591a1240218ac35382bd2132195c901822906f640fc5648aaf21822a32901d19d15922abc8948a8ca4030e248df83c910063a2c8d091ff8abe1d028fecb5106862f228d0c6df23d21d2c3a686570ae246828fdc2c7066e0cd48fcc62323ef01dc67951f5872e19c45f283a30efa20043ef91f5057a42648f051f5858e0cd40fb8ae904fa06841148380a3df19b48c151e197ca30745bb912983f20d0c6f744798d360c748eb91291dae222c38a871b0e3a478415f87070e060ef48e991ef23e2024c20d8478a3c344a476b8715057e47828f9c74f1f2215c475951e18e0e1c0c1de91e086ff0dec1b8837f1fc947c61bd837105f503ae0758026a3df170c2e0837b06e208e417e82fb009a47b60a08026a3c3474c1bd837123c147ae36f86f323d51b7616586dca3d71d2c3a6865d0aee2eb28f0c2fb05fa01340f851dd868635c24f7cebd0732243a4f5c9eb13de174a894c69b1dae4774332866d225147768f08233232a3b5c894c4b7111644a438a870323b947a636f86f30e9a15dc57051dd872e0ef48ee8f9106fa074c17d51e7877a464c11980f70c4a0cc414f51e58e0a01528f1c2c9004d47860f586430de2460a8efc9ad0686257239ec6f10e7947761cb8ea71d7a0b2c2e951db84f60c440de51d982a645aa8ebc35b063947568d691c38d1212fc15a91c2a3a70a6c8e6829ca26f15ac89b84949fcb3af47f28380a3a30e941d08b20a39f012480b4e959d2a06d28dfc3a3237d11e68048478a39b01cc7c451cb99fa47265b18bd3181a430c75051c783f233ea8e2ccdf1aee03fc67e51c38c8a1d9436851c18eca42128dfc3a1179146f60818cdea3770b2c1c051b987de0fc423a487582c2)) (q (ReplayFast.packedGroup 6 0xa2462049bf8d360a7a03fd21f00fe05ec4df89c30466483c34d829f1e7a2b4a80dc0fb01060c746114f3d9e1203d2313c69b1116189c8e94f278aa614da42fc42b197d01fe1ac807e85df127c29b407f80fe05ee90f82ef02f60d6479e817b1e4e0d3c42f4f3d97a62cac068834d23953c9e90f8f2717a605ec1778f3d069e3a846064f3da43e2d8c793c35902f53c261cb8155018a06b276cc0f3038927966d78f3b04d91f4e20c84a082f7487c17789e5072e0f645e989c316c635c462687d3058e0e0476c83370c4e33cc039817b19fa03445954ed99ae21f4c03b8cf30c3a35ec1108d4f03d2406a3e9c1f704161f4c30e82251af527961cb83d917a60e5c1ec89c316c63a846b88c4d1ac2303410c82c706663234035816913c9334e6698ca685df0d6c1774db783f230726dac0690136003c07c4cf786f245443b04cf599ea087c10c8d4c99eb322c1098c88990336dc6dc869f1b6930f63b490c485df0bbc1cb85ad8ed20f72177d21f072e03ec5e982bd16c648bc59580d105de30f41638cf50b5a03ec8ea8c230106320267ac2c7138601b46798627066e05a42d689e4987b2f4c0688b63181a082c1138eff2186187403b8c3d02c230ac2a99202987b31fc67a822519ed0bbe90f8b6301f60af41778c0d058e0cd4199817302d23b64163921f138603ec8ea8c23010630f44f24ed982e60b1c90f89bf13860e5c0c182f903d6449476c42efa43e2d8c07d82bd17a607e41778d631916020c1128c231aa719146b442efa43e2d8c5e981f9245e2cac06880fb057a0e5c67d8c491e4e01a407c8f3b0702003c902809b204612fc322866b0926354c1378f1705de3cf42504c819e123202917d231058e05bc9179158a463217c91852339bf6329c10f8dd6a463487c5e980fb057a487c6068b6303f226fc4e18d6f0d8e48c40f491df8392477c74752319ac635a41108d4ca45f0cdc3138cf300e607122d6c5ad187d48b6163922b8e0e0cd2442c55303351e9e08486ab0f4e2212914c3b307b93c267848380a44f01dc44b49e5872e0e044f2814f1e6948960388daea4474264867875ca44301b47c4521f8782042a90ec70722b545f62738e348cd319a48be487190f221c28c8c5812321486e34487a2a3d70ee438991eaa433426476a90c30951485e06592078b061252901d0cf1daa3bfc03b853699a7328c10b8cd2a4031d948c34f2d9e5a1ba28ffc2c9025e0be28fec3890e9947d63898762a3d71a243b151e986ea0b240798e8ea3cf1bcc0a982fea2ff0e5c8bf82f8a3c3191423d51df82ce03ca8eec66b04d545166c2867d2289476e24b919f2091470e3478654a1d340ec874519d883211da8cdc6f71115465e1df885ea32b1bdc7ab51878d121d8285ec6710dee464a085c35b0215425e07f8db29e472d440688af088f301a4038819483fb01240d6410b9ff603ec16a847903fa03ec0858f23057e2b6c76b888b0e362a346bd862d15d1411e2b4849693d707648f1422f82e21892085c39713d607f408591ab07422b22085c1fd077a0e241e488011d0a042c16390bf22ca2b9453e858903821c1c0af8336821747741c483c910063a2c4038f2301f60b5423c81fd04660e5c117815315c22ba456d8ac9151a15dc31684b101060d0c3a78657021508be1c491e905fe096c1cb838923d20bf40ec87bb0466465444587031f22191c11789cf23be25743168d889f8b1a6c8f34f23a35a07f2754cc4d1d510ce62a983391a02207a76cc70b1da308dc1c04e95872e07ac37882fa93df067c74287df23b61fda1b4c14b072e1a1213bc16d1e45092e034809a83fb09dc0fe824b058e42fc1dc83891aca46841e4880110063a143ec8e8b06d206841cc814b207e0e0417c86df0452076c3a685710ac206d405389ef048e070c0688b8493df2cfc42b8b0086d34864557424b93de46fc0fe827707120f2440187d91d163a541b4839902963b647688b850cba160c3a581b50dbe029c12590ea9da30344580865d243a43a274ad1bf04ee0e241e488070f4a200c74587d913de07f407d82d508f23b441cc814b1f8a3a5432e874f0ae215840da8e89014e42b45884e95975212c42c18e949f8b46fc1c483c910023a145f28c1d167e2ecc0cf81bd0456425c9004ed1a37e0e241e488011d0a03ec15d8a7d159235c40de8aaf061e48643828d8093df0efc8cb8ffb077e068c55789ef1da205040a78e8f122603ca768c389237e09dc1e488031d1607f48f482ff03b6201c3d280fb05aa11e456d8ae90962042404187d916920a5e32e822b049107f60fe8297058e42fc8d0839707120f2440088031d0a3a2c768814b207e461c9034ed1a42e2aba14bc3b9058e05bc8b141fd852e3b440fe4ed99db22f92768c39706d227ae0a58685819606b21b4ca7d01a22aba117c3970f763b444f541fda37e0e5c13b80fb07120f244018e8b03fa052c8c3874f0e9a195c36f903f06f60af48ce41fd955e09dc8df83890792200c74580fb052e200474283690e9a42f4338874f0bbe1f7c16a8479208e1a1414081cf03ee08bc7e2815315c229f456489110dc206f48eb81fd1eb20c2c6c850bda37e0e241e488011d0a03ec85e87630e0a411c5f0919b162142f61ba837723e9411e40086f70e0a486a14bc3bf232e0a5a7e2d1bf072e0e241e48803100e3a2c3c591e91f8a) (ReplayFast.packedGroup 6 0x2ece1d5910a8f5f183c3d747ef8b0e0e9487b46eb8ffe165a00cc019001a0572193c3ab033e0c9a1efc6eb1b110d2606184bd1e0d0cb6073889285a73b5c169832d1d922af2196ced705a63b2476b83b305a60f7c76b82d30fb60ecc876832d06ba2a341a4834115910d2676b875f0dee2a3487190911dae488c6b181f925222e5a196ced717ca0d2416987db167e0eac5bb83b30ebe1bdc33890ed183a0cb41a082c3211a1fbc3f18f5317660f7e1c983de85a704d450f8a3b148a0ecc3af86f7069219c48768a4f06820b0c1d381f9211a1fbc3f1827d04fe08a411580cf145a0e4c1698a1705861edc8718a6685a7068c16981c49e4707741c5822b1e453d4e115827c9e4719743eb4d33a0123e945b9cf530925028e0518fe08fb70ec48ae43279d0a1fac3fb81bd04ea0c5a09ac07f01f6151c09a83bd233104d62a3813501f63b5c15e83270ebd04d62a3813516c62bc45aa8385074a1f6c5ad833f07862004742918921c62dca3edcb5516c60e145788d3316e6162476b8f231d110b963ed82e48a8f0d742a35091977e2c445e490c917c13eee1c48e889e67195c90b4ee78b02424276ec0311db9151e2a3839524513a869398f330ba536de03b8ee69af70c2c6a042d385a60e0209ac1351b051c969248b5b16aa0cfc5b1432d97ca36dc5bb42538b02142209ac725077e151c0d080fb24c6224c0e4839b026a3af48e580f3018b03140a481ac826b0e6c0d08135025e094c0d642d3865a0b4a402c3a110091c962a38395063a0d64051d15b072a0c741df81c90652224c6c281a105a60e040518253030a06b22a3cea11b050c9e94b807f0e4a1c8c6bc8d7b1f760c9c6b0821d191a062c0218d1503e6151c2fe8d72864f3b5c1934fbb9af63c146a78fbb0446323294bc07f1ae243b49244cfd99be323407e8cfc803f007c00c80f89e673ccc01180f89d4303ec75092959dae0af2282c50504dd3a861ae8ea125270e4c9145263a4c60aea36dc3bf239a3a3a169c1350db60b4a864c2c30f6f0ea43db4ea181f643245698ed71d414a4632e81dd1b163e946a84ea1876603ec15c82090ebe0c9c07d8a8d05722abc750925d15914a3e0cf8a7c835f160c0a481ae9d4b0e2419f90a71d4a226a946c6f3210d1a161cd8684a3630ec40e450c9878246c282dd0c907b909061c5824105be0b5c82d42e9870a0ba2945c6090c1e1a9a0d7c0c7035d4a261c2838717194a1e1c4874ea50b13742b752838dfe137429852818b023bd2620c0f31882009a93fc22b07161dfa7f0c3951fc149f6745927b8e960b6e3ec877f05b609223f6c2c3074248ec3f68318a25b0cfc89652799d0e48ea93bc1890391201619f8804a4eb02dc13752738042006c07c526d877249b434787629ecf1c147b352718e0e1d8a937c76920ed49b62e9870b0d2a1d8a173c2c305cd49ae3738c34a20b0b0c19f9104a4d3452c8a75267893a0712932c2cd066d474e14584a923a6129a931cd850522224a8fac3b923e949861b78336a4bf462457252118efa3a244018561242149761dc87071a0548763b2921c852b0b0c60640a3852a028a92dc1f704f949661d283c8a4af0ad48b082bea4ab17c40f95253859e3cde3758f368507010c0f9427f85060d9413f43398e1a05dc19c52518dbe1cfa927c1771ecd20164028844a49b1bbc3a2524b8d6e36128c4c3a92311403e028900e8f6f05842c4831b0f6e07021edc2a9075e0f6a924d24917da0d14606524986820d0c5f94d898dde174a4e1c9c31b11491e1c38248849b0e1c1265245807e3ca27d5c57f092d325e64b804305f101fe1ad8fab00fe0ef41c885aca48712dc3e94c8399060a7a879c68d21e549061458f54a47f129c25484b70f6148f611c80b5014948ee1d083c2a473090c3a552378be217b417f52358832128a770c4011dc148c62f9866ea45f08e4052521f83ae075414d51e1871e197442b918f9e9e1d2a754c7b7062d325e17c81fd03e1322e2af91e098ff1a4c8c746538ca601dc14c4699808e012417f46538d320a7203fcea9069e01fa085cc971916085c644407fa43e01fa051c0a30ca501fe03f80fb02160ad463f521f86b23aa2874d0e923a943e62c1839921f1481626f856ea3ab0e1c1e451d3896e220a754cea91f57042c7d551cb8342160c75941598de616040ac41fd85f217ec17e4155873205540fe82fe82b305642a551c98be622026dac3b31b693a3611582468a97152c74651c7872248a28c3c3b3187945462af86450e89449675283c89e8f3cec0068f46a187033c811c68921e5406e2bf848e9e7b107c25043638f6a1ee43bf87e306c53aa603f8ea901f60ae41c890cc9d530e441d98ea89aa7354c04d4ea98ee60f726dac76d230d32160ce81930aa60602197c4d50b120cba641c811095131fe6068b6317a647248e58ea101a23bfc5958c4182da071a4e1c2171ac51a6634c8f890531081e0b98206863b0ec41ee407f80fe0ef41ad921f00fe0ecc5e983bf165603441dc82d5063a30345b190cf21863bfc113901b190a320c03b830f18fd0c7690f807f07662f4c1dc8c0d16c607e416a901b077e2cac06880fb063a322c6da8cfa8dbb137437f86ed0db9195633186550ba5189e06891c682f707e46b7407f938605ec75489c302f608cc313807e938705ec03f828b13861c1c02a49c39022)))) (q (q (q (ReplayFast.packedGroup 6 0x20c32185f1099e0d1471e843b0852110c2a38a8b8e361c5c3918e448a8f32cc71d8ddb1c720b8c0378d27008212f404d44cf899e30a41a28e34899f1b9c72b8e330a7e0d141a08c2d0e1a303a1d7c36d06de1ec4441833281072a2c2f785eb0be21c8c38b87210e36020c2678b930a8e1c6c390864116ce020c1d78b6e8a8f1c6c39087170e46190c2f886410bd617bc5458b670106133c5c98547218a1b9c5fd45478e361c8438b87230c8617c43208a8b16ce020c8628bfb0b42151c5b7853d1866391438683411829133e5a38ddd09ce133c6f6821f1c89133e6518cb104263294198819a875f150c83f411b8a862b72041cb67151617bc2f586410be2190c39187170e421c6c1d78b470106046c61884cf186e30e208dc11b0411377696d8cbc81072d1c04191751bba2b72718c4ab203537760cd87b11bba4b3c9144ddd888610dc718821f1bb948a69148ca3042632ca914d233197a220c2148cc6810730c4532808319a230c42d08547186f15043828c36a0ff16842a343af8bde17ac391871b075e2e4e83f8b92875f2d9c320871b25a20ebc8588ae30c8617bc2f587170e4248a41c992e0a5a31904391871b25a248a218ec31d25a308241c982b8a4531c8c38d9228a5274b4473f45478a8e29aa708c11709252e4e249811704112d9e38d872304121c6c39185f10bd62a2c5c98e1119aa2d9c7054e0d807a084c96b8e0d174b1f1c273881707fd2e4e38d87210e46190438b85d50c8617c42f585ef15162dbc32e8b9325262e9296bc1e704260b7c7064ec3a59a38041098e3897573b0c2a24ba58cba169496b8bab0e0a2e9c29e8ba522ea2a625d5c65d25ae15042a192d925be4b843828baaa5c315fc286917502a2125c712809aa5b328a49678a2aa5af151c5164b93a5b2133c10490c502360b4c10482a7172612b496b907f25a92e4e5c98ba50a7a2e9a08dc57f2036046c24b4b9396fe1c34901817b1725133e2678fcea5bf19740418cbd194632cc66c92dd807a139c16f8f12a5af4b5c22192db9bbe087c71a52d7997a328c65984290426331c6808ca6a5ab35547298e7725a600f42738f139e260ffa969cd551cee0b7c71d4e0b9c8237a41098e0aa0ff04741044e119bd2087c72046fb8df6220a5a3ce3d168e37925b7ca8b0be21c8c390871b1c7a379410f821319a2381c7168b678c3201b47c4870d1f4e3e6431b84a8968f087c6684b459e8a04742494b439bca087c71e4a8b8e421c6c2d08a8a8b4b15ec2d24a8b8e361c8438b87230c8617c432085eb0bde0f042ea92d725a64b5432e92db151613943828e1095170f0496a865d25b62d0c5a380cb168a15fc28384d7151615045434b47892e15fc5a2cb670e0a2dba5a1cb43168a15042bf907f168d4b6e2a38b49143e4b6606182ad04d54b4e72b8e7d25b2395c3738e3d1bca0f0401e92d303c94b5e38d87210e2e1c8c32185f10c8217bc2ea8b6d16ee4b5c96d8b711cfa1b9c8628b56a5b72db45bb92d71cae139496ccde51cfa38f401e90411d8b3b141ff52d78a8615045b892cf16e94b5673f8e411bd2396c16f803d20824b4e3e287f506954b4673c84e71cb5431696090c4a59f15fc83f52cd9bc610a46ef52cb86e20db4321849b19060a7c3868882a2ef0e1432e9176a10f0b1c1a69086a5930e2432e909f23a94916354878b10a534ce69981dd1aa948be34a84a089e3429c37384f0a45b01cc78550d9869e48b22c0c58121b1450e1119142a23300bc88c4875875221d27a2c1172489050e0a18f449f2f00e47cb469381de48ba11dc69304754b1e0178d54a0cb087483241b9833e06e2840d21f21013ede0308fb69f430f9c7d04c5d8aea3172962c5ef08a61032961ccb9087a333a895c38f0e99388e0a986f32256388a8f9c1530de647cc80e52bf87123d42707ce0f139614f44e451e78abe154c211501d86b6479a707c5410a86275a6f8c141203932a66548df10432383a95ac5750b252ece0688bb2a54b4a94504521381a2484a712c017001a03320abc1570b29388e1cb82690b160bf40f592be9c232dbc5b3853d16d12dbe2a1854116dd19562e982370ca937ce65c92b5199d32ae2dd8422811f38446558df31c4a023c71152c186ea0db417d52bf859619fa95ec14b033909a60e98268a577156423d5191873246420a3c4db028d4ae62228e4ea567412412c84928603032418084929ccf4acc72a842d1ccd09a60eb8268a56f4acc65c92b588563302959c439088a3922958d04909253db602e8f6ca03b137c80e52af8bda17c417d430180a20c02956c583091d4aae1c48780a553057c12741bf8b0e1e340df40bd817a009a953c2c705930ee419941478592051a5a5c3ab16954076164901ca54b28cc8c48a389387270c6a852a3801e003407c51b7872e46da950c16903254a7e29e8f50a3db01048f64053829e014a6c3ccff1b0e03fc670529d82c2093a94dc06f2533010c04d415782ae0702127c587049e07028f7c3a523dd4a5e021824aa52316142c95263829e05040794301872e012c0278300a37b35dc8de8c8ca4930cf40cd52238282053c07a51e38592050409c51bb8426353a8d2c39903423af48f18380a24b19ac25d9216a1ef0e2489291fca12303048aa4fe18b0e070a7d2c5951ea7055c0e14d89873206842e591a523752bb65768343160d) (ReplayFast.packedGroup 6 0x1c842f88641010600dc06b81fb0c3217bc72b8427025a1efc74b8e2d1bca00f415e827320da419c1828b56825b1c6c39087170e4617c42f780371cae04b40dc41d1807a41020dccde5007a385c8208e2a825b035c01b85eb0be21c84096811d022e355473881e319e104b638d87210be219042f78083006e395c15f823f1df2379206bc5ef0e421c6c06b8e570e361c8406b8cd10e361c84391864303f6035c71e80370be21c5c018842d1bca39f483683051689035e01b81fb075e17bc2f585f10c86175439187170e36035c66a84431cb5035e06b8437088638d47268e5f1bbe1ec40178d4520da0c1418588111bf9035e32e8ca319b232f42738ef9007a3b1201bc1fb0bde17c432187230c321c8438d80d7006e37745a38443085248a4651870d042648cc663807b1f1100de38d87210e2e17ac2f780371cae0f9c06b83af0be2175430c8de51cfa39e40e68213007a0b7c32c865d1c5a381c0f3863724421efc3e38e7b0e1a205c7d383ff1cd21b84306885a806f035c1d785ef0be2190c2ea87230e2e186438d812d0cba00dc72f8ddf16ce084c70d8dfd1f323d1431b83312442344c6768e5d1a8a1c3402f80351f4e079c72687bf0a2a18347878416806f0ebc096865d01ae07ec2f785f10c86175439187170c321c8438d843b08524b540dc870d24423b0c7068dd70f62450424d84990a0e339c6878d3900c637ac01b830b04f2183c1ff8eb9040906e621485d51f4e2dd496e8e6c825b07ec2f785eb0be21c8c30c871b1cb6382c214806d1f1239ac3868fa681af07ec2f787230e421c6c71e8e35088632cc0fd871b0e421c5c39185eb1c7a17bc71a842908760f9c1d785f10c8617542bc8e3b1c72376c7208e4509361ec47d39141039a00f432c865d0e921d1c6888d4309321c3467583ff00be027c7218811101e1ddc6fd879f08fe04b4095827901ae07440dc45a185c634922c5cd511ac608546474547846617ac2f8914109324b2c13745079bbe37b42738de4899f091464c41fb875e020c2f785eb0c8217c432185d50e461c5c30c87210e36133c283870703f62d4c2d0834317d107ee383871b0e42186438b87230c8617c432085eb0bde020c1d784cf0a0e07ec5ac833f1c6a39046ed865d1f0907ee38383af0e361c8430c87170e46190c2f886410bd617bc04184cf0a0e17541a28e171c6a39147208ddb07ce1b8c32c81cd22f6203c787885b0db637ec0fd858b0a22151a36dd1cd1022433c6888e3905163e4c721458b842a18546598fa71c71141e2ea870713662d7c5f889b10dee301c1a082c31c7a38d47228e411bb62a2c3718659183e45ec2bf880f0a0e216c26b81fb184237ec36d87b71649133e26791f1203a307c949865d1736162c1cb826f01864a522d0ce351c82376c32e803d2221133e875901d099e2a1c56b83430af32a2c71e44cf899e197454c8ac3058e3a522a3c7070e0a3042267d29315ad0ebe04186410c86151c1d78b6d184a0d0c3838c14875f1c6c2f78da10a8e1c8c2f88717099e47c417f871b0c8617bc2e185c10af216841d784290886139c5b28cc5194248a4109870d102232925b2cb6500da01bc6ff82131bc12d96020809b23da02c485243af8b42151c267871b0e421c5c39186430be219040418619075d153e2bd854e875f2d9438682c705f60ebc17d8373258239a45a384271c5a39cc08e8fbe96cb37945a3821316af488470345a18af21c6c39086410b422d0a5a2ce690f6220446a5830b1c0d2d0e38d87211b7916862a185a116ed15e62f886410106133c2a38579203a2dc41a18707182d15e680e8c288a8f15e438d87170e4617bc39086430c8238f42a38c31151745f47224579899e1c5c39185f105fe1c6c2f787211c7a053c71a843b0852110c71d8e39196612f48004547899e17c480e44cf8c82020c2678bf516ae151c1a1870717dd151e39085ef0a8e190432184cf17f61c6c39185eb1c7a38d421d8429088638ec71c8cb322823eaa2a3c641099e2d5c0418bf50e361c8439186430be217ac2f78bff0a8e15e48be8e3c8af32ffc5fd834317de1c34601853f1cae37945a184ed042633446968e2d1c0e01045a28f288a8f190432184cf17f62d5c0418bf50e361c8438b8a8b06862fbc3868b6f1805133e38d87210e2e1c8c32186410bde020c2678b6d184a0d142a38c310dce39122a3c50d029a2b72267c71b0e421c5c39186410bd617bc04184cf16ca151c5c985789867047404d4b938e361c8c2f885ef0e42190c5b38c33172638f2619c71b0e421904041834105be303c3868b7496cf38d416f8dde8af32d9c1a08c0f0e1a30b473e85410af230ba5b3ce3d1c6610a4221857f203638dc6589141092d151e5b2871b0e2e1c8c1a28e450e361c8439185eb0c8617c42f78b65068a151a5b2c7210bde1c6c39186430be219042f5808316ca2d9c6198b5d067e151e71e8e351c62151a619c71b0e421c8c32185f10bde1c345ba82df1c7a38d45c9c43b0a8f10a4221854696eb17bc2f88de51bbe4b342218fa719452d9e320808316ca2a2c19f870716b9133e38d87210e2e190404184cf16ca2dc43738b6716ba0cfc5454b678e1a2dbc5ba44cf8e361c8438b87230c82020c2678c290dce2d9c1a08c0f0e1a30b45b7c53f1cf92d9e71e85430b4230ba267c71b0e421c5c39186410bde)) (q (ReplayFast.packedGroup 6 0x21947668c5e902f3da475f8e828fe7116408e929a896b018407f84b48fa301847d7400190ca218c7668f0f00011f2e02e8fac8f833e1c7e542f3809a0bca3d8cfe307f51ad630b86b48eef192c34f865e840b1f4410245259022149444147499072022a3a3c5d710d90bde02882f68e2f00ac08180888c63175c31847018bbe139c1fb46fb80da4a621edc77306b20f6a209c5db08563d32000c4270bc2104c00083fa8dc31a8432582450cbd1b6e1eb8eac8d03042c111821d1a990c9e1d2838505860f0c193880086c30e8c1e483610501152e25980d10a9516c61d285870d9515e61c7865d18b9152e2c385751f4915161df8c3c8a0f0ecc68143ff8bd23c4a1d7c2131ee10d1e1ff8545198d0bfe3e4904083c31f0482041d18b621ba2014c71b0e420744014804f008a1c8c30c842503c240f417f8caf1c3e10dc71642ff8e421c8c17f41e1884a078417fc7b1033107860f082ff1cd210cc73942ff886e112473241e199a233342178cc6805307440098015006e1864212864701061c8c38b87210e3600a41a38041008607847d386ff0e1a19fc32a84a70ba60bfc08886bf04764a8c8b982b485ff0bfc28683af1c4e386c212843b1cfa34b46f28b4505be13b45f541e1875e3994726843b1cd100a601b8619084a191c390871b0d9200a437d854a805307440f080370c32109432386c900861c84014871b0a0e152e7168e1f0852386a283c0370c32191c36480830e2e1c6c3d88e2f1bf237646a0830b0a95078601b8619084a191c36487210e36141a0e8c0370c321094323871b0e4207840e883470d92141e2838e1b088638b22a2ce4d088639a2283c0370c32191c3648544868f0d1c65e8cd1087633321a3c3470892110c72943479cae10fc73941d18e361c8430c8717006e020c0f08507084a191c206857f068e334473e8e69223a1ec47038d4b04320c2c34085790956125471681d11bca00bc83646818d7e38b21a3c425006e1c6c390861903c2141c1a384490af315e401b86190c8e1c6c25d8e268af300dc206857f0c32191c04187230e2e1c6c81e86bf1cca39dc24a87b1223a07446a48e03258e355410c906c868f00dc206857f0c32191c04187170e363364663911d0f62329c64380630616151481e88470d6e125466b81d10c1e328c16f8213068e1f2c7d945458e3632ba283c4250c8e0ffc283842f086e333481e8cae8a0f334421984bb1ce50ffe1ff8cd1085a395a1ffc429086e32f20f0c7210e3607841ff8dbd08ff10a46d043af875e395c2138e72875f103c21783ae87ff078401b86190e421c6c1ff8e4d1cd210ec1d7900d1c3d0ffe80080370c32109432384c703c21c8438d8dbd1b4210ec6d941e1806e186421286470e3610342bf83ff03c211fc26884950d7e151223fc037081a186432380830e2e1c6c8008f291ffa38047368cef00d6351c185847f20e2141c01a854b842641b223fc71b0afe18643358e1f207a12520f0c3ff084a00dc20686190c8e1c8c38d8485091a0784283907124aa074406186cf0496388a0f0c42507fe11fc24680830e2e1c6c2a5823f018640047948ffd1c0239b4735806b0bbe0b7c6a381e1061620ea2a5c42507fe12142a590010496128a2a5c47f01061c8c38d8117016208246d58037081a15fc1f787170e4201bc7d3870d0a963b8c8f985479296253419f89488a8b387c637913e88ff121401b83ef0c32191c041871b08fe045c061854520e2141c1098df88a0f31b489f8de288ff40047948e010426378c0e88e1e87ff1c6c1ff8b43085e12146d943ff884a00dc206857f0c32191c390871b07fe141c23f871b0e420ffc716454583aa01b49108fe90e0245bc34086ce8a0f403471643ff884a10bc1ff8037081a15fc30c86470e36389c23fc6bf09290ffe01b86190976191a0fdc02f2265074612c9008837314542a2412d84b2473a06bc6151e5d020e38d87231b2500de391871b0bde07ec09681d1006e38e42148e34806f07440dc812d01ae00dc0fd80830bde19042f885d50e2e186438d92cd07fe0ebc08e82bd057e09cc11f847f085200f477c8ba51cd911fe7268e5f05be07843df87c51d2e1fd4833834703ce37f21ffc43b085e39321d7ce53085239920e8c12d01ae00dc0fd83af0bde17ac2f886430e461c5c30c871b0f623e9c0e8870d24420ffc21d8d55007a11fc6a4906d1ced11fe0fd812d0e361c8c2f585ef075e00dc32187b103a2035c7d3870d0c3248841ff843b1c750ffe6a28dfd07fe0c2c71a43ff9ca612b47e78b5a83cf0c1491041d18372035c0418641023a0af42a382be837300dc2f785eb0be21c8c38b871b03721fcc3e481e71c8237a472d81d11cfd079e06b871b0e2e1c8c2ea85f10bde07ec01b812d03721fcc3e483ff1c3610ec0f343ffa59a386c214803d1c72410473641b9837204b401b81fb0bde17c42ea87230e2e1c6c9668da1085200f471c8e6d174a41020f3cdd9007a078c0f28ce922824b4a0dcc61901ae3e9c38692210c861ec401b85f10e461c5c38d8df91a82385c6ec8e2f06160b7c1a3412d8e421c6c71685eb0bde035c096811d1c2104b606b812d010617bc2f58641057a0afc8008547007e124a096c12d0e361c84734412d8e361c843918e3d0e361c8438b85ef03f6035c72b84271c5a06e40968e7c837304746d6412d8e36) (ReplayFast.packedGroup 6 0x157c449885f093a1c8400e83ef077e49dc07c80f712fe008c4e585850ab6272447685710a7607246b2815f13460e9c461915b0dee3ac43c488510b21230e3b4877b1369217e6c2871d23250fbe1f788d7095e274a1f7c4b3095a230a07cc3f107de03e4878842b087232da390c7330e42456a2cfc769216100763b2801c81f30fc41f78e4710be398a011c5531725007686b83f1003a008c07c43e187c20f1a07cc6890952167c84280f891db068c75948e5877e438a2cfc4c70b3d238610a8d548b3f0fc42cf48d38de6156c8c246f58dea1b9c6ad45cd8b9a17041f785830182125c83d866e905f2d0c68d47d5897a049a3d3d1cb12251b162c180c1036916761df90fc8a33160c8694477858e0ee48b143f3871220ba1f2c38d0faa429a130c3b1216d00a664f82151add00562598594800f00a400386c511f206847594007800e0d741d9876921620f741c985c1002a0b540f98d5f11c207744724007800e098447e800704c23fec4c94261805209844ef835d0a320fcc48c83f107de12dc23b8475013222b425983e487e7277c2e685c107de12dc1f945198b4a2674469891287e71674956436999ea162a130c6c513223a8c47c42538b9a17041f7848f09220984337402986d20e242d2800707de0fcc129899d132615d45c988ed133216042c28519109e3a2c3a786570052267c32e89670b06032c24b402984a6001c4c985a5133a00a42ba838907e20fbc322847509561df42d8897522c224a2129c2530f4e0e2401488e1068a48ec3c088f31aca2372129c5a5000e0fbc1f989cf172623f41298575134e27244a0c84f1d16429a3d3c38906d200a43d3857517260fbc1f98581118e255c4a98585214e20d428c48c7868a0d7a3d3c5a5133a25741a2923b0f0226b46b2894080530da42d2800707de0fcc4018e8b00521e9c4e7899d0b02429c4ed47a7805220243ff88031d160da45c983f30aea47f436f8f5d0a3216144eb90a71331146600389a707e20fbc2c985950956146423b402990121ffc5c985a5000e0fc41f788fd1226242c2ba85850b2a12ac01484750c8a24621b4cb930b4a0fbc1b48913121615d42c287a71006202474587ff23fa164c36f853d230a240a3d3c36911c20e243d383432475146670783f107de12ac28c88c686d30d6c1f9912311a62e9436f801521d617041b481f091a70b542d28007139e27a44694ba597260e242ba91fd114622943ff880b0f4e48ec1a1895712a6161429e8592934f272c70792908f4f0d6c3d38389134e359492c88dc934f0b1c2e385c1003a00540d0839902960be480889a5877243623d3cb930b4a001c2e0801507de0fcc4d189ad11e6269c2ba8581029616144d2853d0b26213c74591fd0dbe1e9a4f4c09925791e9e875868503e11b162c188f88b3b3a04337447f86ee0f62129c14d04a50d1e159908a800f0d1c4f4842f0f4e11fc00386c488ff0d1c4f484350f4e11fc21285c70b820fbc2ce8d9a93d30fbc3d383f11b291e9e1a38429088210ec1f880071b4d11fe1a383f107de11fc6d546c587e20fbc3628e4b088e391a362c435085e3942318c6030c610d1e1f88da5002a0074212834701360fbc36287a7023a38a42158e188d8b005400e8425068e026c2e385c107de191c4f484250b82171c362864693d327a408886b7094d27a671084271c311b1600a801d0d8a0d1a3d3c7a71c9e10ac73747a78862109c72a46c5898e026a1a3c3ef07e227a45d284250b8e170432383f107de1e9c4f48ba50d8a0d1a5d2ce67086e11342218e4a93d31e9c5d289e90d8a2fac1f883ef17d210a421a8cba93d30fc41f783468f4f27a43d343ff807a0ffa5f5c3f107de37ca5d2cba507de0fc495b8ccf084a17042e38646974b17042e3842507e22fac2148ba497d70fbc1f884250b8e170465a8cb9086a191c65d4be9996a11046614ba58882191c6614b759b3236942168c948f4f0fc41f787a7197233042138cc88f4f0fc41f787a7086610fc72447a787e20fbc727842d1cc1055e2c383a902ad1466322847487cb18ac03e83f10942128c33880cf07ca1e9c45643e5822235da014c3f107de12ac2598477013222b2003c4250b8e17041f880071b4616746d5400796ea10942e385c107ca007400a842d08522e946d98dbd193e00a439687391baa374c6c985e50daa1ad4889809b0312373c6e481131a6e343402f830f0a32001a5d2cb75085210942e385c10e6616746d64b75884a171c2e083ef1b4216746cb4b7187e20fbc5b88d950862366a5b8c427087a369a4f4c9e907e20fbc5b8485f888a217a5b8cb71196a10bc65b4b71887610a465f49e988862dd22cec6c50c8d152e1d5854a87b70e441ed459b8b3631642ce8db293bf19145b8459d8b3a3aca469c8d300fe2672463c9df118e27a24efc53d13be231e2598099118d2e4e1f883f318e9167e34484a08b37167c635859b1d652dd61f883ef089210dc7234b71899246e25b7cec1087a3f8a443c3231f7116d64328873110e197c2da86e896cf015c080844b01112d7e02c8b5e96cb17743194b5f805e445a5abc4ed1f960b847674b47872a42ba5a2c38f0cba15d43a745e18bc23f22289c5131a62145c6d445138a2a144c69a4b43968634642738d1e968713ac2748d9c9517156c2864a8788d617bc42547018e023b344328fd89363))) (q (q (ReplayFast.packedGroup 6 0x138c8d588df0a2a0e5415a83551ae11b0e8f7835e8b1709146a74515814e455446f44e3873a237c0538fa303420cf40ea81d9004a17442c181b306da0ccc0bb84e2873b31d41ce44cf875a0e5475e439d81f60c1428a858b0b9e170c0ea81d3073a35444e182451b161afc337439d814e03ec0ea81d3069a0d4415a82bf076a0e74267810311c21b2436186811b7e09146ab48e183aa074c4708d66873b03ec00981d70036076404d818b09920e741c0912f226d0e7631c839c899f07540e9810b19121afc267458b98fe321c48e858b01f607540eb834d06a2258c15a82bf12d20ed41d2838507862004742868d053e033c0e185871dae1dac4b84c8783aa07648ac83b7034603ec75e83d324ad31fe07d83050a2b35c40ea8d6103a6353c0ea8f050026006c10a8c8d030e064404d90011ffa34bc6bc8425031635d46b980630a2a34542f48fa098eb31f404bc0fb0026006c0e981d519ea026c0538c7501f6004c00d81d303aa33d404d80a70426088404b8d6898fb07540e991bb1ac131d66a6821b1aae025e8008ffd08e2124c35f80970941162e05380fb03aa004c00d81d30042270c2c59001013635c423891391b0d31be19f90c8988b1c2c7864523853a148c14c4c3780fe297260dc29d243e03aa60bc41918893056163834d05f92e661d291fb2425153e3b3854e935f12f424a4209803a30742ba8209181e0e245cc8b23135e06842c18c370792316440486570ffe12548cf84ab182a165c3bd856f0a86305c60d4c37874630da5ccc209181e0e9400e8c1d135e15d41f78c590956195c9034b5d8a8212bc2cb4a51877603940e249af94a22c8c4d78583018e0efc4498eb501e52946053801d183a08242c38c6f0182294406892130f721f8c5ae8e81173131be5e58e81173208246078387003a30742c383a50792200474281c3019e1a6c25384ab07dd08263b4835d0411305e26b8c1698db43ec08442099d020e54764820898bf0e542be907918be0f2a388c58517dd05e626f81790a691c3e388870f0ba52d7611583ab050219c413d81b7047e03ec1398c0f05762d740e18587183a337c25c914a96bb0e1c3da8e850fb22004123916d04262d7262fd1b1180645e262cc389213e0f22479c5730f0e429a456c233115a0a8c14c8ebb11e6099a620ce850b3130f62298740986f072c5e54c318d2a1a3c2e94929887e24a2131c02f042a016c74c8fb284ab0954131838086133dfc18490668ca30c3c1858df68bd734fc1868d3a8573185c61885c3201a004c80081d70036076461b838105720e4c34d82bc85731a6c15c40978c2e17ac63e8651201a117c6188097003630dc75e825f0cdd30de89d84a2812f19442e98d09012e0af2618c28f07660af204bc2910945024e04b8093004d308638681771e4d307e30385db085618ba608c21b1dd1300e0508047000d2ffe747836d03652fee6d88d0b020232725f8c38924b12fbe2b9859297d70efc75a4be9880a031c24845a3897215742d144c58af613125d2c68f094d2e4e0458fa921e9188e311828b110e082a003c0071d212dc600391b68cab001c32a49eb800e27aa5a0c00724c527a6003922293bf001c8d243df800e0f7a4edc007188109de003827693af001c93649d3800e31fa33fc0070cfd273e0038cf69397001c76c49c9800e477a4dac00723d103d600380f481e7001c07940eb800e03aa4d6c0071fc90dfe003837e934f001c8a249a3800e42024cfc0071f21148e00385228cc7001c331470b800e1c2a4cec007220526660038ee29327001c8834145800e05124c8c0071f0502ee00380ba930b001c79a45d3800e174a013c007004d1fc6304805b043e00bc04585dd0fe107ee02d906503f5044e089824a884701bc22a9127084507462ec81d11f9925fe0808f2092fb0134809497b92f6324c2148c9092f7110c21b8d9492eb01947b5496789aa13c62bb84f092bb3b348bd4957848a2d024a9c80b12770cfc91d49338546026a35dc5eb0d7619ba496c5f90e8124a61fe8f250e2d07ee02d81fa924b49fc401491982663ad41b683ca922712548a48490921712cc365490387661d8a47ec37b06e20be23d0c09f0f4102f600380b1017923e600380b91d3d23ce00385f70a4523b6260847c91bb0d3481048d781ca4402461c4b30b2d22b611982a30539214610f8edc8f4f35b46e682791a1502fe05f82668047134c011475d99a608541118e08805300a46af46d18e663752104d05b0411094e1d9875c80471914368401d8aba1692003c01d0046001c25582528b4f1d9c2d342538af6094c6268eb28b370e948ea4007800e166c011478987460f22390d2450b2d17368778e588b8f0e541ec402380461e9a2e0c33f070a49e48c4459f9d0e1df21f8c1611a6d0fbe2ba83890b61008e011800681f30ecc2cf4023803a03e42e6832d004617342af85c70b8223f43238b708047156c3c480f90a76008c1f884bd0942128c34d80cf07de16142c8884d1d0a23748c481c307560e944bd925d12f90fbe49d89850b0e0eac7a9859081f3157c2ad8023003a0fbc07c91cb0f12242c2c2853b0e4216423c4c57312051c868e5884d1d0a1e248c4872111591e268e588dc8e432164405884d1d0a1c848eb892d24ba1df449947218e421c743838ed712f51c864458507124a25f41d2877a81f3) (ReplayFast.packedGroup 6 0x3e547734481881a120427ac4f50add22b622190628f87178c0f187c30dc10e761d291d5073a4b22167d0a714f102ee1da836f059a0b3c05d88ac969712cc1f74acb8e1a493a4f7c6df113247f24f0c7650ab61e8c1aa87070cfa1a0c1ef873e93770e248fd47ed844a4132101c3850fd9018e0318202874f0e9c90549b58afe30423bbc58317d109861c882608a8f175c3bb45158a2a151a35fc2b10d7d143e1aa850e88ef0d3c23b47d188621f421bfc37706fd08261048aca935b1d9c87642838be20a0a4d4c66523190b6e1c582da848309141204363874e0d8a4d3c3a713dd268602d90648fdb0cfc3f642038436080a4c6c3a321d1195633f86549317096c9594805870a20124c0c28923a50a5e1c7829692ef087c63c492f8ab64272490c35b2519241e0ec89b491d71d944d34759897a42e425181a7034a108405e802708123bf23abc4bd094d1d561d9876921c51cde80e900911a50f861f085928d870e945a546bf818647721c0c1d713590a3e061826a84f30ef41c040bf873602fa08ac1d51ade074c6af82791b0634341588111021e045464f8ce51b66085402d886b128a371412286bf1b9109d61e082730d3a0a3c13a915d03ae31ac0ec83811b060f0415d83f187360b2213ac69d03aa35bc0e98d5f0036009414790e321da1d7c0c087371a6e246c13a85870b1200744f0427587121df44008e8503aa35bc63483a3038609d43fb831112950c560eb8c6b03b20e041ca88e6851f0a3c338801b004a0c541df83b922a624bc4d089bb03020fc218ac6c304e60c52361c28f0ce21b0a39bc2170426020c6e246c3877a0efc1dc9153098b25dc490801b004a06041f88980862b360c15b830d9d020b22147c28f1b9e0a3c18683d11afd0c361de830d051e0db46bf8e8121220aea186c28f0eaa37341dc81d51ad60c546c6830d11dd0c5639a872b0e6e241c6e08dcb1b720d6c0e98d5903aa35ac47582e31a3a062c64d805b005e11345c9428f8eae360c147875907720efc1d986c31b8a0e7c0e98d5f03aa35bc2e485c3062a25a410a82bd0c8e327c22f811109450c566ea81d51ade31a415e84c5129a252c48d898d061a0c52361cd8303a6357c0ea8d6f042e0e7c14783b3077e0ee43ac8dd51352327c01786c3131603ec15d9273047e343442481010f7e36cc7e984991b5526a615e8dd503aa35bc63481111a1a26364a68947129609d418983891e2a1df24c5c1d31abe177402d802f0d86447c04446c38872112c6d584991b650c561af88011d0a1b0c0de8587062a26a24b1c3a5225a4622174c33f05860ba248aceb71ad9145628a898d0686262a487c3cf19fd241e0ea81d31ad6356410b8dc086730d5419c48ff87a23a0416488f486d307540e9810b0e6a0da2475c2c91319145e0ea81d703b2312482b8d6e86670d0c1e342ef85de464a18dc3a325910bee1d292c885930bec16488ef063623bc0ea81d311be0d0c04189c286370c6c47f835b066623aa18dc6f707420e240e9901d11d60cfc16183c510021fac18d815f0e0a241c0b08f7511b10bee16488ef05f6074c80e801d121e0e2447585750ab6237c28b888b11cd145e1d0833f078a20043f582c3211a07e4882815f1eca241c2c2851707c523860ea81d311c23c1439a8d8291c70cfc1c491a30e990cce1d0833f07c90bee47f8577059223bc1d081d903a60ccc36f86e711d60d6c17d92c1072e238c4b18765259224524b1d15b0e7e438c46c853b0aba241c94e890e866723fc2bb82c911de0e841f9834311bd0b26164801d121d0b260ea83550a1e241c0ec915911b216241d2838903a60ccc47f901d11d60b240af83a512c641d2164c1d503b20b22199c5750b1207540ec81d30a7a164c127884f02be3a2c199874d214e0db436f82fb11d5321e29e83e298ff37e46bd8e168b17162c66f4c7d8aea47f214cc1d503ae0eec14c46b18aea43da328c5cf0b861ac22f5cc7d0ca217ac69e4651862a19446f74c7d9c2a194469f4c758b0e484a4efc3b313bd3046264918a93bf31344ef8ebc8533039414c4b75887a3fda4efc9df06ba23824efc39511bd26b60ec83b3070125ee4bd8b7492e30af413546818972341a085c681021635a410a8d5692d317242e181d503a6357c6b78217042a37146c1900d193d258e1a288de9077126429b451586820d144d0450f82ee143a271c01300423fe406644cf85ba20ec446439d900215847b041a989c606a44a684cf11bd06a61ce8355035203ec0ea81d90782145466f491d8ed625620d4c4e306aa03ec2e485c303aa004c0eb801b0ba207640e98021019a068448e8d511ae2133c15a83b5135a0cd44ef81a91292345c1718d8f0e2a364a48ec0fb0026008406681a109c60d542e485c303ae006c2e881d903a624746a7896902de258c1da89ad13be06a44a482dd1a29258e4a380fb12c525a607d81d503b20ccc7a083b7128e258e9398e93123524760098021019a133c0ea81d90a2b0ad41da922a899f068426744e386aa0e7407d80130042138c06681a111c2133c28a48e198fa35c228ac013004203342c181d5003607640e982b5057e0ed47a083350a2a354467a8c110136355c2648ffd0d7e123a28ac2bf0026075400d81d30a2a33d410982211aa514560ea81d313861b1c6c944e383aa074c66d8cdd042633821cec0fb073a)) (q (ReplayFast.packedGroup 6 0x412427d84f4806701ac0308dc30066087404040339b0201442fe900719c60bd46e8806b00c2370c69080330103064464e40338bb2016c0198e9d0c6901ae6c080611b8634846338dbb00d6327422680811b52073c6c8828d0612357402882f520a637446b685d9043a3ed2184c0611b8636040408da9051a36ec0358c9d089a34842ee822306123ed46b6430980d602046d481cf1b220c940ca428d8c12180c6b68dcd00f6225a0e7c0811b5201846e18dbb00d632742268d811a4208940e78d5d0fe240142678d6d0c060c146e6828b1da9073e0308dc31b7601ac64e8225010236a42268d811a42319c8298d6d0c123b2c19d88691ede16ac6e3869d04b6120c6d886a31e7e3732040cd211b7601ac64e80611b86113402e80811b220894089c7790f9502060308dc30c0e34846dd806b193a11340168d8118ce450c6ae805105ea37442ec84eb10da208410e8d351ada01dc817406b9b7601ac6ae80811b5201846e18607039e17746c08d2102263644184882310d218d431782171ada18dc6e686a31f7a0a32184c0611b86181c0e6c83d030e34d2089c221200902066dd806b1aba34840308dc31b0201140e784550226319c0408d9104420b748028b530c021d043788422810301bc04d811719c60444685809f0bba00e40e681871a6a04a402f8081042e35b431b84a6810325441aa80811022219482f8d6c839f01146c080611b86109421a84471b5236c4089c06f186501ae6dd8d8100c2370c0358435088e36a43f98db080d736ec6c0806b1b521fcc22a811280d7360481c8dc70bfa01140f982d503e208fc0308dc30bae3484303806b1b621a940e78d910542374427585b51fb5073e35286070bae3194317886510c6219c4398e971e1e1fd432f8f9d0fa219346e68d0b112a35b410d8f7f06960c1c1c483088227360481c85fd200e0c7a035c0611b86181c2fe8d81200e338c0228d2108ca047408986fb0136342c6b6806b039e3edc69a46b59e6235b22f1c48519c510ce27f9048851b371c2418db080c301846c04137a0523732030c6d100c101a6219897e80c301a468585ef1a42319c6dd8137193a44fc022846b109636a46e683e900c21834146848520d604746718d6d013600cc04f81cf00d634d428981290f050a36633913f0bde11ac7bd41379b7601a4690802d026e342c2f7828d0d92121423186b51f1e338c6e68da9086e40aa146cd0b00fa36c45fd844904ba36a47c786c71ba9097602b80870f1e3c3c79890291ada3ddc6e641379a4236ec01680691a16015c03e81371a6a01e403b8da91ada10dc12e8bfb103509762f7848508c61ad4671902b1b9904de03e815f0329035e685805700fa187403d903d1b52144c5fd84371f1901a66908137001a01a403a8073193a36a46b6802d04ba35746c0901724aa1b446dd8c79086e0a3478f80d6826f04dc131c6d11b7504de63381371aba12046d490451ada01446908263193a00b421b8d81202e495481a828d825a338c02d8c67222a021c6c880fb020646cc1468db08903114c43790b92091098e2188d80826f348409b8d6d03c73e646c041379b0210c464e8215026e36a4229849f093637346d887af021e338c3e188471b8d04de6c08431193a085401c81cd0bde319c1f4861508ce36c4242846319c612746e6894f086e36ec39c8d910906371c2f1824503c6192c13187bf10b60c2c3698d350902102409b8efa929f08547bc44678c2a36042188c9d042a1ebc219906084bb36042188c9d042a00bc2f7800d00e201d469a8da918e636ec2338f7d04ba10346908dd109ca04a47ff48799fa636a23d7cd8103f6370c2188c9d042a00bc3d7805b10f21e3c04548799b0207ec6e18431193a085443c84531b521ebc7e9487983f6370c6c08431193a08543d785ef18ce28744a7810319c6012c050848b081a009c435c4db0add1ebe2128433089236a46dd849f10de21747be87391b9a144469a8d210f5e3642218c06902223ff20fdcd8103f6338c025810f091a371c3528431193a01a44358425013521ae0348d81021e012c10b86090bba18cc4318fd310f236a2218c1fb19c612346e386a5042e016c017844b1d3a44c20fdc0cf18ca10c464e805b0896040c43581fa8863085c2ee8d8100d2044464d8da900ce3dac6e68291200611a46dd82171b52019c2ee8f6b1b9a10c46c08c8f1b223f7c6ea4c8f842e18241d79005191d326e0228d81022201a443c4c99893636a264ac4991b61324e24c8dcc99231cb46e84c1f8a6e144c5b4487988aa026a2a3c2251939000631b8dcd0c0636441108d5d2072371c34f854708d211742378d9f1b5236c40008c1e8a8f08846ae90391b8e109431b8dcd04ca40247de823f10ca21cc2a342659b7610946cf82651b52181c33c8d6d0c6e373443c8d910442357481c8dc71f7a21944318ecd1e1e203441e8c8f9a422dbe0c18d3490f3181c0c3818b1a6a20842748d208cf3181c10b821b1aba364415081871ba234d4273882084cb109422c8db104ca35b43048217043635746c890390542371c3808dd084cb176c31b8d011b9a09cc351860316de18bc671886510c63b3443c880d0cf23484325818b1b8e364413282211ab93236303841304e2218c6908f0f1913060c41e8d3498f301c403a8512982313647794be9806e49325c9c1a109ae) (ReplayFast.packedGroup 6 0xc64e803908ca36c46c085dd005a07ec6b681830c6e062c69a8dcd000225d2025c003193a00e42348dbb084a001c6d48607191200b2015c039084a001c6d48607000632742348dbb005634d441e882310d211946d88fd91b8e20fc6c0402b800632740c1802c800f000c64e8c67227e115401c8dc28007319c0258dc300c635740358d35000636a403c8480800700b40258dc300c635748218d9118ce013c0358d35206235b410c8f7d1b76074c21b80691a16300c0038ce3013a00ac00187910f3213e482484631b62040c054406980c635740258dc318ce00b4027806b1a6a40c46b686151efa36ec21b90431b2208644308dcd0c2e3604096903d19c636c4015806880d700b40258dc31efa018c6ae904300fa057c0cd4063805a012c6e185ef009e319c0318da908a60202031c02f005a012c6e18f7d1b7601f421b8063042a087c6c08d6d1b223e6430e8d051a1640f45fd80d704b9018e016804b1b863df46dd843700ba103c01780630a261d22031c06b1ada00b40258dc31efa36ec21b802f00fa341403b8d9100c6374474d846303c6342c5fd825d1b0101ae016804b1b8617bc0278c6700d636c4231808189f21032035c02f005a012c6e18f7d1b7631cc30a8d3500d2342c038846680c7179c017911905be087c82a404b809635b40358da90072109403e802d0806018c6d8808d1aba020417980731b22342c5fd87d11e3e44d2046c04b1ada01ac6d48607044600bc0348d0b00e60202031c039084a12142418ce31b8e018c6ae8223221d018e01c84610806012c6b6807d005a020417980770335012e01c8425005a1824031804b0f1e3c3c0468461089e36ec6d4883d030a34d2046c0390806018c016808d05e63572046cdb100961e3c74b8eeb04e60cec43487910f92018c10e86090072109403e802f10922d940fd8d81047e1a743528dd51b8e0f5c246811f0575012e02d821d007210940258d5d005e022a025c063009600b2031c21d007210940168d910fe236046ae81d3026e044c671825903ea37442ec80631a6a300c242842500fa2fec04641378c1200e4212802d0f1e0cec74b88691f3e3f3469a8dd1025e07d474082f6822700ac212911480d701ec03540819b0200b40278c67010208941118d91205e3572040c06b1b5200b48a18d5d0bfa401c4668ce31b8e00ac3a3406b80721094633844f1b6201446e686030d4636048298d5d044600bc5b2886906762d9c68582891a0101866018ce280a3225c6c04039805a013c74d8dd10bb200e40288061193a01ac6ae802f20821f2443280810bea371c3188dcd026e16ac7a686a5022504de21c844b022732546d4408180d63574028802d1d36374401c8061193a00bc82087c910ca1f1444482df09ca14040e8844d1b7501ae0168e9b00a20cf431590490a021d02030c02d031a014419e862b005a3a6c3a04051805a3644028804b1ab901466c880611ada014464e914306aa20446d4406180a232740178039005a3a6c6e885d900b6063c6dd844d1d3a417a028c18b005900e601680391b22012c6ae822303163272025c5fd05e500e6016804f044235742fe904902a607ca016c0611b863604035802d1b22020401c82250442086c64e8d5d1ada011478c85fd209207c40f9806d04ae24cc8438226807300e46d48081009634d40328051005a36446c080611b8634840898dd10fda1f3464e8d6d008a18dc7948dcd023a3dac6d84113810200e46d4802d1b2201ac0308dc31a423c6427f8c9d209210e43e58fc31ab9020601c8da9005a364403580611b8634842128469193a089402e81128097012c028c06b00c2370c2ee85d91aba10cc6e8404b807236a40168d9100d601846e18d210fda062464e403980d6319c2288039039e357201cc06b005a36440308dc31a4200e4110804b193a3c646e881891a6a1f346b6906d0c52079a025c04b005a36440308dc300a235b417a87f080a300b46c88d2100c2370c44687bf0f5601ac228904b0401012e0168d9100d636040308dc31a42319c30386090c0636a46b68dcd08a2414c82588830c6e0a2c6ae8d350a22327476a888d00b204a41828c60805b36040308dc3005a00ce303828d1b5100b60358d8100c2370c6908c67006635b40c88c9d009600b46ae80510bfa40b4829902f200e07c46d4807319c6094421c8d0b0c4603f409b404b80d6064464e80611b86088c035804b0e623742025c0331ada01ac0308dc31a423e5c3df87ab0096020421284391b520c94100c81111063e6c69a404b9a423e5c3e4886500c23fcc6e1403380c2370c69080331aba085c184831f193a016c100804b19c60d2c6e88f970f7e1f1c19d87171f6236c46858fd319310d2e398806a840300cc6ae80611b86085c184831f193a016c690803900d631941a58ce3040237442fc84ff081a11442308da91b623d8c03489a10e2d080602d80611b86085c6908f970f7e1f1c19d87171b62080443c434b806635740308dc3042e0c2418f8c9d0bba34841a58dd11de23e5a1a5c0611b86085c690803900d617e427f840d090a11446d88da903f601a4685431f832201aa184c0331aba01ac04082f580c2370c02d8439089636a46d882018906371c10082450bc508060308dc3042e348401c81f710921efc74b82010932126c3d3403380d6319c0198425039f))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4813929a809b011c64e80031b3e1b446dd84291b5210ec6d8914119c6109430d86bd1b8e09146c0811d201a40042f680411ba22d0c69082e307fd012e0018d9f007a001c6b68213008e327442e818d0e5a34d46908dd1025213b47ff40478096001c6b6805b0006367c0188219008e01343ca87ce808f011c6ae80031b3e1094216843f1b5236c430d8068809b001c6b6821900b6000c6cf803110fa001c6b682190006367c018804d1a6a16bc1fd404d8006367c0268da9008e357442e8dbb1f02374482883f91a4101360038d6d0432016c0018d9f0062013441287970115013600386b4808f011c026879100af3b3402b405d9e6236a202bc00322f6367a026c0071ada000c6cf804700624452023c0071ada086402d80031b3e00c42168443087e36a46dd8db110ba126c69a872d0616374482087bf1d2e07fc24c87a6800f18740018d9f000e34840238c9d009a35746c08f991a16015c02e8d9110a210b42218da91b7601ec8f3405d809a35740238c9d000e3484682806b0e721cbc69a88151b76374409487a9027901366c0804d008e32747cc812d1a1603f4671404d809a011c64e80031b3e001c690803b0c3a36047cc8d0b00ae01743c887931d9a1f243d9806b1b2201846ae900b084a11b422b8dbb1b5213a40dc90291a6a489c6e64061843e31c202ec0031b3e021c04284250886402c6dd8d5d0e72087c6c8404d809a360202cc55f033901360038d210006367c0238c9d1b6210fc02c804d1b2225dc6ae803b1f3204b46858ce300ae027c04387910f3202a202cc1e317f501360238c9d1a0a34d402c80031b3e10fc0038d210076021c3c88ecd1f96018a023c0031b3e001c690803b0c3a319c80c806d244235747858273008e338c0f18d0b013e01346d880ff1b0218dc6e6805d015609146e3860b084a117c3d08da880bb17a43ce879b10ee204c37083fd1b8e1094305404d88e21af46e382451b02000c6cf900d06aa17b46c88dd105ba13b41ff40478006367c63390191aba17a40368f0b0c3a48841da8305000e348401f804d008e3e6444a8293021a268c8008f291b52109423981691b7634d4032805c809b11c408c40479a16187491080071b62011c0268da91f4e0d54309404d9a6a017c0018d9f18ce40646ae85e90c3a488418280071a42103c213805d1b760644026405d8a263e82026c0071a42065c0268c90808f000c6cf8c67203235742f4861d2442001c690906f1b52109c0c48dbb008e08c2026c0031b3e109c7e58047901e3c3c6c08f93007318dc6e64007800e144401c8081193900e60268db10006367c633807d006210fc0238d3500b200e46ae897d20a201cc6e88bfb0bca021c7fa87908073011c69a804d1b6200e4025c02b1b2100e60018d9f087e00c40308038808f01346d8861d03aa319c0978d0500ee47dc6c8897d04e6012c6ae804703c6342a023c0031b3e10fc0188057020224a40458ce30f1e011c3cf80d5004d0136003861d0006367c0448c9d009a11b422b8dbb1b52144c02e8d0523ee364402588ad007101865af821f03c101361318089193a000c6cf80070a22220c6d4842d0c3a1af46e381d518ce144c682807723ee36444be804d00963574685910f00c102260038511010306347d38dbb0306144a035c0031b3e1ce43978dbb1f023742031c72f1ba1001e003802b8e6a3752003c0031b3e36440038c9d0056078c68580631b622fec21f806b0096287409282ab0c160a2c5b68dc70d423732035c0031b3e10fc02b80311a023e346d4406383c6342c0158007193a364430e804d1a02082c6d48063043e3574034d00b1b01018e0018d9f085a0ce45b4404d8c3a1af46e38d910006367c633804b009a36a403d8883102225f41da8d5d00c6110c6dd885d0a4a1cb429084f720420dbc1bd82cd1ba21fe416f8ce304de255a031cd810006367c36486470bda37446ea90690e6636ea026c61d0006367c018842d1b020a2c364900b1b9a191c6ae8f930bda207417f8dd08057001c64e8d9118ce10940158da908b601ec6808dbb12fa012c6ae80031b3e41a401ccdd1005b1c9c6ea402b884a000c6cf8007193a00c430e805d005648b48fb802d17f63e32016c46d033500ae0038c9d00ba10940018d9f18ce00b4039889512fa37346ae860d00561052016cd91000e32740258425007200b2025cc67043e35746c0804d202e495414382ed1d4d00e60038c9d00ba10946c880031b3e11b46dd8411103a209476687971f0244646e890511ab900b664e805d0006367c0188bfb10720222003c18300da3c2c30e9221076a319c80c8d5d1a6a408419b8007084a117c6d480650006367c208802b92ba2072003c04103aa01b430e9221059a009c1bd8f0b076a319c80c8d5d031a36ec0018d9f1e52036c05d80071b523e9c92789912149001e20784290a6e2da45fb81dd174d000e633802d009e000c64e80071b5200ac6e185ef1efa11ac6dd8e9b1ba200e46b6861d203241ac0c5806d19e648846ae8db11b22060c46e8c2105be10bc2898bf6807300b40158dc31efa36ec0018c9d000e36a40fb80670c2a060c69a85131b0210c454387a70316105c6c8882506160812015c003193a00e4232800700c63604015889d1ad900ae01c804b104621a40158d5d0bba109410b905e80c700ac6ae80071b52) (q (ReplayFast.packedGroup 6 0xb2474088b5168a007446740179166003c00b88bd057e0fc40078017057a00ac1de8ebc805707540e98c471892084c62740178ed2471c45988b9001e07540e980171bf6376c10b82151c7e32cc15c808304a5005e1a088bb20ee0e54454400f83a6003c15788b3116a005c45c81dd0ee6357a00bc00f0ee6003c1c8801711660aa445b83dd075a22ec0fc8516802f003c15788b511660f3c1e9801703ba0d6445c401783a6311c75e400f917a003c45b82a5005622d445981d50026006c0e980170136191401688b9068a07746af803113861cac2ab40319172170c2e881d30dea2312016c3990296138c85d402b859222f200bc1d503a60da4014400f917a09cc18682b4801b15d462c400783424a02001d099219e1d6a000c0031b3e001c6e18001084a10ac21e8445088236a46d88c9d1b7600346c080470fe62452006c0071b86000c6cf8001088a327421e8db1085636a40068d5d0fe63602006c00d1b22000421280031b3e001c6e1843d1b6210ac6d48067088236ec2228c9d0312063469a8d21111a1efc74b90251ada011c6c0400d800e370c0018d9f0002111464e844100c500060038003001a367c64e80311b8626c400380031b0200cc6cf80011fa2370a006cd810002000c6cf80071b86176c0078dc7001a36c435280170c662dd427e8865007600f46718ecd1a42357412c83f703ea37442738060802f001c6e186090c0600e46b6400d800200b40038dc3000600346cf400fa07235740078dcd0c6e35b401580071b8618240018d9f007a000401680171ba2205c6dd845d00b9005e35980031b3e00042f98881047e3e12007c0031b3e40e46ae803d0002001c6e185db0c063fdc0038dc30006367c000802d0d4636c4006c46f08b236ec6468da8800300046e3800f001a3272007c0171ada001c6e18c67044a088c6c08d91001e3572006c02d000e370c00180491aba08840068d808093000402b4017800e370c10e8217193a012c6ae40019b0200b400180071b8600046b6821d04363274006c0171b2100060168003000e370c000800d1aba088c64e801783220992006c02d0002000c6cf80071b86176c633800d112e3734301869f205e01246718fe30bc100060038dc31b2200042a3400d800e370c0018d9f18ce005c006807300da01ec6858c9d1b5208946c8902d00a209641288ce30c4601942f04051a05a07b40f882eb0b7616f4142820b047a221a016c0031b3e001c6e185db005a327401880691b0200cc3d88c67000e370c6c082251b2208746b682231aba003c6e3869f1baa3734028828b2132003436d8321064640b4777400f8bee096c0dd81ef001e003417882eb041e0a142e2823d110e3bfa034c0031b3e001c6e185db00d236a40358635051a3602035c0031b3e00b464e8031000e26c46e140698006367c0168c9d000e3db46e14067800e370c3018c928067001c0198dc2805b01a40c68d21005a019c6d480071b86000c6cf841310ca3b347e58dd10e523752034cdbb005a001c6e180671b52181c0018d9f183e060c1388d20805b001c6e1802d1aba08846c88063000e370c0168d5d044236440c58d2100ce36a430380031b3e20344078f0f039900b60338da9005a35b46c086fb0086001c6e180031b3e18dc7a28855023a37346718d0b1b621a8c25a40679b0200b46b688830a2218a403681d50006367c0038dc30bb63d1410688111a02342c1828693008e36ec0268d21101a20643c28067008635744468d91064a34d402f8fa080cf01b40ea802702ee0b34865404d8082060c01381330a69011e7a28d010d260a1c40883050c52083468588830a2201b40ea80071b8606342938d211a6a04a402f81911b2214941668165004e1eb402187c9111a3572016c0071b86000c6cf8609005a3574023821b1b22360415090391ba2371c0268da90fe636c40c887011b7501360018d9f005a35740038dc3008e360481c8dc7009a338c2f0880f1e1e086c6c881871a6a182441e8063832236ea026c02d1aba001c6e18047043636440018d9f009a06446d486791b75011e0168d5d008e015e6e3804ba0723602023c02d1aba001c6e186090006367c2ed80470c66219476685e119c6012c6d4804da536045c6c0404b8006367c0038dc30c12176c7ea8047805a357402180071b86000c6cf86a51b0236c43f9811d1b52026c0238ecd0bc2338c12c8e251ff607b2023c067103a3eba016c0071b86085c02b886500063fbc6cf402b8006367c0038dc3042e3fc2003c047193a00ac690818b005634840168d5d009a011c64e80071ada36440318dbb0096117c6d483af16dd012e0168d5d000e35b46c88213005634840268047193a060c0254063805a35740038d6d1b22084c0238c9d009a11cc0c4804ba06634d2015c0071ada00b46ae804d0006367c0158d91042631c480a87bf1b763c3c025805c805b00b46dd873900c501967b98dcc80c7011c64e802d1b76062469a80631a4204a40018d9f007601346c88b571921018e0238c9d005a01860c68dba805b011c64e80071ada01846d4804d0006367c0318d21005a1f046e84063800e35b40238c9d00c236a430a804d0006367c8288dd109ce20845b74061850641c42f881d31f4e186c22f86470dba1952026c047193a000c6cf84250da236ec21d84291b6236a430d804d1aba) (ReplayFast.packedGroup 6 0x13c449341e383ce16140f181ed833e07b20f1c1f122ea079c2c281e3126207d61c481fc83c705340d881af03c507c60f3858503e207ec49b8ffb035e26541c681fd03ea26da0fec57507da0fac415836707c507ee0f381f10b0a3a047fd81af03f60f9c1f481fd02321b9c6288c5b18aa318c2fc905883fb263c0fa892683f715d41f683eb256a06a4415885912ca0d9c40591d483eb0ec403641f183ce07be0cf858503db0fac1f685751055079e00e88d103ae079c49f819f03da276408c8ffb133507b60eb801d07da0fa48ba8ee5138225cc1c483a5173247544c388011062466c28d41e7803a3fec0d7899b03b227640a681b103c73e8c1b780b50286021c009836d0ab6078623c81c483b315dc0d441d78b0600742c4893f112606bc5f5806882330f9c1f683eb0aee1b9c08c41d587da0fac0cf882a83a73bcc26d80688063224c06f803080df01bc6558f1681470984051419187da0fa40c841d18ede1a020e7c8ab11ee1f6c46d413d87da0fa409e403181b200c428c41cd9dea135c0d381a500a205d4210908e80a3014400984090a1106ee2048012837342440d48399132d06b61df806c83530f9c1f690a70dce3c720c8c115209d063e09f8088830b15f41cd83cd01ae0f2a0a2c2c7069a42fa09ec1151066147209bc19f07da0fac2b387bd038104ce3828f5e825b026408f412987d2242408e84d718ee15ba08ec41912110466277882680bb0b1c1a781fd00ba40da08bc2cf14e104561f583ed0ff5044e20085590afe16044da849109b6136402480b5012618f423e410f8c8a132423e410d81763f74052410b8b0601a40d089190add040661b8bf881ff186401b900c81eb0b8c026cf2d03c9003e007804c81e7003c4f040eb801e1d6206bc00f180503560078c448127003c04940cd801e30c205fc00f0e1d02f60078c5e8177003c47c40ab801e02f204fc00f0ca902760078b40812f003c4f4408d801e0f7a044c00f13b5021e0078276810b003c4eb4083801e274a040c00f0cfd01de00789ce80e7003c4e5406d801e2722035c00f01e901a600780f280cf003c0754065801e23aa031c00f133d0186007866280bb003c3854057801e2672028c00f1331012600789928063003c0a24027801e174a009c027001f003c4708012805706b41b681c8804b12b42bc401391be00ac4a680571166004c1cf83a100620142009c0131d022512009c02b129a0e241e48801001e074c6a78d831896012400981d7004a08fc02e87f70456090c4a38d7d0776194460d405d80ae22cc0d4894b001e07546b08d8306260c1c000871f1ae1015e015894d0092003c0eb81d30532015c4a383a311be02fc4a2822b23aa312c4018e8b212203041cc858b24f6252202bc00f03ae074c1c38945017e237a024c91b001e00744ac85750092277c4a64049833e003c0ea81d3074a0e24024894511be353c6b08c590792162c121880110061dfc74280c10b3222cc18880518352252a024c00f18b2195c134839b11bd00f6363924a80770e6484840219cb2173473a84451999003e01d8049004200f44a6895f001e173c2e18275128e0a8c4a2866f230100ee010803b11fe00c446f403b801e0144074803a80a3012401e82b6809712f40609206809300840078ec911bd00a61d092c8804300f400785cf0b8600a4025811700920ab41ea83d10cde00844d74049801e012c08b804900a20172024c03d0052012c024805700bb003c0258111007a00ec15b405791fe07642e485c30ba22dc475e825f001e23fc08e85c90b8607540e980570a2a270c323846b203d015e0ea81d924550126007804b022e044408e8029007a17242e183d70076012415b80511d7a097c80f8423094501460eb81d306e61412024c3d10091012e1b48028809323fc15b4029805200f400785c90b8607540e9811d0982191c023402983aa074c014800f007a17242e181110092191c22f84a2809307540e98d5f1b8a085c6b7403da046003c15882ab03a6043c024803d128a012c6af8ce50d6609146e4404b928e04546e740498092003c07380cf05660ac4155803d128a246c36191d510023a140e185871239012600782b3007a2532023c75d19a6375c10e8de6807b003c08881d503a600a4363810a807707540eb83bd137d00e61c48f42806306841cd8ebc804315ac75e401b8b0e2e6200bc4b30af1003e01080310ee6008401882af0552003c2e785c90b8607542e880391d4200ac0d4801711b223bc31388e6802f003c0108031055e06a401c85d10b86173c15485c91d4200ac0ea8395002e006c068817b1255006e2e885c30b9e172475081d50026006c0e984c50052305c04d401783aa074c67d8cf9002e084c487402b8056237a01cc02100620ec40d182af0552003c75e8395035207546b7831511be07e447740338aea163c8534031806600c401081d50026074c6b78d5f129a00a44b482171b8a1adc80084a080670c340188ed7056900c63b28020805b1614643402b83420e541c040218056008447a82c900573a0415f802180560e4c0098021072a03341ea83d3001e364c672809711bd00ae1c083b30b5a0f5c6354017987e3af2007c017001e22f41e783d307ae31ac75e400f802e0cf4007802b07420e8c1d288bb116e22bc4498f7505220ca402a402b91aa0e241e288031d16))) (q (q (ReplayFast.packedGroup 6 0x43c4e083b1007245e2087c01d0002244406381ab027604244ec83e707da3a8c4cd8d65135615dc37384f30fd20ba2063c01d000224442c180c7016a0f2c1b6816c8213007400089110212043c49f80310a7606c41b7836d1f4604560a181af016a019404381e0821f0074000891122ea270408481a1006214ec83e8fa3133642e44f185c113560d540cb816902e60192084c001003a053448840018aea0002051c4b71da5000600081291212161405188db021e245c08a84b30b2a214c42c87a50f16202c0008109039623a2084c0010062150447d853d120212cc0848d850ed21df447b41098ce21aac3158893019e127424f810900fa4aea094c0010146236c018853b02e21c1417781c6814700040878917022a12cc1f683eb033e161c0514115800200c429d811511ee0ecc3aa835d0ed2141c684890900ee14f45f48900822b0004455832d11b6161c0cf8129121204541d285870002043c48b87b5109e070c2ca80cf095a305c47d4129800222ac19688db074a161c0cf80310a760fb41f5854111f602643fd81371006057c924835e821f0004018810f11f6150486f8908821f000486f89090252043c1f384550eca3682094c0010062437c484853d1202191425f853b080211d2087c001006214ec29e89010802043a065c42100cb02d406380128013160c25b8c170eee1f4c0388013019a02847e04001800200c2002c3e707da1b9c8538f1b09e5000603281290aea14ec1f683eb00023a044b6800513aa16142a089c7001222643fe836718d24b243b289dc80130e242ba83e7250e1d345a286570dbe27743b284c90c8a3684366873b080619f40314005871215d429d83ed07d6167449b819f0b0e0e943fd87fd2592200c44c89dd0e0a4aac3a68765067a4942000c065025214f40008ffb132e429c452880b118e2552000c065025214f42a185750a7616dc2d983e90b3a1c1400086f91122223c00285870b1a24d420c84b71b4500161c483c107ce0fb41f483eb000a24d47fd8927214e22643fe8c5518a211540654005801200141f683eb033e0e943fe81371002059418783c6825304a42ce813d0b0e1d54498413d8b3a15d41f683eb0eaa26dc4988e811ff6067c4b5898f0ffa0e3c37388990e9904a607c812880cb3b948ba8fa300ca25ac5c99167137a22fc2c28541002e26cc08989c480cb06c41c1814d0aea14ec1f683eb00ca067c2c383a5026e1ff40af8801227a065a032c00703620db40328585127206bc0364065829a15d429d813d00ca459c20088cb0a822302032c1b107060fb41f580650966242c2ca8367105101960d8836d1f4606bc05a8401080e019449c816d810e0722032c541126a01944e8413d87ce0fb41f58c510a1a1ff44f741138992044a094c9bd0a7a26da073c8711f39037e37388e281b302840ca8479007e004a06bc14b1be242ec05d817501220652065c3e707da0d9c0cf89271262429c373889f105a13cc09d819d067a0f92040c4030101028e3fe8eec8073035c0e4403181ce036400e80310072278c3aa89c0807315d401c89bd0ed204a4051893880731d5401c90df138900e63aa857507da0fac01c8931033e161c3fe8899168a3a044b540398e0a464c33883bf0eaa0cb445f84b30e42195c32e80cb12d500c600e80390062234400e91671ff6037a07bc0cf182d00c607b8575006216744588007126e06a401d89268197032c342839b0b060684003921723b615bc24b926704de137c027817d130900c649c88cb006206e44ea4039827a03dc01c893902da47044f3416d81ee24e4461884f10b23a2c4058b450efa25bc7e28982807315d407d83c107d21c140b6915b23261d9444580391006202474587ff250e165c4618657095612bc90b89d10576154470e40398ce215d41c4877d1312160c259803910fe0f244b086570742032c4bc910902fd05b607b816d0eca250c461884f1d162d14740891e82db03dc87183bd12461df440490df0ffe230c4a1413d834200744f1801d00fe266c0ec90b913b104a61f683eb033e161c415411d8d06454a08cd0b901d6069c0d28c5301c606ea073c0d91212039c3aa88f681cf036448480e721be245a07bc58703d9039e07388db074a0074488858701b2242407b8597109a3a140e180cf023222ac90990dd11d1046607388db003a24442c380d9121207542b980eb120103de07388db01b2242400e8911095a23ec60b80cf0fde15c42b989010a9204a2073c0d91212007448880f70956437c48b84b3095a22ac47d80e7023a128a07bc11911ee0efc06c8909003a24442cb884d10b21f7c4058893019e03dc47483610ce21c143b1411981b224240db83e922f23dd408c876d122e0f0406c8909003a24441f481cf09663b7c48185290a5e369208cd15b0a5214bc73440d987d2036408c88f702da236c7ba889302be04f43b48c7b093e36120b6c0d9023223dc1d9819f02da00744888585027a057c0b088f106a2064437b833706de49ba09ec0d902da007448885850279046606c801d023224420b6c0d9003a15d448841198b0a07d206fc0df13b104360b481730175037e0ec899a81b300742c181e322ce03047518519035e04fc06c80df127e075c4ec899b033e046206fc13b03de079a06cc1b306da03640e2816d021a021a06cc0df01b2004a0f3c3ed126e) (ReplayFast.packedGroup 6 0x30048d5855b0dfa1c0c38a8c191eba143410184db0812101c0fb806b026d006e00191ad0036039c017800b00060e248d5869b03920f244008e85020a12ac25984a7167a033c7f04105871215d42d88a7a8037039c0178003235a3a0400d40e78396000a062c76522a1006e00d91ab0391006e1c4857507922004742801b07de161c25581c3019e022e34d84a680372cf49648afe8007002c017800317c2022c5728b3b00fe30041d183891732158487b86e7186a006c050c1b10d121d941b687608117000c017800b17c2359460c83bf00fe30047528c3501162b9200dcb3b01a201fc60083a3071230ec0f38e8917621584772926b21ed000e017801b238206140f0800d0d62177c001406189760182001c689047e1a7490087650772373c32580031ade183c0738676803700bc0058389014207841e488031d16006c74081fc814300bc0508d65018a042c0d540c58746073a050c0a1005e3dd46b2815f018a002c556890515ce2b1c55d877d074612cc40288070d62003436a878b0bbe196408240c5877e01b41cd80c4814300bc7ba889301420efc1ad8aad07461ac436f812a830b0e240f083c910023a140068575036e161c0d4401b830a2f8c00d8b3c830b2d140c28afe83570e241e488031d162b9c5a28a9c822b00c4286410583da19d430286aa80633bcc26d8c11077e00c2045c55b036205347d1836f0229016e7a78856805f00bc85a802f235a30ac017800b185a072c5948587002e2e7c7408ad0805f06cc6da800b17a230ac0d58b2918ea3a1442687b90fc61e943da8e8b0fb203441d58587033e071c5cf838f04560a0413d877f15a2183c2c1838f0aea26e43a6874f0b2a177c36b86570cb612ac25781f5092a1e5c0538247020a0854017805b0115071e0d9912515a106ae8e081b2821706bc2c1810b038e06ac5ff405d872e068c163816f076e4404768809d00b906ce0d981b903fd0806807849683ff002c3b480f9026a07f60fe8ae683730d743b4831c836730ac0058bd103662ca415e8d651816465c0dc8d6083fb2ab42a58a7a83f712c435441f18dd222240f841398272004a0e4c3a50391078e32e81e283cf1df440187d904564b2432e885703a615dc0f181e6800300047c541f5800216e20f8c001108107be000885a83db00047ac41e7814e2cd48c88b1683c70e24068921083c30e941d18b0e83b30e3c75541d7894e136c03541d39d164a1c0e98f1083ab0e241d183c310064b2432e822b22ee074e2b282da839f0e845e3406780ce48f20e6c715232507261d08b1e837712ac03041b983f22d82030c76500c106de32b8b0f07462bfc9648a7b167a160c34484bb24d106ce5e8854b185906461c4801a830b161c2a58017170504ae906806c81433c2485d80a1010d02f63b4908881673c2475190bb029615a4059808703920dd409c80888017002c4ff405f8ebe1bf403b402986b61eea005c0bd00be295c2b0812b14d2002c51c83a3259206ca005ca69017a017c52b8561001628547e291ab145600a4526417f8dd6228a05ec17f14ce27fc0c8800b142a02f47ba8893030a133415d87671b0506ce7408a2a835702d4043417f8aea27fc0058a1500be295c1c4812b14d2072c51c83a301524b2400684ab1e6628aa095c00b23822852054c3a30d95027e322886e8017002c2c380a880c33d5c34486fd06f2018404f86410d99002e00580a994ce27fc0bf909b14ad002e005812b147208cc1de80a914ae0e944dd81c3019e46ac34d8c8281531da4054812b93fe002c1d5805f14ae0fbc00680d389563cca02fc0f913fd002e515800b14ae0e1c1d2805f0ac2161c9648a6714d21a243b590db0ec228e41dc822b0efa293440090c3134d017e515800b14ae0e1c1d289ff033e017c53380d314d2475432e92c9100615dc7458a610e9604ac51c81918ece3b5a095c22b131a0b6c05391911485034e02f8a670016295c86d81ab1471017e515800b14ae0e942ba92c914d21d9402f80a99dae28e202fc00b14ae0e945158575259206ac534400b832236d45348a2b119207445338587000208ac1d5838f033e2d1444c88a11d0a1fdc3ee81c303820a5c42b805f01a604ac01a800b015106ae1d2877d10023a140d4d15f2045064685a8a3882ff05fc86a8a4282ff0e244d68767149a0cfc3c088031d16429c2aa8a6082fb0c148cb85ea82db07ac8c1413d814e195c09e41658bde03320a1c15f1ecd04f62558f06826f0dfc14f41298cae3c1a087cd0900ee2fa43af41098ab60d6c469901d0de617f439f80630cfa26a480440c7814e195c4d740738dbe3052002c54d000900c62038409019a074c039923f232500162bf81cc8003043c00e8001122204244ec8031018e278c07c89c1000a24fc0cf83eb07da15dc2c487fd113214fc4e6853b07ce0fa485391fd13361b7c275814b06b61d1469484531a55043e00e8001122204244ec80c713c603e44e08005127e067c1f583ed0aee16243fe88990eca429c94389ed133619740a5868512e500e62c18038818f0074000810913b2001449f875513820e941c480c71336429c452880b2152256a063c01d00022444018853b01ae01fc46840398996068460b87770ade037407184df0025001600e8001122200e431c813b003a000408489d9122215dc002814b133500e600e8001018e)) (q (ReplayFast.packedGroup 6 0x40ec09942578ed20b4a129c3a710020e8c199425187460cfc161824b924a04ca122ce511cde110c665424383420e6c10940f58bce03d211ec575250d08c67aa89a523f211da117c3b30e0e41dc1a99260844f0e7c900422584a223f2105c239041503961dd80e484471b7c63e42218cae315a072c0e50ca6294210dc743066e0cd431d91f6843312b42cb421590063a2c5a242118b0e005a107c387070a288a105c3b51e5507b62cd8a9283cf150c019417f896605fc5a24031834600c20e4c53d0e2104263b28108837f0084001406f88aa01ba08ec7650239065619f832682f30e9483a417587460e9458941038aea040a099c3871135009e36e86f1004d040e1c483e081ff0b7c2d040fd9a02480c0bb881e81df05dc8fa8713107503b66568e13043237d205bce131c52086c6fa40978e9e0e3455f40218eaa008203ec26d0bee099a034ced50e661c6c30e8db70a6d015e2268441196d010e5ea8c751659008602190e521be0082021d0dd0eca008601080431d0227e2010c0210086015c076806880af154c02b40698042025c2a9859d1be215d40218397016e057c0ba80691e7636bc06792a3043e06fc5928b270a8636b40f6849b00fa25ea076c4b3095e3092064c3971d5d02060f0806a808743742a9804280d30d6c1cb81c703d203240a788fd03cd010e05b802100d2437c02b81450b3a06a46f886dd0aea057c0ba82bd010212ac02182051af102061cb80ed1e7627940408f3d03fd03b60e384a701920202038c3a1074628ca02bc7050dba015c60b84b70d0e04cc20c80711e76082a03cc4d70a6201e47b2406980d2025e0d4802081031a5406681ff236901de85e827e80d301a4740809721be02044268e8521ba01da06fc4af07dd01de03b8b4b14dd025e01080578dba1c14449919301da127434a80cd03fe1bc47ba830100ad02068b8885880ef29fc63a8ab080d3008403486dd248612dc20c922f0d1e03340ff81cf00ed01a62ba80211d0201a404084ab096612bc0778a770b0e164c29d8ad70cd606cc0c891fd15521b7c27590f30cd2025c180840d105d02062ca85970b0e037a034ce8101021c1444980ef2326230c24f853b1e72085403440ef95ba2b8c25781c881bf29e42a18a76813715cc56740818eca2392027c4bb094101162a880448043437c010404589761064322928308ea02049214021800a008201bc16b02ea05b44c29274804300842ba859d006e106461085532506037c382868702be010c25587d302ca1a3c0668187039e24b423a40438b0e16540ab884d1882292201bce810b3a154c01080b702be05dc2ba80df21ba083c4fd854313f900862a980ef01363a040e68021250614dc29981ff09be36f469b8dab006e057469181970e321c8c6e98dc509d610d43038820806f03240229046804303bc0e6809b1d0210642108043004200dc87081e10dfe07fc02784891b6612bc2598adc809f33940278d0d0936007c2498db32092040c1358933193d013e07e8d83193e24cc15e403782ba071c12581948043026c0778043083210840e68511045e013c0bc81e10e1a1bfc10880ff0912122c87f81ff093e26a4013803704421c642fd824b0042011c15e8c7f16b108862ea85ff252e09640108e2d1c3638bc2738baa81ff0734210804f02f21bfc0ff822f083203fc249849b21fd03fe8248970809f01a40e34043839a0324027870d0dfe07fc10e8dbd008a33946868da1092603f424c8d83193e373c07f8041008648846e28d231abe35bc301821704e108760ff80c90936127c24989a90816009a027c0c9040214d402784dd081607fc0138495093226a2077c09b02ea05ac10e816d038e03bc8cc421d8e0a05c404d817502d6032467290dd0eb64a8c11190971a19026e04d80b683c3069490240b78e0a14dc0e687050a6a13740ff856d0402438421080b7038e01ac24d81e11e76125205bc705039a0324022804f840214d424b84dd03fd0116022804f0329026e0b8809b0832305c25b9283043a05b405b8133041715a4112409b9d0205c40ba816b0136082c912821d00d63cec0ae824b044108962508fc1019908860ce871f057a14c48de8569093a07f43b1836d04cd087686e92a284170884254409b82e205d4296820b0136010c86e80c925460af48e28c4d04d6121c2b7420b82e205d40b5821d02da071c05b849b00d6082a10ed0dd01924a8c10e422389321274110c215038f071c05b8012843f41242fa826e843b0af467e421581921a5438292830a6203340ff840b208d084e119827882cb10643e9919d02ca11ea107c24f074a0eac51a40df81be283a106d1930d72456a105c2bd2379081650885431425037e5098a0d01be282a100c5690a6907fe3368665004d071e0e3801283fb424c10041ed98da165a0f3c2bd04cd07869028068839f18fc3218026839b107c38485368393150c2cb41c7930a02920dbd0a7036722944058bf083570e1449d416d82ea05b20d4c4d70afe24ba0c7c4210a6d061634591e482db05ac0094089a1fa0dd487f817101da02240c790ca826f161c3c68c748257260414f4105894e12a425b852a81cf0e144a940778de205b2017c6ef00ee006e06681cc800700740058003005e006c0738b3b15ca01fc60083a507120f244018e8b214e30d444586f7029a3b5c34d83bd00fe) (ReplayFast.packedGroup 6 0x35c3828294855f2e049648bde852b2ac41d2857525920abc4dd85430b322dfc0af868684470a0c039857506b60b243b2811d00060a5429e854117ae06cc1119150852b0e94127815f02c211dc14a42c9850601cc1d283890b0e15d41f78f510792316435884ab0a76200432b86df1d0a16640af84770502000c952819d0567242c5ef428186b61c147938741040212542478699258901ce0398737179d01ce5be858700e60a043b2811d17a207244268e85231208c45e1428196fa0a045ea853b0a7a150c2bc8bd1179a12ac36e816480e7161c2ba8a35002e2f543b2811d00060724426884f154e3a14745839902964624895807317850a0e2ba8b0915e60e2414182b3161a407408481db16262d1496488a106ca15fc3ee80c685672bcc1598b130eca047458781c910b2202c1188aed06bd0ace2ba8b452592228c1d087ff160e07240a28b0e85072bcc58482830eca047400182b302122c32159c585071215d429e81c907c6213c53783a11d160e640a58b0700e631f2141c57505062c4c2bc92c90b0a0e841598b0e82cb02640b2411d86b6047416491530cfa009a0cec53d0392093c42c816103390b262a99156857315d45a284ad0b1d0ace0a28b06838f02440e342af8b0e15d42c9884f1d162d1454842a1a32a0cba14acb7b035a2f120cec80b03390a362b9890a851712bc0228bb8850315d43c38280850f195c0254283941212cc589428197aa2d145be419d833a2f0a0dcc16102ad06b61c385731ea106762cd8b7a806315d495f401b865a00c400d91c1021606e455a403f9526005c55f401b8036151401891c10b3a00fc39b805d85022b5201fc35b077e052c85d81ad007e224c02e819d1b121bc4066885e85032a5c5678ad1168a20d40e44269952a05fc104421994062d144f94031865a00c20becabb0a7a2ae208ac4d302290556061866b25621afa08ac099191502ce2a18218813b0e1c746405f86b60be200dc893077e0d6c02f806d013a483401486ed0035017681f8155120d00c6018805d016606fc08a8e8113e9045625981150ef60e846b28bb4822b12cc1d1877a816700c402e80b3144609a451840b38062017414184b307461dec2ce800280bb05f402e80b3050201c41c481bf0b0a15d405981a30d620f8c36f853b0a7a04544fe4281871215d40df85850966242c05483a1154905f6140857522ca05f45108071259105f68b2869d07820aec7fd8281096605f400185850ef6005c1d08b7a82fb0d6c0a281710e0a05f455242818712068c1d183c910121ffc2ba92c90d621b7c2ce80030b0a072448592b5145214ec08ac153022900c6018828123822f02141c10b15450a068e08ffb1561017e1df805f0052053c0d64031806247040858abe80633fec8e083890f1220243ff859d00060724571803111a509a610a877c84b319c49214257869e092e3838268848309bc3388f4a83170e2c1d5804682730b0c1c5880302721f9417340518afe014209cc80110061fdc7459238826702540c58138807b095c01e81331d022b4a106c349182207fa0cac38d24f905a644c87e10fee3d2c161867104de3032096c1611d5221d2042c3b90e0e0d540b49264807b021401e8195157900f60428abd0182160c01e9167035e12f4074804b092204b42fa4143897a429413a811e810b02140a18e81041a3594392420d810a050c1af88031d16429c0618ae10afe0a0a0a1c085039600f601e82b6808f08ac32e804705ae090482e408582660a8c8d08133010a050a0cac58320f5021674083850792200c74590a701861c1c570857f24a602120a1c1330e4a0a8c8e88385078a20041f28e811d0a2abc53e828115922b840a18194826700f413f82b681ab160c14340478fae0b64106403d8eca00f41558bbf21860ac45c691af04562fcc1d18b550e4a2fb409981f921a100f63b29085007a0aac5a882b116922bc40cf921b16c60e8c392828b049500f615582b1007a09645d08bd316560774115819f0756011c3b280d4841b463c12440d5a35e1c9415040478716195c35986c10cce19843eb80d5052900f626882b11eea0acc10682af007a0cc41468765008d09663b291af04b20d1415882ab237e0f9415081dd05910a8626882b1051a0a846ed4259868a0ac415586670d821acc33080d5237e195c1f282b904b20b265d69167153d0ae636082ab05722c4212cc38d03ba08ac12c824885730aac35987a317920aac35991530b822f82152c05705490ace0888892855f1acc3608d8484af0acc12b4057855e015c12242af8876111c2248cba85431a2415042a5a5863322150c7650d9a1c8c3ad429982da14e2149c0992241049626981248523325c0c9428d9e922dca145cb5505862d6a138c35504e10a2606684a6850f00e4362428588121242063d247018e091a141c4bd0062124213fc0e904fd0a0692f8ac8807303040d084bd0072244a042c4bd1f82021213fc69b0ead09ee115877d2076491a12fc38704bd09e61bd82cb0a4509de1c4833f03a641ca072c2a30466039213ac0e3002509c60bb8884846f08dc8e141978ab63e8c0a6810d032d039646b80e484df0ee4938426b8122004a134c3b91e0640dc8fc876284cb0d6c02cc09900b1098e0a0814f002504b6260812c846b08d4852426183d2004a12fc2592159097616d880284b3)))) (q (q (q (ReplayFast.packedGroup 6 0x3c4155865709a21a2c3b286ce81e3002c2ba815500ba0e3c1ed8f5113f1009e1ad86dd0aa61c148f286970d22020c01392370e81017600585750b0e164c4278e8b02aa0e3c5a2821906ae3d4456a400b80ba05540e5800b04fe284a005c35b0a7a09fc29d820501e2002a02ec3bd240242d41ad81850aea0bec02e41858a7602d457180f10a7a2b9a02ed0dd00b905562ba8155036a06140dc83db257e2a5a0dcc1550aea06d42c38593109a3a1407d90dd000646248d58268830b05542c38575036a164c42c880b0b36213474280fb03720f6c0c28f5b1582462400141b9877a05542c38575036a164c42c880b0b36213474280fb21ba000c02e918907221da48418269248226920dac53b06b606d454d853d0a862a740788a98836b05542c380fb235a4374001853d02af005c571415581f60d6c0aa81cb0a7629e429e8543000629dc078c6dd0e0a03c48f24155839629b48d6815481e303c404140e182c205e206dc2c7040e098c052c1a7041501f61de920f072e0a8c03e8c4d042501f61cb82330546030c05281b504da01f40708012816305842578156814b08e406d80b1014903860708278836b0a8c1198397223502ae2bf80e301ba02ac142801282ff2ce45a28afc81772c8c5a28af68043461c010403781c6037401b40b9897a05fa056cdf1029642ec05680b9017605b40488192833b2b1454a820902b62b0a027c4bb009e452c20f8049229d05fe15680c3024e08d40acc09504d5055653f817f13e104760d48a7e82331d5401040f7897a15fc08c80eb217207841fa80e301563bf202dc22b00b62d12010c02101ee000c04fc76509a2408c3448f5706f2038c25086fd013e0124366404b8b06012c06090a28237134406182b10526055207bd0df004103563b2811c8043008406a8ffb15cd035601080030072006c07b83ab023603541ad8159018600c429d8587097a0fbc358800d137612b436f865703862b6411b8493019e43042518063187905662ba92c9153903561d580d482373fec56840f794f62ca41d1800301ab0a1c00640b582362b8a01bc0950025008600d803901ee056401080b501aa00dc0df40d58dba37c42a985750712161c1d1877d0b6220042558e8503861664067815f094e128c21081cd0b0e280c0ce8aa0804329fc06a81590b060e641d1802116061df435888030dbe1f641ad814b21d606d40ed80a70139056656a8b2d01aa056461485730756161c0cf802114b62e8c909822b071e1ed43bf8e8b05821d341ad832a81ef00e400d80f70dba06e46f88553016a15d409b8587038e0e8c1c485b1079212ac25688011d0a070c2cc80cf02be129c251842113f607360558705019a08047e040b58aa61c1405a41b98aa61c1405a81cd006e06e20e6c02103731df4401818f9d1606a205acdf10732160c87c814b036a02d4032816d031d06a65a28a6c81ef006c01c821b01ee0eac36e80d5035215d46f8835b0aa605940dc8acf0a862b3201bc6dd0aa60d6c6f881a9097a0e5c0e686950d1e033401381ff03d6483401b8280839b030c11a84bd0eae12942508013083e08720dcc705097a1b74127910b02be033c0e682010a6a1d5c0dc8ba5004e15b406680ab0e82244c91b40d58732035207bc01b0072086c0108587028a15d409b8a25149208ac5a2838f004a22644d380f714a5088e4fc8137896604da0b2c5530982059210dc21b097a1b7412b8aef24322c740fc85531ace12b40b28b24843700845078af914ea12cc0ac8b270ae605fc32e838f0a8621fc12c8b24838f0eac60b9243019e19c40e187b91d0a1f8c400836083770d2453c41b9897a431a0cec3871731066615680bc807301cc01c8e811545037e0618292807301cc5518073007203e45db403980e62de4551807300362c141d2857525922f0401c8bbd01ae2eec00d8073160a459c0898a3101be2ee201cc07300362c141d2857525922f042c18199146200e428c4199803601cc582828b07dd0006000887b0cf5056e2a182b8828f150c257859080e7461c0394103896606e2039c01b00e60a0c0ce81bb22d2086c552801b00e60a0c0ce81030376088c1d2858706b626ec2cc81c32312057c0678bdb028e054c2ad86f302b6071c0cc4223803601cc141819d020606ec8b483a5137616640af8f671555040e0dd91690436040c552421b874a11dc0af89bb0b31040e0dd9169074a15d40818aad0a7a4a72081c1bb0e0a040c2a186dd22d20e944dd859902be2aa426580c30445040e2a98305074a161c2ba824f0206057c187830b1e4e3b5470241bb874a15d41ad81bf052a042410d82a1178a05840dd81568543035c0df4295837e0e941c485870aea095c14a8bcb121628ca14ac3a5052326ec8c4424b856628da0cec19d22d22a9a111c55304023c9c24a841d03fd067614181bf033a092c084876504462f3a125c283037e067451a857506b62f54259815704962f0a141ce8114dd088e58482270a7a0a820cec15f02c211dc5e1410d821a0a4206bc3890aea4a7a039c01b0e6e0a0c03983a50712161c2ba835b0446035c3b2811d043606745ed8bc502c205e41a18b4c84371d9416384770e0e0ee40af821b0a76093a0cec3890aea4a7c5e3835b1b260d0c5a740d780e60e942ba82af01ae0a540ce853d255211da14acbe325922e0a06bc0730aa6) (ReplayFast.packedGroup 6 0x2ee2c2807100da15d400b877b0b2a05d48d580ba8287028c8b591a724620194347813f88361282055c093008a160c0d0806d09ca02ac077c56f21be007e8d690230eca007c36c8f56815715cc0388093008a01b405580030aa6437415d8129027e12bc2a180ee827f2ccc18d8b0a825306842c1856f09ba00260f0870500121a1a077c06d0b2e388407780ba815715cc27283870392213c74580aa80e30e1c0498045034201b40058a0b0aea04a450990b90006161409f8a190226486c8d68a1100e215041f1413f8aea2d14964802511420d9450887dd2352215a094d0a7114a202c4638a04823b1a340eb40c786820b9a060c1d72295024e022804ba1220dc428c813f035e03048b384bd214a050c049804a8157002c5a2874d02fe1b9c58d408b844e070a02ec4bd0155011602e808b019e01b40058ab5152e29d41c5819f0b0e04744fc80c7025212bc566804500061d948d690ed1eae2a9c56086f70456484c16183630f6d04a6063805d0976002c0a840c780ba01b453a8587152e031c08ec09b00da017453a8587152e022c06780e9154e0eac0e1815d0f6903ae1a28a1a813f231c575405d8116033c005805d0b0e0e940e18e85100203aa02ec06d013e022c005805d235a29bc7a384bb0efa200c745823d0252045a02ec06d14da29fc0d4805d114a45c4537405d8aea017204fc09f0b0e022c06783a503863a14400800b01d707b41c283c8813f026c036808b01d203aa04dd0df013d022e036808b14ea026c4fc811d21e62a9c15a8e92823b01b40458a750b0e2a5c04d80c793f2005c56a408b8016031c08e902301162a8454984b302a70e142ba85b0811715d42c383871732408c1d285b1121612ac0458ab0823b031c036809b204629fc0aa88c302f60474002869b0006129c2a084b714ed031e036809b0aea27c44f983a520464b24501409b8136131c34484a6813b1504018409b818e027404d84bd01ee129c568854102ce2b32063c0c7013a026c54b8ad5097a129c0a98167813210042ac80a30d5e23b20a9c58705722b32063c09d00da29d204ec09b04fe02740058ab115422afc115877d10061f641c3857f018e0774547409d82a602740b3809a831f069c7794167874a14ec00581a515260e141e48801097a03dc74284a7174a2a7434a854123122a6454a83550e0e43b404680a30d761d020a9c27f023b01b4075ca6f0efa200c745811c813b02740368a7f013615d4036815501d6164c0a4c58514f502762ba85870b2621644058153001607b204dd023029201b4567809b0a8614f45668c1715a1026e04d809c82a32a5c0b38ab48293408c0a440e1867e03820a4c18f0292054454d853d0a862a7460b8a9882a3063c0a88ae3034b08542cd41a3877a015414f86f703ee080a0a8c149036e002c55c853d0a862aec60b8ab6829301b40a48150831f408c0c7417b94f214f42a1817a831f01b453c8a7f02aa02cc0e4817b94ee305c53d41258132049204eca750b0e164c4278e8b0139059e6998a8482bb3a2c0e341498aea05220aac06d031e213a0a9c3851ea105261d28587070a164c1f08859068a202c0a4415180162ae454981ad14e105261d291d5150103660ae81a50a0501b60a9802f834630441df802f077e01b4043c15108122a2a015c011029203640154067835e18940b38067010d054e0858153039605545678aab1aca1da48cb8ac502f62a220aac59d0396054c1968003153616140aa801b070a2aac1d191c115c615d448541558aea28dc1d191c1259229920a9c59d0396006c196813d800603164a081c8813b071c54b405b8a7a259a016c1a510d5002e2ba815505aa002c0108511003601cc016918700b6031429e81b505aa002c01080c50a82461c039802d02aa161400d81530de640740ed81b907460e1c365827b027a02720dcd16b164906d659383a32592027c59c40c580b6461c16a800b00e600b40aa80210b0a144400d8593109e2164745880b0efa2d1404f8b2c80b7461c016815505aa0d6c00580210b0a006c03981b90a8214f40da80c5203a464408481db014e027402d8b2c818b2c9c5098b2f074643dc00b86df018a2ce20dac2d500160084039801b0b0a0d6c0aa802d230e06d40dcc22b0b26213c42c87d91d16202c3be838f22561b7c53a90eb0b060e640a58750836b14f439b8a78805b055416a800b0042161400d8073230e2be41c4802d15fa054c3798109160602a4256916b15f500b60aa82d50016006c8c38af9071201cc1d1802d004105567fd857505aa002c03983ab06b600840aa9187036a150429e87370371071e5a28ad483732b3c56b92c921ee2b8c36f80c4836b461c16a800b00e60eac010824f02be11dc0da415585aa002c03983ab0042161428881b908ee057c12781c11d0a20040e38f0102a9071e3b4823082ab1cdc0aa41b985aa002c03983ab0042461c0dc87370a7a14440aa8291172906e61d58585049e164c0b0885922e22e420dac3ab0b0a164c127885902c2202c3be8ac0813b1df481d809c80171cdc00540bb909e2164745880b23aa0e8405d4185974628940818b9080173fec0054155973a14f45cf40f1839e1d02005c00b02aa09fc4f9400b82aa15d40e5800b13e20d5c1de920100bb29d453f92c9074246ac539400b801615d42c38593109e3a2c02e838f0e9e)) (q (ReplayFast.packedGroup 6 0x29c403a80210086016c2c283a30aea0e2487b80a907c61b7c256804523b229da03ac07d001101ce25681e680a3063c0284071869a036a036c3a9025901961d1827c80af14ec02b402d8afe00b202dc5110231013601c8bbe80430b54010404385aa01ca01fc0af0469003e0c6800e8067179c026401981ca006a004c00900320d742ad83b30ed2043a00cc0091b6a0064036803315fa00fc5148009175e15d409b90b5170100fe0048ec900322a6c019c019007e00cc00480f9001201c403a8042806700cc1a380088067002407c80190012010c04580090eaa006401f804306ba161c036800b1542019454e803300b612b409d80591531010e0058a92807f002407c801900da29b200cc00901f200fc00c800900da010c53c8db50b0e055a021ca13008636d45324043968a22640218e8523124974525408b8eaa04f201fc03f00120064038c53d00871d54001403f807e03e4004403f801200fc3b980190086000c2a98dbc808700fc0e4884f1d160064036800b022e03140e4884d1d0a46242b989f515662ecc7ad8038807f00243aa803f003204f201fc0190086002c0018585007e27d200cc0091d920062021c75500110066004875500860024036800b00ca2b7c2a0801915ad01962a1853d15b2006692e8018808b29ec29e8a78808700243aa80091d9200241a3800906ba010c032804500e101d62c388f280e30024036800b00321da484482a70b0e067c0ce83a900e22b8c15c8ad680e30b0c1c590a70dce226444f87f70fce08ac0128a8280cb010c004835d00da002c1d9876921120f741b780650e0e3d54117833502e6225a032c58700322ae455f815b156d010e004835d008601161d687070ed23d54844822f20ee05cc1b788970669010e004806d0016006453b814914fe056c53c401986ba01642af80990032066c0978180804b0e2c0ee80c6803f154c20c928302c9005e45187ff256900561aa81968013024c00a800321be024c00a8003001201c40368af9144a2e8c2a590dd16f9005600480710aea024c512800b171201b457c8045018a2e7400a811301e62e6c0588b90802b01c40048575012628940368af9174606142a5870711162df2004c093008a160c0d0806d0012022c0228009008601c4049806d00060054089801716ba041c90040178b0a294c2ba85410b2500562c181a1003e15ba004c0450342019485c806d008a024c0388065004a010c2c181a10ade1374004857500ea161c00a8147002d01d65968b2701662c92012ca5b141e161c012812914a501960218071012601142c180030b0a072403a8b5d002a00b40328017802e3092032c14d234e45ac05184b700ca1bbc440813e802b15d400a8c2880eb160c52d8a55005a15e4012814d0956050c5294043812601142c181a100da010c03a808b8ade1a2426e91ad009d01d6021884d1d0a024c001858500ea408c067808a80eb0114021884f1d1601c4036800b162a0e2c06285750e9a2c9c36f86e3029a044c3b2855b0a1a2c947a485411bca34b40ee81df01e9010e4278e8b109a3a14038806d013a01d486e8b45008502764268e8500e2024c03680030b0a01d404e9189002e010c8d58c0e813b005c5964075812601c44278e8b168a296a038c0ab008a01d40a680710b060e2404f8587173202ec0608075071202ac04f858717320e942ad8045029a01c42c18f011002200c7428e8b0b32070c0af80cf0aea31f448586df170e027428540bb813e0e9442c880b1e01027e03a80ab09ca01c402281a100da15d404f90b915fe161495a85950a8202ec0a8409f80e201b40058af510b2202c04f40c18226161c2ad8575036631f42ca86df095612bc2858087023a2dfa05dc11315f502ae055809300e201b45038587008a01d40a68575256a165405d8113144e437c2a08002817712ac0368a07074a161c51789bb095a070c51380a3019e45ac8e484a68157024c038806d140e0e940058a23041e216440580eb078d01d60388093008a01b403a80ab0b06068407783a50b0e0e242ba80bb121606dc5d740ab81562bf40e480030252437c57d80b3160502ae426884f1d0a3a2c0558587074a070c067800b071215d44859023171e429c5d740bb874a161c0058b8f051a2e2a055c84f1d16002c57a90a715f901d60388093008a01b45038a290b0e01d40e48bef0006150c0948a2680eb002c4a08a2280e301c41d28587070e024c022858300ea166c5cc880110123a143ff81c3019e0fbc3588031001a12ac36f853b0cae02ac0a68a8b0a16101c26c8288815715d42cc815f0b0602ac00187050a6a3c9c26f80cb092902ae2c383a50386033c0e49023094e1a6c125409d8d36222c76b84a90e3e48240824075808a068403a90b900ea01c41d285752592437c049800b148e02ac532407580e20e940058045012615d496485830342000c06b80c1013a1d94089856f0976408c3448f57094201d4295409d8016024c0388045074a15d4964800301ae03042ad806d013a02ea060ca6514821d942e090ed149502ee0a68a5f096e028c8b58ee1234e1ddc2f98881018102ae37386b080e3024c022858300da01c425d91ad0eca45347ab914f1f8219840314071815601c40498045034201b40a880bb000642e486e857516720c6c58641518b0612ac25984af16722ccc0a6802d0285) (ReplayFast.packedGroup 6 0x30745cb859b1f76197440180cf03a60414254822900f60a7a030c047002600648d68009149e0e8419f82c3003229ac0338583142e05841de8e81145a19748bb916d07ca09dc36f880114c608a474287eb029a156c43a83171516142c06781f7080e1364041829e80b70d1450f401b871a0f141f985650271004e00c91ad00123a045d08a59071a0064617801b0cba011c60682c300ce2cac02d8899214e3bdc61386df029a156c8b58f5d1516308c26c8f49080e12c404180550e3e018c11d84830025016e1d4819f077a144474287f710ea08a4067869b02560a72023d1ab003300740048019008e013451d804f801201fa023c0f9021600647fd8009148a2c645f9859f23ad00868538a628033042c00c802107820122010c0210032013c2d18009029a0f041c691a116222cfc7728fa316020aec053822b0cba478412f82e11886011a027c0210032168c018c00923422cdc373857707e60d1457840218042156c01884c30062013c0108019001203cc2e08bc8806300842ad85a50012013c0108019074a16241c68a3b17ca03841e48bc9100e3a041dc870700621e2c5c2876317b2197433881fa809f008400c85a3014200242c4838d173229ac004819f1dca3e8c51680a70316197412f4021803a002400c8021036e2f72010c019004216241c68b9880430074004801914c628ec85388a51016008450f4019803216a4027401981f200240278b2b14b200243b28bd301a200648768c0c8033002400c8b62809f0074004804f01f22caa027c009009e03e45e9404f8012067c02780d1075601848ba8c2f1dca2e84115865d032a1ed43f0887500b501861d5804f01a2067c74080f900bb00241c68c2f184e2e84853822b0cba06540b4405b84823032027c00901f2296201cc589173100b600482d28037002409a8a58802703fc6aa400da50a013a005c3850f110026004809b00c20026004800d00160ef4907801304663b5c445869b06b61c0c38a871d241a01ac14f83312442066a009c397069a029403882c71fd6081c1304009801200b40098abf001a090c44591ab02621a12009c00d04fe0024039800d002600b47e28a70802706fc2c2802d0aea004c00683a5071226ec4859189235628f2009c02d00ba004c58a81cb0019004e006827f005a01742ba858717ea003451f84b3042216545c4884d037e3a148c491ab17cd0036009802d0072016c00d806d001206fc2c2800d1d0215d41c4808a801b16141d18a190aea0e24365800d07c612ac25686570a7a28447698a1280db00b401c805b032200b401c805b001201b474081bf0b0e0e8c4dd91890382057c23b89f680db016c016803903220e8c00683ef01a627d202dc013005a006c03e402d805a4704016805b002600240df80c500e601b40178ae280db004c00481bf018a15d47e283850b0a01cc01789fd00ea2aaa02dc02d00ba004c00481bf018a01cc0178ace805b016c04d802c80b70184016c013010a02248d580c50b0a15d4036838500e6016c0168a7f14e60e84485402d801208cc4458ed70e2a46ac34d8a13141a021c016806b0345016e044888b0dee46ac2c2857500da0e1403982d5074a0234485805a811b16141c280e100e627da044c06d0b0a15d41c28073011227c4045ca7f00ea29ba044c5850aea0e1403983a5011206444858ab0811316141c280e1018a01cc4fe89f71406054c01884ad13f501b6036809b00da018602e804980c20122036c06d002602160df800880db004c02e8073018a01f41de8ed711161a6c8d587150e3a1c6c0368b270012021c016823300d6320a036c9f915aa03141c685750b0a01b4259859518ba213432b8e85014632048c48541180d01b60368103181101f602e807314ea2b545538575044501263b291ad009101d61d1890a80e73a04004406d818a295202ed0950011012625d86891eae0de41b586fd009100ae87f808902e200aa02dc20914fe31bc55f40438afe0ab41c9835d07b20dd402183770186099c05c801103f900c62ad8030808b030c25e857f069200b47e0866500ba018c2538695019a08341be8f3680870e5c490401983f20062010c3850ee10066161834100d9004e00480130cd6046c06184d11e0d005e01f8274802700240cc80091d0200240098ad5065a29d42c380190aea0e3400b8ad1000a007c56780731599005e06180c5002e2b3c2c9822106910066009832d14ea2ad400480c300fa00e401083ab0aea12f400b910b049e033c0af816109462b041a68d01254d005e2a0853d159a469c56740138032004c196801714fd00c61aa870704de1a3c34a808d1fce03c200bc5750b0e0b5400480c3006203dc1a491a715ce195c56e80970a82005a018cae3018a429c57388a3003e1ffc05a92b4802700640188575074a161c1c28009008612ac256803f079220044018e851d16070c06784a3001a429c32b901f06922b5c91a841b080a2b7c02280850025010e1c285b0806315d400c804300120cb453783a3001a43dc32b86e70375006600c8031157e0e2402180210b0e095c104816102f20d0c547403180320e942c3800900b615d41c489bb0386033c85580390152003401884ab095a195c55b8349246a05f202dc019008600840048257008b0e944dd800d0062462432b853d06922b12021d0ab00110066004801914fe))) (q (q (ReplayFast.packedGroup 6 0x2b0a01dc0670aee459c05c4017802e01d200cc7650005005606b81f900cd004e03e83850105000e00980150006010c02d401581ee1da400a4013817a004c00ac0fb009e006c02d40138006016c00c80bd013e004c02a805b002a039c45240198076006200ad0a722ce015a009c0150006021404f8d650146004c00c8385008202c401c91ab00c101060428015013e004c003835502ee154c3868acb04e20804308804101b1005602d80131aca028c042809f0032005402b90a7114a202c03892aa810b02141aa83ad002600f42e3805a810b00fc0014013809e000c1aa801300b501be027807480db003c2d2855d001d017e078805d07560292001c0e10af603843ba8a0314b6017c16a800280bf006407090d51405016600e808480a700640ec8096807f1da407b402d807e0aa402c805307aa00b2029c76900a501663b4839100a73f5c15483d706b200b201fc03f230e00f2021c03b007900fe07580298ed236d407b4025871608ac0ee82e5048d005e077809d072a3a040d8808d018a1b9c853889f0fce00940364013858e42ec0a5916907320432008c05d03f2031a007c03f0026024404a8159005216fc2e582d1002205b486580bf001d004601f801302b200a42708011002e0244168805f009600341c990cc805300a400880530026025401480170186012c2dd805921ce103400280430019017e0c3813280b300fc25e8013012a15a402c80c30022005c2dd81f3009600341c9826706ba11fa02cc41f0532187c25040138022004a029cc4d097a08340ff80c30202124a014c01101bd005e00880c3097a049c0618011097a005c02980290941014e01f81590022313402984db1de5014e01f80c3002242cc071809902b237c47d380e9097a005c6808103012a27ac1cb8c4d00de12442b4857123c606240c391ff05fa095436f839f21ee02f404380bb014202cc29f80b6802f00fc0a7814102b2005c0904011818612f401f803d0022053c0a08159002e047a008c03d06b6004425e84a3007a00441968053072e038c088819300b2096c8ff8c8480b300f411284bd072e030c1a484930192016410f4053872e12f4163834d05f207a425181112542005a022c38921410046008825b01fd0046082803d072e030c25e803f008a047c00880e300a6098c4f5805e808b04442534011865a030c082803d072e12f401f811f01c6098c022826f06b6016464282250022087a082c03d018612f401f849f023e026404881591be2188207fc0ff097a030c01f83490926128c08f812302b201bc6f8803c81ff03fc081c4bd0186124c1a482930203412414740ff81c600fc01e8263097a0d2406180ff04ca262a07fc35b22fd00a61cb8029019a0b2c1ad910c80e30d14038401980322afa004c009234100f6004803c81f3002408040f7801204d207ac0090e4903ce004928e81e300248e840ef8012293a075c009147503960048b8481c3002453540db8012296206bc0091591034e0048bec8197002460940c780123032062c00914c503060048b368177002461340b980122f7205ac00915c902ce0048c2a8163002461d40af801229f2055c009164102a60048b18814b002459540a380122cfa050c0091845027e0048c2e813b0024522409780122ff2049c00917e502360048a2c811700245d0408980122d52043c00916c502160048a9e81070024569408180122b6a03fc009121901f60048abc80f70024570407580122802039c009151901c60048b7680db002450f406b80122daa033c009155d01860048be480bb00245e9405b80122ba202bc009187101560048c1c809b002452e403180122f62015c009175100660048c05213600ac0048c050032291a015c0090606301200cc57d1d46006a006c009001a2b4a009c0c30fa90036004801d157a003400e832d00120e245728a7d12c62b22006c009003a2af4004832d002600748d591a1001a006400483e5008a2b82006c00923424a3c53e8aaf153e1974006822b22da09748bb4019868a2a32009c009003a026c574400d833e062a001c0130006154c2d280078012006c74080130006154c0d08a45145a00ac50b83a5009a29ac2c181af000e015c00c80311476003444c850f045619c43ef925a809b00240098003009a0f948bb921514c50136004805a806300245228a4f067e015200dc0130006154c00385a500123a0400d8bf30026000c2a9802b1656437c004819f0099006e00d80130a9e000a00dc0090026000c2a98e81003600ac86f90dd2342001c01840578b060204879404da1ba2f4c1d580d100b900c61e488031d16015c02680311631015e0048056809b00241e488031d16018402681e318090186004819f214e2f7461c818b03a9015e5c690a7175901560048a4514b2298c8e883e4808f00245c683e51759008615280570042091421f8e548043112c95c401b80124a2200cc00900422912009cffb003a002400980190396011c5f6801b01f22fca00dc00907420a4458c401381f20064009804700c246b4004801904e60684033858323a23a04035893d167e2c8458082c3067e06ac32e83e5003620044038277166e1b7c37286e30fd61e2c116814d0ab614347ae916b080e136459880830962015435486ad0dee180c3168845063207d40b188a680d700241de838d0b120384445856f0d36) (ReplayFast.packedGroup 5 0x1ca000c65d003e020c1d0838700fe45b40228801100615942bb87df0fb23a2c3a580010012019c0ea822b052e1fdc03285e7058a19cc33a81f080131a6c00f8083074245b44008e8523ca02d48c481cb015d000600f8083047e01fc0fb802100ce0004114869b0d3a007c04183bd0536007415f400180fe007c041802100ce19741d0916d100e1e2c945838710063a2c3a587d9100201142bb85650ae2158c12680090fee09240538035058a179c0128033042e1ab425580010c92222c7e08062804b4a2c42186a703de085c7f640218cba0e848b688070f164a2c1c388031d161d2c3ec80450aca158c400825f03aa08ac14b81f9006a1fdc2f382c503ca1efc0f786730c9d007e0148007017a006e00d809b0005006e00d803d230e09cc34e802a803b006c139869d078200aa00dc04300360cb4057401b80da010c00d8577003a0e949648058803b00b413f805c803700f403687371ff601ea00cc53f0039005e04d8048802303ec00d4009874209da002c54f000a167400c8011000e005c3aa870521ba437c004801f00260f2440088031d0a3a2c033802101a202a485380c08043000c004802102be05dc0de80ab01523a9406040219e4e1a1c207801d096200ac76d401f8022001c00b8755003500660088007002e1d5400d87550105004686e800f065a005c3aa833901ea017c0088389003200ec07290a10cba015200cc01700220e243aa832d0672017c07a855301fa00f438283c510063a2c00f801901a602240fc80251bf21d9402940198eaa0ce400b80f50031007e023916700b100660ea805480231d54196833900be154c07e8017007a031c04380a500ba022c0498011033e0b0c6fc8f230031005e1ad854f00421d542a78017015a020a00bc54f01aa1d5400b8027028a154c056806701ae480c015912900e5005e2a78017003e008200bd0dd0a9e00c43b2801d0dba1d5438285110aa605140a5806f009a005c0348727006e03342f7802b00e601040c185eb01ad00de252826301ba129a00bc54f029601bc6f885530dba1c143a086f11d3603342538037002d01362a7814b097a01ba020c0ed195210ec04740318dba1c148a990e306ea0db406692af0e7900ae15b806d0579009626b80791eca05ac0284021809e001a00bc02108fa0072003c0751ff6005c06d800700e9005e03a8017072a49ba00ec01d00b6015c764804d007e015c2c18fc702763b1c053805b1d0200ac76480f9072a1dcc5a39077006201ac02083410586009202dc1d100af015c2d180a080af00742d183c100ae0134027801b0039015e025801c80ab437c001401d803a0202020c0cb0b46)) (q (ReplayFast.packedGroup 4 0xfc0008007009e0042000c00100b2003c0058005015e001c0018067003e020c02780130071000e00191ab01ad00160018d6501ad000e003804f00fa007c041800100b2000c0338005016a17047e280ae8007007c0418007009e01f40d588010fbe000c03980090019000e003804f00fa034400180ae801b02bc2e0800b800a02d2001c01f01060cfc1d080028013007c041800704e60c14027801304a6005403b400387ca00bc03d40018002035c0048273000601f4000825701ad000e00580030002035c0068f5b00cd003600f80830016000c00080d7070e00340038019015e00e48f580b48033000406b800b243a000a005c01f01060034003800b02be00641ce80ae803300040b780d6801b001416a801f0019002e00080d700320edc00f8083038a1894067806700160e8c40087df1e9619c43a940198002035c00f8083070e02bc00280b5007200268d580668003001400480af01e60004001801f010602d43b2801900fa0b0c19f87b704a21bdc8a3806680330004001810900f600040018765001202bc05a81610b120074003801b0042006441b87bd231100860118125093e045200cc4d50032465428f401d803e020c027807d0356200c16183a1001203cc057927f0b82019c86e80b4801300048e080028003007c04180010686) (ReplayFast.packedGroup 1 0x1400185a70001001625c8000800715ec000c0010006012c0034003800636d400b800381f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27882 : (runProg 6 (evenMask 217) (s27882,get4 s27882 0) p27882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h62 h63 h64 h76 h80 h84 h102 h103 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,(R Z4763 u14 14),Z959,Z959⟩,⟨(R u102 Z1749 102),Z5638,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2575,(R Z7604 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z148,Z3829,Z148,Z148⟩,⟨(R Z1172 u24 24),(R (R Z5073 u14 14) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z1961 102),(R (R Z6733 u16 16) u80 80),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2817⟩,⟨⟨Z360,(R Z4163 u14 14),Z360,Z360⟩,⟨Z1358,Z5217,Z1358,Z1358⟩,⟨Z2177,(R (R Z7072 u16 16) u80 80),Z2177,Z2177⟩,(R u124 Z3029 124)⟩,⟨⟨Z564,Z4398,Z564,Z564⟩,⟨(R (R u93 Z1499 93) u125 125),Z5424,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2362 109),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1004,Z4799,Z1004,Z1004⟩,⟨(R u103 Z1809 103),Z5711,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2613 113),(R Z7660 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3877,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1229,(R Z5098 u14 14),Z1229,Z1229⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u111 111),Z6803,(R (R u103 (R Z2024 u101 101) 103) u111 111),(R (R u103 (R Z2024 u101 101) 103) u111 111)⟩,Z2843⟩,⟨⟨Z402,Z4198,Z402,Z402⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨Z2217,(R (R Z7200 u16 16) u80 80),Z2217,Z2217⟩,(R u124 Z3086 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4470,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5459,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u111 111),(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,Z4831,Z1101,Z1101⟩,⟨Z1832,(R (R Z6174 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u124 Z2665 124),(R Z7726 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4011,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1254,(R Z5127 u14 14),Z1254,Z1254⟩,⟨(R u103 Z2063 103),Z6849,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z2881⟩,⟨⟨(R u76 Z488 76),Z4236,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1415,(R Z5314 u84 84),Z1415,Z1415⟩,⟨Z2247,(R (R Z7342 u24 24) u64 64),Z2247,Z2247⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z747 u16 16),Z4535,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5517,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3774,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z4883,Z1137,Z1137⟩,⟨Z1855,(R (R Z6334 u16 16) u80 80),Z1855,Z1855⟩,⟨(R u102 Z2763 102),Z7769,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z332,(R (R Z4128 u14 14) u84 84),Z332,Z332⟩,⟨Z1323,(R Z5173 u14 14),Z1323,Z1323⟩,⟨(R u109 Z2128 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u62 Z2952 62)⟩,⟨⟨Z531,Z4315,Z531,Z531⟩,⟨(R u29 Z1470 29),(R Z5367 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z905,Z4674,Z905,Z905⟩,⟨(R Z1657 u80 80),Z5572,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2528 49),Z7536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z983 u84 84),Z4770,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u102 Z1756 102),Z5656,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2579 49),(R Z7622 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z164,Z3847,Z164,Z164⟩,⟨Z1180,(R (R Z5081 u14 14) u84 84),Z1180,Z1180⟩,⟨(R u102 Z1965 102),(R (R Z6779 u16 16) u80 80),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u127 (R u103 Z2821 103) 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4167 u14 14),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1365,Z5224,Z1365,Z1365⟩,⟨Z2184,(R (R Z7078 u16 16) u80 80),Z2184,Z2184⟩,(R u124 Z3033 124)⟩,⟨⟨(R u76 Z600 76),Z4407,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5432,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2395 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z1042,Z4806,Z1042,Z1042⟩,⟨Z1820,Z5734,Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R Z7667 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z3978 u14 14),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1236,(R Z5105 u14 14),Z1236,Z1236⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u111 111),(R Z6819 u24 24),(R (R u103 (R Z2029 u101 101) 103) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4204,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,Z5262,Z1396,Z1396⟩,⟨Z2225,(R Z7256 u64 64),Z2225,Z2225⟩,(R u124 Z3090 124)⟩,⟨⟨Z714,Z4494,Z714,Z714⟩,⟨(R u29 Z1565 29),Z5468,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7459 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),Z4838,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1836,(R (R Z6298 u16 16) u80 80),Z1836,Z1836⟩,⟨Z2681,Z7734,Z2681,Z2681⟩⟩,⟨⟨(R u102 Z292 102),Z4025,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1286 93),(R Z5133 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u102 Z2068 102),Z6856,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z2885⟩,⟨⟨(R u76 Z496 76),(R Z4262 u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5322 u84 84),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2270,(R Z7376 u64 64),Z2270,Z2270⟩,(R u62 Z3176 62)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4564,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5527,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1143,Z4890,Z1143,Z1143⟩,⟨Z1859,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1859,Z1859⟩,⟨Z2773,(R Z7781 u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z336 103),(R Z4135 u14 14),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1330,(R Z5183 u14 14),Z1330,Z1330⟩,⟨Z2151,(R (R Z6981 u24 24) u64 64),Z2151,Z2151⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z541 76),Z4326,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1477 29),(R Z5376 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z926,Z4680,Z926,Z926⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5588,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),(R Z7560 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z4774,Z988,Z988⟩,⟨(R Z1787 u39 39),Z5666,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z7635 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3857,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1184,(R Z5088 u14 14),Z1184,Z1184⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z6783 u16 16) u80 80),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,(R u127 Z2828 127)⟩,⟨⟨Z385,(R Z4171 u14 14),Z385,Z385⟩,⟨Z1374,Z5230,Z1374,Z1374⟩,⟨Z2189,(R Z7127 u64 64),Z2189,Z2189⟩,(R u127 Z3042 127)⟩,⟨⟨(R u76 Z611 76),Z4428,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1527 93),Z5443,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),(R (R Z7442 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z4813,Z1065,Z1065⟩,⟨Z1824,Z5770,Z1824,Z1824⟩,⟨(R Z2650 u60 60),Z7688,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u102 Z277 102),Z3983,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1243,(R Z5111 u14 14),Z1243,Z1243⟩,⟨Z2049,Z6836,Z2049,Z2049⟩,Z2868⟩,⟨⟨(R u65 Z440 65),Z4211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,Z5272,Z1406,Z1406⟩,⟨(R Z2236 u111 111),(R (R Z7298 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z720 u80 80),Z4513,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1122,Z4845,Z1122,Z1122⟩,⟨Z1846,(R (R Z6309 u16 16) u80 80),Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z7742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z308,Z4031,Z308,Z308⟩,⟨(R u93 Z1299 93),(R Z5142 u14 14),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u102 Z2072 102),(R Z6868 u64 64),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2891⟩,⟨⟨(R u76 Z500 76),(R Z4275 u84 84),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1445 76),(R Z5335 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u124 Z2276 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4575,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1641,Z5536,Z1641,Z1641⟩,⟨(R u113 Z2519 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3810,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1147,(R Z5060 u14 14),Z1147,Z1147⟩,⟨Z1863,Z6534,Z1863,Z1863⟩,⟨Z2787,Z7798,Z2787,Z2787⟩⟩,⟨⟨Z343,(R Z4143 u14 14),Z343,Z343⟩,⟨Z1344,(R Z5203 u84 84),Z1344,Z1344⟩,⟨Z2159,Z7009,Z2159,Z2159⟩,(R u124 Z2987 124)⟩,⟨⟨(R u76 Z545 76),Z4350,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1486 93),(R Z5399 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2329,Z2329⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z932 u84 84),(R Z4751 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7568 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z997,Z4780,Z997,Z997⟩,⟨(R u103 Z1796 103),Z5693,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2603 113),(R Z7645 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3873,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1195,(R Z5092 u14 14),Z1195,Z1195⟩,⟨(R u103 Z2009 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u103 Z2832 103)⟩,⟨⟨Z392,(R Z4176 u14 14),Z392,Z392⟩,⟨Z1382,Z5242,Z1382,Z1382⟩,⟨Z2209,(R (R Z7192 u16 16) u80 80),Z2209,Z2209⟩,(R u124 Z3082 124)⟩,⟨⟨(R u76 Z615 76),Z4448,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1532 93),Z5450,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7446 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1082 93),Z4820,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5843,Z1828,Z1828⟩,⟨(R Z2654 u60 60),(R Z7704 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z284,Z3998,Z284,Z284⟩,⟨(R Z1250 u84 84),(R Z5120 u14 14),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6841,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,Z2875⟩,⟨⟨Z455,Z4231,Z455,Z455⟩,⟨Z1410,Z5294,Z1410,Z1410⟩,⟨(R Z2241 u111 111),(R Z7319 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u124 Z3098 124)⟩,⟨⟨Z741,Z4529,Z741,Z741⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5511,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,Z4854,Z1133,Z1133⟩,⟨Z1851,(R (R Z6318 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u62 Z2736 62),(R Z7758 u64 64),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z328,(R Z4122 u14 14),Z328,Z328⟩,⟨Z1311,(R Z5151 u14 14),Z1311,Z1311⟩,⟨(R u109 Z2115 109),(R Z6882 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z504,(R Z4294 u84 84),Z504,Z504⟩,⟨(R u124 Z1452 124),(R Z5353 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u76 Z2283 76),(R (R Z7407 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4655,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1653 u80 80),Z5546,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2524 49),(R (R Z7511 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3818,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R Z5066 u14 14),Z1167,Z1167⟩,⟨Z1868,Z6578,Z1868,Z1868⟩,⟨(R Z2810 u39 39),(R Z7826 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z347,(R Z4148 u14 14),Z347,Z347⟩,⟨Z1354,Z5211,Z1354,Z1354⟩,⟨Z2171,(R (R Z7068 u16 16) u80 80),Z2171,Z2171⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z551,Z4375,Z551,Z551⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3318⟩,⟨⟨Z941,(R Z4757 u14 14),Z941,Z941⟩,⟨(R Z1734 u38 38),Z5612,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2556 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3615,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z960,(R Z4764 u14 14),Z960,Z960⟩,⟨(R u102 Z1750 102),Z5639,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2576 49),(R Z7611 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R Z1173 u24 24),(R (R Z5074 u14 14) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 Z1962 102),Z6737,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u127 Z2818 127)⟩,⟨⟨Z366,(R Z4164 u14 14),Z366,Z366⟩,⟨Z1359,Z5218,Z1359,Z1359⟩,⟨Z2180,(R (R Z7073 u16 16) u80 80),Z2180,Z2180⟩,(R u127 (R u124 Z3030 124) 127)⟩,⟨⟨(R u76 Z593 76),Z4399,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1500,Z5425,Z1500,Z1500⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1005,Z4800,Z1005,Z1005⟩,⟨Z1815,Z5712,Z1815,Z1815⟩,⟨(R u113 Z2614 113),(R Z7664 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1230,(R Z5102 u14 14),Z1230,Z1230⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u111 111),(R Z6805 u64 64),(R (R u103 (R Z2025 u101 101) 103) u111 111),(R (R u103 (R Z2025 u101 101) 103) u111 111)⟩,Z2846⟩,⟨⟨(R Z403 u80 80),Z4199,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1391,Z5254,Z1391,Z1391⟩,⟨Z2219,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2219,Z2219⟩,(R u124 Z3087 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4476,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5460,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R Z7453 u16 16) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z4832,Z1102,Z1102⟩,⟨Z1833,(R Z6185 u24 24),Z1833,Z1833⟩,⟨(R u124 Z2668 124),(R Z7729 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u102 Z289 102),Z4012,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1255 29),(R Z5128 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),Z6850,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2882⟩,⟨⟨(R u76 Z489 76),Z4239,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1418,(R Z5317 u84 84),Z1418,Z1418⟩,⟨Z2253,(R Z7352 u64 64),Z2253,Z2253⟩,(R u124 Z3103 124)⟩,⟨⟨(R Z748 u16 16),Z4536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5521,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2510 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,Z4884,Z1139,Z1139⟩,⟨Z1856,(R (R Z6337 u16 16) u80 80),Z1856,Z1856⟩,⟨Z2764,Z7770,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z333 103),(R Z4130 u14 14),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,(R Z5174 u14 14),Z1327,Z1327⟩,⟨Z2133,(R (R Z6944 u16 16) u80 80),Z2133,Z2133⟩,(R u62 Z2953 62)⟩,⟨⟨Z532,Z4318,Z532,Z532⟩,⟨(R u29 Z1473 29),(R Z5368 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2299 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z906,Z4675,Z906,Z906⟩,⟨(R Z1658 u80 80),Z5573,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7538 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z984 u84 84),Z4771,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1757 102),Z5657,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2586 49),(R Z7626 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3852,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1181,(R (R Z5082 u14 14) u84 84),Z1181,Z1181⟩,⟨(R u102 Z1968 102),(R (R Z6780 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u127 Z2822 127)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4168 u14 14),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1368,Z5225,Z1368,Z1368⟩,⟨Z2185,(R (R Z7080 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z3034 124)⟩,⟨⟨(R u76 Z605 76),Z4422,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1505 29),Z5436,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R (R Z7439 u16 16) u80 80),Z2435,Z2435⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4807,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5738,Z1821,Z1821⟩,⟨Z2628,(R Z7670 u24 24),Z2628,Z2628⟩⟩,⟨⟨(R Z270 u38 38),(R Z3979 u14 14),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1237,(R Z5108 u14 14),Z1237,Z1237⟩,⟨Z2030,(R Z6821 u24 24),Z2030,Z2030⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4206,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,Z5263,Z1400,Z1400⟩,⟨Z2229,(R Z7264 u64 64),Z2229,Z2229⟩,(R u124 Z3091 124)⟩,⟨⟨Z715,Z4495,Z715,Z715⟩,⟨(R u29 Z1567 29),Z5488,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),Z4842,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1837,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z7735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4027,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1287 93),(R Z5134 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u102 Z2069 102),Z6857,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z2886⟩,⟨⟨(R u76 Z497 76),(R Z4266 u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z5329 u84 84),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u124 Z2271 124),(R Z7382 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4568,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5528,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1144,Z4894,Z1144,Z1144⟩,⟨Z1860,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1860,Z1860⟩,⟨(R u102 Z2776 102),(R Z7790 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z340,(R Z4138 u14 14),Z340,Z340⟩,⟨Z1335,(R Z5193 u84 84),Z1335,Z1335⟩,⟨Z2152,(R Z6991 u64 64),Z2152,Z2152⟩,(R u124 Z2975 124)⟩,⟨⟨(R u76 Z542 76),Z4327,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5377 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u127 Z3298 127)⟩,⟨⟨Z927,Z4694,Z927,Z927⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5591,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),(R Z7563 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z991,Z4777,Z991,Z991⟩,⟨(R Z1788 u39 39),Z5667,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R Z7636 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3861,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1186,(R Z5089 u14 14),Z1186,Z1186⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z6784 u16 16) u80 80),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,(R u103 Z2829 103)⟩,⟨⟨Z386,(R Z4172 u14 14),Z386,Z386⟩,⟨Z1375,Z5231,Z1375,Z1375⟩,⟨Z2197,(R Z7136 u64 64),Z2197,Z2197⟩,(R u127 Z3044 127)⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4432,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1528 93),Z5444,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1070 93),Z4814,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5775,Z1825,Z1825⟩,⟨Z2651,Z7694,Z2651,Z2651⟩⟩,⟨⟨Z281,(R Z3986 u84 84),Z281,Z281⟩,⟨Z1247,(R Z5115 u14 14),Z1247,Z1247⟩,⟨Z2050,(R Z6838 u64 64),Z2050,Z2050⟩,Z2870⟩,⟨⟨(R u65 Z441 65),Z4212,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z5273,Z1407,Z1407⟩,⟨(R Z2237 u111 111),(R (R Z7299 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z721 u80 80),Z4515,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5499,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2497 49),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨Z1124,Z4849,Z1124,Z1124⟩,⟨Z1847,(R (R Z6310 u16 16) u80 80),Z1847,Z1847⟩,⟨(R u113 Z2720 113),(R Z7747 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z314,Z4032,Z314,Z314⟩,⟨Z1304,(R Z5143 u14 14),Z1304,Z1304⟩,⟨Z2075,(R Z6873 u64 64),Z2075,Z2075⟩,Z2893⟩,⟨⟨(R u76 Z501 76),(R Z4288 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u124 Z1446 124),(R Z5342 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R (R Z7402 u16 16) u80 80),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1643,Z5537,Z1643,Z1643⟩,⟨(R u113 Z2521 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5061 u14 14),Z1148,Z1148⟩,⟨Z1864,Z6542,Z1864,Z1864⟩,⟨Z2791,(R Z7802 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u103 Z344 103),(R Z4144 u14 14),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1347,Z5208,Z1347,Z1347⟩,⟨Z2161,(R (R Z7053 u16 16) u80 80),Z2161,Z2161⟩,(R u124 Z2988 124)⟩,⟨⟨(R u76 Z546 76),Z4351,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1487 93),(R Z5403 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3308 124)⟩,⟨⟨(R Z933 u84 84),(R Z4753 u14 14),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7570 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,(R Z4784 u84 84),Z998,Z998⟩,⟨(R u103 Z1798 103),Z5694,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2604 113),(R (R Z7651 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1196,(R Z5095 u14 14),Z1196,Z1196⟩,⟨(R u103 Z2010 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z395,(R Z4190 u84 84),Z395,Z395⟩,⟨Z1383,Z5243,Z1383,Z1383⟩,⟨Z2210,(R (R Z7195 u16 16) u80 80),Z2210,Z2210⟩,(R u124 Z3083 124)⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4451,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1534 93),Z5454,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,(R (R Z7447 u16 16) u80 80),Z2472,Z2472⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z4821,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,Z5853,Z1829,Z1829⟩,⟨(R u124 Z2659 124),(R Z7711 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z285,Z4002,Z285,Z285⟩,⟨Z1251,(R Z5121 u14 14),Z1251,Z1251⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6842,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,Z2877⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1411,Z5298,Z1411,Z1411⟩,⟨Z2242,(R Z7320 u24 24),Z2242,Z2242⟩,(R u124 Z3099 124)⟩,⟨⟨Z742,Z4530,Z742,Z742⟩,⟨(R u93 Z1593 93),Z5514,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z4855,Z1134,Z1134⟩,⟨Z1852,(R (R Z6321 u16 16) u80 80),Z1852,Z1852⟩,⟨(R u62 Z2743 62),(R Z7762 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z329,(R Z4123 u14 14),Z329,Z329⟩,⟨Z1316,(R Z5152 u14 14),Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z505,(R Z4295 u84 84),Z505,Z505⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5358 u84 84),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u124 (R u76 Z2284 76) 124),(R (R Z7408 u16 16) u80 80),(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z883,Z4656,Z883,Z883⟩,⟨Z1654,Z5566,Z1654,Z1654⟩,⟨(R u49 Z2525 49),(R Z7521 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1169 u24 24),(R Z5067 u14 14),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1869,(R Z6597 u64 64),Z1869,Z1869⟩,⟨(R (R Z2813 u39 39) u63 63),(R Z7829 u64 64),(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨Z353,(R Z4151 u14 14),Z353,Z353⟩,⟨Z1355,Z5212,Z1355,Z1355⟩,⟨Z2173,(R (R Z7069 u16 16) u80 80),Z2173,Z2173⟩,(R Z3023 u60 60)⟩,⟨⟨Z555,Z4376,Z555,Z555⟩,⟨(R u93 Z1493 93),Z5419,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3319⟩,⟨⟨Z945,(R Z4758 u14 14),Z945,Z945⟩,⟨(R Z1735 u38 38),Z5613,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2557 113),(R Z7587 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3616,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z962,(R Z4768 u84 84),Z962,Z962⟩,⟨(R u102 Z1751 102),Z5643,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2577 49),Z7616,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3832,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1175,(R (R Z5077 u14 14) u84 84),Z1175,Z1175⟩,⟨(R u102 Z1963 102),Z6746,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u103 Z2819 103)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4165 u14 14),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1360,Z5222,Z1360,Z1360⟩,⟨Z2182,(R (R Z7074 u16 16) u80 80),Z2182,Z2182⟩,(R u127 (R u124 Z3031 124) 127)⟩,⟨⟨(R u76 Z594 76),Z4400,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1501 29),Z5426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4802,Z1009,Z1009⟩,⟨Z1818,Z5713,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R Z7665 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3879,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1231,(R Z5103 u14 14),Z1231,Z1231⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6815,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,Z2852⟩,⟨⟨(R Z404 u80 80),Z4200,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1394,Z5258,Z1394,Z1394⟩,⟨Z2223,Z7240,Z2223,Z2223⟩,(R u124 Z3088 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4488,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),Z5466,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7454 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z4833,Z1114,Z1114⟩,⟨Z1834,(R (R Z6234 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u124 Z2671 124),(R Z7731 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z290,Z4022,Z290,Z290⟩,⟨(R u29 Z1267 29),(R Z5131 u14 14),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2065 103),Z6853,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2883⟩,⟨⟨Z492,(R Z4254 u84 84),Z492,Z492⟩,⟨Z1424,(R Z5320 u84 84),Z1424,Z1424⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7361 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u124 Z3104 124)⟩,⟨⟨(R Z771 u80 80),Z4539,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5525,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1140,Z4885,Z1140,Z1140⟩,⟨Z1857,(R (R Z6341 u16 16) u80 80),Z1857,Z1857⟩,⟨(R u102 Z2770 102),(R Z7775 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z334,(R Z4132 u14 14),Z334,Z334⟩,⟨Z1328,(R Z5178 u14 14),Z1328,Z1328⟩,⟨Z2136,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2136,Z2136⟩,(R u62 Z2964 62)⟩,⟨⟨(R Z536 u12 12),Z4319,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1474 29),(R Z5369 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),(R (R Z7414 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z907,Z4676,Z907,Z907⟩,⟨Z1659,Z5577,Z1659,Z1659⟩,⟨(R u49 Z2530 49),(R Z7551 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),Z4772,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1762,Z5658,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z7631 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3854,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1182,(R (R Z5083 u14 14) u84 84),Z1182,Z1182⟩,⟨(R u102 Z1969 102),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u103 Z2823 103)⟩,⟨⟨Z380,(R Z4169 u14 14),Z380,Z380⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨Z2186,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2186,Z2186⟩,(R u124 Z3035 124)⟩,⟨⟨(R u76 Z606 76),Z4426,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5438,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2440,(R (R Z7440 u16 16) u80 80),Z2440,Z2440⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1051 29),Z4808,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5739,Z1822,Z1822⟩,⟨Z2647,(R (R Z7672 u24 24) u64 64),Z2647,Z2647⟩⟩,⟨⟨Z275,(R Z3980 u14 14),Z275,Z275⟩,⟨Z1241,(R Z5109 u14 14),Z1241,Z1241⟩,⟨Z2047,(R Z6822 u24 24),Z2047,Z2047⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4208,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1402,Z5264,Z1402,Z1402⟩,⟨Z2230,(R Z7277 u64 64),Z2230,Z2230⟩,(R u124 Z3092 124)⟩,⟨⟨(R Z718 u80 80),Z4496,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),Z4843,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1838,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2688 49),(R Z7740 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z294,Z4028,Z294,Z294⟩,⟨(R u93 Z1292 93),(R Z5138 u14 14),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u102 Z2070 102),(R Z6862 u64 64),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2887⟩,⟨⟨(R u76 Z498 76),(R Z4270 u84 84),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1442 76),(R Z5333 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2272 76),(R (R Z7398 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4571,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5532,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3803,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1145,(R Z5058 u14 14),Z1145,Z1145⟩,⟨Z1861,(R Z6398 u64 64),Z1861,Z1861⟩,⟨(R u102 Z2779 102),(R Z7795 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4140 u14 14),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1341,(R Z5194 u84 84),Z1341,Z1341⟩,⟨Z2156,(R Z7000 u64 64),Z2156,Z2156⟩,(R u124 Z2976 124)⟩,⟨⟨(R u76 Z543 76),Z4343,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1484 93),(R Z5378 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z930 u84 84),Z4695,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5593,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z7565 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z992,Z4778,Z992,Z992⟩,⟨Z1789,Z5668,Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z7641 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3866,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1190,(R Z5090 u14 14),Z1190,Z1190⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z6786 u16 16) u80 80),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z389,(R Z4174 u14 14),Z389,Z389⟩,⟨Z1380,Z5236,Z1380,Z1380⟩,⟨Z2198,(R (R (R Z7190 u16 16) u24 24) u80 80),Z2198,Z2198⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4443,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1529 93),Z5447,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7444 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1076 93),Z4815,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5838,Z1826,Z1826⟩,⟨(R Z2652 u60 60),(R Z7696 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u102 Z282 102),Z3990,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1248 u84 84),(R Z5116 u14 14),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6839,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,Z2872⟩,⟨⟨(R u65 Z446 65),Z4215,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5292,Z1408,Z1408⟩,⟨(R Z2238 u111 111),(R (R Z7305 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u124 Z3096 124)⟩,⟨⟨Z722,Z4516,Z722,Z722⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3462⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1128,Z4852,Z1128,Z1128⟩,⟨Z1848,(R (R Z6313 u16 16) u80 80),Z1848,Z1848⟩,⟨(R (R Z2731 u101 101) u125 125),Z7748,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩⟩,⟨⟨(R Z323 u39 39),Z4034,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,(R Z5144 u14 14),Z1307,Z1307⟩,⟨(R u45 Z2084 45),(R Z6877 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u49 Z2895 49)⟩,⟨⟨Z502,(R Z4291 u84 84),Z502,Z502⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z5347 u84 84),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u124 Z2280 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4651,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1647,Z5538,Z1647,Z1647⟩,⟨Z2522,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R Z5062 u14 14),Z1160,Z1160⟩,⟨Z1865,Z6546,Z1865,Z1865⟩,⟨Z2794,(R Z7807 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u103 Z345 103),(R Z4146 u14 14),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1348,Z5209,Z1348,Z1348⟩,⟨Z2164,Z7057,Z2164,Z2164⟩,(R Z2997 u126 126)⟩,⟨⟨(R u76 Z547 76),Z4372,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1489 93),(R Z5404 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,(R u124 Z3309 124)⟩,⟨⟨Z934,(R Z4755 u14 14),Z934,Z934⟩,⟨Z1712,Z5604,Z1712,Z1712⟩,⟨(R u113 Z2554 113),(R Z7571 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,(R Z4789 u84 84),Z999,Z999⟩,⟨Z1799,Z5698,Z1799,Z1799⟩,⟨(R u113 Z2605 113),(R Z7653 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1198,(R Z5096 u14 14),Z1198,Z1198⟩,⟨(R u103 Z2013 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2840⟩,⟨⟨Z398,Z4194,Z398,Z398⟩,⟨Z1384,Z5247,Z1384,Z1384⟩,⟨Z2211,(R (R Z7198 u16 16) u80 80),Z2211,Z2211⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4452,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1552 u126 126),Z5457,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2473,(R (R Z7450 u16 16) u80 80),Z2473,Z2473⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3730,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1091,Z4826,Z1091,Z1091⟩,⟨Z1830,(R (R Z5970 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2660,(R Z7717 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u102 Z286 102),Z4006,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1252 u84 84),(R Z5122 u14 14),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z6847 u64 64),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,Z2878⟩,⟨⟨(R Z483 u12 12),Z4233,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,Z5299,Z1413,Z1413⟩,⟨Z2243,(R Z7332 u24 24),Z2243,Z2243⟩,(R u124 Z3100 124)⟩,⟨⟨(R Z745 u16 16),Z4531,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5515,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1135,Z4863,Z1135,Z1135⟩,⟨Z1853,(R (R Z6322 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u62 Z2749 62),(R Z7765 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4124 u14 14),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1321,(R Z5153 u14 14),Z1321,Z1321⟩,⟨(R u109 Z2121 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2942 u125 125)⟩,⟨⟨Z510,(R Z4296 u84 84),Z510,Z510⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5359 u84 84),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u124 (R u76 Z2287 76) 124),(R (R Z7409 u16 16) u80 80),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨Z894,Z4659,Z894,Z894⟩,⟨(R Z1655 u80 80),Z5567,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2526 49),Z7522,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z1170 u24 24),(R Z5068 u14 14),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1870,Z6630,Z1870,Z1870⟩,⟨(R u127 Z2815 127),(R Z7831 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z354,(R Z4152 u14 14),Z354,Z354⟩,⟨Z1356,Z5215,Z1356,Z1356⟩,⟨Z2175,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2175,Z2175⟩,(R u127 (R u124 Z3026 124) 127)⟩,⟨⟨Z556,Z4380,Z556,Z556⟩,⟨(R u93 Z1494 93),Z5420,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3320⟩,⟨⟨Z954,(R Z4761 u14 14),Z954,Z954⟩,⟨Z1736,Z5633,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z7596 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,Z4769,Z979,Z979⟩,⟨(R u102 Z1755 102),Z5653,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2578 49),(R Z7617 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3843,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1179,(R (R Z5078 u14 14) u84 84),Z1179,Z1179⟩,⟨(R u102 Z1964 102),(R Z6778 u64 64),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z2820⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4166 u14 14),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1362,Z5223,Z1362,Z1362⟩,⟨Z2183,(R (R Z7076 u16 16) u80 80),Z2183,Z2183⟩,(R u127 (R u124 Z3032 124) 127)⟩,⟨⟨(R u76 Z599 76),Z4403,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1502 29),Z5427,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1015 u24 24),Z4803,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1819,Z5733,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1235,(R Z5104 u14 14),Z1235,Z1235⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u111 111),(R Z6817 u64 64),(R (R u103 (R Z2027 u101 101) 103) u111 111),(R (R u103 (R Z2027 u101 101) 103) u111 111)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4203,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨Z2224,(R Z7247 u64 64),Z2224,Z2224⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4492,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7455 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),Z4834,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1835,(R (R Z6294 u16 16) u80 80),Z1835,Z1835⟩,⟨(R Z2677 u84 84),Z7733,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u102 Z291 102),Z4024,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1281 93),(R Z5132 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2066 103),(R Z6855 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2884⟩,⟨⟨Z495,(R Z4258 u84 84),Z495,Z495⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5321 u84 84),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7369 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u62 Z3175 62)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4563,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5526,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1142,Z4889,Z1142,Z1142⟩,⟨Z1858,(R (R Z6342 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u102 Z2772 102),Z7776,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4134 u14 14),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1329,(R Z5179 u14 14),Z1329,Z1329⟩,⟨Z2150,(R Z6958 u64 64),Z2150,Z2150⟩,(R u62 Z2965 62)⟩,⟨⟨(R u76 Z539 76),Z4320,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1475 29),(R Z5375 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7415 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z908,Z4679,Z908,Z908⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5587,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7556 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z986 u84 84),Z4773,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨(R u49 Z2588 49),(R Z7633 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3856,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1183,(R (R Z5084 u14 14) u84 84),Z1183,Z1183⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z6782 u16 16) u80 80),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z382,(R Z4170 u14 14),Z382,Z382⟩,⟨Z1370,Z5229,Z1370,Z1370⟩,⟨Z2188,(R Z7094 u64 64),Z2188,Z2188⟩,(R u127 Z3037 127)⟩,⟨⟨(R u76 Z607 76),Z4427,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5439,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2456 u64 64),(R (R Z7441 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1057 29),Z4809,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1823,Z5743,Z1823,Z1823⟩,⟨(R Z2649 u60 60),(R (R Z7686 u24 24) u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z276,Z3982,Z276,Z276⟩,⟨Z1242,(R Z5110 u14 14),Z1242,Z1242⟩,⟨Z2048,(R (R Z6828 u24 24) u64 64),Z2048,Z2048⟩,Z2867⟩,⟨⟨(R u65 Z434 65),Z4210,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,Z5270,Z1403,Z1403⟩,⟨Z2235,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2235,Z2235⟩,(R u124 Z3093 124)⟩,⟨⟨(R Z719 u80 80),Z4498,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z5490,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),Z4844,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R (R Z6306 u16 16) u80 80),Z1845,Z1845⟩,⟨(R Z2705 u61 61),Z7741,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z300,Z4030,Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z5141 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z2071 102),Z6863,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2890⟩,⟨⟨(R u76 Z499 76),(R Z4274 u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u124 Z1443 124),(R Z5334 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 Z2274 124),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4572,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1637,Z5535,Z1637,Z1637⟩,⟨(R u113 Z2517 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,(R Z5059 u14 14),Z1146,Z1146⟩,⟨Z1862,(R (R Z6490 u24 24) u64 64),Z1862,Z1862⟩,⟨(R Z2782 u126 126),Z7797,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4142 u14 14),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1342,(R Z5197 u84 84),Z1342,Z1342⟩,⟨Z2157,(R Z7008 u64 64),Z2157,Z2157⟩,(R u124 Z2986 124)⟩,⟨⟨(R u76 Z544 76),Z4347,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1485 93),(R Z5397 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u101 101) 109) u111 111) u125 125)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z931 u84 84),Z4696,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5594,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R Z7567 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z993,Z4779,Z993,Z993⟩,⟨(R Z1791 u39 39),Z5689,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z7642 u24 24) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3868,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1193,(R Z5091 u14 14),Z1193,Z1193⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6787 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u127 Z2831 127)⟩,⟨⟨Z391,(R Z4175 u14 14),Z391,Z391⟩,⟨Z1381,Z5241,Z1381,Z1381⟩,⟨Z2199,(R (R Z7191 u16 16) u80 80),Z2199,Z2199⟩,(R u124 Z3080 124)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4447,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u93 Z1531 93),Z5449,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7445 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1077 93),Z4819,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5839,Z1827,Z1827⟩,⟨(R Z2653 u60 60),Z7702,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u102 Z283 102),Z3994,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1249 u84 84),(R Z5117 u14 14),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6840,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,Z2873⟩,⟨⟨(R u65 Z447 65),Z4227,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5293,Z1409,Z1409⟩,⟨(R Z2240 u111 111),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u124 Z3097 124)⟩,⟨⟨Z724,Z4527,Z724,Z724⟩,⟨(R u93 Z1591 93),Z5510,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,Z4853,Z1132,Z1132⟩,⟨Z1850,(R (R Z6314 u16 16) u80 80),Z1850,Z1850⟩,⟨Z2734,(R Z7753 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z326 u39 39),Z4036,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1309,(R Z5150 u14 14),Z1309,Z1309⟩,⟨(R u109 Z2110 109),(R Z6880 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z503,(R Z4292 u84 84),Z503,Z503⟩,⟨(R u76 Z1451 76),(R Z5348 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u124 Z2282 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4652,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1650,Z5544,Z1650,Z1650⟩,⟨(R u49 Z2523 49),(R Z7500 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,(R Z5063 u14 14),Z1161,Z1161⟩,⟨Z1866,Z6574,Z1866,Z1866⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7816 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4147 u14 14),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5210,Z1353,Z1353⟩,⟨Z2166,Z7062,Z2166,Z2166⟩,Z2999⟩,⟨⟨(R u76 Z548 76),Z4374,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1490 93),(R Z5408 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3317⟩,⟨⟨Z936,(R Z4756 u14 14),Z936,Z936⟩,⟨(R Z1733 u38 38),Z5611,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2555 113),(R Z7576 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1003,(R Z4794 u84 84),Z1003,Z1003⟩,⟨(R u103 Z1808 103),Z5710,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2612 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3876,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R Z5097 u14 14),Z1200,Z1200⟩,⟨(R u103 Z2022 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2841⟩,⟨⟨(R Z401 u80 80),Z4195,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1385,Z5252,Z1385,Z1385⟩,⟨Z2212,(R (R Z7199 u16 16) u80 80),Z2212,Z2212⟩,(R u124 Z3085 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4456,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨Z2478,(R (R Z7451 u16 16) u80 80),Z2478,Z2478⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,Z4827,Z1095,Z1095⟩,⟨Z1831,(R (R Z6110 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u124 Z2662 124),(R Z7722 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z287,Z4007,Z287,Z287⟩,⟨(R Z1253 u84 84),(R Z5123 u14 14),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2062 103),Z6848,(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2879⟩,⟨⟨(R u76 Z486 76),Z4235,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1414,Z5303,Z1414,Z1414⟩,⟨Z2244,(R Z7341 u24 24),Z2244,Z2244⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z746 u16 16),Z4534,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5516,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3771,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1136,Z4864,Z1136,Z1136⟩,⟨Z1854,(R (R Z6326 u16 16) u80 80),Z1854,Z1854⟩,⟨(R Z2757 u38 38),(R Z7767 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z331,(R (R Z4126 u14 14) u84 84),Z331,Z331⟩,⟨Z1322,(R Z5172 u14 14),Z1322,Z1322⟩,⟨(R u109 Z2122 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨Z512,(R Z4298 u84 84),Z512,Z512⟩,⟨(R u29 Z1468 29),(R Z5363 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u76 Z2288 76) 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z900,Z4660,Z900,Z900⟩,⟨(R Z1656 u80 80),Z5568,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2527 49),(R Z7530 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3536⟩⟩,⟨⟨⟨Z147,Z3827,Z147,Z147⟩,⟨(R Z1171 u24 24),(R Z5069 u14 14),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6732,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2816 103),(R Z7847 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z357,(R Z4162 u14 14),Z357,Z357⟩,⟨Z1357,Z5216,Z1357,Z1357⟩,⟨Z2176,(R (R Z7071 u16 16) u80 80),Z2176,Z2176⟩,(R u124 Z3028 124)⟩,⟨⟨Z557,Z4384,Z557,Z557⟩,⟨(R u93 Z1496 93),Z5421,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3321⟩,⟨⟨Z957,(R Z4762 u14 14),Z957,Z957⟩,⟨(R Z1737 u38 38),Z5634,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2574,Z7602,Z2574,Z2574⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27882 ok27882)
