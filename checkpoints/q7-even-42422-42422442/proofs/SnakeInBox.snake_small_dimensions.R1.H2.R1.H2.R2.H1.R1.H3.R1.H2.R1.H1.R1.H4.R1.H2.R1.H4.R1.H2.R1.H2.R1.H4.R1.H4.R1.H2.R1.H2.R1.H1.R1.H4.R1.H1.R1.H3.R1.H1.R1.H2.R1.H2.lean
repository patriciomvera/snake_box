import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27387 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 8412526037914533249156) (lf 774706002963824670) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1130531059349127182) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 107763951239216) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205138888510980100) (lf 98967322124340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292645) (lf 810742496564248620) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 16375832692) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023657) (lf 9076870049835984470086) (lf 2023657) (lf 2023657))) (node (node (lf 86871016292486) (lf 100062001127478) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740197) (lf 12080300084) (lf 101716973740197) (lf 101716973740197)) (node (lf 12617996332616565440534) (lf 891820488761327684) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3522835)) (node (node (lf 100615985488007) (lf 819734301850910736) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526441) (lf 738675560167014408) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 81373255860236) (lf 1990887) (lf 1990887)) (lf 3293509))) (node (node (node (lf 1597579) (lf 89619861717008) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 918821191174160414) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620096901296) (lf 1062934734143586324) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1067481769849749676) (lf 135252279214136) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13624270987) (lf 819749694678155308) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 11543314476) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 1098968479434702884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1711438234393477180)) (node (node (lf 97316511015053) (lf 139651063988296) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508531) (lf 12214599734) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056415) (lf 1044943975603830854) (lf 2056415) (lf 2056415)) (lf 3178789)) (node (node (lf 1286299) (lf 711654508668895260) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 1130534357481406472) (lf 1564843) (lf 1564843)) (node (lf 7315693605) (lf 91268994875406) (lf 7315693605) (lf 7315693605)) (lf 3424597))) (node (node (node (lf 13221568645) (lf 92369916755996) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160357) (lf 100066832859182) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026932878448541828) (lf 1130517865746268182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852679219) (lf 129756331606096) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093899) (lf 10939334702) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369121227842879504) (lf 100061329932334) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12322920488879407022094) (lf 1130534359494672422) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 17249067201)) (node (node (lf 3422724115) (lf 1335392) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 139650862661696) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241755165) (lf 1098992668690514000) (lf 6241755165) (lf 6241755165)) (lf 3408175)) (node (node (lf 10551816850382935736334) (lf 85767678705692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 828747552983023628) (lf 4094074909) (lf 4094074909)) (node (lf 7986815079) (lf 135249863294996) (lf 7986815079) (lf 7986815079)) (lf 3408225))) (node (node (node (lf 4765048839) (lf 107212987498526) (lf 4765048839) (lf 4765048839)) (node (lf 1053936882281627786) (lf 12886278208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259986953) (lf 16845832248) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826975260759) (lf 9076590809066900946982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7527046286980976582788) (lf 864790088998453300) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 688174) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 1071953478740197424) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 12147990677) (lf 92368640999440) (lf 12147990677) (lf 12147990677)) (node (lf 101717107974313) (lf 17046683732) (lf 101717107974313) (lf 101717107974313)) (node (lf 12987084341976450695248) (lf 1108016360619688046) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3359035)) (node (node (lf 1466531) (lf 10469572636) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 698140415144149006) (lf 8523358271) (lf 8523358271)) (node (lf 16577781959) (lf 114360215797796) (lf 16577781959) (lf 16577781959)) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 86867190333470) (lf 56628540203047) (lf 56628540203047)) (node (lf 11806492703664571351088) (lf 1098963530759962638) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1941613) (lf 129754184122416) (lf 1941613) (lf 1941613))) (node (node (lf 9731907719) (lf 11275624532) (lf 9731907719) (lf 9731907719)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 16846340214) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007273)) (node (node (lf 26939175854089) (lf 107215269199936) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 7527136373262611120182) (lf 134702591025317) (lf 134702591025317)) (node (lf 761931) (lf 1130531062973005892) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 1237141) (lf 105562780467216) (lf 1237141) (lf 1237141)) (node (lf 499755) (lf 828747552714588168) (lf 499755) (lf 499755)) (node (lf 1925315) (lf 101164465455116) (lf 1925315) (lf 1925315)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 864770297789153296) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 10603888670) (lf 92919941079177) (lf 92919941079177)) (node (lf 680003) (lf 16845553686) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582149) (lf 918828887084392492) (lf 24740152582149) (lf 24740152582149)) (node (lf 34637770711055) (lf 9371864818334892130348) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449747527) (lf 1130504672680280102) (lf 7449747527) (lf 7449747527)) (lf 14093889002893308837950)) (node (node (lf 114910844559503) (lf 13691543628) (lf 114910844559503) (lf 114910844559503)) (node (lf 65424767508503) (lf 12885491776) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 1071965573368102982) (lf 2056395) (lf 2056395)) (lf 3309861)) (node (node (lf 1286173) (lf 92369446092828) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 1153006725885853704) (lf 1466523) (lf 1466523)) (node (lf 15906709733) (lf 114358739402766) (lf 15906709733) (lf 15906709733)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (node (lf 128104984289417) (lf 11274993710) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839069255) (lf 1130534358420930582) (lf 5839069255) (lf 5839069255)) (node (lf 16577880275) (lf 129757942218856) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 112163272884270) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751733905) (lf 918839882200645678) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510223437) (lf 1130538757541249062) (lf 6510223437) (lf 6510223437)) (lf 3195139)) (node (node (lf 12013723795) (lf 139646433230915) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 688200) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 1062977065811017832) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 855771350710796430) (lf 810733701276532764) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 499741) (lf 891797947766325260) (lf 499741) (lf 499741)) (node (lf 7449927751) (lf 108861718052886) (lf 7449927751) (lf 7449927751)) (lf 3539297))) (node (node (node (lf 13355786375) (lf 86867056287774) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964965) (lf 1376352) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 13288824902) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114783987) (lf 9076626843361478115376) (lf 17114783987) (lf 17114783987))) (node (node (lf 3154255887) (lf 98962489376803) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 786478) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133055068520594) (lf 882806692436803640) (lf 133055068520594) (lf 133055068520594)) (lf 3326217)) (node (node (lf 1237015) (lf 7527046280379342618640) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 137997836312584) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088922192) (lf 7305586267904576503816) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3522875)) (node (node (lf 10773348927598900822020) (lf 85768350105628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 738675560569667598) (lf 4228243487) (lf 4228243487)) (node (lf 1908841) (lf 140748495257636) (lf 1908841) (lf 1908841)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 7527082316872943042590) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 1130494775867523092) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693613) (lf 140749300564016) (lf 7315693613) (lf 7315693613))) (node (node (lf 11342520453) (lf 1597608) (lf 11342520453) (lf 11342520453)) (node (lf 6936768500368374268044) (lf 864785692092792876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 792723704772952100) (lf 130306155323533) (lf 130306155323533)) (lf 2105529)) (node (node (lf 44531361882121) (lf 105559559266368) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759972) (lf 918834385179476022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765570287955020955674) (lf 1130534361507938372) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490077)) (node (node (lf 1220745) (lf 918813494458548240) (lf 1220745) (lf 1220745)) (node (lf 352283) (lf 891797947497889800) (lf 352283) (lf 352283)) (node (lf 8929278100447367282850) (lf 127552744914956) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 1144001175227203614) (lf 128104984289447) (lf 128104984289447)) (node (lf 1728707) (lf 1130500273559961622) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 114362497499206) (lf 8523735087) (lf 8523735087))) (node (node (lf 24740957888517) (lf 11544059948) (lf 24740957888517) (lf 24740957888517)) (node (lf 91277957880799342247591950) (lf 11543429164) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5033746447) (lf 1130512369261789222) (lf 5033746447) (lf 5033746447)) (lf 9445881521099733975230)) (node (node (lf 114910844559497) (lf 10939531348) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633159703) (lf 105558888316992) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321749) (lf 1107994370387132486) (lf 6510321749) (lf 6510321749)) (lf 3227943)) (node (node (lf 103914386137229) (lf 7084324429206577840156) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056347) (lf 698140415009931276) (lf 2056347) (lf 2056347)) (node (lf 16443613413) (lf 135249460641806) (lf 16443613413) (lf 16443613413)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 774708756708950046) (lf 1006706695) (lf 1006706695)) (node (lf 8560081976655523119240) (lf 98967321575476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 126457193447558) (lf 11007123492) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852679253) (lf 135255903092846) (lf 7852679253) (lf 7852679253))) (node (node (lf 112710479093893) (lf 376867) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995944592) (lf 1144019866924613678) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223377) (lf 1130511270421233712) (lf 6510223377) (lf 6510223377)) (lf 3293443)) (node (node (lf 29139004465171) (lf 7084252365015470014480) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 1144026463994544204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 1108013062084804712) (lf 6510338079) (lf 6510338079)) (lf 3277107)) (node (node (lf 8191210140077751713934) (lf 100066027552796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058221) (lf 1062934733606715404) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 7305658333195195957270) (lf 6912794663) (lf 6912794663)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 918828887084220460) (lf 59926672416805) (lf 59926672416805)) (node (lf 876619) (lf 16846028880) (lf 876619) (lf 876619)) (node (lf 140204310421687) (lf 9445804919216218685488) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 81604190059559036492267526) (lf 12080021539) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987412517) (lf 100067638165556) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 936849887965347896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3195149)) (node (node (lf 47832447049751) (lf 79169669414928) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515703) (lf 698134917183275016) (lf 1515703) (lf 1515703)) (node (lf 843843) (lf 108860778528776) (lf 843843) (lf 843843)) (lf 3473729)) (node (node (lf 125905692598437) (lf 1144000075715493916) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 828747553117241358) (lf 12953575583) (lf 12953575583)) (node (lf 197919140266056) (lf 108862791794726) (lf 197919140266056) (lf 197919140266056)) (lf 3277173)))) (node (node (node (node (lf 1335431) (lf 711647910458277904) (lf 1335431) (lf 1335431)) (node (lf 127004935774343) (lf 100066161770526) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445602264933595545776) (lf 891797948303196180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130307900154029) (lf 127555697705016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 810742494416699427) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 918828887084433452) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1130512369127571492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2056427)) (node (node (lf 10035389090457605750796) (lf 1144019866924638272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 12214501430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1130538759554515012) (lf 2056413) (lf 2056413)) (lf 3440927)) (node (node (lf 237595) (lf 9664380944) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 1130531058946473992) (lf 1548459) (lf 1548459)) (node (lf 7047258181) (lf 140746884644876) (lf 7047258181) (lf 7047258181)) (lf 3457359))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222821) (lf 918828893258481708) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681115941660810297348) (lf 1130511268676403222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 17047609574) (lf 134153707094086) (lf 17047609574) (lf 17047609574))) (node (node (lf 86321394720907) (lf 98966985670702) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622125) (lf 12080021550) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449665551) (lf 1130531060959739942) (lf 7449665551) (lf 7449665551)) (lf 8658083937)) (node (node (lf 936845489248256140) (lf 10939531350) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101717107957927) (lf 12885606464) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 1044949473161969744) (lf 6241820749) (lf 6241820749)) (lf 3391789)) (node (node (lf 990895282651873428) (lf 9371720694350722990108) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 738675560435449868) (lf 4362575917) (lf 4362575917)) (node (lf 16443547813) (lf 107762072190996) (lf 16443547813) (lf 16443547813)) (lf 3490139))) (node (node (node (lf 1543626759) (lf 810737553727979550) (lf 1543626759) (lf 1543626759)) (node (lf 1400875) (lf 100066833203254) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 11812429872) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662517) (lf 140753998184566) (lf 16443662517) (lf 16443662517))) (node (node (lf 7526974222789667537028) (lf 139648916504622) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7717953587) (lf 112156629106734) (lf 7717953587) (lf 7717953587)) (node (lf 1712332) (lf 1130517867491098672) (lf 1712332) (lf 1712332)) (lf 3482023)) (node (node (lf 10537312403) (lf 711647910793822224) (lf 10537312403) (lf 10537312403)) (node (lf 171527639580724) (lf 704596) (lf 171527639580724) (lf 171527639580724)) (node (lf 1040479) (lf 1130534364192292972) (lf 1040479) (lf 1040479)) (lf 3473719)) (node (node (lf 417827) (lf 864776896133988380) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 91270471270436) (lf 15638257831) (lf 15638257831)) (lf 3260777))) (node (node (node (lf 1122313) (lf 94569275613228) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 11543101484) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 16846258284) (lf 1679437) (lf 1679437)) (node (lf 2023669) (lf 8560226106682844512324) (lf 2023669) (lf 2023669))) (node (node (lf 711647915559436422) (lf 918834384642531382) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864357) (lf 9371810779537410097204) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003799) (lf 1071957876786708536) (lf 65426781003799) (lf 65426781003799)) (lf 3408145)) (node (node (lf 10671546503) (lf 1143993478645399568) (lf 10671546503) (lf 10671546503)) (node (lf 12416622761) (lf 698139315229851656) (lf 12416622761) (lf 12416622761)) (node (lf 1925349) (lf 7305658325498614562824) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 125906229502117) (lf 92369580310558) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1130512367651176462) (lf 17114325151) (lf 17114325151)) (node (lf 128108541542568) (lf 134151559610406) (lf 128108541542568) (lf 128108541542568)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3441021) (lf 90119) (lf 90119)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806492703664705601592) (lf 1062934733740933134) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 108863462883376) (lf 16040943819) (lf 16040943819))) (node (node (lf 1188989884648439812) (lf 11275624520) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 97318390292621) (lf 810742497369554988) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 16846323828) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023609) (lf 9076870068527682142312) (lf 2023609) (lf 2023609))) (node (node (lf 1187857) (lf 12215148598) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 12080382004) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248672278) (lf 1130512371275055172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277077)) (node (node (lf 819742003734659206) (lf 7527091316375616405520) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1581241) (lf 747682759421771784) (lf 1581241) (lf 1581241)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 7158066364012550996100) (lf 107212047761424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 918821191845249054) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 1071941933398343700) (lf 565315) (lf 565315)) (node (lf 130307833036972) (lf 140749837434936) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7453250302387237781643) (lf 864785690951942188) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 918828887621337132) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436432455) (lf 1107975678689460260) (lf 5436432455) (lf 5436432455)) (lf 1711431637323710524)) (node (node (lf 114908697059469) (lf 112161125466188) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638441930791) (lf 1144014369366736950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826971) (lf 1130531063107223622) (lf 1826971) (lf 1826971)) (lf 3195173)) (node (node (lf 1302683) (lf 711654509474201628) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1098963530357309448) (lf 1564827) (lf 1564827)) (node (lf 7852564549) (lf 96766553096206) (lf 7852564549) (lf 7852564549)) (lf 3473749))) (node (node (node (lf 10000375941) (lf 89620667023388) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 105564391079982) (lf 128104447385737) (lf 128104447385737)) (node (lf 125357547602052) (lf 1044920335768289302) (lf 125357547602052) (lf 125357547602052)) (node (lf 13651122103080490516530) (lf 130855843250256) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 86321394720901) (lf 13086818350) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751766697) (lf 100062001020974) (lf 106114751766697) (lf 106114751766697)) (node (lf 12322920488879004368910) (lf 1098969578946330662) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 17249059008)) (node (node (lf 82814444134824463330082835) (lf 786499) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135801968418967) (lf 112155823800392) (lf 135801968418967) (lf 135801968418967)) (node (lf 761885) (lf 1130537660848177232) (lf 761885) (lf 761885)) (lf 3457327)) (node (node (lf 10551960982613777399830) (lf 85768349794332) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499765) (lf 1130504670935449612) (lf 499765) (lf 499765)) (node (lf 7047274567) (lf 9445525680646158417940) (lf 7047274567) (lf 7047274567)) (lf 3473761))) (node (node (node (lf 9597689991) (lf 918823944785068062) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1376328) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 13153894427) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826975162455) (lf 9445525690541763067942) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171471) (lf 918833290969448500) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 139646433132590) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 1098975076504469552) (lf 7718215763) (lf 7718215763)) (lf 3211529)) (node (node (lf 12147925125) (lf 11275468816) (lf 12147925125) (lf 12147925125)) (node (lf 12416639157) (lf 786518) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348688) (lf 1153059509289091182) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803)) (node (node (lf 1351717) (lf 918820091528314908) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 1130485979371716622) (lf 4228309039) (lf 4228309039)) (node (lf 16577781927) (lf 129753378816036) (lf 16577781927) (lf 16577781927)) (lf 3195245)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 86867861422110) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691389105) (lf 1107970730014720014) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315742797) (lf 130853695766576) (lf 7315742797) (lf 7315742797))) (node (node (lf 92918464454791) (lf 13087604820) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511117) (lf 819749695819005996) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 17181139072) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443580601)) (node (node (lf 44531361898505) (lf 918839882200670272) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 864791189650931766) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 1062957274601717828) (lf 761883) (lf 761883)) (lf 3391773)) (node (node (lf 1237129) (lf 9371810759746200797200) (lf 1237129) (lf 1237129)) (node (lf 499739) (lf 1130504670667014152) (lf 499739) (lf 499739)) (node (lf 1925283) (lf 107761535320076) (lf 1925283) (lf 1925283)) (lf 3375437))) (node (node (node (lf 2483101701) (lf 89619861930000) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 10603905054) (lf 128104447402149) (lf 128104447402149)) (node (lf 1614019) (lf 747682760361295894) (lf 1614019) (lf 1614019)) (node (lf 69826438324271) (lf 129755526299716) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 24740957921293) (lf 918841537910636588) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049777679) (lf 94563772039212) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436399631) (lf 882796796832153638) (lf 5436399631) (lf 5436399631)) (lf 14093889002892771967038)) (node (node (lf 97316510998665) (lf 13691805772) (lf 97316510998665) (lf 97316510998665)) (node (lf 30239992635415) (lf 918839882737614912) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 1130534361642156102) (lf 1663131) (lf 1663131)) (lf 3326245)) (node (node (lf 10478164998020038606868) (lf 92369446502428) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 1153059502443986952) (lf 2056371) (lf 2056371)) (node (lf 16443580645) (lf 127552879132686) (lf 16443580645) (lf 16443580645)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 10469531676) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160329) (lf 1376302) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 1098963531296833558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880243) (lf 135255500439656) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479126669) (lf 5637693486) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446778294416) (lf 105558753935406) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5436448785) (lf 828759098861748272) (lf 5436448785) (lf 5436448785)) (lf 3219847)) (node (node (lf 14161207443) (lf 17046986878) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 786504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 1071984265065775208) (lf 6510338135) (lf 6510338135)) (lf 3211569)) (node (node (lf 999886538786652302) (lf 98966515908636) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 936833944040112140) (lf 12953559221) (lf 12953559221)) (node (lf 7449927719) (lf 127553416003606) (lf 7449927719) (lf 7449927719)) (lf 3162467))) (node (node (node (lf 10134610055) (lf 107212987613214) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 17047027838) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 16845946950) (lf 1663051) (lf 1663051)) (node (lf 16577880247) (lf 9445561724836340236336) (lf 16577880247) (lf 16577880247))) (node (node (lf 25840603750411) (lf 98966986031156) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 139646433230894) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 1130511270958104632) (lf 64327135158293) (lf 64327135158293)) (lf 3358987)) (node (node (lf 30238650327059) (lf 94567664025616) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953526455) (lf 137998775836694) (lf 12953526455) (lf 12953526455)) (node (lf 1585337444088905808) (lf 90169080578056) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 10469670940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 747682759824424974) (lf 8523341871) (lf 8523341871)) (node (lf 197919140266084) (lf 96768163708966) (lf 197919140266084) (lf 197919140266084)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 810734800788160542) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197728433) (lf 1130504671472320532) (lf 141300197728433) (lf 141300197728433)) (node (lf 59930162339885) (lf 107764488110136) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11342585993) (lf 94568939110444) (lf 11342585993) (lf 11342585993)) (node (lf 8707709976289488486564) (lf 864785692898099244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 828752501791981604) (lf 130306960629957) (lf 130306960629957)) (lf 1908921)) (node (node (lf 44533509398541) (lf 12886237248) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759956) (lf 112162400469046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827037) (lf 1098986071620747332) (lf 1827037) (lf 1827037)) (lf 3522845)) (node (node (lf 1515657) (lf 112159850332176) (lf 1515657) (lf 1515657)) (node (lf 11584834534455200006170) (lf 1130512367248523272) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 79170474893328) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 139648580960286) (lf 101716168335497) (lf 101716168335497)) (node (lf 1613893) (lf 828747553654112278) (lf 1613893) (lf 1613893)) (node (lf 139654017663206) (lf 127556637229126) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 42334217674757) (lf 11543273516) (lf 42334217674757) (lf 42334217674757)) (node (lf 91277957943850287122169870) (lf 11543511084) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449698319) (lf 936839992360697894) (lf 7449698319) (lf 7449698319)) (lf 9445881521099197104318)) (node (node (lf 792713258540826760) (lf 6443139139) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 93694038668630720082395158) (lf 105559559405632) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321741) (lf 1130538759688732742) (lf 6510321741) (lf 6510321741)) (lf 3309863)) (node (node (lf 121506572181645) (lf 7527046286976412385308) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 1130485979237498892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15906676933) (lf 8781388847497343172622) (lf 15906676933) (lf 15906676933)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 774706001822973982) (lf 1543577607) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 12080971828) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126457193447558) (lf 16845668388) (lf 126457193447558) (lf 126457193447558)) (node (lf 64329148440629) (lf 140753461313646) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 112711552835717) (lf 1335342) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995911824) (lf 5637734446) (lf 105564995911824) (lf 105564995911824)) (node (lf 53331750395977) (lf 891809493645049904) (lf 53331750395977) (lf 53331750395977)) (lf 3350935)) (node (node (lf 46731190509573) (lf 85771570872336) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653868811560468630) (lf 13690912844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 1130538761970434152) (lf 778327) (lf 778327)) (lf 3424565)) (node (node (lf 303139) (lf 864776895194464284) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 1071941932861472780) (lf 12685058205) (lf 12685058205)) (node (lf 16040927463) (lf 6789194535126662774806) (lf 16040927463) (lf 16040927463)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 13087522846) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 94563637510188) (lf 59926672416781) (lf 59926672416781)) (node (lf 614411) (lf 15570526312) (lf 614411) (lf 614411)) (node (lf 1144050111280365750) (lf 9445831940813982957616) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 87420906365067) (lf 12080930868) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412501) (lf 9371765743541136310324) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 1130517868027969592) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 918813493921431568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115288703145) (lf 1130480481410842632) (lf 106115288703145) (lf 106115288703145)) (node (lf 876611) (lf 127552476479496) (lf 876611) (lf 876611)) (lf 3506497)) (node (node (lf 99517145063557) (lf 10469769244) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114341567) (lf 882790748645785614) (lf 17114341567) (lf 17114341567)) (node (lf 197919140249672) (lf 114360350015526) (lf 197919140249672) (lf 197919140249672)) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 819747502366670982) (lf 105563719991326) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1153027620231151800) (lf 936833944576983060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497500845) (lf 129754720993336) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 80396297311661228071944203) (lf 810742501865848876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8707709976289488437388) (lf 94563637723180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 1044925283906158628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8658002029)) (node (node (lf 10035389090457605750792) (lf 112163272884296) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 1144014369366638646) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1153059506470518852) (lf 1810587) (lf 1810587)) (lf 3473695)) (node (node (lf 253979) (lf 9664462864) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 1062934733338279944) (lf 1548443) (lf 1548443)) (node (lf 7047258149) (lf 9002749775282748817420) (lf 7047258149) (lf 7047258149)) (lf 3539279))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 94569274966060) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115943859833552900) (lf 891797948437413910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139654017663206) (lf 135253218738246) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95117487743115) (lf 107214597963822) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365777) (lf 100060390408238) (lf 26941189365777) (lf 26941189365777)) (node (lf 12322920488879407054918) (lf 1062940781927301158) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 8658083905)) (node (node (lf 936845489248256136) (lf 704579) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 105015777091751) (lf 1144019866924793920) (lf 105015777091751) (lf 105015777091751)) (node (lf 761941) (lf 1062963871671484496) (lf 761941) (lf 761941)) (lf 3457325)) (node (node (lf 990895282651873420) (lf 819740897712652316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 747682759690207244) (lf 4362575901) (lf 4362575901)) (node (lf 15369543845) (lf 108861583835156) (lf 15369543845) (lf 15369543845)) (lf 3539291))) (node (node (node (lf 2617368583) (lf 810734798842003486) (lf 2617368583) (lf 2617368583)) (node (lf 3154485291) (lf 12215189558) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 16845766704) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547829) (lf 9002803831672416895012) (lf 16443547829) (lf 16443547829))) (node (node (lf 7527046280383705464964) (lf 819754099167117364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 13690830894) (lf 3691405331) (lf 3691405331)) (node (lf 14027423888) (lf 1044931880975925296) (lf 14027423888) (lf 14027423888)) (lf 3514795)) (node (node (lf 12147925139) (lf 86871082516496) (lf 12147925139) (lf 12147925139)) (node (lf 171528109367350) (lf 139646433149012) (lf 171528109367350) (lf 171528109367350)) (node (lf 778271) (lf 1099008061853302892) (lf 778271) (lf 778271)) (lf 3178809)) (node (node (lf 1351843) (lf 105563585773596) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 1107970729880502284) (lf 4362592311) (lf 4362592311)) (node (lf 16577847527) (lf 96768029491236) (lf 16577847527) (lf 16577847527)) (lf 3309929))) (node (node (node (lf 40133315338247) (lf 107213927809068) (lf 40133315338247) (lf 40133315338247)) (node (lf 90673421238059478307651620) (lf 1144008871808188460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 15973179502) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577896633) (lf 8707800059272789360708) (lf 16577896633) (lf 16577896633))) (node (node (lf 79174434898054) (lf 100066497560630) (lf 79174434898054) (lf 79174434898054)) (node (lf 64325255864341) (lf 918833285130944564) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 1130534360702631992) (lf 52232641372183) (lf 52232641372183)) (lf 3457297)) (node (node (lf 12282224791) (lf 7527082309176361648144) (lf 12282224791) (lf 12282224791)) (node (lf 12416622761) (lf 1130485978969063432) (lf 12416622761) (lf 12416622761)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163)) (lf 3195205)) (node (node (lf 6641602578041397330052) (lf 864783498035593246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581121) (lf 936833944174329870) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 135251071254566) (lf 1925227) (lf 1925227)) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3473789) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 9371720695450234617886) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601584) (lf 1071941932995690510) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040943787) (lf 114361021104176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1188989885118226438) (lf 13087604808) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915728511141) (lf 98967589650476) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551661581) (lf 16509747227) (lf 59928551661581) (lf 59928551661581)) (lf 17248985321)) (node (node (lf 9346855575561) (lf 12214362166) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916265447589) (lf 1144013269855109172) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 936856485035114564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162391)) (node (node (lf 10134659209) (lf 100065222246416) (lf 10134659209) (lf 10134659209)) (node (lf 1515689) (lf 1130494775062216712) (lf 1515689) (lf 1515689)) (node (lf 1892515) (lf 91268860657676) (lf 1892515) (lf 1892515)) (lf 3162439))) (node (node (node (lf 1089541) (lf 810727102260609040) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 112160789856286) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 1098963531162615828) (lf 581699) (lf 581699)) (node (lf 1067481769849749676) (lf 108864805060676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1155085) (lf 107213927022636) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 918828887755554860) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747531) (lf 792724804284579878) (lf 7449747531) (lf 7449747531)) (lf 2089087)) (node (node (lf 97316511015049) (lf 112155823800387) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772698647) (lf 139650191573046) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 1062958374113345606) (lf 2056403) (lf 2056403)) (lf 3227941)) (node (node (lf 1269907) (lf 86871887822876) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 1130537656016338952) (lf 2056383) (lf 2056383)) (node (lf 7852564517) (lf 101164599672846) (lf 7852564517) (lf 7852564517)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 107212853067804) (lf 11074117765) (lf 11074117765)) (node (lf 101716705222793) (lf 11274879022) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026932878448541828) (lf 1130531059885998102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577896691) (lf 135253889826896) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743109) (lf 112161125400622) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390276241) (lf 12214255662) (lf 97318390276241) (lf 97318390276241)) (node (lf 1712209) (lf 1130537658029604902) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 10134659219) (lf 1597536) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 112155958018120) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1107999867945271376) (lf 14832738461) (lf 14832738461)) (lf 3506479)) (node (node (lf 10551960982613777399822) (lf 10469359644) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094009373) (lf 882790748511567884) (lf 4094009373) (lf 4094009373)) (node (lf 7047274535) (lf 7674674278363839266836) (lf 7047274535) (lf 7047274535)) (lf 3490145))) (node (node (node (lf 10134560903) (lf 918821190502998046) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131685) (lf 1376340) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 13154607172) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826975031351) (lf 8707691961886615994416) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603766799) (lf 918833285130903604) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308936883) (lf 704558) (lf 16308936883) (lf 16308936883)) (node (lf 7718232147) (lf 1130537658700693552) (lf 7718232147) (lf 7718232147)) (lf 3260681)) (node (node (lf 99516339626117) (lf 774698303832293392) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639157) (lf 17046683734) (lf 12416639157) (lf 12416639157)) (node (lf 1585337444088922204) (lf 1130538762775740532) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3473723)) (node (node (lf 10773132750418740527108) (lf 918820091662532636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228309023) (lf 10403037198) (lf 4228309023) (lf 4228309023)) (node (lf 15503777959) (lf 134151425392676) (lf 15503777959) (lf 15503777959)) (lf 3244397)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109418018) (lf 10603577374) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197744817) (lf 738675560972320788) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315742765) (lf 134152230699056) (lf 7315742765) (lf 7315742765))) (node (node (lf 9731907717) (lf 13087604832) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577741) (lf 819749695953223724) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 17181925504) (lf 130306155323589) (lf 130306155323589)) (lf 2007225)) (node (node (lf 44533509398543) (lf 105558753960000) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322458773) (lf 105565330604086) (lf 134702322458773) (lf 134702322458773)) (node (lf 778315) (lf 1130533261996294212) (lf 778315) (lf 778315)) (lf 3440925)) (node (node (lf 1515671) (lf 9664266256) (lf 1515671) (lf 1515671)) (node (lf 516139) (lf 882790748243132424) (lf 516139) (lf 516139)) (node (lf 1990851) (lf 108861046964236) (lf 1990851) (lf 1990851)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 107212047974416) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 1144001175227121694) (lf 101716705222823) (lf 101716705222823)) (node (lf 1630403) (lf 1130494776001740822) (lf 1630403) (lf 1630403)) (node (lf 7449960495) (lf 135253084520516) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 94563637682220) (lf 42333143965709) (lf 42333143965709)) (node (lf 91276186993368266130636814) (lf 11543412780) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7449747471) (lf 1130511269750145062) (lf 7449747471) (lf 7449747471)) (lf 14093884494345342271550)) (node (node (lf 114908697043081) (lf 1144026463994478659) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258007) (lf 112163071557696) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956932425629850) (lf 1098987171132375110) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162407)) (node (node (lf 10478164998020038606860) (lf 11275567132) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 698136016963354636) (lf 1400987) (lf 1400987)) (node (lf 15638241477) (lf 129751902421006) (lf 15638241477) (lf 15638241477)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (node (lf 6789194545579406164104) (lf 139649252048942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15436669122) (lf 1107970730551590934) (lf 15436669122) (lf 15436669122)) (node (lf 9224480056519836713138) (lf 134156257230956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552868493) (lf 13086933038) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944616) (lf 105559559241774) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223433) (lf 1130504673351368752) (lf 6510223433) (lf 6510223433)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 17046683715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 112155958083660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1130534363923857512) (lf 794719) (lf 794719)) (lf 3244337)) (node (node (lf 999903581552459926) (lf 7084369465202851627036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559213) (lf 1044920335097200652) (lf 12953559213) (lf 12953559213)) (node (lf 7986798663) (lf 135249997512726) (lf 7986798663) (lf 7986798663)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 86867861594142) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350181) (lf 810742494416715820) (lf 33538393350181) (lf 33538393350181)) (node (lf 630859) (lf 13959299099) (lf 630859) (lf 630859)) (node (lf 17114783927) (lf 9445615768031868780592) (lf 17114783927) (lf 17114783927))) (node (node (lf 25840603750407) (lf 98962489499700) (lf 25840603750407) (lf 25840603750407)) (node (lf 31339638579237) (lf 17046683694) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045637) (lf 891813891691561016) (lf 64327672045637) (lf 64327672045637)) (lf 3457291)) (node (node (lf 47830836371475) (lf 9371720687753653223440) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639145) (lf 2056219) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 101164197019656) (lf 843877) (lf 843877)) (lf 3375425)) (node (node (lf 99517413531813) (lf 85768350122012) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341855) (lf 1130494775464869902) (lf 8523341855) (lf 8523341855)) (node (lf 1621353597059760200) (lf 101166210285606) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3424627)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 98966650126366) (lf 100616656707719) (lf 100616656707719)) (node (lf 141300197695665) (lf 882790749048438804) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315497005) (lf 108863999754296) (lf 7315497005) (lf 7315497005))) (node (node (lf 756683911430455428) (lf 94562496659500) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8707655931444491223180) (lf 105564659515436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 882795697320525860) (lf 130305886822541) (lf 130305886822541)) (lf 2089211)) (node (node (lf 44533509398537) (lf 13087801408) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002839869819446395028) (lf 9371864823832450269238) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810643) (lf 1130537660042870852) (lf 1810643) (lf 1810643)) (lf 3359007)) (node (node (lf 101165137297544) (lf 9371864802941729341456) (lf 101165137297544) (lf 101165137297544)) (node (lf 1564861) (lf 936833943771676680) (lf 1564861) (lf 1564861)) (node (lf 7315726437) (lf 134149814779916) (lf 7315726437) (lf 7315726437)) (lf 3359055))) (node (node (node (lf 2483200005) (lf 79171280199696) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 94569274654764) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 1130504671606538262) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040935654) (lf 129755660517446) (lf 16040935654) (lf 16040935654))) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 139649520484396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862215) (lf 1130517866820010022) (lf 7449862215) (lf 7449862215)) (lf 9408965512754617893054)) (node (node (lf 936828446616682632) (lf 13087014996) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 12885590080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794717) (lf 1153030366660919366) (lf 794717) (lf 794717)) (lf 3326247)) (node (node (lf 846763051944411276) (lf 774704903586414620) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 10403020812) (lf 1548349) (lf 1548349)) (node (lf 15906676901) (lf 7674737325460087685134) (lf 15906676901) (lf 15906676901)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 878296495940796446) (lf 2617319431) (lf 2617319431)) (node (lf 8560118009301034123400) (lf 864791195288076342) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 126457193447558) (lf 11141341222) (lf 126457193447558) (lf 126457193447558)) (node (lf 7852433461) (lf 135256305746036) (lf 7852433461) (lf 7852433461))) (node (node (lf 112711552966797) (lf 548910) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 589870) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 1130512369932877872) (lf 53331750395921) (lf 53331750395921)) (lf 3416479)) (node (node (lf 46732801187861) (lf 756691608480759824) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 13690994764) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 1153059508886437992) (lf 8523604055) (lf 8523604055)) (lf 3522869)) (node (node (lf 319523) (lf 7527136358968959959068) (lf 319523) (lf 319523)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (node (lf 16577798375) (lf 9076590800270807924758) (lf 16577798375) (lf 16577798375)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1144003926154002462) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723173) (lf 94563771727916) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 16846225512) (lf 13758980235) (lf 13758980235)) (node (lf 17249001717) (lf 9445840948013237714992) (lf 17249001717) (lf 17249001717))) (node (node (lf 87420906365063) (lf 878307492667850806) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538930286629) (lf 7527136372163099492404) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879316) (lf 1130531062167699512) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3293453)) (node (node (lf 10671546515) (lf 79171280027664) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 698136016694919176) (lf 12953526453) (lf 12953526453)) (node (lf 106994141370981130044981282) (lf 135249057988616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522881)) (node (node (lf 125906229469349) (lf 1144000075715575836) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292319) (lf 1130511268139532302) (lf 12819292319) (lf 12819292319)) (node (lf 15638257833) (lf 129753513033766) (lf 15638257833) (lf 15638257833)) (lf 3342711)))) (node (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 1035927981128999074) (lf 10603790366) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1153027620231151792) (lf 1130517865612050452) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307833233612) (lf 130854232637496) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9597722763) (lf 810742495423397932) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 94563771940908) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1062939682415673380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711438234930479164)) (node (node (lf 10035389090457605734408) (lf 13086933064) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 12214517814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827027) (lf 936857584546742342) (lf 1827027) (lf 1827027)) (lf 3490079)) (node (node (lf 221203) (lf 139647641436176) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 1130533257969762312) (lf 2056381) (lf 2056381)) (node (lf 7852630117) (lf 9002803818478277361676) (lf 7852630117) (lf 7852630117)) (lf 3375445))) (node (node (node (lf 10000343173) (lf 1143993478645571600) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 11544100908) (lf 128104984289445) (lf 128104984289445)) (node (lf 125358017388738) (lf 1130512368188047382) (lf 125358017388738) (lf 125358017388738)) (node (lf 1990771) (lf 140750776959046) (lf 1990771) (lf 1990771))) (node (node (lf 112709673787531) (lf 105564055535662) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416622097) (lf 918834384642424878) (lf 35737416622097) (lf 35737416622097)) (node (lf 12322848423588385046542) (lf 1130533259983028262) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 70927023611969)) (node (node (lf 936845489248239752) (lf 1597526) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101717107859607) (lf 12885688384) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820701) (lf 1071971070926241872) (lf 6241820701) (lf 6241820701)) (lf 3506477)) (node (node (lf 8117414155484147122316) (lf 918820090991198236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 532541) (lf 1130494775330652172) (lf 532541) (lf 532541)) (node (lf 1892455) (lf 127553281785876) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 2617434119) (lf 864780749256523806) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 105564391145536) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 12348489755) (lf 57729796874311) (lf 57729796874311)) (node (lf 134706416615604) (lf 9445525689442251440164) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7527046286980976582794) (lf 819754092724666420) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7717969971) (lf 5772050478) (lf 7717969971) (lf 7717969971)) (node (lf 14027423888) (lf 1130531061630828592) (lf 14027423888) (lf 14027423888)) (lf 3547567)) (node (node (lf 99516339626131) (lf 9371657637358869921808) (lf 99516339626131) (lf 99516339626131)) (node (lf 171528109367348) (lf 786516) (lf 171528109367348) (lf 171528109367348)) (node (lf 8523603999) (lf 1130537662727225452) (lf 8523603999) (lf 8523603999)) (lf 3211577)) (node (node (lf 1368227) (lf 9371810766343270563868) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 1130538755796418572) (lf 4362592303) (lf 4362592303)) (node (lf 16040911047) (lf 101166076067876) (lf 16040911047) (lf 16040911047)) (lf 3342697))) (node (node (node (lf 1188959098322862084) (lf 11275624494) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90673421238059478307651596) (lf 7084360466799689891884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 16846274670) (lf 42336231399437) (lf 42336231399437)) (node (lf 17249001705) (lf 8560226107782356140102) (lf 17249001705) (lf 17249001705))) (node (node (lf 86871083442314) (lf 100061195821110) (lf 86871083442314) (lf 86871083442314)) (node (lf 64324987297813) (lf 12080185396) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130537659237564472) (lf 65426780905495) (lf 65426780905495)) (lf 3490065)) (node (node (lf 12282159239) (lf 98965710602256) (lf 12282159239) (lf 12282159239)) (node (lf 1515701) (lf 10402988040) (lf 1515701) (lf 1515701)) (node (lf 1876131) (lf 7674737322161552801800) (lf 1876131) (lf 1876131)) (lf 3227973)) (node (node (lf 8412526040113757855906) (lf 92369580523550) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534705) (lf 1130517865209397262) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449976939) (lf 140748629475366) (lf 7449976939) (lf 7449976939)) (lf 3375485))))) (node (node (node (node (node (lf 548871) (lf 3506557) (lf 548871) (lf 548871)) (node (lf 30239724199943) (lf 86867056115742) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806492703664705568816) (lf 1130534357884059662) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9224444023324234301610) (lf 127555160834096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1188989885118226436) (lf 112161461657676) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 97318390243469) (lf 9371756731943835041836) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344237589254090412032012) (lf 16510050422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105589)) (node (node (lf 26939175854093) (lf 13087719478) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 139650057355316) (lf 101716973625493) (lf 101716973625493)) (node (lf 778333) (lf 1044942876092203076) (lf 778333) (lf 778333)) (lf 3211543)) (node (node (lf 12416376981) (lf 7527136352371890192400) (lf 12416376981) (lf 12416376981)) (node (lf 516157) (lf 792718755695558664) (lf 516157) (lf 516157)) (node (lf 1990891) (lf 96766418878476) (lf 1990891) (lf 1990891)) (lf 3293511))) (node (node (node (lf 872488965) (lf 819744752043212816) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 9371864810638310735902) (lf 101716168335525) (lf 101716168335525)) (node (lf 614467) (lf 1130538756333289492) (lf 614467) (lf 614467)) (node (lf 130307430383788) (lf 114362363281476) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 24740957888523) (lf 918828892922937388) (lf 24740957888523) (lf 24740957888523)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436432399) (lf 1130500274633703462) (lf 5436432399) (lf 5436432399)) (lf 14093889002893308969054)) (node (node (lf 114908697059465) (lf 112156629106755) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508519) (lf 105559559307328) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 1130533262130511942) (lf 1728667) (lf 1728667)) (lf 3260709)) (node (node (lf 1269899) (lf 9371657643955939688476) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 1130538755527983112) (lf 1466539) (lf 1466539)) (node (lf 6778560549) (lf 108861181181966) (lf 6778560549) (lf 6778560549)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 107212853379100) (lf 13221601413) (lf 13221601413)) (node (lf 128105521225897) (lf 112161460944942) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 140751448047696) (lf 16443662547) (lf 16443662547))) (node (node (lf 112709673787525) (lf 112155286855726) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751766673) (lf 1144014369366392878) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436448841) (lf 1107976778201088038) (lf 5436448841) (lf 5436448841)) (lf 3187075)) (node (node (lf 12013707411) (lf 139648916504672) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 13690830920) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832730268) (lf 1130538760359821392) (lf 14832730268) (lf 14832730268)) (lf 3522863)) (node (node (lf 86441664369572064459407374) (lf 1144000075715166236) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499757) (lf 1130511268005314572) (lf 499757) (lf 499757)) (node (lf 7986864231) (lf 107762206408726) (lf 7986864231) (lf 7986864231)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 89620801552414) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 1376342) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259970569) (lf 16845930564) (lf 57729259970569) (lf 57729259970569)) (node (lf 13798700558169410289718) (lf 9002839867066505691184) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080514063) (lf 98961684193332) (lf 2080514063) (lf 2080514063)) (node (lf 12282388627) (lf 139646433148974) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 1107982275759226928) (lf 5839151123) (lf 5839151123)) (lf 3293449)) (node (node (lf 810733704834072708) (lf 6641602564839673528336) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719529) (lf 17046683744) (lf 106115288719529) (lf 106115288719529)) (node (lf 12987084341976450695248) (lf 6124994647185017716744) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3506491)) (node (node (lf 10773348923200854310916) (lf 112160655638556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 16845488142) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266164902) (lf 135250937036836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309933)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 10847144907794593103878) (lf 1144001175226794014) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557171377) (lf 747682760227078164) (lf 106115557171377) (lf 106115557171377)) (node (lf 59930564993069) (lf 135251742343216) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 92918464454789) (lf 1376419) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739076749) (lf 100067101294636) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 747687708499165220) (lf 114912724033677) (lf 114912724033677)) (lf 2105577)) (node (node (lf 26939175837705) (lf 105564055797824) (lf 26939175837705) (lf 26939175837705)) (node (lf 6936804533563976614036) (lf 12214403126) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 680011) (lf 1071964473856475204) (lf 680011) (lf 680011)) (lf 3473693)) (node (node (lf 12416360585) (lf 1143993478645612560) (lf 12416360585) (lf 12416360585)) (node (lf 516123) (lf 1130511267736879112) (lf 516123) (lf 516123)) (node (lf 1990819) (lf 114358605185036) (lf 1990819) (lf 1990819)) (lf 3440973))) (node (node (node (lf 1409392645) (lf 918813493921603600) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 10603986974) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 792718756635082774) (lf 1663171) (lf 1663171)) (node (lf 69826438291503) (lf 140750642741316) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217707533) (lf 94564442988588) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 1144008871808499756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7449698375) (lf 891803996086911014) (lf 7449698375) (lf 7449698375)) (lf 9445881521099734106302)) (node (node (lf 114910844559501) (lf 10939449428) (lf 114910844559501) (lf 114910844559501)) (node (lf 34638307581975) (lf 9371864829330008408128) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 1130537660177088582) (lf 1810525) (lf 1810525)) (lf 3211559)) (node (node (lf 85837127663780156267462668) (lf 6641602571436743295004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 698139315498287116) (lf 2056363) (lf 2056363)) (node (lf 15638241445) (lf 134149948997646) (lf 15638241445) (lf 15638241445)) (lf 3490135))) (node (node (node (lf 1105927) (lf 1144021518205829148) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 98967321477172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13356253318) (lf 1130538756467507222) (lf 13356253318) (lf 13356253318)) (node (lf 2007157) (lf 135255768875116) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 6442999854) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318323159184) (lf 12885426222) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436416017) (lf 882802294390292528) (lf 5436416017) (lf 5436416017)) (lf 3285391)) (node (node (lf 1220629) (lf 17047249022) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 13690896460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 1099005862830047336) (lf 8523620447) (lf 8523620447)) (lf 3195187)) (node (node (lf 999903581552459918) (lf 7527091322972686172188) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559197) (lf 1130531059214909452) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 6494001593950499291158) (lf 7986798631) (lf 7986798631)) (lf 3260771))) (node (node (node (lf 13355835527) (lf 10940039198) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 819749693805674540) (lf 26941055082509) (lf 26941055082509)) (node (lf 7181279307) (lf 13959913552) (lf 7181279307) (lf 7181279307)) (node (lf 16577781943) (lf 8707800048277673082928) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154370575) (lf 107214464090164) (lf 3154370575) (lf 3154370575)) (node (lf 31339638579221) (lf 819754094670823476) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1130512370469748792) (lf 64327135043605) (lf 64327135043605)) (lf 3178765)) (node (node (lf 47832446984211) (lf 864770297587679248) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639145) (lf 137999849668635) (lf 12416639145) (lf 12416639145)) (node (lf 827459) (lf 107761266884616) (lf 827459) (lf 827459)) (lf 3408193)) (node (node (lf 95119098552453) (lf 10469687324) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575607) (lf 792718756098211854) (lf 12953575607) (lf 12953575607)) (node (lf 1621353597059760200) (lf 107763280150566) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539315)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 7527091324072197799966) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305118384) (lf 1130511268542185492) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429720636300764741676) (lf 114361557975096) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 107213926809644) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 9371810775139363586092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 891802896575283236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056435)) (node (node (lf 10035244958226898321416) (lf 1144019869408149568) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857884217955877012) (lf 100061330178102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810635) (lf 1107993270875504708) (lf 1810635) (lf 1810635)) (lf 3408159)) (node (node (lf 1269787) (lf 9664364560) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 1130517864806744072) (lf 1548467) (lf 1548467)) (node (lf 7852597349) (lf 135249326424076) (lf 7852597349) (lf 7852597349)) (lf 3408207))) (node (node (node (lf 4630683653) (lf 107212048171024) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 94569274867756) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681079912863791333380) (lf 882790749182656534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17047609578) (lf 130855172161606) (lf 17047609578) (lf 17047609578))) (node (node (lf 81000834017446539126980612) (lf 1144008871808360492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 98962489376814) (lf 1450033) (lf 1450033)) (node (lf 6375923727) (lf 1044926383417786406) (lf 6375923727) (lf 6375923727)) (lf 2105473)) (node (node (lf 7674638247921714299016) (lf 139646433132611) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855638) (lf 1144019866924777536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1153059506604736582) (lf 6510321693) (lf 6510321693)) (lf 3375405)) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 16845471756) (lf 4362575925) (lf 4362575925)) (node (lf 16443547845) (lf 91269397528596) (lf 16443547845) (lf 16443547845)) (lf 3473755))) (node (node (node (lf 4764803079) (lf 89620801241118) (lf 4764803079) (lf 4764803079)) (node (lf 8560118009301034107016) (lf 100066833006646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535120453701) (lf 16845684774) (lf 44535120453701) (lf 44535120453701)) (node (lf 13724904574675183108148) (lf 140753863966836) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6346382602072256233604) (lf 1597486) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691421747) (lf 112155823800366) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 936845489918836784) (lf 53331750363153) (lf 53331750363153)) (lf 3449251)) (node (node (lf 10182981059645083369476) (lf 711647909048991760) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953558581) (lf 139651667968076) (lf 35737953558581) (lf 35737953558581)) (node (lf 6376054815) (lf 1071986464089030764) (lf 6376054815) (lf 6376054815)) (lf 3424567)) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 864795044384964764) (lf 1098963530625744908) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15638257863) (lf 9445525681745670045718) (lf 15638257863) (lf 15638257863)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 1144001175226966046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 94564442816556) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053954476615417994) (lf 15838961772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577896681) (lf 7674737355146901635140) (lf 16577896681) (lf 16577896681))) (node (node (lf 711647915559436422) (lf 107214598111286) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (node (lf 47834326425623) (lf 1130533261190987832) (lf 47834326425623) (lf 47834326425623)) (lf 3162383)) (node (node (lf 12282159251) (lf 9664053264) (lf 12282159251) (lf 12282159251)) (node (lf 12953526453) (lf 1130481580922486792) (lf 12953526453) (lf 12953526453)) (node (lf 1892581) (lf 140746616209416) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 99517413499013) (lf 139648446742556) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 891797947900542990) (lf 17114325175) (lf 17114325175)) (node (lf 15638241449) (lf 130853024677926) (lf 15638241449) (lf 15638241449)) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 774698305241579536) (lf 1335435) (lf 1335435)) (node (lf 1035920284480454790) (lf 918821191039942686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1153027620231119024) (lf 1044920335634071572) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307833233580) (lf 134152767569976) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11476787339) (lf 878300894926897196) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 94564443029548) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 1071946881670430756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1711438234930348092)) (node (node (lf 79724190736521) (lf 1597512) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772796951) (lf 1144014369366655030) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827019) (lf 1130517868967493702) (lf 1827019) (lf 1827019)) (lf 3522847)) (node (node (lf 221195) (lf 711654506118758428) (lf 221195) (lf 221195)) (node (lf 1564851) (lf 1071941932593037320) (lf 1564851) (lf 1564851)) (node (lf 7315693637) (lf 90169483231246) (lf 7315693637) (lf 7315693637)) (lf 3391829))) (node (node (node (lf 11074084997) (lf 734173611149213724) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 98967321215022) (lf 101716168319113) (lf 101716168319113)) (node (lf 112163408068740) (lf 936833944711200790) (lf 112163408068740) (lf 112163408068740)) (node (lf 7986913395) (lf 127557308317776) (lf 7986913395) (lf 7986913395))) (node (node (lf 95118293049483) (lf 107215269134382) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605713) (lf 100061195714606) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879407054862) (lf 1071947981182058534) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 8657838145)) (node (node (lf 1543675923) (lf 786467) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1144019866924875840) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 1130534362313244752) (lf 761933) (lf 761933)) (lf 3359023)) (node (node (lf 1302559) (lf 85767544487964) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 792718755963994124) (lf 4094074925) (lf 4094074925)) (node (lf 7449944167) (lf 134150351650836) (lf 7449944167) (lf 7449944167)) (lf 3375457))) (node (node (node (lf 4764917767) (lf 864777994370547742) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 105564391342144) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 12349300792) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023543) (lf 6789194543922755797030) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 864790095440904244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 92487031301390908245950482) (lf 6443139118) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1712272) (lf 1062946279485440048) (lf 1712272) (lf 1712272)) (lf 3383707)) (node (node (lf 10537312389) (lf 92368640786448) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 139646433230932) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587295) (lf 1099009161364930670) (lf 17114587295) (lf 17114587295)) (lf 3277113)) (node (node (lf 1400995) (lf 85768350007324) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 698139315632504846) (lf 4362592287) (lf 4362592287)) (node (lf 16040911015) (lf 108862657576996) (lf 16040911015) (lf 16040911015)) (lf 3506539))) (node (node (node (lf 9740205138888510980100) (lf 13087604782) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238057828838834188) (lf 7527082324569524437036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 16375513115) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105591) (lf 9002947965552190685254) (lf 2105591) (lf 2105591))) (node (node (lf 86871083442310) (lf 107214598225974) (lf 86871083442310) (lf 86871083442310)) (node (lf 93091568025198314593337364) (lf 112162266251316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672326) (lf 1130538758749208632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522833)) (node (node (lf 100615985488019) (lf 9371756716550672252944) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526441) (lf 16845438984) (lf 12953526441) (lf 12953526441)) (node (lf 1925351) (lf 8560226073697495678984) (lf 1925351) (lf 1925351)) (lf 3260741)) (node (node (lf 8412490009117514285188) (lf 11275583518) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 1044920335231418382) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13355938164705535279146) (lf 101166881374256) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p27387 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fce38587168ef71fcc3bd4f918096110a7c7c1d50ba208427a0c1d5064a3d040424f8d8542083a7c5c7d50bd911461fc855f03990a2e19282fb0eb61142141c28b05060eca7c4c7bd0e653e1e146849501b53e162ca85ee9d9f176c76786729f070a8c1074f8180ea3bca7bfc6450b6e16427bec5b71e613aa62158ea89ef70cc422845cd8b9a13f42254f799ece015c3ed8f7781061b9e3de86e69eeb17841a8c06908a50d3e1a7839f06a13dce01d811f1eb13c960e98f2488a307542e2805d04211136216844c863301bc228431586320e5c18a4f718336153c1f686a91d32070a7b7c5190a260fdc3584f138cda3c4a7b6c1db008a07ea313c3df0aa23c52311c6270af2188a7b5c53f015e3c6c30a827d1ed3201439dc7eb0e753d9e2e185ee9ecb096c1594f638b76080a7b0c58f00453d7e34a86369d473a8c15947dd8ed61f727aec4cb16a9079e0e9803104ee079a7adc09d01f53d6604e80da8447178c1114f5781f6097404e82989eab0b0c7a9c381083d3d4640b876987261ddc3b447578fee1d5a0ddc1a103753d3e0d381a101b13d3604e80f89e97077c12e80229e930c9c1084f47884a018422547f18fd21fc27a2c39b075a0a427a1c1dd0bbe16427a0c2111e7f18e43704f3d81021c8e39187f38ff61b8a3a6c7f30e993cee2f6820f1e7318e43ea47498ff21d2279bc46908ba2e4a79ac4f11e67200c3d0c7f70f413cc62158041088519262c886970c9214b23ffc1d31db607aa200c3dd08011b563ff86d51e5f1f042b24f2d8776100a21bc423086d1e163fc87848007000c05b4f2b83a6079a323c6970c8d3ca6211859908c610da793c6f30e49191e323852c9e4b0bdc2cd803503d11d6e1ac872d0ff21d6a791c46d0a66121a070c55f07f21aca06ec0dd001e0382755c3f51d553c5678a85649e43066c1f480ef03893c7e1f986950cd21b043584f1d87ba38da78dc3c70c2a1a8278cc3bd0a6a152c78bc5671e2b1014786c7c50f8e1dca0e6c1a30399380e1f986b29b4f140c3ecc6d70e31108659e86bb16cd107e2108395083d1b2e025843e8d93002c36586c881ff01cc07f451d8d2a19a4358851d0c991b3e2b384938d56115640587be81ff10b42f0845480f716bc11585f8800b014c02a805700a2040c03d810f09263c346d38dc91c0637c402781dd0d9e16f400280ff04351d7e2cd81e681ff05ec07f4005809e3c447198005000208941168ddf0ebe3852367c04f1e2238cc0ee800500021f6410f82231c2a08941a38ddf1c76166c2e086ce8fb3077478a475f8b361b3e2f787d70fb21b2c36787230ebe079c1ad826307f60b4278ac22d067a0882789c3f70d5d3c460ee85d90462087a787c5bf0be13bf6170834a9c6f0ef42024e359dc21d7235ac6950d691cae3f4875e89273c3418d810f022201ec02a8057009e00140008e311c0637c40ee8223043615dc2bf85bd0bbe17641128e371c66377c2cd872b0bde3bf43eb86cb0e46079c1318277092638d2786c04f089d3c2e21581db009a008a249c48d0c4111162d9849308893c2678285ee9e0f301c602852c9e0b3b843eb4f038b76013422047818f7a1e02770c7fb0e453b662eb8ef68e5716fc2cc800500023b642f780af0fba079c369c6d30e55028e0d380a28e2b3b8438a444f885a113a780ced517dd1b7638f85670dba1f2277ccef90e293a9625e86d90e351e6675287989dff1a5411185df0bc61ad277ece251de237ba77dc1dd04453be640687be9def10b422a4ee59dca159a77ac37f079a0b0c20b4ef3885a179422a4edf83423b7a778c1dd0bca088a777c3cf08393bb61e6841a9dd71df4379c7f30de53b662df8ed89dbb068476e4795901a1e523bfc1570efe1c0e3f487028fcb1fcc3f247558dba1d52774c7fb0ef51e9e40687a69dcf1c2c3e046d98db21e6239cc8010e711b7e36f879509813b9674f87c09dc71e9c770c80d0ff91ebe3e387ae8daf1b5c3d54edf8a8a3b761e781ba9db71e043de87289d13151474446af8d2a1aba76cc0070002166421b8ed78bde1dec3fd87d69dab068c0d380f89da7180430f4ed18ea61fdc4014ecf8b0e18ca766c6f9100d3b2e40587fc9d930f3420b4ec786fe105a762c3751d253b0e0ef81e107650cde1ed83369d833ad42014ebf8db21bec08c4ebd8ede1c2e400870a8dfb3ad420046db8db61bf275dc1ed07a20a42416c42f086214b2415c82d1056008a75cc4e10a053ade0cc854303553ad674f876e9d670f4c758c1610371256607789589d5f0a5c0f682d2866f0b5c19b4ead8a861a7a755c1a302f60732754c5b708853a9e39086398ff21cb231bc6370afe18e207ec0fd002a03fa3e5c81708021dd636e87748e8f1b743a346c78d8e1f2c2ba4ea39d461aaa752c7eb10253a8e40987438fd61d0a39fc80d0e7d05160a28022839f068c0e74ea183e6094a74fc8010ffd3a763b68e9b901a1c5274cc8150e3b1f1c38e480b901a202a74bc0a5052d3a561b98e938796105a748c3d105253a3e2ba87d50ff21f2a746c4051d17202c406876c9d13068406a83d503753a1e1ee83bb03320ae420280ab0ee606b437cc6db0e2110260cc80ab035a046438588010df1101e2a68566837306840dc438788120e1c2034e85833214dc1dd81aa8ad7066c2a883df038515a62b585070ad1181e30383ad0a59) (q (ReplayFast.packedGroup 6 0x172c3de505185f2414282ac5a7086d414e2eb8318a08f172c0138105208d41462d281e89f37169c7cd504f85c20d32826c1e91c6b38d41ac504b8b96083a52bc34f064a295a824c5cb00aa042c823c2ab01023cfc1075045825203ea821c5d70bf11fbe18287ef0aee08040ff830105020ecc19d821a860b0a1418281faa083179410f503f85020eca81ec45d0bd93b5e76b8436a077018c08f8f5aa07300c41378f2aa06f00dc17b81e8a06b01741928fc6a06713d4818c7a10ec940be2bb8ef6a05b0a84522502b8486019c81150298b5e07fa813c7830da607a2812cf090ebd408e2ec821ea04316ec100501f8b7607fa80ecf252037166c78450199dc21f5c2f55017808202527f5c3251fd540560b083d3202715140dc4f398b3617ba250c5c51e71126e24d8517094140462ef8efaa01f0fd41a6500d8fae3ba42658f28a01704fc0b9500986d2105a803c565200b1d3c3e0500385c20c3a800c57f0c3911ee23d87509fff0fc420e4ffd8ba63e4a775c59f013200cc13980b71dd610da7fdc5451fc13fe623f8f289fef0e640dd4fa180ba3e8279ccf391efd17ce2f98f7e9feb0fe47f9c55f039d3fc63ea8f669fdf18043dd4fed8fb617c22f9c6390be53fae2cc82109fd3165c2f74f1980663c627f3c5a308713f962cc87e89fc701042d684409fc30f3c0dc4fdf87e207227eec98502e226627edc545036d3f661b8834e8be71f542f8c5f30ada17c27eac069089d3f362af81d09f8711d40514c99992e32642964f9b890210da7c4c5a90bf13ce679c8f6a9eff016c7e14f798b8a083a7b5c5990bd93cee3ea85ea9e473e247c74f1989023ca277fc5b3088136ce05c8022905b120401985991dae3ca2406c4ab095236ca400c5df043d1fee2cc8f668e0716542f5400b8e06002a3fcc685083d1fde07586c88feb14dc2b2414b905a052a3f7c22d043d1fb62308f788fd71afc78c4409878a10223f4c5c51e751f7e2e28fcc8fa701547d847d1878e3daa3e7c1dd1dfd181e34c86068f8f10ac7ea429b80da0a6a3e2c0511f85173e19385ce8f7b01547c647bb88563dfa3dbc0611f35173621285cc8f6b01843fa475f83a61d7a3bbc4c91e4506ae0cc81aa8383066c0e041c5833607120f5c1d303d507960e981e483d3074c0f441ad833206b20d7c199035d10ee211843a866f0d5c19b41c78336071a0e1c19b0385084e0ea821284170754105444b884a112a107c1d5041d08360ea820c82871ddc0a1471f8eee1c7a389c7770e251bfe3bb86fe8f271f1c3e2476b8f8e1e4a374c76b0dd11b463de86d08f0f1ef43c346f58f7a1bd2366c7eb0d991e463f587908df71fac37d47b38fee1eca3a9c7f70ea51d3e400874e8ddb2004376478d90021e323a8c80d0ea1026e406809a8dd71fa437542df8ff60b7a378c7fb0de11b163fc86c48c871fbc32147b38fda190a2ffc7df0bfd15d63e985748f631f442ba47678f9e15d2288c7bb0a211d963da85108ec71edc28847518f6214423a7c7b30a210e4e3b383928e031d941c946ed8ec60e4a16fc74f05bd1bae3a882de82871c040a1409b8dd6026a366c6ed0135002e366800a8d8b1b1400546d18da2002a7c7c0611f1d0c6621683189ec7076c7b141e78b42079a790c55b1e411b2e21586ca9c071a547014fd780e6113a222c42b08891ace0398ef680f7176403d414d834a0532326c6970c9909860ef82608d631a5435844e98d2a1aca10ec1dd043911de2178476836b06840da41b7834206da0dec1a10379080e0ed82028403076c10041fd83b607f20ffc1db03fd086e0ee821a887f10ac21f42e983c20ba2218c43109d107ee0ed81fa8397068c0e541d1834607420e4c1a303913ab61e48eac888310ac220443d885610f2788c06d1e21038634a80e09de301d47784f0388563c0a7eac48f08813f460ba8022853708bc0928094842317140ea8fcb04210a5614a839905351ee628883931fa21ee27e9c5dd1ded3dd62168f749f3316cc7cc47118e220e4c7e8c7c70ecd3f3e3e085628e6b1dac39a433986720eca79dc1d505463cea1aec3fb06b91b3e2a786ce9f9b021c7e5cf390bdd087e0ee821e9f931f043cfc8010f3d191e0398ef28297191c296814b09d110e621184389f8f07541084fa183aa17147d04fc58bb63e4a1a3c1050101088e03881dd068e088a7c1c1d51f051eae28887ab0fee1ed27e1c5c51f193f062cc85bf0bd93efe08780809f7b165c7b347dd8dd21f742f64fbb8fba1ba27dccf3f00f9199e0398ed886a3175c21683508b9f01542e7866686b70ff41ad4fb78ba617e27dac2490bf11f8e3fd87e29f6716b479846578b4613bc32b4fb1864e1d6c04346f78ff21bda7d7c2730b3e12147cf4fad8e5a0b027d5c01d02013ea62d68f908ec320343b083929f1b07547c64fa78b5202127d2c5870c69293e2778a4e8feb0c947c74667810e18fc33387f50e693e8e1e68290888710ac22147498af218d2396c7490e591c163fc87049f430c941084f9988563e62043c1d5010d3e7e2fe86169f3b160c2c280229f37109419885cd1f1e3e267c487869f33011c24a844088a710b42ea84528feb1dac3fa47cd8ff61f342ba422183ba08827cbc09d024203ea7a4c1d500aa021e2e78f48810b18043104001810a00040434f95884600b421c4f938c0218d27c8c42b1f21) (ReplayFast.packedGroup 6 0x69c610827104e62ee40ed80230b12160c31a5157834e068c08051559e7e020269dc1ff03b615ec0114c2187360eb414b81a5034e22c445a802291570f7c20148a7834a069c45388ab0045300e601848308fe2f12601cbcb090a341242ac1a3115621540778bf3090a2eb23cbc1271da911f60d281a717a211f401181db193a09bc3cb48978d0a1ac23cbc39b075a0a5c458447d87360eb414b915519762f4431481a7034610ac2168d0b1a4a00cc2e8806108fa327413785a71e561e5c390447d997610b469280610ba210ac68580330af6069c0d181ff040611f46a482431736043c22d80810dc21e5e31c8f8d0202300a23eccbb085a349403085d10856342c0198197034211642cc8c211a761e043c38439086e3c64225853908fa13842a9874f0f2e12fc1508845016a225a69dc5d1034e068c39987db1efe40f46018d3b1ab7049c07b4c218856342c2168d2508b217a465d806100662e6c12a810f060e0c240408c211ab61b8c7748fe6a2ab06940d381dd004610ac216857b22ae2f446858d250066455464e81ff045208ac5cd8d49021e119c8acc0570b8641f28aac26f10f745646a4842b1a16169c1378033085a349443d82371736116c8aa5159885a34942158d0b08b222928abd15304e222d28aac0572135454e2bd842d0856454c13988b4a2a72f145e48bb90b3e07fc114822b16e21fb45e65151834a069c44b88930045453e1388bb8a29b069c0d28f0b178a009401f8b7108ce17b43ed86e72297069c0d18001065e040c07c8baca293179403a821ea28f02d40d651238a9e066429b874e9d1f0c3489146138c26183c747513d84b603a489e4b3b8a96153c59d51458a6e44aa8a1c3f502f607228a0c4bd227f1b643d6513d85760fac3188ea2a2770fd40c081c8a27314dc89591379dce159289ac4d10a9a44ce29b912b1dce159a898c6ff0f9144be0e2912d9df21592895c3c5015606b273cc4df093535fe73c8d7f08b639f2894c0a501c604e2893c04b21b53a3e74785eca24b058418a512187720ae489051238b72080a883c3d3220d3c6e2998ee51e35448612d827ca23f13843a8511d8a72417288dc8110d51446631882b2a22f032c0db51158bc60872889c0a50369444612d82bb0fa1443e32a82fea1f30e0c87c510d879e1adc86746ad8aba0fb433286aca1db0f2c87f4803a1da200a885c3ed0aba1aaa884c0a504f1441e0b081b4a20b16d40ff474785661d1c25f50c7829e431a881c3ef082d3d467a886a8a203192c0a346ad82e21ab474c81c6a1f743ec15950ff86ee106a0fec5b503f943f633686b0a1f71c743a250f9879e106a87bc0cb1dbd43d630a853f0d4543ce29f8f1aa1e3195476850ef88da1222876c7a109e91ec636887b0a1d70f8435450e9902a1e4c873c4c90ac143961e186550d3d438e1b384168177031405d50e183da0c3a05dc0bb0045437e1708312a1bb147c24e447588ea127424c90db8b66110a86cceb50d413b461e18ed10d3d435e2ef821ca1ab1c4c3d250d38706105a85ec55b217943461f986c1079a433e1c1841aa19b0f242a186090d41432e0b08312a19307b418850c78c9e0c4a862c0c90369430e23684bea1830e0c20f50bf8f26158285ec0ef038d40261f79008a1773da413d50ab8cca0b5c85550b98ab211b485950b78c120a5a85ac6310d553a962ad817108923a940e34ed19da20bfa859c6ab0f3212fa858c3a7052542be3b58814a15b1e8427850ab9ea21ab2854c6650d51429e178827ea14b05540d7479b86fe0b2420f47478e8e1e6a3d7c7af1029428e3b58806a14320143c88488a13f03240dd4e938522097c30e4e3587de0d7c7494dd186d6107a6bcc1690cbe0d326b4c3ef06d2106a6b3cdd11ad2018402f8d669ad337446bc805d1ad13746029805500ae3742380c5a720711b362d685f888e7414417c8e34865f0144084807c84db40dc391800084cb074c21286e30dc23b8431c87851e563e3c225826d04ca0cbc195816f0e021b2423986cc828b01ac0a2509d8ba2083a84dd039021e3cf20a3c14705d1426603690109f5701ac7d58182a12f166c01586e30dc23b8431c875f03d23de41df825b21254256015810f1e7a41e2002c083000a0002849c5c500aa3de47e382d707c6424615987430e013ce62e28f38a11f020437387db1ecd29761fe841f14b942360378fd2a117174c2d785f89fcf13bc7f347ed805a1fb23b1cee900aa075401685990d9210e421b84730a7212fc36c8762a01701b440047378b8a17ba153c59b0056171402886e30dc23b8431c875f03d21f147bc8fc705ae0efc15382a90ec21cdc13e4fa58b023e923fbc04503fd1c1637087050c721b8c0ea9035064a04fc2b8820b0fee402a844c40d0765421e17b81e4a0db16ec83650858b4a0bf403e872303d1416e024905aa1071ea427f5081808e10fa83fc02d20fb020437387db1ed541ee2cd8f66a0f3166c81c507781023fb63738feca0eb170c230802b20e7166c83442618c0a0982838c02d010541be2cd85bf1e1240e23eec7dd068f009c0288346a0db0134221506b804e16fc08890698fba0202833c59920bd41962dd87c6a0c716b43e3506180963aa23e3c0470f8d417e21c84370a72138482ec4890f221d8a811c22b20453e0e2e58f82a0b709042d783070401416603a8ed8a0af))) (q (q (ReplayFast.packedGroup 6 0x459e5be916722c731645be916318a141be2f4852b0a46146c2938c99212a41bc02a805100a634a46578bf71876402c808833d04ad45a66809075192945668af81a5034e3c2c8ac8d011a0a12ac8ab8bf2a2b3009c8b491591a3945a60138f190f061ba40025167834a069c78591671a1e3c3c0138b78a2cf009c5bc8f6b22cb16f477b5163804e41e439486e70009458683f842d034a069c0ed85b51e16008c5e2802500922ebc8a586e30dce3ba43ed8fe71f823dac5eb8bd30b8217143008bdb177619147a1507f834a069c5e491530b86015c785907f1789457e08a810f1795456e0878bb4a2a72ee45e4907580ae41d28a8c0271ed61f6c373914f8102015c634514d9daa316484789711de6229a847c109021e2eb27cecb91173e12a45ca4f6180c21fa2775c6b10c65358624680849ab7356c2ef85db198d356e6b085e3197d355e02b844a9a9318047a14d358b32166c667804d192134962e085ee9a1706940d3858d1ec1337e2d98cbb891a110264ec4990c41236e17c832711b5225e0d281a71f39193633488970c9930965f784b919c1308625c8bee8ce319c46694a6d99a612a466b467199ae12ac5f741d398b2074c63b463d80a601f223ec099020e02da0e9c39b075a0a5c23e81d30ce22df431e804118ca146c2958041093e09cc5364c1f98d211646394c0394722e6e0478969022631ba31ec02516e2010401f803d178a337c5dc8b9b179a1a245d78bb9178a0e6c1d48bd7062e18f25cdc59f0ebe3b843eb8fd317921d2e22c8f668ce32ed40e9847d004a043c3388b9b0e961f748ab8bfe8fbb015c2ca8461211d1d2e02b810f004a1f743a58d07009a326c0f38bd18e521b9c03e474b821e116c3a547dd8b2a11842e187dc973700947e98d2117361b8c8ab832f17ed2e6e2ca852b034a148c28d8527034e3ba477081e719323c2c6808a81890a119c21b4a6d890a2a9a464cfed068d2146234908d1a4119c6338847d1db2168481c87290dce043c012885100ae01f2428c39b04e60eb414b83a30d1e1a4c69a841919da0ff454a467184e611f41cd83ad052e06940d3867110a22324785804903e60904344851b0a56127c0d08a6d14fe26cc551865502aa3092536c48519d2344c60a82fb1509232603c88558d260932428c27307360eb414b8a3c8ce309cc1cd83ad052e28f41159157021e09cc03c847d004a2fa4338809910aa1b8c3788851016d2156012832e90a301e423c813309b51d2e2428eea8ce30e6c1d682970a56146c24e81371bc2120c4b4463d89de0bf4540462f9dc21d2a0e9c85103a63142303c551225d074e0e9885118f6337c0f387250e9a21ec0d381a302022f922e3d1570265074e42a839b075a0a5c23e885118f6337c28d85230a56149c303802517722dc42d08f2b0e4218e446481d31776114e02a8f8283a717f45dc85a1004a3cac77087d70e42074c008801307360ea45cd8bcd0bb208d477d8bc10c5e2f1421184530d8e18f42c885ab17ae0c4417c8a8488a7171c2e48bdb08a62f22317cbc11772074c008801307360ea402585ad175e0c3c2c882f70c7a227453686c70b8e18bc5ed8671150d2e6e2df85ed08c23bcc5e448c987360eb414b81a70346453c51a4855976a146c295847d0082127c1cd83ad052e214463d85fd19be069c0d188550b42079c39287e50e9a3ebc30b8c0310f6356c5f9487b854a041c16048558082069c0d18c95090a29c451c82a5011e03dc5f4485198f6146c29581a7034a3c2c24f847d007e00941cd83ad052e215443d8bc516e2167c4288bbb043e16f42ec914d179921ee1398a3c90ab012401f81a7034a3c2c01281f310aa09cc43d8b8d021e232465582a30b960154160872d041d23260d381a51e1608ac68385bf11923e145bccfbb000923262308ef31a0121ee13981a1090a167c7d78a71136629fc3f382a30f0210dc21d8155181e2de41158467183d215601f81a7034a3c2c0128bc516e2167c4288bbb04562f342df914c90a3069c0d182a30b96015410787330dce04041978bac88fb0e6c1d68297034a069c23e885103b6078c7858d3b22be008c610885504e6454c5e98bbb0546235a42ac42d0a3614ac24f81a117a2355c6858d2510aa32ec15188c9016a211242ac5c9006608a41158b9b1a92043c22d805720f9214623e839b075a0a5c428915b19be06940d3915122c221546ab8c9d054632ec0ee887b004521568a881a7034604040d281a7114e0774011842b10a945868a881a703462f4c8a7c2a502022eb266fccdf229e2f428adc85108fa0e6c1d682970a56069428d81a7093e10ac01181dd22ae229c8a88cdf22b62f4266fc26f04e63272453c8a7054a0a8465f48a78a56148c28d852717d60a8c783485188fa0e6c1d682970a56069428d81a70346337c5df8ce11922229c13b849f0856008c0ee8ca522a20aac0808bee88fb0e6c1d682970a56069428d81a7034611f466f8bbf22be324413b88a7093e10ac01181dd0b0a21446528ef703ce334c39085d100c218e4107810101de2fba453cc9104ee06940d388a7090a333c21580230afa11028afcbbf19be0e6c1d682970a56069428d81a703b63c2c69d8023093e333c216848519a6246c22c845b19b6090c5c3515d99560a845f9515b97762eb45dc82a104e2454269dc1a5034e34ea23ec47d034a) (ReplayFast.packedGroup 6 0x28da5dcc46322b228f25bac1d3101a14ac28d815103ba327424c81671532402c62c8bb5075a06941cd81a71a0e12045ba842d004600fc1488c9b04de300a5bacbff0956348254cc6010b5218720b3c151101a077464e8c59034a068461f8b75046608a469d8a9917722f345e98bc5178200e42cd84631f821f5c77081e91e4a0bac5d7803d02cd2a6662c8151101a077464e8c3f16ea08a469d8ef31532457c4604a998a5631640a8880d0a36077464e8499187e2dd41cd83ad04520a4469d8ef3153134ee5e58d051a7a34e46f087010b7e166480c4b7598de054440681dd034a069c5ba803f004610b48ad4b7598b205444068c3f1a76077464e83ad07360a44820852b0a36126454ccb751486120454c845708c63482521ca431a0145962bd85890c4134ee1318d3b22ca457269dc03f1a75459e5e6826f193545968b28ef3118145962238b7522bf09bc2548c9ea2bb2f2c1378de0a2b345645e2515b98de31a4645c4a918f530fe40685d902a208dc7c481d29237322c1fe8c5e901b455c40648c18a56148c28d8527179209bc64c480d901a246c637815118b2074c61f88c1114e3ff45e8803104de3ee483c87250e521bcc3c0915b1e3245728adc5b30082110423c847d17ee01045234fb997fe0a8465b4bd1991e0a845f448c198b230fc1d6880d0736246c14888c10b0a224c1378ef7192d23066378c59187e044c4068151034a069c5e888c1004532760d281a7085601040114c3f901a31bc0a88c5917922eec5d6810d05422304523c8971ded2306295851b008212644608973098e25c2460c08f148a131c523480d98de455c61f83ad22ae14ac64e839b12360a44637815118b2146c40688c109323ee4240915b04de2a62460c80d034a069c02088970046162c4608635114d456e2558be8901b06940d384571f72010444b80230b1618d4453889304de203264ec39b075a246c14881d30a56146c215857b0b1232728acc26f19293ee62558bf2987f12ac5d6491b98de069c0d28f0b0a56146c24c81db02a200fc0118bd1176a069c0d281db007e008c7858c650902115c48d4bd1885a31a25cfc2910c412e465e8908696eb2dd45e44b838b523b4a5bac4a917a52dc66878bf3201632aa521c4a91a1d28fe0408f3f1f05208e02a8fb91f05171e69e84651a1d05460a88c7316e231640e983ad073616a42e3829110462e7c51f8a43172212e48ab8b74947f2e7c2ec8b8305461a4c3478c3e90470e6c1d685c705222dc462c9157147e208c03d88a71489423e65f8caf19d312e45f54a4383b606940d3842d004607bc2fc4a3f96e231648ab839b075a171c14881d300f6229c1d181a7034a3c2c2d483a90d26208c2fc85d70baa225c347834b03ee10646748a43147e0d5c5204ce999da116c674482387360eb42e3829116e231648ab807b114e423c0ed81a5034e07bc0118133104540062d490010bf13c9e013802d1789171e62c8f2722b6171a8a5cc6508b631a22e3cb7118b245642e39157229545668ab8c5922a704cc8a8c9771312453615c896aa2970e8c1cd8977114e176410f8235082d357e6968d5f09723022649cbc119da33a464980570b4e426a793cb71173e455c5ba84b91db22e42747cf27016d30fe5c4839b07462ea420c83fd159d2e56015802717712de60248e8e96e30544639868103a6180429183a316e21a3c3584b718ba618ca47ac32707fa23d20a8c1d3075a06941cd81a716f205445b88b8d1e160a446b04b8d9fa62e34233846122b12e365c8845917192dc60e981510c022de462c83ad034a0e6c0d3906f0b663c2c1488c3f16e22e045ca826f006241e422e872517221bcc8468b7508fa11e43124c3f96f2054423484611fa634720a8cb79034a069c0a88c3f1e1641be837846708d23412837cb9508c62e3261fc15116f231640d381a3187e2dc45cf8b8104de41e4392874d10f62dd409e80f6987f11a4230915f179634f46f08d1d04de41e4392874d05820a8c7798cb291a318f461f415196f231640e9815111a2119c837907f178941be63d915720fe32548378bf2a0ff16cc8a9506f84de41e4317887a8d9314ac291851b0a4e32643648d2891a3054462c8b71173e2e04364c5bf0b36406483c415196f206940d38f0b02a22e3422c844f172105460d381a51e16076c62c846708c22f14680842d0046455c0248c15021e009c68781a117e6026402882a511aa292c4e288d103e62ae40a886c90dc601f25bccc59034a069c5be906f1e1641fc013810f229645345bc805701021b9c3ed9150a2c73f048b0c4b917e5454663d8fc118c945368a58b7d034e068c8a6810102652de601381a7034a3c2c6948d0116f23f028a5d06f22962df462c907f03a6069c0d28f0b22b218040878fd322a216f431a51599fa634028a5cb7d18b241bc83f810f004e015c83b507f98b2074c8ac91609ac316cc6b0506fa0fe31645be85e903a6452c013810f22c641bc5318ef304a1458e2e1805720ea020437387db0bda3dac2c98c9522a7123421e514b98b22ee42cd802b2296454c8acc1031daa423a8a5d14b18b141fe62c8b7d03a6457c8ac907f22c22ee42cd802b2297452c37387db22ca17b28accc5916fa458c8ac852b0a36069c0d291631e1612640e985b503b62df462c915f085a008c8b386010c4207bc4b19157026d)) (q (ReplayFast.packedGroup 6 0x1c0601e807904a20864038808f009e2e5463b80f10d92020437087850dc63b8400c8cdb19362f345ff8c430e02426c25c85cd1a0e16946a58d511fde353a364cf45007a003444186c908c23cf669d845f1a711b266908bc908d2119c68e8d011ac21b2269dc46108b6337c6834c25984a334a617c08f00f204cc4b140f1811e00f403c807500de03c41288c2f026e258a617c079007a01d4078825100de013c0068c7702a2337c6178cb7191e32945dd8d3b195530be01e804f185e33846a58c9f17a6343c69dc467212930be5ca8f45007a013c0478d3b0e661b9c0408c2f055628d478c915908ce459a78cccdb08ce333a69dc5cb1f06083c51dc2ab17dd03c601e806f00ea01cc027808f18ee28ec0a88cf901e233846678ca517de336c5df8467208d03c60788d3b180a2ffc5f58fe517e534ee67186e10dce18e43ed8c370f8a415c6a54c37996e32fc7e08caa81e331dc67c8f27185e03c42338cab186e1f1439986e70c7903c66178f27179a310c65b8fb901e130be5ff846717e528ee03c803d00ea01bc039804f001a023c09b8c2f147634ec5ff846917f534ee03c8c771a76436c8374d3b979a310c65b8fb9004e03c604c80f10dc218f251dc06f00e601d40278d3b179a310c5ff8cb71f7228ea69dc07500de34ec45389709a77006463b86010b6a006c2ee859100de01cc03a804f1a762fac5f08bad0b8a009c04086e10dce18e43ed8f7b0bda302c604c5970c8a302269dc07519c61b8431c8f7f18a9338e1a38bb4985f00f4037807500e6006463b8ca517de336c5df8c2f19ae1714013846920920d1c67086e30dc21b9c30085dd1dd218e43ed8f191ef6333c67387bb1fd2338a685cee50d4133e62468f0299e3054463b4c3f808a30fa64ecc9d19f132ee2ef8f92993b12e45f84c3f8b6a0a3c0ff4c1f83a618bc25c8d3c983712447a74c039daa047c092803c977316a48214b9f834a069c2c4858b00452e6e2ed863495330a2488246cd8bae1b3251dc027068e026407886e084170a84192832f1e7e082a51cc5af047a17e251bc047091e3d3a37bc12d007602522b8c1a5034e077403a802282d7169c01c8f3d1e5503c60ea86f70c72083c10580f10ae205ac36249fd88d2171483949af8aba0712484c06f22ad214622f8850918741bc83e8d04914b335c69e8f831965225e2a183c90d4122460b886651899221674e84029107336c2308cd290f7291407789fc905718bc0e947978ede0ffa3a6c4690b3641aa317c4ad058312ac69441d38a56148c28d852717f63c1c2548bf682cf41e431782c082af0a8c7d68f828017002c0ab41518bba3e4a047c03d18b22ed4083810f17ca018c5be403d83a6054401e848102ce0e6c1d6874d052207bc44b81f103b6342c04786190b2210b4121880d123d1d360e98151007a12040b38c59034a0e8c0d3874d03b616d401f82290486080c011842d0f2e3a544068909057e22923cbc42d090206940d38797101a20aa3cbc12717ca203462a82a115a91d360e98151007a12046328c5902a200f40478bb508f200cc628826f0e021c94379847d0f2e2f92396c41722a1023e0e981510e5a00f42408167011e136a396c1a5034e1cb42bd857d00451cb60e98151007a12040b383ad034a0e6c0d3874d004616243968243173d1cb60d381a50e9a008c2c481d30e5a1882418cc9f09722fa2396cbb5034e06943a68023085a225c0e98151007a12040b38c59075a0e6c1318291045220c43968d011f26343c3cb916090633e4c2168d211a961e5c25c8bfe8e5b10b44188797114e230c22c8caf17ee34a47bf872d10f520c644b8f928e9b074c1d6839b03b6162c5cf44818b66010465d4167890200f40a88c59075a0e6c0b381db052221e48ac874d04de1e5c0ee8bbb175a0a8443e474d8b0a076c77b88311105059e1cd83ad02a2221401f82910902059c62c8891176a319413790790e4a1d3451b8c1f1fa6455c63d887b17c9224601f8c50910b069c0d28891004520c622c8c96901b307c632448198e6059e0a881d3075a0e6c2d485f90afe225c01f82910c3d00f60a881d30a56146c40681dd193a12640b38481007a2a6469c403d82a220340ee8c9d090234140d281a7007a20c401f8023085a347422c88849063120462c880d007a05440ee8c9d1a0a14ac28d8499075a0e6c148915d147228dc21a8a3a807b054440681dd193a12045e581d302ce1804295851b093231641d681a50736069c11982290522457401e80230af6188201ecde119e20e6c0d083a9007a023c60d830f17360bdc4d780ad12cd12060a8880d03ba327462c81a5034e2ed44188237045212042168091004512065dc8d0719363484240803304de169c79584571db610da5dcc52b0a46146c2938b7117723c6441687830b861b4c83c8c989773340464a85c316eb406c83c483182a220340ee8c9d16ea2ee44188b7188ba118c6804831977220340b3862902a2077464e8205106234042558b709063069c0d2880d03ba300c0118c5902ce402c5da81130a56146c0a88c9d0932120409c883098072ee462c8b75101a05440ee8c9d02ce402c5da83ad073600fc1488c031e321e0c369907917d212ac64b4bb998b22dd4406815103ba32745da83ad034a0e6c0d3842d004600fc1488bb918063c643c186d320f23142601c03f22b2) (ReplayFast.packedGroup 6 0x15c02880f717ed18860228043008e02940d080dd0206188437180008c4331dc77087b7182a32542cd81e90c420bf42d88d128f6f3ba42cc87631832325c1368fe719da1a346964763832e015c2e180810dc21b9c3c287db0f6e112a0b7cc770342069c669805702de063404086e30dce3ba477087db0c5e1b4c06f8d351ecd1b4e23c8491092a335c7948cce8c5f31dc131828f0ebe32420c6c1a1034e06320b7c05718ee06840d3810302de009401680d9092a333a0b7c10318ee06840d3816f01b2306c06b8479092a335c131828f199e3ca4648878309631b4c3af416f8206170c05281970342011c0228d35199e32440b780dd04c61d7c39087290f0a1e04225843708da154c265906682df011c66785c318ee124466b900d1ed503c603b8c7701e2040c0b78cd319c2015c3178025096118be6708c1b14d912c62e180a518ee065c0d08047008a333c64884a919ae124406e82630ebe1c8439487850f0212c20b7c10318ee14ac291851b0a4e042408a816f0c5e3c1c69e8c1b001a3b52317c5c318ee0684317867b1e9e03740128047008a098c64a859b204918be2e18057014a065c0168fc10fae1f5477487850963112c25a84af20cd05be63b81a11a5234742488c1b146e037401280451a02098c64b8fc11e0a1d7a078c07701e2077431784b11a5216fc0b78fc10e031c043ed416f98ee06940d38d010856011c011816f009e41ca258c0a518ee065c0d081a700ae170c04086e30dc21b9c7748ee10f0a1f6c22587630f761edc68784b1092a1d7c13180de8f6f154c2e18599207a1edc21b47bb8aa6170c0528197008e01146878c9f0b32415481e87b788da417a3b1cc77097212a47e090750ec6011c02291688ec719ec0d081a70432036406f81230d930a3c6f0467b89221254682462f83ba31dc0d281a1034e0094016802b096205bc25c821900da008c2159169051e037c24884a91a0905be29581a10a46146c29381a7193205bc68044b18342069c687816f193d08660d081a717e605bc5f4418d804a06320abc1231da903c603b80f119a6338425c815717dd0636016802b199e32440b7c495051e037a0abc1a314da048c07e40f181e201dc63d805518ee06840d38f830fd2055c399859904c61b9c040802501be124424a8a431a0903c603b8c770342069c6578cbf20ea323c147804501be12442548cb280ef31dc01e808f001a013c078807700da12c40c6816f177632bc65f80270952020465986e70fb6337c61b416f807a01dc03684b118ee03c40c6862f00d6013c04785c502de009c5df8bc9176208645e98f611e82165c5e0867b17ad05be2e2803d009e00340478c7701021b8437386390fb63de40b782a314da337c7b58cce82df00f402785c5011e020437086391f8e1e14371806b01c6003403c8c77032e068c6948c47084a112c2a984f702de03f409e84c519be1d8c687462f807a013c0478cdb179a32dc6a58027147d063601e800d0d92063479e8d20831b11840c644b181e200f40068c77096218bc3648d3b031a3482317c07718ee180401e806b00da03c4027808f0f6e18bc5e48caf1876009c04086e10c723dec5cd8d308c5f023c01e804f01e201dc036806b18ee180425887b7001a2ed463b860101c6009c04086e30dc21b9c31c87850fb618bc6158b9b189a3ef40438c4b0d1a30ca317c5c30896154c21284c518ee180431481970b9a13dc3178f8f02de2e6c3b18cdf1a2d18be63b8cdf1ed632aa258cc770c0200f403b806b00da03c431784b10f6f348465b8c430f6e2e6c6a844b181e201dc317808f09621ccc380c6e7000112c6078807718ee180401e806b00da2e6c2588caf18763dec69844b1807a01dc035806d009e003404784b08c5f214469c84611a3912c663b8219004e12c479e8cb718861edc6a844b188c241da10ccbcd17622eec5ed84610f6d01de078821900ee34845fb8cd3179231dc0c683470dc218e47bf8caf197612c225bc95912e10636234818d1a3912c65e48bf718ee18bc68e88c9031b119c67c8d0080ef31dc10c85b501e200f4027800d011e1c042308077031a009c04086e10dce1e143ed84b70962074c6028cdf22c512c6027807117c2173460585c318ee16d400d86290c0212c47a18c09207912de01e807118ee12ac25c84b11976311a258c04f18ee16d400c85cd0ff612c41028d5b18ee341469e8d450c021eec7de8d40896308146ad800d003631dc66f8d0f1a2e180431986691e8506362e1846118ee065c5d68ce30dc61b847748785089612c425b84ab1796337c7939067178901de01e800d18ee01dc7938027175a12ac66f8bca80ef01e401e807708c2013c0478c770a56148c28d852701021b8431c8b9517de2fac7c18f070c0206345cd8c0a831b02043708639010e06345f84b9588c200f4027808f01021b8431c86e31dd201e403b800d18ee12e45ca8ce1194a18045cd8ce7010e06346654b9588c212ac63b8f7f211e32cc3008cdf0c3a32ac23c88c18b3210da380c03d009e00340478c7719b62f345ff80271e7a020437086390e02310c0388cb7110717443de470197fe00f4078807902d201dc63b84b91976352a10cc0f1007a013c0478c77172a1b2404086e31dc208646908cd311821d7c64b4219807a30bc03c82510432023c380888320ea20c2441cf9318ed)))) (q (q (q (ReplayFast.packedGroup 6 0x9403b82a7183e31dc16081dd014a06940d381a300da3d3401181030856322c02b80810dc21e143718ee9032e34f46828de10b9241542d3844b08da12d482f42c1845630fa153c05703460b0407e810301021b8431c82a68583111c0e9882b058232ca322cc771ffa01da310c057011e02043708639007a316403b807918ee09b43228621088e023c0d18137096e074a322cc7700ee00f41368057011e0204370863918b200942d48cdf0c8a19342ec8057010201ec41886e31dc2111c2fc8235192641443448d5e8c9b111c84788a72139191602b808f01021b8431c803d0c4301b4153cc7b1f063152136c019003616a430085d30b2218cc29183a30752149c326416f886e3b6c79540f181be034e349828f049900960128c58818b455c6104025801a00f40228043008e009403b8c7701e20a9c2ec80d302de031410f823504da015c64e86210c5e17cc418462fa2c2343a310c00d007a010c61184b917bd17ce0ab8f770e5109b66808c19192e2fdc67685a7021209b2062c00d007a3b5406280c70c4631da0b7c00d007a011c0c6849102de188a069c077001a00f463b85a901a50a9e15380f1001a00f463b80770b52034c0068caf197e455c67442a7840a03c4006803d18ee01dc2d48079054e09442f980d38c02034a2f9c025001a455c0e982c180aa081408480810dc218e47c182c111490946006803d008a0942153c00d007a01140238079031a09462488855200105be062816e831b063422d84651a390636680845f1a0905be24884da81a71874069861e81e303c403b41578b4e40da078c00d1db1037642a8f8880ef01e463b807701ba3e6478c8c7308c211a4233906f0cf63404078800d004a2e34687915717e604244118ef3195503c62168c770342069c2b88c1b01be32ac0918263051e17145f98c950f7a00ac753875e81bb31cc03b807918ee06840d380f1085a03740ab8025005a00ac01485710cf605bc06f82a70d91055e0788cf100ee03c406e8157031a10b41288571008e011466786210206042476a8bf284a301dc07880dd02ae063463b81a5034e094478582a71bc234f466b8cb30b3618ba128ccab0be601546678bf30212094404042a78b661f1a128cccf114e19120c6cc770cf602940cb81a1034e0034027807500de037c7a78251051e040c66f8c95010232ac1538bf282af0374078807718ee06840d38433031a055c006804f00de094424881511836037c0818263051e02040b58c9117a21912128ccd704a232ca0abc0f119e2055a128cbfb021245543e24157831a166421980dd01e210b403b807902ae329466b8ce100aa1c04022825122ae28ec522470198ee12440d281a1034e306c01180df0206076c131816b1921055e2f988a702ae014432286d382120202322c6e10dce18e43ed8f79186d055e5f581570c5f01543f445f380f2038c76a81570206048c2df8cb300aa230a10cc0751fa506360788077085a15c4022807922923bc41b6825682af14ac291851b0a4e3c1c0ab8d3c81bb03c403b818d043200342f9915701b9188664a859b1a1e16fc38085ec81bb00340238621008a010c2168c7701ba325460a8bf30b36014404086e30dce3b843ed81e90bda0bf42e085bf1a26345c3178d0e81bb0034310804500861314216807918ee06843698f2908f204ec06e82630f6e1b8c3738ee10fb61d7c7e08f6b181a17047f386448f6f02040288be48da71e0c37480008c8b327c6518ca10c5f180432285b11e8518860d18103022a042c7a68bee8be7086400685f3020604540858f008be7000403b8219008a010c0238011031a03c437387db0be6188402a89fc8c431b9c3ed86e31dd210b463b8cab186e303c30085dd1fce3dac66185c10b62331c32285908be7325464784b18b321cda10cc18d01e210b403b8c77034a069c2b884b108f2125431785f30c42020437186e11dd218e43698f29192a32ac0ed87c5004601bc10c4621834a069c02780550046076c64745f380ee0634258862f01e210b42b886210be518be63b81a1034e040c08a80d70c5e3b6c369462198ee125423c86e30dce3ba43ed8f291e7232aa258c0f1085a15c40c680770342069c06f8f4f04c6040c258875f0e521b9c2f9c08100aa3152258cf4f020631dc0d381a101be0a3c21685711922323c02a85c501021b8437386390fb61f147b584b0831b03c4216807700f231dc0d081a7004a00b40158029031a15c40b7849501be0a3c64785f30963242410c416f992a30542da8c3f051e080c183825481e301dc63b80f102de12c4012802d005618843b1c49518c918860d081a701be0a3c77f8c94896331dc0d081a70c421edc3b1810301b2306c06b87fb04c60a3c3c184b11bc11d8e3db862118ee1eec02b80810dc63ba43b187fb88f2230433d476380ae02043718ee11dd231dc05281a1034e037c131828f0ebe1d8c6f08cdf19291eee63b81a1034e34742488c1b0246037c5fb8263051e014464b80810e461d7a3dbc621022a1edc371914e8f6f04540528c770a560684291851b0a4e069c7748ee10f6e3194794847901be098c147875f0ec632623dbcc770b661254220462198ee18040068047008a1eec3108479018e1edc77488c11a0219ec64a811520e91eee022800d04c603143db8ee10ebe31423dbc7b70dc6020a3dbc1a70346) (ReplayFast.packedGroup 6 0x97c31a4bd79d5e0c525e9c3a707320c425e8c15b00452f360c281cc979725144a08590946f2e045aa8a371565147617286590a3927a6327869f1d5a14ec4f44bc98cfe2a62171c2e30045291679083e921f50cae15d825b078e14fc30a80af12be1cf43b58a4483830ab419581c0978b01148144bbb87ba2eea5e0c06d04412efe15f8a3697770f6c5614bb181ca07125d7c17103812eb61d98ec304be16425d1c0fd17452ea603887ce9747368c5cfc0e901ce282a5cac1cd039e01ac07d4b8d9d3a0ffa180c3d1060240fa10dc06704352e2606a89f2970f0b447084b8381ce156c0e24b81857e2aca5b8c3a31736038254cc55f07f21ad2536cb5509ba18542658e6e949b0dec5344a49857a3c72523c0af148b132c877495f8c2a257a521c775080528fe2ab81c49477038c0e74a37877a43cc3e88809071a1dd42024a3582e227f62ab81c292e307d412b496f8a8644aa337c6510f9919ae335866f0b21257e057827c92b31dac39e491b829e0b5418949098e7e1db2468c2e1201d23261e981b8918707b412b470580ba1c1245fc3e51d491fbe01a9084844f089c3f7420b80aa082a453c5c51f0922962e1903c905b118c416489188c6128220ec3f1083921fe2a58eb890fb165c69240c58b4a031243dc2bd229921562ac913c8c7b00a431e485187a6432a002c027000920c61e890c8905700d4843480d80623e6a3fdc0471f0d016e02d8f8c828706740a1409b833e026a375c1d90dd50b7e0ec82de8c9b0f14326462f8aba18ba2e4c3e70b9109461e482508f8b01b47cb47bd80d21bda3ddc03920a91ede030909c8ec714ec872472d806e3f9a380c3c721e91b261ea909e860b08e418245cd80be17320c6c5b5031919ee026901e8ce301347b1464d8a82451a322c55d0ffa202474d880b0eea071488582a51e3918be1f686a88c430f242a1870b1d3e06ac8638eac8b93155485445c787720afc1ff45718192441a295c5190379149e1fa82e102f60d8c28dc66d069912de2a587f4896b369c0e1400b813200bc005441d858e10721d6c5650753115435443a38abe0fe4358439b88da14e428842c182f60fd41a442a7874e0e5c0f6829284db0f44858831084a3150c0d6424b8a8a06ea108c3f91f99074e1ed82b904b60ffc1c981a7863a0ab20d2c067045e02520cbc03f04762a620c6c045051e080a0b7c55309c24504280416b80aa3de209bc0390b4e10e2078c5dd0c65034e5da810517c9031617e81e881170c94108407b80d6040203bc37f049901962d3803900ed0096078802500d2034c523403d812a064c1274025804a2df401e806518d231bc2558c0317c9019601e816b18ee068c031806500f634745fb810d026e05bc5b8407b80c62f940b5803d00ca034c63b81a1034e068c0c6887b026e022c047810d1f32035c06c80c51a0a098c23c8de10b3201ea0c6cc7708b21174682816f8b663cc209bc87b011612da032c0630ce100f6069806518ee120409b8197007a06340b78c58831b018c5f2416f80ce203462a902d0542022c4b8416b80ca31ca069c00d007600f2062c1a1034e0a3c06b407b807205ba03bcfe705fa409a032cc770b5200941cd83a3075201942ec807b0bf21a2411b82350d1e0c445c38ba317022ea45c4841905f20ff457b406598ee148c1d180650c02174c340868f1dd5019663b80250a460e8c1d480c500ee03c40318065114e05ac0c681a501163e242ea86930d6a0d2c06941a5811e0eb41cd896512be090c148418d811e0e6c1d18263031a022c125872c831b16a40c6416b98ee16a403b800d01e206840d3816b04c6035c045818d9f1215fc30f416b98ee01dc0068025018a03c409b8063114e05ac0459001019a28d20b5c1d30a56148c28d85271a7a34a42558f06826f04b460d40f1804a2df206fc0390b4e3caa03bc02518ee00f403b803b04a23e7203bcc77007a16a40128b9f0d1e18742488076818b2e1c6698ce1018a334c67080631841034e0d189f9149a29244488a4080ef455c6129157074600f40d2839b034e3e74453803b083a01dc125891b117a22fc0114077834a069c43e887f0045009663b802501be03c403b80d30bb231642d4807907360e8c03d85f9046a1a3c20c813700da05ac0478f4522a505ae7cc914a826f00f45cf861d1f3212440c640d398ee01dc2d48079026e174c1368b830bf2034c01e413798ee009406f80f102d6316403b8079054e06347cc8fa9007a023c02781d3026e01ac25a87330dce0b040138029175d12d67c188a508be32ba160c8d108be18f461d41d3834603f441581d309723472153cc77004a037c0788cdf2295065e0818c1b011d05ae694845b08be343c66f8d3c81e301dc62c842d004a15c4078803d00de31dc0b588a7011e01e41cd83a30d1e1a4c20c8133123625ba078c07720a631dc03b816b01be31dc7cc80f10b8e31bc23284ad17e503c663b842d004a15c403b85d70b5201e40d081a7092203c42fc40df98b2009463b807701be10b42b8905302a2229c56a40df81be31a20b5c5d71f25037e03b816b004e00a406f8f271f522eba06fcc7702d600ac01680df1f32325206fcc77004a05ac01681a1034e0a3c3b180de82d7015c0128c770342069c3108645032e337c2488c1b0246037c0818263051e20c40b5862e832f1914310844718b2)) (q (ReplayFast.packedGroup 6 0x12fc287850283831b0487640d593e6070406a4b279d6a10124f6c2d10d86108470840d5860e03545668a930a860aec59380e913d9326e1f580e9223111fe23f87ba982b0fc40e74b23878e1c047b4895e93470f8c1f58b2283830f2c0e083f10836327435b864f182a27ca0e0cae919360fcc64e8a2f15d2326c1f480e504b60c1c64c81c1193e268c38d8743188608141564c9f92de1c2474d8a3f16c507061838c9913e60f1c1f480e504b625bc38481c1164132761838ab299370c1c5598c95145e27cc4b787091d36088c5b34c9985762aca60acc1512dd069e38b871b0dda1d0c0d34c9787e23b1263dc71318f531be637834c992b0fa41f58a308e230664388418383060652295c5d30a55324e75e8402896b13842ab84b4991f03a408c4c338ab242ca5c4ce9d044518ce2c185890c6517561f8841a860f30cc1838b3c8aff0f2475b430786ee0c1c1f783a1073e0f446478c9314d207b475d8831052616c420f86b70d0a175412b80671df615fc5c4861c9927323c183839f14d207b441887f9049d324635b841e991f0b0c5344c8b9bfa0c9c7114c7788b235f2183cc3318ee297c1bd830698f720243514c7786ee0c1a639c1cd00d6073a0b2c3d102ca033c0da4c478ffa202c2e449df9bd6368c1558e0a8bab07b41e883c90baa20c4187864f029e3ab47668eb68bab150c1e483a7054e3aec30489de8a57175435a43079866311c1e8841716790c061e88301050e0c1c2954c6f8bc601b410f4c6980c63d6a632c4310a5928ee2ab83ed0b9205c451d4c47988e29a2181c303076531367c98f56989718844074c4798660b0c59e4c4385c219b41a54601879218020fcc1f904d91abe86b91150d5d30fe033822098770b0c20f4c3780ce4042619c3fb01a930be33683a2985710143b68c0b90162ec25f9c53f09061a825f4c55f07f22fca5f0c76f1e392f5e1de869e979b18a432f8a9881ab0df406a4bb18ab242d25c3c405153f1db474d8b8294db0f7c5c14a3b9d32070a51bc62f1af2070a511c70b057e1dbc20249e983c20b8a4efc0a50d4226ae76682508dbf144c86e40d582060354361842117ca1b7c5c346019d3e1c2c1e885430c423adc1288ead0d420e9c0a780a50c9e180236fc0d508422f941de89df07c210143b78e9f07a21b0c36f91071d623844143852f1816449236fc9df07c203542108be5077a10143b78e9f020627a436f83d10c4220c44d546df877a0f84202876f1d3e27a438583d1074e27cc2a18eb704a21b7c35049df81aa2d9a32dc69904be0eca28ec3d103f2196c18841c183363a6c39f81c10ec1088e2ae8bb083eb05e47e841bd80c6025206acbe501aa07d40de86b715d22acc3368f1304b60e8c3148a2f173e29120dec2e107ee2f9434a83bd17fe1f3c202876d0ede3a6c39c8e9f044606841e9816110a20ecc187864f04b2078c34f852f0a0e06f40528a2f04f207140728a7684471dbc38589de83eb03545f283bd177607d45748b21145e2acc5cf819b04b6088c4ef81610a3a1c5c5f4451d87a61ce4376895f05aa288c5aa4223877a1c2438586f90e7e1dbc0e941f582060354168822307f2157c08186b701c20e8c28e8be10bb629a43a081f50bee093a111c0d50446405451b422382060354168822293bf2acc4b789f284472eec5f283bd080a1dbc38589df0206137c2678e0481ab040c1118a9f173e040c5f28a9f0f9e0b841fb80d50d6e3c4c5748a2f16c619b43148a3f06961c6c1028743056903563e783d1077a10143b6876f1d363a7c31089a302c2214406a8c0a9347268c4e146df829e0294300c60917ad088e111810301fa2e7c26f8da9099e2d2a111c55f07f228ec57483f90abe040c1de8c0d044618a4300814f169627cc2678eb716c61c2422485530dbd18060818be504460fe42af8c0d09be180478e86b707462d2c2ed84cf089a2d8c33ac4491c6118063148bbb07a22f943b6876f0e7e1c2c74f82b304b219d435b83a313e62e6c128860114d202940f682988ceb0ef44f48a6c84470fe42af8a9901c2088c33e867514d207b41298bcd062930661fc80e31fe52a7e1e882e11831288e187854503c644240de473d9d7e1c6a36dc1190db61cf24f6c4cf0811277e4ef896f153d268e4d18a3f13d9035629785070a7e06f40e280d5144530962a186a098470b543b04c2187d2071260fc543079230540d541f783ee058c18a4c1ba1e6428c50544a58d6e43ca08bc1e3061d026e07483e304b60aec1e381990a8602ac204896f0e121c3c39f87610df61cec15682b305b60b7408b827d04f2172c103862d094a1844015809b0f6128fe07283e9147d30661fb869503460b040bd83b30422097403680fa982b3b347564c0f815625bc890873b0e1d303660491069817193c34f4c09839e02745ca4c059cca39ac34d8e66980701c410f4bff8abe3aaa5fdc3b3039e027c5ca415d82ba05940114bf79d7a1012523ce9d0809282e29f8615148d1f3e1ee83df1415088e11187cf00da08425f9c7cf00da3fca5f8cf1d17df1db45f5ce9b1e412fa65748a2f16422d8c0728bae97cb0af457447498aee1d225f0d0990f9e01c40e84909840a2acc57483dd04b63c7448482ae97bf02941284a6d862a07b4534474197762e043148ab315d22f2c12d860114da03a415987410e1625bc80a89f297b7) (ReplayFast.packedGroup 6 0x6d2671c3a301c2176c2af83f918e63fd41e881ed1899336e1fc81a319ad0986007826099af196c5cd4ccb89ba3d746d44cc3870a062c12a4ca5985e088a0a4c1490c9532561bc81f301220932325c64b05d132461a68169038d2cfe2ac80e9167d30ee1e0853d214930ae0719142981f06d432a814f1da103462a2815f01a11f2e3e585c898170ef41ab876315273ad42004a4d87e2433a111c22314d10bfe1db82fe8447088c5b340d181a206da111c22307f6026c21083fb01aa040c58183b717ca1ec45498e8914992f963b78e9f0ec62d72484c90916052e361de86a086670a7419946498bc219225c4c25b077e1bb25afc3cf1ffd2cfe3188cca8d470f0c351471b8c6e179a111c09b167e088c59e42f18e721bb4178827a84470e0461d822284131c5c38d86ed0e860b5410482ac844728bc04d83cf15d23254559825b078e0354581819b16ce088c38b86ed05ae35a45904b3f967a0f3c1f88b058702106a577cc0f1565293626e8f5d1c8d28fe1ab8b8c813729a44f98ca5013628fa1b6cddd15de3ada158c4491cfd026e04d8ca484b3061c0e6409b95d2026c12c82bd17760eec5908cdb1609096612c809b149a0ac435b89f515bd0ac615e83bb0d6e0f74202876d0e7e05ec1b6866d056103de00f801901ed0ac610880e30561005e00e801701f50ac654c82b1069d2cce33686b4947f2ba45178b63147e335c38b409b81362cf2582c35707fd293661782588137026c1e6825907e61b048674a31879a0b0c4e44a138c120a52158c2050c520ac24e4c3f30d822cca4e1ce9b0719096612c8a6893470fbc8714259934609643e789c315d628c41fd8421153e29224e1cae9134609643e780d5057a270c4e48a1307762e224e1c25913461f3c1db82bd07f61084615425996ce32944d1809b15d2270c59e89f3149a0b0c1e683c103323254590854305ae2f9412880a5160a203c74f82590dd92c1664a8bb0949b0e041618c9093872cf41b783cd0586440a4d1ca6915d229344e18cc3057a268c06a89f3160610841dd8cdb080929366618b3c93eb32cc766876293870dbc66180d516be270c4fa8aeb160a2cfc15e8421149a338c5244be598161c224e1cb5f06de270a5f0c70d14852ade0ed81dd049d270e66180d508422f844e18ab7159a0f045f287b1149a338e386876e97c3330c21080d519c229345f08b0299c32f9459e4b5f9986035415b842119c227d45758b05167e3c743b7870b19662d7a670ccc308420adc06a8ce113862adc56683c107c210143b7870b19662b7a670c0d519c22c0a5f0c9f3167a1c345f04ce19986108415b89f3167a3c7466dc76f19af1c2c6598b5c99a70fc47764ccf87e2434a661ccc314d1332e23684cb097d331e5b3863115d1330e04d8cbf85860fc41e68ec699770b9c1a64cb78ffa1c241e08eb705e63ab2650c65f06de0d2a64fc3571bfd326e2eb859098df0e5c1a642b398320aca599c3810831268e4d18ac307ce2baa04dc09b13e525be35b8f528ea70fdc33687118d821ac204dcab301362ba464f8a2e8e1b0f2465d409b94d2026c4f98ca50e221d4c386490986ae2c823a9cb2106ae2cf2386cb2115660b5c1e4896f0e1a1c2c3a9876f196e2ccc1ed85c68e232a4c1fa836f02f61c442af8c2f0cda1adc35a834f167a18a4484471187922a4c5b38b3d0f621dbc385896f1565026e4f9809b156625bc384873f19422ba415d825b19362d9a04dcab301aa026c59089f305ae1c445744b83a28605ec63782c0871b0fb45c142b58b6a00fc10042b1856a0e34158425984b242dc3504cbb8e163a7c75b82fb1d5932de0aa910e95df0bf4756409b81362bba659c3c10a7a05540d54caf8a8605548784a8387b6100a51ac3e5146923a602690208e23096c1e3896f07c61c4204dc0d511d223b44e48ab701362a0a655c06301f5329606a8b0298f7150c1e48c7b04a1036600f801101b132761dc827a84fb0ee413e4049862601241884015802a003406d40138042004c06b41a58aba0fb40e1403b807606924d7c3ed135d326651b803f061d303e30a8b54949b10843618e6a8d3b3da434e4a37861e308c0ff49ed8b6a187a3e8c18102fe008a196c3e70aba18bc19681c2808b010c022831481ab293406a430787f23022130c00d01f5027e04f826083070ee420240d5860e2ba464c81830d6e035464e825b0fa240545aa47f798461fdc18747418aba0fb474d880b146d060e4f68183060e2a4c607810305a22e8c07083a30bb60fe434a80d507a606845cd85870af218141d982e10e812e8e0818ba299470fdc87e4c23861e16e41894c0f83062cf25c0c3eb01d218c42ac84cb08da1d1a4f6c30703062a4c08189ec95272e045498acc97132e243d84183883e040c18382cf01aa0f4c2ea81611ad2405488390ed073e0c3c0f9823b01b6005400e818287271c741c9476b90a20e7c87644898ed61222549c2bd05762a4a104c205069503564f9820915d2040c1fd8307170203542a182d11c1a3274607869b1d0d1ec61f086bb080908266118b3c840f082410387b098472ba41e580d5060e308c17083110626078c0a78c9907923adc387873b156602ac13cc25b04f132863608c2e98472ba41e580d5193a096c05583c5060e32640cc896f0e121c3c39d827903c62c8418883e31845143e2a987950f4e))) (q (q (ReplayFast.packedGroup 6 0x1a6c69744fd847a021c27e45cf96f6311462484611e1d13f634a8b25073a0e94587867f09fa1aec20d8b0c89fb35542308baa841b021c12a85f503b60eac1d28349010e09542d786810d321a5c1ce8eb10b2210b4344868f0832083431d88f709fa33bc66a88f51a6d13f647f845b187233ac68a84fd0b9d23fe5c58b7b064e13f447f48f7974e34cc22d8d188c772e14658845b195908361d583a506921a5447b891d1242199467f8cc9064a313a043c229047e021c106818b15763dd48368eaf0c76116461c8cad19d63e8431c87d50cf22f8e74b85ea8c773abc31d4abb83160834043823f04522aec757906d17c618ee6778cb1187a340c31d8fa097c711646334abb83160834043823f04522aec5f14be78b763e425f1cc7118c232246148c5708c617047d08c670c723df43ea8c830b2e17aa55dc069085a062c106823b045200fc1d785290a420e941d5852503b6024c0c8814d039a008c07e80a320ca32245f38c670b8218ee31c85991e750a8e22c8c6a841b090c63a4087847e08ec1148243074a0eac75b8639041a33d465c8cdd054631140438d231eea354c1a58abb0d65021e10682431d6e18e41148cb90476337434a80611f1e3e0c18d80871d9e3532151c6990d2a017481a8f830b7a18ec6a6420d9d6e18e411f823b04520e941d58c31199a0d2475f8f7f0b8a3af461a8be31d8e313c1938f8f041a30f4151908d18913b1e34a8f75187a01847c18ecf18913af62e286990d2a017481a8f7b1f0633ec75a8cfe999b08a42f887d71dd233342de85c51d7a3aba666c229047608fc75b8c31199a3afc76380869d9b17843394ec78c723e0c7e3831b0d2e1a5433985db18f9021e11f8c611d6e18e40438c889d7f08a462b4ebd845210b434c869703b63ac42c88cad0b7233143968185182133361148fd518d6018462b4ca7969613245a34c31994e18e46668fa1031630c275bc2430faa17c463a4eb58bb618ea758c6990d2e076c21585bb0b212aee65c83270bba35341518aba9d5f170c2e28cb097cf315c62d8f7f17cd3a966918d0908b62e6274bc5990b2e3452743c5d100b63a9c06f4e7f84e23caa737c067007e08a404a49938c2a264a3a5c5990e95399e1e781b49ccb0f7c2a88f169c8f039c2688b9e9c171dcc6fbc7930fe907061fc81c09bbb3b9c25b471187e61c426e2c02d0b3e10e23ffc5a70ffd07ae01a85a503d536a61e8865b0c691c8e39190508e63016c23e86f30e611d6e3ad8f8e8007000c03e4da7804e3efa5e2c23d178935f601580809af301540404bc5850e2f126afc7ab0a09356e2e88f469aa30bf46e24d4f97ee3a126a5c6bd160d35165568615169d34f669e8d41931a134c4c94d3d89ae13545a343a98a9e0ea23ffc7ff087534ee77385629a733f242b14d358afe1fcc0e148038ec619544014c4387d60eb25d8c36518851dae1ba876a975f0f945d7403b825600ea2eac3cf0ba91d161f58bb0818b00d4062441d879a1072132c06104c9074e3a281d29a630f9c8554c938776324a0fcc5ab03f119161ee86448927153c24985649a5b0f841ee83db158d34a61e3869e9a4b0f140d64c93992606b2516c54f0aa2152c5164d2181ca297a68ececd21e5345e3108251074e3a5a689c3df1e5930860728c208bcb17942c8410d8aa21c243858e9b0f82071408685669a1f153c78b4d0787763c5a682d0bf10290ea61d485669a030af415f8a7a8527076c1494cf187c21b3a36ec6dd135d33b61dd81ac8527077c1494ce98a6614c45954ce78a6614c456b47b1877a1ec2365c0451eb116de781843d0d9616dc18a4ce39d3a060a670c96d12f20ae44c549e38a6e14cc29889e2875b153c1d6415d87a627a4189831103b6057224bc545092d336e0b48b269987076c0ee825291270f6c78a482183b6330a40ec89310420ae440e4893857e0af44494ccb818e008a5d6c3d117592f460218bd0998707741264ca59bba09dc70d4c4d82e22c9a612c069007e0252602cef903852c9e2a8912d038525a64b982b912d10b8e1e981a11d860b8c1d949fb854a0a846fb49f9877a2c9c5eb495592aa27ec15e89f897f7032c1254ba39d3e43ca5cfc55107be2c162b38ef903892a7e44281c494bf0fa43034a598aa20f7c8974a518a9613fa2f9c371012617d42f941d199661fcc51a4149834605240e84a1387921c2c74f8251184a0294509428385062d7a19ac7570669171e16b8b8885a72a7c2e3422394d20b4c1118ce08be7085c12a433f805a17ca169c33f05a62e8a484c671040616d424b414982920eca19fc22302060b44169809b020603f45cf81031d12332a111c09b04460f3c1f98b0486032964528835714bd0b4e534809b05a62d7c67082230d2a026c2af80e105a625147fa8ca521320fe40e681a10602441c1e98c95013a3b0c0fa4301870a026c1698223194a157c0708ff521320fe40e683a30342040c0a4830107aa330c2fb86771da60cfc484809b05a62d7c59e433f85a63012180c3f90abe1a545fd42d382060c0416983010446026c08182d107aa0cfa1a1c0cf02be06d219fc3f90abe073407083a319b6338c0a4c34302910c0611183a301c2176c1fc855f0136068408183cf0baa3fd4639828306e60b3c1808c4c85070e8c1e785d507f2157c0e6833f1fea03840d0869502920ecc04f8283030e) (ReplayFast.packedGroup 6 0x1a54013810f000a1f743738d0d0fb63c3c68886331a91067e2e686791a31022e633846100ae1fb47de400198ae00040438b7e81030a3c4f64001800218e43ea87330dce067c2e2808b04721a3412085eb00aa16542cb808119ca35742348da71f322f62120c08b0d1a000431c87d5033e17145f1400180aa067c0458239000211a4233846106f60a1c668824119b10a1e7bf8f83050e090468180f11a2109061208670850f34fc68f908d17f9090602683af073a0a1a040c5950b2e357467c8d428003022c120819f00020c24040829d1905020602a808b0472067c0008c5b0fb61b9c6d38f831efe2fd45e3809d08de3dec61c806b01f6040c0c380810052305a237cd110d321a5475a8d18853b067c00083090fae3ba474b85c503aa108c7ca866f011608e40cf800118b60c243ed86e7005a35e408a87d71dd2015474b8f9509da23046d3816b053a3e0c305846f091217fa184ce970e6d090634b83090b721972000c08b0472316c02a819f1f0609047af8d3f022a0002144c5ed1f7635e2000cfed0001090602a8f8304821f6c3738da71ebe41945ea424180aa3e0c758804d033e022c12088a70512176c66f8d588513229c02a8f831d6213942ee828889cb33e46ac428985123ac2143d06519be0a5a0cfc08b048231d2045c19f011631d20cfc5f503b616bc0ce828718c21a6434b83a507563ac42c8819f19621a041a58d33064e241a0cfc19f08b6247a1cdcf231ab5067e0cf86811a31067e0cf8cac850f022c630808703b62e642d785f50d321a5c2c882870d022e9a143cb85033f0e941d5865f064e0d2c483419d8d321a5c2168c9a8117318404580870bd20954836819d170a2e3c0cf8fd7172507ce0908f58833f021c3a5859908b201843ef8ba7084617140ea8b6902d21a543eb87d50fb63ba431c8785041e3f1c225831b063a154c7678ba1097212bc254862d16ee2e5c3e6806b1f2e04a407d84e516e6025c01986d1087210dc29c839b0eca050c39687b2833b41b4630808b02d207cc21285c300ae1184633802d0b321d2c3eb87d50fb63ba431c87851f2a10dc225853909c211b42a9819d0eca1b5c2818f4918ad06760ce819f16de075436841f3a0da022c0f98fd71a0507ce0458c6103e60a1c23385990c4a1b9c3ed87370b8118960458c6103e60a1c3d585c1996203fc664428788ce16642e085ef0fae1f5477486391e9233143968189182107ce2338599005a1a6434b85b90fa617042f787d70faa1f6c77486390dce10dc7a484790cba07cc0f68625197a0a1c0418001177a01440818f5917d91f4e2dc84670b321a6429486970762148428c81db10fa10b42c886490b7a17bc3ed86e70fa521f633c8d328fa733243d5c0550bcd1c6e34c85290762148428c8d191a0610b4324435d86ba0b42144c6950e35083601381110101022e043820d047a022c5c58ca919ea17141448cff0f561f4c6758f6b00aa1fb63ed86e70bcd1f4e0438b8b047a33d43d586990a520ec4290851903b610ac2dd8eb10c92176c6778cfb0fa61f6c37384a9000a33cc8328bc28fa7021c5c5823d19ea1eac3e9867919f91f4e2e28fe88f57119c2308ceb19de17847584289810e022c5c58ca900aa30d4106823d19ea3dec39986390dce1f5414487ab08ce41b467547ab90fa33f45bc8c13089f00a40414289841a08f40458cf5195230d47bd86390faa1714144870319ed0a1e0138595150107c624284368117083411e80870d321a5c0ed808b0cbe1eac3f68cb900aa3d2439986e711ee342401680831d4a10b43e982eb089e23fc0f882870b2123fe10185770899113e006844e91ef08f465c8f490e661b9c32f8eb1050e19c417587d2850f08f465c80550d2a0a1c5e7802700fa0414600871b00de113a3f6c20d01161eac1d583a5069213f447b8cbd0b2a1fb4233906d195923de2e087ab1e9218e43ea870309fa31e247accb5195a33e465e47ed8fda01543ef47ed985a0ca458744fd8d3213f2078c6990d2a03c23d5c23d010e2e645c28b7b1ef618e43ea85c5010e17ac2cc8673a0da2e3a27ec28913d9022e106823d07560e941a480870d2e1a5427e808b1d9a2e9a045c6970d2a022c7668cc88117015404585e11aa6313c7d087330dce179c8368d188bcf119c838408b80aa10b434c86970d2a076c75885910b26179c3d586730116313a3d5c6970d2a1eaa2f3c6970d2a179c3d5c6731aa5179e34b869508ce1eaa27ec20d047a0eac1d28349010e1a5c34a84fd1d62179c33988f68bcf359c47a85e717322e147f58b8e8bcf23d43f685e691eb1a5c34a8673189d1fb63f687b51f42348a3f6c6970d2a1ccc3738083005a1eae3398d188bcf32e46588cad0b9f16643f644fd810e359c106823d0b7a13f465c8b851962332423085db1982173c37387db1fd219e466245cf88c200140418bbd005a32b42549065196913f62de80871ace083411e84fd0bb6354c5d38c4f1a6611847d087330c721b9c3ea800501063fa45ee80291aca0a1c5bc8c2689fb021c6b3820d047a0eac1d283490bce13f41928b7b16d6311461e8c4908c2173c3eb87d51dd21e146ad8553095e1eac8368c388f5711842cc802d087210dc270863b9d7214e43d544fd8b7a3f1c31c87d5047a13f40438d231a563c3c5c98f3708ce347c681804d19be19fc33c8d271a6e)) (q (ReplayFast.packedGroup 6 0x6c147893d07f2157c26f81cd0316182a19cc3391afe11642308d7a8c1720ec48f84d10c1518961ed87ea8c17112419c428f8d1e1a041d140218d8243e200dc021003603e426f842d127a182c147867510c1182e26f883b085a039c2688db50bff112448f4339885a10ac73b83391cf917f680285628947128c3a745f18f221f0a2f4c6bf17ad100e78684028bcf11b480345e59e4222ea204c5370811176e77c85628b9f0fd40bd904e8b9b18d407045c19966435427a45b9857216d612d80ef1489164e2c4857b085e10ac2a280cb093e1b2430f458d89ba3902272c3cb09c915d62a291168a370b841fb851a8a53116c6b9452587960dd43cd90ed083e0e7c1638a368a071adc11144fd87f22e52276c3c30dfa1d8a272c2e106be0c4a257c54d095b132478d448987e243fa237c37b03da0c52231c3eb0925113e268883a88771f0474f876288330fdc5d843b189aa159a1d7c67d15310eae495861511690e9670983fd1c010bee13880de8373144c0dc42a380721ffa144c6b9129d08be019884c813712a47284033923e160c216801b08560cec1d280331c4a38a42308d6f051215a43e0870b1d3e15fc75681930316384c6e3828b1bde087c2158033085a389448f833b074a38a414485690f821c2c2bf84611ade026c74f88971d5a193c0c98e130316371c1458def05f6053c11782291c02284c18a8273113d0a26019842b085a389448f83a51c5211846b782890546024c446428993ea24d204dc033085610b4712891f06760e9471484611ade389c1288d8b0e161c4c09687c1101206442b48ead1b72064c15182fb1c2500ce48f833b074a0eac22d84591c7e35cc0c98e1900660294096825103221c2c3898dbd0f8220242b48ead05f60a8a019c91f0756116419d83a508b635cc0c98e191b2200cc1d784190322062c6de8dcb027e0a243e08569013620da144c2890e1a1dfc1d84419923e0cec1d283ab08b2364422d8d731c7e16242bd81311c0e106413182730c3e392220cc91f0756116419d83a508b635cc71f81271b5604c47038d91075e00cc2c485830af6163423e86f30efa0ec43e0856917950ec674f82891d5a168c21d43af8b1215ec23c84850c3a39221d5c91f085a0e947198e3d08ce35c4216867f0d221a1c71d8e151c720eac0c88dbb09de222a1d5c63f085a0eac6ef82291be210b40c8818b1b760a2c6e443ab885a00e417c90510e4e1fc432b81911b750e9621683a50d1e38f21d2c3a50b0615ec22d868f1aee1a0434486931cb2395c2fc8e23048608dc6f48dfd191600e47c78ea720a10e96215868f1c5d0cee48f833b0d1e0d4e216842b06a6389422e8e2886a7115c2318e32867710b42158e2f08ae38f219cc46718ed026e0d4809a83b3347432641d783ae0764376430d858a07b414a43098a9a1592151c83701aa23ba14ec4c912550a3e268881a85131c2c74f857f09de3ab2143c64f029e307a120c9ab112d08e6277843a80d3119c2cc806884270cec19c4201820a01f20fdc0530056020a0f8c4ef0e5a0bec3bf419f852a2a82043c59f010d06762558db0831b168473f40f187923b0444b408b8b8a04541444087806607c2034c7d70faa1f6c77487850dce170c0168f950102355c21b84e10aa6013e236863a804f015c227401d895e1d42002c0331dad00060008a6320da00740028c6b16fe116c633401d800a007401380630d2a18dc0278d1f17f212b4695404f8d2a18dc0278bfd0952301a027c6950c6e12e42558d3e804f007404484de803b00fc0028001003a15ec100839d075601a43448c75054610ac633401d80020e741d58027000200fc04a804f003a0e741d581db0322064c04380bb0fee07ea043c001007e14a41d78095009e022c0c981910d320e7428c83ab0146126409280871932308c30e829681171bdc09380a2809f00fc1d5852503b6013c011408780020ebc1ce81fb040216d414b404f831606440a64005809e319c002808b00020e741d5802791d23df40344005809e021c002906d1a1100160278469004e41b40028f81195900162e280550bd61f5431c8fc706363f5c0028c3906623462013c04f085a111c00086990a520ec41ce8521074a14641d581db0b261654013864911ea41b474b871b1a1a1a3434384fd069633ac68d841919a20c9c1fe8a54811719cc027c08b08ce076c02780271faa2e1434c842d0a42146429483b10c922e9c00083a507563f5c5bd83530662296a034c19103260c4a027c08b08ce16e42da85770b32108c1d283ab063240bc027807300ea01a45bd8b85173a2e945bb85c501e22e842fe82ab031a2e9c3418349000906360ea863f066215d439a8212811731d4043c1db0b5e0672002c6970d2a3b32000c0011f020012040c0530bcd00160028c6a804f1a6434b842d0bc900160438b7f000a00041158c74800b11842f88001000a3ac42f186990d2e16ec2158f4308c21f543c287db0dce009c2548c7c804f015c0418027005202045db906503123072040c08117ba17345d94081810217348328d468103419462040058b9e022c68a84610b86015c04087890f0e1ba43ed8083000a3e140148bc71a1a305c186818c8103022c68a85b90002089466884610b86015c0cf8c3904722f1c04087db0dce020c0148189182d020634c8f850102343211cc4610d2e) (ReplayFast.packedGroup 6 0x92e1ca83f5107e092c43148e986de07ba054c0a91161238e46b8de304de382246bc27704e6376a443c0a503de092c44340f985a2368a054c0ab1092235c052910706aa07740f082c1015202bc081801903b6007c18d847311c60d246b5810501f2367a471c8e30caa248a1a4c1dd03c215147ed81bb030a0e541a448d7814a441c2be858f0cba162c0ed8de504ee187c72648cd87de0f3c76141ef90f202ac4204091812207bc12648bb899a2632446c99312d5221644281c290c314ec3a7484d87be0af45238c20899f2c3435f8b208983154c26784490981059645d8165220e2bc458c8763100e1e4c59087718a9a1fc2316cd050e8905965628165161a18b415e82b9130a0324547462d96422184589853302ca2c341ee8771130a032454783b90c5a2c9435e854f09923c5a316c62d14322c847fa812302421324702477190c22c4c0b28b0d07ba18b450c80a5164213544268ff501c6046437d87710d7e38da426c165109a2c32430c62d14322c840b28b0d01963a2406082d110f613f459286bd0d86384227ec55f09f918b60b28b0d111a1514589862d130a0324547861510c122365908165161a223435f88cd130a032c5898a8f11ae2e8c3e048d7964214cc2a890e6919b2a3c0b28b0d057e0ee41ef8b8711772c840b286bf161922363648e89130a2c4c316cb210a6605943168b0c8ad30ae42004165958a15a45928b19111a059488388b515e105960b28985158a15a459290f7162622340648a8f113f0a7487945698d82227a1c6c38d1df21a9a0b2cb2109a2059450c8b210aa222342b487bf1d363084562489f8706227a08dd1310235227e44f8a5a916b0a743b1489f879e106c1f98b25158a107c44682c90586261442a8a8e911b2c8435c8021164905960b28b208d47152c3f841658d462c6458e81651117152c3e087f08d470fc488641659d3e2c641f889030ec62bc47599015220e144c58981cf039a43cc04e8a8f02ca07d2178c2f10d4521f61de90d9080921ce1dd80ab14463492435c54f0a621ae436ac6d50ec52186297854516422c4c264854d0d7e0ef4685484f829e1c2c2bf484d964a0f8459086bd0a6613542e0c6310d9d14f629e81550b81211e19483251cc121166ea83271b9d20ee13980b6906f027402180129037073c406c3950375200e53486bf14c11b4e02886d28fff3dfc79f832e8fef126c3388de08fe314c42b2400b8afe002c128465389c2152c28045a38aa230142b1421d8b46108c06f81e90ca6184a109c5df042608720a2c1231eb1004e009814482bb004c0ae47ed80262eb23efc01313d10b8e00982e28fa7004c5e847d180261f420fac01303e919ae009866a8177004c05d459180263d2a23fc0130b21008e009802288cb119423f428d8b363f2a0f9c28d03e51f3602a90970e4d06f609381bc8f670d9477e47ab844a452221cc437223a10e234cc5350a9e1a623c3c4e10eff14ec401477d8002314a14ec29d0ff91dee1ab8a828e6f2a1430a8afe8e6b16a430f420d901a1dec106472780aa35f238dcb890edd1c4e2cf803904e2409237ecae50c622d920b3c10702cd1a9e26884068c7f0e9c1cc830e82cf09bc0b340bd802602f466546338026030c6d945f9899a2d1a00dc16121c1004e4a2801b0025160e3a28e991e4115ee25990068027247c009894f128a1af437e857b0ad1113e15f8182885b134478b42df85be1d821d8c7a10f1d00762aa84e10a6215843df880b0f4e1aa435384ff071e007219dc56713861efa14ec80b0e890a2629a86310925004e009891484b31adc860422f858e333a019c0e30761004e4a2828900262514019801b129d004e1178013128a14bc29b86c9109900ce12c8873128a15442c1822f128a0a7487b803284b308bc009841d0d6e0cec12c842d128a08bc2a68013083a1adc29a85670f7e202c3a2863284b30fc4009822f058e0f3412c8416885b10b4009822f083a1adc31f422f928a006c2278945051208ba2c4c54d0ac5113e2278944845f253c2c480131d1208ba2c4c9450a9e24ac29985838ace15ee3df880b0e8a235a019c0331099125e29b856286730fbc19c442f86be3bf2215cdfb1ca20aac6d8425987e203243648e670a2609621d8c9fb13bd0eae2a783b086a71ae48794013928a004c019c2890065004e009884c86730d7c827428980360a22009c33921ee137c009433989b2004e48f85830af60d4c00983390e3617e219cc6fd0671004e1d585890af610bc21580130c3e125a1a9c3ab06a6004c0c88ffa86a71c4c1a9871b8d1e1e6a389c5830af617e41a946fd899a251234cc6d50d411a5e1e790088757251414e83ab22ca3902341c3eb0c6203a4619467587fa386a339c6bd19e119be1e68cce8caf029409c4649878a09cc0d6463f8066213a009c5890af610ac009861f093518ee1e78416885b006c4a2435386a610b42158e271c62116471f462d8d7e391a2ffc537077639922f2c535077a39921d7c3af01c1164e69d8cb28037006c216829d09b238c42ff893c80430fcc010401b8036164c31685e5099a247a316c5890b0618d430545e58c5a15342b187bf1d3617944358f2111991796316854d0ac61efc74d85890b0621cc51a86350c763c4c2f2463b8d6e3c84319c033108918b629b8531108d182e5e480e0867310b421583388037))))) (q (q (q (q (ReplayFast.packedGroup 6 0x67c422d03b1b2d067e2548e51056e078c052826f1ffa067a096c5d1025a049c6cb8db104de00c402d87311d0e1cbc23c8e2d1dc23f8c3af8e4a89f706146e084f780ca0e6e3448e5481a738ec0c98dcd0b4e08146428e21069e1ed4192872f073626047748ee109ee13ec09b87bb05f640e426580d290873b6471d46478e4e3cfc22940538b7e045423484a920d238ec02986471b9921060c28dc087fb38847078e59083e0ff4594480d83960724289880c8e0705543c3440989a210222fcc4c90bf112261e58488847300dc11c45958b2a3e7a28dc5bf0e0510be1f7842e85fb0d9428d41eb85fa07aa41fc16513a1081e0ea8206834f0f8c0d341d38ee6074a413c5551a6120861e3895e8c8b1aec32245a98062426a113c001044d07e62d481f88807100c2b2481d97d61efa0f0c1df03c21a541f983b28483090442441b186aa290a07cc84901f206c23fcc9af054a442a3cbc6311ca51d6e0188e8f1e5517362c585850b991cf61ef8a3f14690bfe1ab82d705fd1cd61dd8d4e8d5b13446474409857603a420446a790924514458468187c21af4687467789aa24a22f4c2cb01ca1cf2290c1dd03be078462a8dfd18ae4222160c7c1096d06c629088490bd223cc4fa867703621c343e084b7125d06c64fa83bb03ba07840d888ab1506219c16088fa83630eec0ed81b10edd19de4fa8385111117a6290884911d627d4498452190921afc49c88eb126207be32a81ee86db150c1dd840506da27e207cc3d101f10db6327876f109e0c52198c74511a503e60f081db06220a1c18740f78a6a1a9a03bc36d08090176012857d0022076c1c280f7156e208403b805d05d6110c07c8191062903e60ee81db0d0a19dc7318e5d1cd639d473683270b4e00e4826405d870a2adc3408025070a03dc55b80771042077402e8185069e0cc407c882680bb0e1407b8ab710421484012807703160172290c6910a4114f629a836c84e3235c6c182711b0d14863478ab6882314d42f4439d85720ffa1b9c54f0d550db63b9824b8f261a9a02ece6b03ba076c6eb8e631cba370c02e832505ee00d47d884731cea19dc7394077903a244a012c1e103b600941ca824b06ee0c4444787f900ed0cc61b68331108a374a198c331108e397a1b6ce69108e37521a4c5350d7234a2169c63101de1ab2165c5511841092e860802507e221bc45888f3004a0fcc4a5802507de240c0cd80250d6e234c16b83d9171202a64078744804b02a4012839d082d01de1b98ab6804b01dc012841121810096458802503be07841d981db18a209c462c4077916201dc20b40e78c2a24a203bc077004a0f2c1e7841f111e2adc34288f30126212400881db003e035c41c824b0156039a125c24b04ee09cc72d424b9b3609c46ce4077a18201dc20b80a98702223a03bc4111042223a012c0251d860f3c1e58077015221e444088410b1615f40ed83830c3e386c6f188e3049502a61e783cb0702162c0ee801103b6007c55b841f05961a1439a80d7023e382470d8de31bea39346d682f9054222e203bc07705a621e203bc1dd03b601dc1e783b5108243042a1858b0afa076c35b8897100e1be405481ac85a707740ed80768597162c39a81db1b26386c20f8de311c61a1444d82f91c99092e17c8c7a83df138429e41bf8b1615f40ef81db01b2187414c41b18e163a7c386836c82bb162c2be8e8907aa187414940f983ba076c00c8e111bfe37ac6ed86850cfa383446d8e0e81ef024c41040db916243cc49440d38a7211b482e408f8dda1e5a00cc1030b1615f4008801903c2076c00f808f037e034c32780db062205741e580d71b06187c6c988b104e20b446c340db81b623ca073cd8305f2362206dc1bf03ba078408182c101a6076c07b80db01ce076c0df80d3020603dc06d80e910ad036e6d282f91b3d034e0df888f020607740ed80f907de07bc44781bf01a603e41f7810303ba036c1a786770495036e08180190636023c0df80f907ea0e542c281e103b606141878ef70362036c6c48d811b1a360c17b875a81b7004400f80d72026036a0d8c10301ee07740ed8ded1bb236840d88db684970b4455b41ef85a209320d8c2f703dd03e606981dd037e078433c834a81a706fc04781030022077c00c81e103b6007c6ca8c811c3e320c6f280d701a605741258e0d01f20ecc0d88dbf05ee226c15f88de81f307746fc83f501ee03e46d7424b803e0044081808f1b2a035c64180d305a107be42c80e5117106fe1b7888e81f3207415088bc81a70684466408f8206162c2be81db116202bc04781ef110e0f3c16580a98c3e238a047c8b1015602a4052810301a61a541fb808f1d8603e442183cf117a06fc7fa885707be0b4a07cc0d3015222c405580af02060aec0df824b06ce03a408180f884973fd40528da5020a03946b6883f0692218a0dfc019003e03ea047c103034603dc04740d38206092c0df80f7116202ac05780a9014a0dbc6d2810501ca35b446283491085023e0478c5f01a609145be424b916202ac05780a9014a040c00c801f049603ec42e81a3172a144c29085491d860ed443a884311d203a46d24875814a3b7443a8917117a243c35c885490eb0afc43a88d9128e0f7435f84d10a6a3c5a43ac1dd03c20f841ff876d10161aec65086a890bb215c41f886310ea3b7c42a86bb10b9) (ReplayFast.packedGroup 6 0x392c2cd81151b81048e8368de70006392c01a859b1b823aa472a81159e12031201ad06d1bce00d4020c1931ae900d60018e4b040a00a4707805508c211a471d8e45006a003c00680471fa6365c02087210c72083c822842a8083079c020403599be393c01a8277091e365a01accdf1c9e000c7258dc1006a08143af87210e4a18e43f2820f022a39442158595063211e42bb8440822b177422641118b8a16fc6fd8e5100ea08b4400409d833a3912029cf811bf500a6014810e808341fc7274029805236c40018e4b1b8200d401e859b1bf601046ba81151c9e16cc04e87d71dc241e43af8d9704c6011c24a8145010a39140298e50813b35d47258111013a38ea088c03d022237ea08acd75007a37ec7258035031a3b843eb809d022238ea04ec46120f5010601e8dfb1c96010477087d70222027471d411180da3bca020d0790ebe06346cb82631c9e12547b940298052379c01e8dfb1b8200d40208e4f031a3b843eb80031c96042c04ec59b0b8617aa020c0291bce00f46fd80031c96370401a809d054a39442ef859b056e16cc7cc8d97020e026483c826f0eb61ca423c86e708820034020821f1df635d412b863d067a373204ec03d1bf6059c6cb809d02173e0471d409d8b86166c7cc8e4f20320632014cdc10b76027401780291b2e35d47ea8e3b09561f1c722409d813a35d4088822900ce4524085821e822302746ba85bb0006392c6fd8f7f0e5e1bc47ea8e3b095639142408f030f8e393c23c8d97020e026441d409d80060274725410b9c76177c04a409d8ffe37ec0848f031f0238ec3ee84ab1c9e123472240038216383c0018e3b20b237ec01e810e8007042c70780031b6216b46e081111c8a418c6cb802f022a37ec09184411e06003404e8de6824704546fd90631b2e026408385ad08f21234727883b0dea1ca425c8e511f6e08ac0f38de6822b418c6cb85d1007a379c67c8f031c9e11e413987308223000c0ce410b800636c46e081111c8a042c6ba83510229042e6e080031b620444722810b0d1e39642558e3b17721a24727869b1ca9042e085802900a2091c1188e211bf601f43828dcd0cce04562558e3a822336c483186931b2e38840178fb31aea044411e82311bce0bdc08a41118b5a044208acdfb1b6201448318d9704021b8c3708ee10c7207940f481e704c615b4727820f1ac210aa088cfb70d9a394425c8e3a812b12e47284003812a000c087d06d1bcd016e34d8e588007370402d8dfb1e22383c0018e4520c6414c6cb8e3b013b09bc01a8fb31aea043c02b809d046a2e4471040039b82016c6fd8f111c1e00d42d68fb31aea045404e82351c420bdc21e844308f2011c6cb826f03ca1c9439486f30dce000a04ec5d904421a24349831b1caa11cc710405b80b6018e8298e3a80b700f4707805b1c8a04a426f405b807a383c0318d7500b6117c08181210e4e12a46cb86e31ca23b847fe81e71c9d02562d6800d0885016e01e8e0f00b6392c0318d75012a016c725803d1c1e018c6ba809d048e3884015805501061b8c77090511caa04448308dc08223016c725803d1c1e02741238e2100c635d4015805501061b9439586e31dc20bdc415826306b9027602d8e4b007a383c0318d75012a25840888f5b1b2d025622f884280c7018c0928249202d016e02d8d97012a40ec6ba409580b6365c01e8e0f024202743fd8e4f0b36038c642802b08d2229c3eb87d51dc218e43af81e904ea09a484984a91c7601bc7ad405b81c600f4642805b1aea015423481110e9a1f3202dc03d1c1e018c0928041007a383c04a82451c423df40c581911caa37341458dc0807b016c6ba803d01a73f5471d405b807a38ec01580d31c5a048c725905300b636c2091c0d31c5a169c02a803d1c76171423387130fd2393c0a88e5081a7015401e8e3b01a6392c0918f831efe39448468db0824700ac3978ee120f206346cb8f991c9d034e01e8e3b01a603768298db081a700f471d85d700561acc6e6820b00d71a4c710405b854200f471d805b031a393c069806b1c95034e2e28467051a05aa035c079007a38ec15b81e3040a175c06e405b854201543908639041e16f4226403d83c600f402d806b1aea00ac22f845b1c8a38b483185ad1b2e043c3498d75056e08141268fb710463942035c03d0ba201ac716803903263884069872f01fb3b84828839a81a740d4045c18b1b9901ae7d9803c80b700f415b81e300b635d40cf8e4500d638b424090631c9e0a541388aa080d700f402d8d75033e3914096844709f6034a02dc03d00c201ac722805b1b2e16a408785a10c8e393c7fe8e5080d700ac01e84a9022a394439385d30dc63b840c68f931c9d016e015803d20c638b42d3805b0e421de40c68f2b0f76393c13184790c45016e2e880610c723e0c02d8e511b6218dc091809d01fa03ec0358450807b0184725859b007a11746ba802b011616a41328e4488bb392c01e85d1033e39145ba8846807b392c2e882b703c60814230845d08b235d47228e2d025a211c020803d20f2018c3908db10c72016a423ce4b1b2e099422c8e2d091f123c84042659b2e166c2e88061190a211c6ba802b109e18e44418db10246027407d806b1b9a0994041484f8b363e2a423c59b1fe2211631c903b1efe36c20cfc5d1095636c40cf8e4b16ea21120cfc4ab1b62)) (q (ReplayFast.packedGroup 6 0xc71685990bda1f5c3ea8ee90c72021c6cb80271c7600a411f8e211f42022a014c00d1c96000c7168c250f7a04ac08f8e451c1e22446d84027800638b40068e4b0b8a16642f687d71dd2021c6cb87d50c7200546f387b7207621146d88e0f01d208ec0958960802b003472580270fae0052013c0031c5a00e40068e4b1dd23b84460875f08f2098c01386231c9d009e0068e4b000638b42cc80391dc207a43af8ee9026e230401e8e0f0b8a075403c84231ff2184c242821d1c8a138c16c864302621bfc08e898c802b000c2588e2c801b00546ba802b1b82063c0068dfb1c4200546ba80270052062c52b8dcc805700ac6f38027000613dc716402b8d2600546ba818b1b9a00ac6e0813f000638b401b80271c4207c41cd402b802a35d40c58dcd004e00a40068dfb20b6295c7104027804e00a600a8d75001a00d46fd4027802a35d401383511c75009e00a8d75004e379c01f85af000638b422b8e451f6e06f402040278d26388400a8d75000638b40f186890322395418a8dc105f2293a00ac06b001a37ec02a80031c5a00b400a80271eee1cca00ac0151bce000c716802d001a37ec22d8e3b0bae199c8298a3900563732013c00d1bf601540018e2d005a009c0148782804f009c71d80430cce3732021c0271c7600546f3800d1bf6000c716802d206a172c7288ffd1c9e021c6cb8bc520a600ae707820b1b61009e0068dfb00aa000c716802d004e1e24014c6e90105009e0068dfb1f1e0c6c3db87b51b9a00546f38d5b004e393c7fe8e510856114c3188fab1c1e2a6411e8a6a804f154c0018e2d005a32142cf8dc5086e13840274015801a37ec02a80031c5a00b464285a7004e0cfc6e080290dc61b847748ee10c721e143dd813701be07a4828853904c60bb417a802b1c8a00548298e3b0f6e3e3c6ad825b064613842a9846d0f71005672a85ab04c6000c71687bb08f204dc3c28639001a37ec01e8e0f0b4e07542118c851b62010c0428e4f010e09a43078d97025e005476c8e3b0ba21edc6ad86c7055213843b48642808737ec728842b209500ae0018e2d0f7611e40068dfb007a383c02a802d041a11946cb8e4f00863e9c0f98e51209236c2014c00d1bf601540018e2d20e2009e0068dfb000638b4016845b1c76199c6e68689064a11cc72a400d800638b40068237045608c411a8d751bce383c710802d004e116c71d90531b620cbc07e86e2804f009c6e080031c5a00341158de70b4e08dc6ba802d0462383c0ee802b1c76015c2d48d9700521b8c7748ee10f76063406f804708f2393c1318e451f4e026a014c0031c5a00b436981fb0051011e0018e2d001a08ac6f385a70462383c11b8d75005638ec02b85a91b2e00b40c680df1c9e098c24886228057000c716800d046e35d401682351c4208c41158de700561b8c77090511caa1a141fe402b800638b400682371aea00b41188e0f0da60372013c0031c5a003411b8d75005a08d471082311c1e08ac6f381570e521b9c1978db100c6116c013400d8bb2000c716800d1b82011c6ba805b1bce00ac7078f111b6201443498e21067e116c71d80751ded00ae02d8de7009a011c6ba80031c5a00346e081091b62414c71d845b00ae0cfc032802b1c41016e02680471aea016c70781091b6201b4811405b809a011c6ba8f11178a36c40828d96809b011c6ba80031c5a00346e080370bb201347888db100a201f43718ee10d2638840ab8a391bcd01360238d75000638b40068dc1006e383c0268db100b61e0c374832e80b7383c0238d75009a36c4028800d1b82000c71686891caa1cb43f7845b1bce38ec03a9022809b011c6ba80031c5a00346e080370bb22f04829831b1c76116c02b807f0dc61b94774872b0e5a39543498e210d0a0d6c72c4047801a37042ec902b187e379c0238d97009a36c40018e2d1f12393c242827700ce016c7074067800638b47da83710b56388472a82f709de0a8a02dc277000638b4242803708fa1bd4394868903d63952026c0471b2e000c716902b1bce169c2ec800d1b823c448058e0f1ca23e2472784851f5e1f9c3c0868904723952023c0670dee019c72288432056379c0068dc10736000c716845700c9010604a8db0801b06446ba85d9000638b47c48f811c9e38ec22d86891caa01046e680471bce28e48118e0f00da00346d84047800638b4016806b0e4607ea020c5d9180500ae3458e54801b000c716845b005a1b4c3718ee105f612e46f3908b1ca1000e001800d005500d612482431c1e00f46f3402b9f52392a014cdcd106e36c2006c0030096418472a8597001a00d40148d750082379c01590511dc21f5c86d8e4f0a3639440268f67008d01362308047843238ea020cbe7000500d6001906d1bce37ec00690611caa00a46ba802b20a206243908dcd0c723e82014c19100050036710800320c2395402590db1c9e1a4402d4003821e00a40068e210006392c6e0859b20323c92014c0031c96170c2e280531c7500360148e0f0006392c00685c3022238ea006c0291c1e321c644800d1bf608b401a8de7009a16ec18287ab044e07fc71d806d050236c41098094806b00d43468e54806b00346fd80031c9604540208461021500366e0906d1bce00d40c98d750246003c00680471b2e1a3472a80c50e521b9c3938347020603ec6d841158006) (ReplayFast.packedGroup 6 0x109c0918535023e1d4404183cf0f3a1ff40b8815109e601f40a788dd11ca06d46b480c90d6e01fa0a8c3cf11ce0f0c47e8d690d2e1adc16381459a8a1a82091c93300fa23b208ec545023a43dc0658eb30aea03440ac8065024604de4368553126623b40cd807c8247053c091885f0d7e049a032c1bb072a04bc0e4881b02f20194026412f81ea04ba098d143021e04be0798022824f10a4434877f10b5048e2a5811f833614d408f810b8d7e042a08ec11d0246049c4198819202a209408c86b70d7e037c1418828824f04742a581230a8a049c43490151d12034447388ad078604b44868edd01820134228893701ce2154465412d8a6a10a421386bf057e401c1c78f14824f04742a585451d1240540688127025714d4211812b00fa19546318ea918fd04ae211842911c23f840a784f309a234e2093c5350852109c35f80d9011e401c3e4889d071e1dd422741238246047204ac429084a0252091c19b0a96151429a808302e2405421384290a6a1d3c3e080d90aca1adc08f83cf1ad23f8447e814f0109047e486807d11c1047641a8503202a23b449981198a76023a03ec4230852109c29d865500f904562688562810b108c21484270a620212088c04d08a1043e07a913a821710a4213819b200d04262a58429084a294404386d7071e446a082c429084e159408287bf07161d42082c429084e100c1c7900681fb00ac43440f98846109c29984d50aca17c424340e78d7224da06fc6b91079037635b80c481b7185424540d98a6a1afc2b240d78d86088a032c51f00c900ae1f8802b1fc1034e29884230852399c0a786b909e63f242b040c589120a0a05ec0e10c520e8c32f8429084a109c2a984ff0f5a1b6460c84c2817705a4228409b884610a4213809a815f05a4071816e813b10a421284270aa612ec89f84fe810f10a42128086813714e424383b109e5020e2148425010502560b88a350fb21402047c42308521d8c045c6551e69021e0349082810b40c4279408380d21ea42804081a1e618544028791091501fe21484270a7e1d443fe90f3116501f6856876480ef0f8412d83b9011d01d674d880b0ff101b602e85090d0501ae29f86b9075501a621384290e9d019e3c987f080cb00447fb80a280c717d40f68e9103f209b412f86590081017e5fb81ac803f1afc00f405d87d613442e0405b815e096c15d86db1041015e1dc868080ab0b5c8784011802218ca029c0110179004e008801280a300443e9404f80221f42026c01103e9011e008866a8087004405d4041802211fa011c011004500de0da81b7072a00ae28981cc804b0fac7514011911e00dc012801102ba00ac02e4025802205740124037911e00440208025006e0f3405282930c120904008896e808300ac489888f00220e1407c805c806f00440ef81db1f46009201ac3d317f500460088037006900fe2a68f14806b00d44474039877a382c2024035922600e415b803512960cc440b87750f6100d601f8011058a00d201fc8d3122600e415b8bf110dd00d6008858b0b0a173431a82cd153219f40498034807b0edc39e4039802200ac01bc2c9111d00ae2c585850afa163c0158bca806b0e14661402d878e43cc30a90ba80571afc48940298d7e179200fc5511099006629a8ee50ec5004641c82b700220e241de83c9078e244c42488b1005a3a244a588d3170224a2008c9411072162c2be81dd0052244c015801103420f3c744802d0c3e0064458894b12061ae42a78521003e3b0c206840b07e2388c645886f064a3dc200fc3e70efa2db46468c7904d210546308327063a3d42008c029122600d400882c3111d004642488390022007c06b88b101562ed45db81e11d86252c20686b91b3100d642481990052244c41c858b0afa077400881db003e103c1e583cd11e6187c06b801911621a9c48180ab0e120b5c6c98d831b12361413483230ec100ae41c858b0afa1874494802b0d72252c016884901b202b45da8d9303c2039c1e688b0805b06841e781e0805720e433b857d0b16187429a82b703be076c01581a1079e0784290894b0a9e159c3e087c31d3e1bec06d829911a6029408c83eb05561b3a015c9291092076445883cd037d00a629a8839056e1afc03b83dd11a5009e29a86bf10f900361a283410765001609f80590d89000e0068e4b000638b400284671aea1164069401583720732002c0051aea000c716800d1c9600543ed86e70102373464280691fae38ea00ac0031c5a003472585991ece17bc71d800d1c9617140294005800a06446e080151c1e009c71d800d1c96000c716874b0fae3ba43968e550d1a1a1c7108a5d1cb1001600a8e0f001a392c0138e3b0b8600146fd82290466379c7108029203a2102014c2291bce373402f800d1c96170c0018e2d0e2600e42cc8c850e961f5c3ea8ee91dc21e143dd813720f2037c225847908da13846cb82630aa63dcc0ce8438802b003472580051bf6009c71d80151bce170c0c88dc10326407471040159cde00fc14d8014804f0014029401582620272002c0151bce000c716800d1c96009c72781971c1e00142508db0800b009c727800d1c96000c7168599002a379c0cb8e0f1faa38ec0148e450b8a049c26d8479092200146cb4029801a392c2e280031c5a166445287d5105a21146cb4027802a379c0068e4b0b8a))) (q (q (ReplayFast.packedGroup 6 0x1b04010822313de3bb4515855115ca2ac461087f32289003e5b1899902160fc4360855f0e2203847e28b9b172a30242bc800f088639e202ec281050a0eca02dc99916c62ce45728b5309aa016c51582cb0bd23a6c05687bf13de01ac0108b6480b726645b18ae500b60174558405b89aa444402d8c19021101761c183f10a6a0f3420d86b70d8201720aec6351531001e3a28b64800b001c002400b800e002a0abc007040d054600386c48293001c3b34137800e1b1a096c0070da1013e12e804e82570f7c1ee8a08824f29243d88ae682470f6c5604057857e015a08fc6bf1671047659f87990e8904661f88b5f0d2218ea00bc65b0292005c174411589aa2d4a085c1090a6a2b9402ec05d16c9042635c8b6480db134403641058a6a0cea07fc6bf0a7a292200fc3bd003d03f61f986c121fd03e6170862081370d7c04d40e7872e2e0a062c6c10189037e36090c081bb18c426490b881b71c5c38c86ed0eae0cca069c3e107721d1415c8e8c817b2fbc20240bb87be0ae46718f20815f32dc5c4409d87da066c74d880b065a1d8204dc3cb05c2188404040958a861c243fe8649112d021629990e681031c5c407862f034a197c0b4833880df178403740078102001c4a18537033210a42138085200d023e38487bf0ffa09445f98566810f0f34117408192861ae4040894c810b15344a1406f9dee03fc03782108103021c4a1893b0a96023c32f808110e202ec04240819286152c21484250101023e4a1893b0a96021c35b83a3012a21c2043c6b7000e250c29b81990852109c4828ca3185e1524288871f10e23c8446a4085800e150c0cc8429084a109c6af408182e228d43ec850480cb15d4065854501a20564032407f899a159a034c3d52189001e003893a806f43cc15c8a92800f212c08e8037000d00263e08114800f01fc04080851286152c0038829105e1afc2648423084e158478d87c1010e207a003c54b00fe108c213800712161354004819b00d2158478d87c11146021e3c683d52226121a034c85f0d6e1ae406d89190cbe0384314809c8013152c0348fce800f152c0048007085215bc2b98425084e0ef408586bf025a036480381050f7e1f041c787950f4e3a7c78a8a510a021a8419481730e0e1f8c30b84d501f2041c25e4085810201fc21184271cce02940428835124e021c2658486810f24cc21184290f161e3c40587a109e2193c32a802111da25243b584e50d6e172448040858102399c052807f0846109c2a58085010e20bc26484870f1a00843e080df0ac1021e03f808709a2152c2148427011e034c432408f9fc2144c212842700560fc405781ce810f152c73380a5084610a4212842709aa121c3c5878f0f1a1e9c3a887a10f82194c0cd84f10ac205a432786550d6e00ac3b5885a810b152c0528423085210942138833124a1354243878b0f4e1d44280819b02d203f2040c07f084610a4213814f02be05840428087010202940d9808f0a96026c49284d5090e1e2c3c687510f82066c2b0886901ba039a04dc08f0a960fec095408f9266249c265809a810b0584042893311da244408c86b70d76252405e8136810b0584042815f029e01fc2118429084e152c08f808f121a1afc803843f18c5023e2a5842308521094279879d0f3e1e9c3e08a510cbe036c047856109aa209206dc6b70d7e1ae442f83a312310216493890b124a055c472408182c2053c0438081124e2494472854b0232021435b86b9033624b41418864810f058441a8833104a046401080de81030584040893311da140c08c40819dba144c03f8429084e152c26a8081010e034e0cd85fc810f152c43480d3021102061f88189039901fe29a853f124d01f60bb817d002100de08e807d006e14bc283850b0a6a3acc0914037806e05640af814f084610a4213807f09e61e743d187a50f4e1e443aa8127014a0324040886501b6214a040c0c901720294097804d1fbe02040a88087124d049e0b0815902be053c093886d11da04c404181190caa24040c386b705fe1754488412782c205640af814f084a194c0b48083024e1afc35c885f0213008443b4083825e203203fc93310d204bc0988ff511fa039c49b8665021100de2148425010624cc43489250a9601fc73381b5006e24341ea81690d7e22b42808ee321e501fe06180b900fe0202041c083124e21b40ae80c30172021c03f891082bb108c2149107036a23b41ea8655115e13c47998700810f108c21380a5019222bc30a88cf0916256489040838106152c21484250102441c0da83d5010e1ea42808169006e217c42d81578d7e0462043c42308521e7c74f84f10caa2394470889d0d7e43ca040c54b014a030c05c80c9010201342288087121624b445488c70d7e042412d8631057219940128c2b11f1021e21180871146225445b86bf0eee42bc3a240878846109c30a848b0f22201487983530d7e2462040c423084e217c42988650d7e0202041c423085210942138fe11cce144c05280c30172032403f885310ca1854245878b0f221e9c4028a5106a6197c388887680ff0134015407d823a155c0cd84230852109c03e8eb302c2441c2b8852f014a030c3a8808701061e2c3fe865f02d205c403f8151021622bc06d892682a3108c21388a301b6242a03fc3390a4a23e425288a080fb155c0cd84230852) (ReplayFast.packedGroup 6 0x6641798ae8861b0df41628093063908465348bff063228ba0cec2c503421b241ea85710192144c14b81b507420672078cb6714d20b1457483dd012228bc0cd80f10d6e0e140f1830d16422d8c18b821113e50c5e1c282c50d9205ac2228b5d074a10d45a540f1812228bc29f8b8d100e202437c877501e102461c2809081e32ba41ee82c50a7e0c64590822f13e60c5c0c880a501e22c0a117c3d50ae203245ae822f16050c660cd8ae9058a0fdc2f9866d064e0c6418d432785e627ca186c5f306190c8e1fb8b3281230b147fa845117fe2fa407a80f302ea024218ec06311850c6e16286c907aa0324289829717b61ad218cc6c90a263e4c35a402d805a2d9a0f1c6751c1100b65598ae907ba0ae412d8319145e3fd42288bff17d22d8c07180f3009a154c046846d005a1adc07086290e8e131c653402d84b60ae401b802d06aa078c534828f04a50c665748aef15660ee415c825b06361adc18e84cf08da03bc5a5831916c50c761b883f703360f74104c66d1e26328c314854901de424410482d519210c6e15c83dd0a7e21f20b1c08900450246048802282b7056c0b18022861b3e4c78942f38ab611b42a08f210e2e1d3c5b184e116b908461dd8557146a05c438b8d350e16053c18b80a514d20844581803d05ae0d5c06d420b858a07b41bc820a850f11b40fa87fc84fb311c87941f58aa6447a0f4c2b7027902d612d80b481e30c340e9860906aa03c20e9c1ed1d7607d4143863e825b0bcc3b040eb802206ea059c19b05b2185415c825b077a0f7438b871d0e723a7c37681d304fa327438082db01da03ac05985a5025a1ca40f44319898e22fa16cc3dd06ae0b5c38d82d880ef0ae41ab82d700ed0c5e2a08cec84230f4416281ed1d760c340fc83a704210c2e09f800a860b1384251865286071afc59642ff8d6e30ba165c2cb0ac50bee29a8b8c85771b047898605057505261f58c430ed21984331814881f30d9407c42f59d3a0b661dc83dd07390b2e28787be85870f2c6b4404f8d7227da024c3f30cda35a41b58c6e80030f440d183f506ca0b8486f80490622196c28e8001008e013a10fc21f22a10aee5cd86350bbe10ba155c6290c150aa65188962810b154440e8084854703bc52f429b87720edc54341498dd60522027c04f11a10a662a58f1a830743a42e4401d8992199400e40958eda02540c14295956a1af454a42938d722ad2047c3c90a66023a146c6b915d90a2e3cd8206816b0f1c30a864d016a1c243878c7b0ec21cec853428589a20432141c3eb0b8d0a061e68277858e402213ac63108c508f6299823c84e318c4519426fa1e6280a11fce05054a038c70282a1047d08a61648e94844f134411340a38b22028a031c37b00c5087e1148103043d084e264821284db134445d40018616000200dc379003509a60ef842081fb0f2c07e41d38772074a132c3df1109097635c869884b3038c012425787ba0f6c55e425587ba0f841ef8a0e849b0f741ef8a0c843b14d410e418789a2061a124c3e10c6214dc24942478a6e0eec201424589922cb2121c5370a6626f211cc3dd047109068798a88847f04ec7218c371be508f678d90f30c2a1434850423b8a6a159a11cc2b90c2a009a11bc3d100b508d61aa8233856e016a118c3dd0572060a117c35705ae303a116c3b90ad100de1de80368457153c316418f8a6a063a114cacf05762a52113c4c9130d088654b9111165d087e43d82bf14f108761de840284331f0402dce9f219a016a0b9c64b02e5084e2a690c2842316c418b420f85f23542106c37f04a9082e31f8eba840f1ae45354201912e1a841e189ca83e707cc50641ff898a06ca0fdce9b0f7e1fd20fcce93052907d60f68bd31d7504362a885db0595028e011810d014507ce0368a3283e3135456d41eb8a6e164a0f2c6b9165d078635f898883bf1afc35c8b4083bb2b3c1658a1a83b737dc40a41cf82a21bba0e4c5370a62275a0dfc53113d506f638687c083731c5c74d876d02dd06de0db81b908b214a20dcce3308ce35c20dbce251c5211846b741b38aa22c120cfc603014211da0cec6b109d2440466b419786ae100a020c61b0c320102000c0010605064e12f829883230edc3bd410d817e04320c7c3bd0d0106361d08c730b21062e15e8a0c83131ae451941878992265206ec3e901de03720b9c591076504ae2a684c90031048e35c899c822b0fac06e41138d7e1ae44c5401b87aa006a02fc3bb00bd04360678022820f27c46598b5a801f2664007810715ca0aec558410796c6041c09583cd001e0adc08489c914cd041e08a812b001e266409183cd056e27bc5158a67020e27245b241078aa214d41f6810d04a2044c08386dc822b2d8c095800f056e096408a812b001e048e15b866e822b26647448123022a28ac2a885670f7e3a6c6108ae482df0ef438688aa802b05d40ac80148257003c4cc8ae5057a2ce2093c3c10359048e29d853f1699003e09183fb001d048e5b18b390256266409381231331049e35f853d024d048e2af8eab02de0f74091416b87aa0d0a095c999077a1afc095816a82df1afc1de816b8a7a10120b3c5d51dde0dfc167410b89be242412940ad9d961d8a02dc70b1a2d003e02d800f167101ae38a8f20801f003c4cc806b16ca28ac1f68b630a6a042437e84d10d9d01ae1c1899907e6)) (q (ReplayFast.packedGroup 6 0x1f02063c02503820094013855f07f230344ed898908122a52048c7bf09a203a4287406383da0dec12783af1ffa018a03cc55f07f2031c3568079014a094c1d7852b1ffa064c31a4025804e0094048814107e208a4535414187d6153c0a4816907e208a41ba83cb08361adc0a086a914ce204436b887f14c905261f88ec506ea3f7c07980f5024a0b620a0c3f11d8a0b1c29a83eb056e0dd41e5841b0d6e01140a0866516321384115883f0c621d144078813151e448c3a1831c82830fc41148a6681232d040488113899a2ca2048c05113b614dc59d81df0c5900960138113012200944ce8141197e00945354141804a102455a4025804a32fc0a08962804b05041f890ed0d6e3b1415b800f0a6e06642a5896b132e096c27086310e8a0094407881510c21e4c253856082830fc487686b700d902460138b4103be0242089c113023627dc08d83f121da1adc007895309a21d1422a854b0475046e1f890ed06ea3acc05f851306763052089c11b13b60df480a80bf0226079419582948237046c4ee89510282276410c89cd0b92204c36c863101d213044e9414190aa26c208dc37d202a02fc08d82211315046e59d901506fa02fc00781611192144c755811b202a33a4113856082371efc3e0880b1d3e17241208b08818f1344074811b066102460368988807f0fac12d83c50a6e066425b8493188609743df87c10f9218ac33286110ec21c2c0eb8149028206aa013c03f1572009c01f80c70d7e02440a58ff515fe060c54280691395060e23684c90a9a038c1ee82b904b60aac3a3414b804e00fc35f809100ca272a048c03f004e031c0a58a850122294a0a5c54d01070f740ce406980d21b240b581590a2e020a063c03f1a960fec3618637007e394c3188b06807f00fc013814b00a2090c02281f7018e27044de89bb138e152c35e818283ef01440d186950abe3fd422881750c16151c7d2819f18c9052e01f8027029601140638ff508a22fa4079804d011a0df41478ea11495031e02280c7036f2b9425b815b8f7e202c57685c91589052e01a89c4818f1af4576404587ea0b848a1836302f62e0c08782f2807f009c01f8ff508a203cc026837d008a07dc3438679074501167fa80f30abe1144026837d0c16014434a81a302b6031c022819f0a8e052a0adc4511fea03cc026808d07f2157c639815b17fe2fa41fd837d0a6a0a3c7eb8ea1059a04f4401854d098a15843e087c91d3e1dd4208864f062a19ec0db823115410a2615c89b684f30ee415c8278833b0ae401c403f87f6077c01f802707f6014429a819d0d8627dc1de837d0c6e394c37e8289014a37740d6428994d6092616281d280bf0eec29b805f10fa120c78b403f8d7e009c01f80519d66441c06180b900a106761fd86c3033900fe1ee803f0492034c4fb4249851226e201fc3bd007e092455a403f857214dc1ee803e858319942e487af10fd05764b984af12c9028622881751fea157c34a81a30a8a13f4050852d086216042c3866902b9072e2048a84804f009c55c86bf039608641be80bf07a2003c4e28ac507b60cbc15b805b05810cbe1de832e84672bb456281db0b9108661e8837d03460fd417085cf0a3a196c02341cb92ee29e429a86bf177e2b6c80a89c510e60f841ed8aed0a4e2b120c7c4d1031d009e0078027067a25f2013c027001e0f741fd837d07a202fc19b81e112a6258c0f6836d132e0adc10c86a2819f1f041198f14817f058488388c9019e02fc289804d039632ac0ca433d87ba0af407fc4d10fd5009e07f897d01fe0ef41ee83fb03c2087c2028027111a40544a9854d1c150cee34390150d96441a19bc6bf077a0af41ee800f065f14d4197433380da2c1a198c4d10b110cbe2a58f148603268c1cb836707e205ec180834c82f31e6c049820d1df603d40bc8fde86331adc6178268841b1a3c10643018cfe1e6a098c09302f606540ac815f02610bc61f490bc85673db418c41fd9bc207f43fb41779f2615dc769402d865e00b459e412d87ee19b41b88177197503c61e18e9f05e100b6581802d056603c416280cd06620d5418091431d5605ec09481250a26147c0ca86df224e1262078c2b301e200b40328ab315d204b4118433181e20adc5f28386825b1dbc74f870b0eda0edc5598ae913e60f7412d81991d5a04b42bf42b38f9e0edc07882b717ca1012104c371069a0e5c5fd40f1960609a435b82b710060b14078845101c20e8c61781690c52197c5dd8ab315d22c8412d83370eb21d0c15940f190060b141db82690d6e0adc5598a2f15d209340cd825b01e20dbc1fb820881e3200c16280f084f71a7413d402d805a0cbe1648a68856b3e943a4865c81e303c4517414d81260ad2028c04d0a2a144c0e681cb073e03d4097805102990cb60ca809319310c9e40787170ff10bd61df825b05e90c762538f6486370a0c40743198ce207f424f40f1833603c218bc46d03e90bd6318882685e703cc04982d982b6065212cc3f51705084617a8f20805b00b45aa40a39d56450c2a4825881070324097808302f2028a016c02d0d4a1b0c1348210845f0f843e5405f8a82017a108cae90d4a067631b879681e32ba45598b0305b22c82016cb3d005a03c45b3860905e629a40cd822f0d6e0844574819d064d08be11782f3945e0244534422f84222c8429f822f13e6) (ReplayFast.packedGroup 6 0x6a0cfc7bf0f82202c74f90f3142e28842e48a26833b09bc512419386c606720c7c5510aca1efc74d8b27034a0f9458d41538bee25c20a5c3df079215440cd856514b22c9c3e0870b1d3e075c0d581ad02961a7c350815301321674275800510c21f84238846d0c2d06161c68ab4828305c41324045833615943df8e9b07da124c1d689af008a069209dc9a712ba44ac5024117899a298a073c0e7092d042689b81aa81b30f1429b81aa817f04ec248813280e701cc05f400d87961a5400640b3816628d203ac051002e01d451583e90aa20f2c06c800f058e0dd40a082771d8a107c1cf83f30d6e27bc58e8b650c42076c0fd83270c5e070c1948dfe81b3014400b807514560fa40cd83cb01b20dd40848ab104b607644f78161220e029408b40d9802e014403a8a2b01b2042635b90ed07e6042206ccb5307d215440c2800f0a6a2ac44f780d90ac9061687b800e822f43cc1e38615022d03663e0870b0f7e3a6c1e28d250356029406c418389a2059e29a810c82b7312c3a241498a9e133431641478a9e256c50191391349045e3fe88050ec21cec16a811704fd05062b8800e80b70f441de87c10f9206c402d40bb8a6e14c44d04075823e01d2047c6bf143501d60288017001e2ce451583dd0336154405d8b5306fa0ef411c8ab107a215c44f7805f011e0adc74d807500b607142b58b650ede0a7c0b482fd1a261d8418f8b1c817740544f7837d01762ac4066824914cd046e26489e681f3029413c40cf899a287202eca1b0572280a028cab90037005c00d8051019e0f2c1be8535051a2bb42a7805d0ae20b1c4e2805b1e5d01765068aed051a14d406783cb001e017408d80f90101046e1468a3b158901760078a3b023626fc02e8abe82370fb40cd854f0325033e5068a79019e2bb41e481a90aa20a3429a809d0aca046c56240d9829e051a067c28d138a40540b08e67014a2bb42fc83ed0aa214d42b383a90f7e197c74d81a515b605a411e83390291014607e801a801b0bf43a984190576148c006401b80a2059c567801b15c2033c2b8815b1389033e1be800f03061a8c170815b0f823a7c208864f106221444d4401b81b2005c0288167159e0954507854f00a20df400d8571019e267a00dc54f077a01441be8957031e033c12e82b712aa267c30482a70035036600b805102ce283456783d101b215c40a081851589050617e81690ad6050438b418587be14d46268ae48307003c1ef85350d46056c59387c102e23a7c4dd841102c2193c2378a4081b3003c29a83df0305033e1de83d10a6a033c06c416782ce06120cec2e107a60584883807d80fa0cb20b6c3df077a15440cd85350d46189c10e8b270f7e1f040b8816d1d3e0d6420882fb0eba194413382de82cf2b3c1ef83bd0a6a0df45708ae502ce1a8c17086270f821c2c74f841105f6193c4288a790c9227120c9c6a309c2124c30387bf09661d4204ec5510a6a09742b287bf0f820274385826b04a1063629a838c830b005c506418382ce336c17e4179839e11f20b3cb2702e22b1202eceb30a3205840d0837507960fbc170869700ba400a0adc3d1077a0f7c2a885350aca189c12382350f81052e02c830b0355052653a8a3514dd051e1ba83cb038607140b480e3032a0cb4044808d074e3f0c3ef414181f2271208dc7c10f7e0ddc1e583ef05c203e43a089c680a31afc567404589f215ea013cef90661005e013801702362ae40288045159e070414681b71389046e01380171572050456783f121da003c35b81c10236051c10c89770a6a152c0f8815b0acd051e0a389c482832b3c0a08147043207041f890ed001e152c35b8232828f25dc1f881c121da1adc00783cb09a214dc2a591330ace29ec3e081db01f217245374141a02a2712073cee72289024610b87b2810f11440ba855f1fea1a540d180c50d823c7c701819f0a8e3192012c87f227e084a00bc0870282005c01286c10f36294a043c025160e050400b8025018e02440438745101e3a7c54290f315fd02460128141018e005c0438025002e050487b89cb033205043a2880f1d3e205c31883eb002e18dc01288f1150a2c0412d83c50692225c3b4859d0c82183404890c114a6024c1808179041a2bc42de85f51de2178c33281371d023a0c3ea84491fd102461648a5280f3039c8044017804a25f403c8025004e005c35b8af70706334a00bc079004a009c048801715ed042e3608a4c81d3157c1fc86950183068c0b583d5002a3aac6398307031a05cc0da83b315323e940a34091804a0cca03cc02512fa009403c80e90d6e009c0608af680f301e4013802515ee11440b4800f0abe1b0438880e10cbe18a4268854b0a6a02442b040c187e2059a03cc149004a03a403186230e6e13442c640638706018c16783f121f215140688edf1fc20304604804d00f2147c7ef868f0f8a042a0a4c025004e2be442a8a7c802f0f342af87531e3e1b04388855f07f21a540d18b7104be005a004c5370a9645143858008828300940138af681d3072c4e540c78d722c1a03cc18518d23f7a031c3f10c750096013802500c6070403c40bf80de3f4c54c407988a23fd4079804d011a01145f4837d051e3a845304063804a07040638027004a0df429380bf131214d45f489db01d2200c19887c30df60f440f68063056e01e2074c3310c02)))) (q (q (q (ReplayFast.packedGroup 6 0x22640bc40f98aa214dc2b287c11d3e1c2c1ef80390c920802075c0070141027e385809e818b06fc054c3b7028e189a050c03f1429027e32b812680ff00fc57b406d99662cd2031c03f1395015e3268afe806f152c03f8ad4803b2c940a48b0e800f001c00e80370056015c5ff800f0a96031469e80631e362ab2031c99115462c4459582bf0c4900de0368007003a2ffc02b801708a205d47fa812f02be0fe42af8c730022399c0318b3502ca0d5c01b8aac80db001c00e802b00ae2d3a031c007003a00ac02b8a73095e2b5a02bc057001e018c2a581b1002d018e003801d00ae003c062845117fe00ac0b48ff501c6152c00b853103b205740db898312d2302a02bc007003a00ac00b80570a9a04ac00c84cd1689015e02b854b000e007422881751fea04bc04683f90abe31cc00880c5002e00ac5ff8019098a04f415b82451816059202bc54b000e007422881751fea04bc04683f90abe31cc00880c5002e14c4015816901c62ffc0db854b157a2b2412b8357003213b426281e880570194050401d803a00ac054806300ae29cc60d8ad680c72abc5a8911115c5015e08e88551545007607580a9000e00ac00e803f00c6027c268806d0a6a015a075c02b16c102a6015801d132d027e5658855152100ae00e802b013e03ac6a080a9007e259c257897a813f001c015801d001e027c075c01709a202a204fc4e1002e151404f80a31fc102a62a78018813f18dc10f82d10d8639c43188976805700ac00e800f0a96005c0c3801880570074003802b013d028e0a7877e813f1534007801709c2151400c877f09a2053c7f0898a8057003c270854d0a8a14c401f83fb053600ac755851f002e027c1ee80a319c225b4276825b0ec6195400c877f05ee201413d84c50e76182407c849c814700fc14d8d011e29027e0d88978805714c4015801909a213344c7402b807e0a6c4bf8a8715e60afc449401d803a2ab4003801d15c2005c03283bf16c20a7429a8144803b001c0518065003a2ac40548016803b005c00e8ae5116a2d9200ec0070146005c032801d01d6005c03280ad095e2d5a00ec0070146005c032801d02562af200ec09f000e019400e83cf07e2005457682c102d200ac7ef815f025d0076568801d1591027e00380a3002e01941db8d2d013e043c5578a7315562a8c54587450cca045416b8357039620441508334821f028c00b8065021e2c5c56e8b4d06ae00da087c0a3002e0194570810f1636227c588410f85720edc1ab81cb006e2d4204fc007013e2ac4051801700ca02a608780a8815b02b42e4410f916a04ac55440a994f629c400e8a6e813f001c0518017013e2b9405488b5163d027e051801700ca027c05480eb895e22d458a40a98572302a04fc0a300ca027a051ceab021e0fd41b8851302622e0c1cb82e701d5027e0b28aed003a2b6a041c3dd057a10b203bd13513d5014e01f8a84800f01dc0298007226a2ab2036c06d14e5001e0298007132d01de4f58053802e14c42a686d4800f001c03b81ad00a62d6403b8053000e2cd400b8bff15c20f742a58b1900f30d5c123407793d6014e00380530146005c659870b0ede2ffc3e086a303b62ce2029c531000e1534029811b136a12b44f24053800e01dc2988ff501e61144026808d02ea0fe42af8c73002e014c0cf407793de001c7fa845102ea05a41fc8bff0d2a068c01f86a30f7e1e9c43f865f1532027c7d282e907ae0eca003c01703ca14dc1e080071d56450c0bd83f50a9201dc1b485650f821c2c0d5814f032a024c092807880ef07940ce80770a6e09d45704077800e3aac2a481e5033a2b8c5578083166d001e0f28199002e06745b08007162e2aac0548adc800f06740f28b610a6e001c0e78b4e800f06740f2807703ca14dc0034077802e066403b8b371596064c5484077833207c45ad8b17155601dc56e41f196c2064454580d3157d06462e48e8b032107964f5819d833a005c659870b0f821dc20edc191158208c4546419d802e067443589c683b3152c0db89868237153422881691fea038c5ff811b036e021c4ea411b88a205a47fa80e3023606de264846d0ac21efc3ca87a7097e2f3443f411b802e0fec4d981b702361dca0e7c54b099218b457041cb86ae08ba08dc793023615820dbc3bf137a27544e782b906ae1002054c283015106c62688018835b028c360879b14c9028e05186c103431e6c53340a38e06005a003c1a10332001c5b081ad155a096c31880a3056e0c0453241ad96c206c400b40078342005c0aa80071d56144c0d681b683830b9c09741ad87d615340d684e10dfa02b435541ad835a1d12003c155036e06643818b1d15620c6c00341b78f0e2d920d8caad16320bd45ac41ad82aa203c40a870b0f3e448c3c98c3b09e611ac2b080a50866131424c41a195c2005c0aa8ae50f0e005a0cfc54d0ec6201c3c98561098a04f416489ac833b27ac4fb8745101e3a7c3b1801683272cc417a8b0a828f0a244e2413b82e20b0201fc53505d600fc0d681a100ea152c00b801b0aca1f243ba8231143500fe0d681a105d601d42a58017003604ec07e8565007e40540c9819e807f269401f8a32827703f40d082eb00ea152c00b85650f823a7c09d9015033904ee17580750a9615943e0870b0342005c0a3813a835b068417580171405068629a82eb0546) (ReplayFast.packedGroup 6 0x8c29b84d90bf2159c0d980450f82038c04f80508053000c00282c701be0f3431b8ccf003a01ac26c8e42803b09c45064005800a0074011855100c5006e02889f515c1001600e801b08f20f7c01183bb0aa214dc0cc8029020600dc15b8735080a1db43b78e9b0e1615ac0e28ced005e026400280b6806f00a4011801d003611e40018039098a00dc029853700ba01547908afd046e1c5a029c4cd15a900e61ef83bb0aa214dc0cc8b9f0bfe159c3df87c11d361c2c2b58ced1d0a00bc04c847d000b1bbc0eb80048037008c00d82b700720f7c1dd80bc80730f7c2a8805f15b5006e011800300da0f7c02980390036016c25b405380aa01444fa84cd00a501b62a880230a6e00a42b383df0a6e019c0a540398992133457d403787be008c1dd85510a6e0d5454f91291925007600e82b7006e286c2a680cf004614dc68383dd141900de00b80370a9a044c01c4037803a005c0368bff0046000c16282b7006e0f7439a815514c900de0118077004614dc01b8ae480db008c00e801707820adc0368d2d0e6a10140aa876d10162b843a28b60803b007403c8a1b0a9a000c0118a0d019e0f7429b856700f6016c50a407b87ba14dc033856680f3000c00b8ff508a203cc07a8175009a010c046813d098a01e42a6803880f3023409e84c5002e008c29b807507ba019c20340778f82019c38583db19662afa03ac54d03d62b8200ec01d14360074011853704aa283413884931465007600e8acf1682008c29b8149165100762a68017004614dc0368d2d00ea01e400e40759a5a008c2a683c10a6e2b9403a8197158d01d60c88ac480db153401183710a6e450c0bd85650f821c2c742814f032a024c04681c104b101ae2648a2480cf0f043e08be10f910166026807a80ab0eec1f485511e4203bc38b870d153d014e56980851685011611f81b2804701140018e890ae2008c0298055010a04ac570405595b62d3c035876280a701440428afe80470114001857100d2008a022c05313d601144f0405380a6014429a805d13c1014e00b89a4808b1534044403f8a760152014c2630005006e175807480330bac00d400787c6036a001c007155a01142988007000600640108029030a25aa014c007008a0064001802121ee2a9c55a80dd14f10066003804500a626dc1e0803e800f00640338007000601640108b610052135c5a44067800e02a202cc00700ee00660038019132d00fe298815500b1001e00c8067000600842988007007e003c05d8a2d001e01b450a406780ce006405d800e80cf006401f800f0a96272c89c897c80b315440844019808a15442568018808b001c01f8023819628aa00cc023008a00fc001805921ee2d3c2a8800321ee17e400c4059a1ee2bfa022c003004643dc050402380060e0c011808b013a0fbc02c85510a6a019c4fa8b61008a2d62033c9eb0aa21d8c0338806813b154400183830a6a0274360879b018a15940de8e22818b066c41f83e513d60b5c1df87630ffa1d8412d89a8813b0efc2a88535018a27d42b2818f16321f040b8809d0e16041a062c83f13ee27ac09d89ee8117008c0018383007e022c1f986c10f36106c1cb80c5009319b47898049069605f440040c58d8201441f4879b07e60e0c29a86af1c462c9c6fe832515e1022e01185510a6a00fc580806d808a2c1a02cc66d0d823c4c024879b1ad205f41cb88010695008e003803f142a269451587031451000e01180031529015e05d8b348047000c59c8003166a152c00180230a66001c01f84e11436066c57b808b21e63c6c23d87fc80531544082402380462cb4001c02900ae0314029855100062a7426980191555000e0148057018a014c00180bb1535000e1de855100b214cc1ef819b09a62c9c03680d10cda000c27c85e681a302ec58c406d8a660ef455a806d14f1031601f8029004629fc55280bb1545022e04590f2805300a4062855109590316014802316a6008c0628b4e8053008c003803f0052034411c8a0881a3132414c40cb945202ec50a402980522882050c007144900a650880bb143d008e011800f005200fc59a80bb15ed00a60508023043e09b401440c582da02ee21d86a281430284054c0071451028601f80070046256c2988a150ec6092c4034089899a0062011c0230a6a153401f8b350daa2bda01cc0191669008e01c8bfb07320ed42ba815901a2032c2a2800700ae15441ef85350046038c0e281b31d3613143b68405056e04f404484750201008e7e180a1004613140448f17056e04ca02bc0070a6a015c01f8a29142a195412689f881433f0c0b1813480ff0b5c1c98a3480db2e7c73282a50ce5018e29b85650f7e3a6c7908ace80bb0fa407784cd036501661ab814080af0174506403980ae00e44f18007007e286c2a885650f821c2c02c8063152232cc53e40638c9a0364595815515e901664ed80578072278c02c85510aca1f043e4877500ae05bc054405793c615943e0870b007e018c02b8a8480b300e44f1800700b2028201cc0390392001c50d85510aca1f0438580bb00da01fa05dc9db007300e405d83df0aa2031429b8247037a159205dc039000e02ec02cc05906121f043e4870b0eea32cc5008231140d016600389a4807303ac1ef855108f200fc0318537007229642b28b270f8201643858e8519da04fc017809901f2)) (q (ReplayFast.packedGroup 6 0x1456682eb12ea00640748a7715be000c15f86550a7600ac56c8b230e020e44143402180060064002803112ea2ffc06b4005800600c400c83f115be00845758005158643e435b80ac800b0f3c00c80051ad100c6001801900620fec01b80d7133500de0018bff003e088c15e81650d6e302c5ae4031800600640d48031003e035c11186b7000a20fc00a85c9101e3a7c019c763002d00161e78ccf000a450a018c00300422cf2017c00314d100a62aa90ea80330064012c003145d006600d8025003e155c1e18018804b000c517800315d2000c00f80e504461adc00480170ec61ff474d8baf1642000c1f480e50aae088c35b84e10ec61ff474d81c702d2028c34b83831cce065433f803b069d007e001899a8037000c57440198006088c35b884c802f000c5ae401580062d9a004c0031679001675585131dba1f1433f801a8007000c0048019001d000e0028031001200640018ce70012152c69e85670f7e13746368ae1062e2b6a002c003000a005c57080151389000e29a800904ea000a00dc17b1fb1005600480148007002400c8005002e003c05d800316c100560148cb2800b002400c8003001200140f9895b000b0024002818d002a060c002c9770012160c002401580062bb2002c99d0007002400c800300a200141ee8017002a003c4ad818b01fd00560018051000a007c00a800300a200141ee80090a6a2c9c0b482fd1fb90056002800300a2007c4be4005801200640018017004a14d450d800300a2002469080251311000e01780030012009400280150012006c1ee806701ed0056004800f0176265a001c009004a00140078535076e152c001895301062712001c0090032000c00780151d12152c01780091a7a14d42b387bf1d3602ec5148a6d132d00be0048019005d000e1fc855f05d61a5400480c1000500be012802f001d00c60048e89000500be004805680531c2c4454025a1a200560018009804a002400a8017011d009601484d1001200940f04029804a00240f080150a6a0434028400980121adc014802f09120622017c029004a048c29a8015050a0142014c0fd0013005406380091462294a004c02f0052009400a80c7001e008400489ca805f00545424029802a00944be40278d6e0b0a00ac01503be0054012812309a2005401386b700520e042ea8189051a00940b38122805300541034027802a0a3400a80250246013c35b82071eaa1024149401585d61a5401780270abe1adc1d183f9185e00a40d183d518e605ac00a8172805300a4012800f00661afc0f78b34804f00a401285350d7e078401381dc805f00a40178025001e152c01b81e10a6a1344073856300661f04015878d14160c0a017c029011e00bc2678029006e009410f800f07ca0b5c0cd8029146a00f438b8b89159d00be01486b71e2618a40478037004a087c02240298d6e00a41d1865f185e03842af83f305d600941c1810b001e107c1e684511fea31cc5f4817702d201cc7cb826101f62dc404b85fb0af2080c26f826d1be639046f08e171c62363c0ea85a103ce0bdc01880610ba21c840a8813705da0be427381430c8500a60108029005e26940c189c4805f0094007802f0a6e0094136810d00e900be0f78a2880530094154802512ee256c4cc896b04b60fa41df86b7005e00a44c2402f833601fa014c97712d6256c78986290b6a0adc6e84025804a00a435b81a08053047c012c025005e1adc1454025805e0fcc35b879b0706106c1cb8049005e1adc014879b004a26b401c86b707e6430416382b721da1e6c0258a530a6e0e0c51e83e90332096c02980b51e4216d458987170c521c2c5c480f11c0609442bf82ef0c12144c28f82b31949014e1f482d7146a2e2438b40298f36045c014404b8d6e1e6c4ff402987e643b43cd841d002e0e8c0708ff5005243041c18fc501e6048409482b5010e044424d81fd0096083c1588a6280732834562805103a22b82017c02f0632023c35f8acf1e423a6c3df802500661afc29b854b0226158a017c02f011e133c0b88025006614dc1f285a3146a1c6436b8717004a00cc29b81990a960c1401c402f84d23fd4228816904d21adc07086290746197c01280330a6e038c35f8113005d011635f85b5159d00e635f8b34806f1afc54a40338d7e276a017c54b059500a603783a2804b1adc012828b03bd009635f802521ee01940479015166a14d457b84e10aea053c5fd839521ee195456784f501de1e7474d82f1175e05a40b2866d0411009601080250ae20df42db86bf0c460c0c59a8a95048a2ca430a843509b239ea012c6bf06062bdc59a8025011e066c27085330a9611b401480c907aa06d40a786552065009635b8451074603847fa81690cbe18a407180248053066c299846d0caa07d454a87fd0e01008e0cc880f101602ba00ec55f0645006600180230a6e001416383cd0706105c1ec8029019a007400c84c50272038c30340198006001416383cd01be0e0c20b83a1005203341488297005e053400c82810126086c011801d07b214dc0d98637006500be011801d0006001416383cd0706105c1d08029019a0a5c1ec8537017e04f407181fe803b000c00282c7079a0e0c20b83a10052033414b860907b2037c6678023112e1ff4405801d06e628ca014c029000a000c16383cd0a9a0e0c20b83d90502) (ReplayFast.packedGroup 5 0x12cc157400d8d6e4304134400380320a0c0104001800200640068003004a004c0048011003e003c01b81b914d9004600180250ab6009c0118037000200b40018025002600241ef800d0032018c336812d002e1d8c3fe8e9b038607140b480e3069e00bc10a8093002204ca013c0130012000c012800d0002006400a80170ec6191400d4023800200760d480388027000c012800d003600740098001005a037a00ec5830029004e0018025003e00ac3608015001a017a001cbff0036004c01b8015001a000400c80630c6e000c3a28e1d0e1a203a009c01d002600c400f401d80ae0004016801507ea003400c80630c760a0400d8003006e156401083eb00461aaa006c00100c61adc015801f005a003417f841f04d1003600086b70056007c016800d1ba209a2006c0010d6e00ac00f802d1ba21adc01280010056007c004866d1e263dbc31480390d920072000c04f05c2007c006800900021adc13482ff1e26328c1fb8419004a18a42ef85231b52007601085b900350006027801f00c6000402a80368003013c00f800d00120b840318001004a0f7c035802700da00542ae81a5135e18bc35581690cbe413c00d8395054a18843b787b08003012400d804f003e003400482e100c60f7401380010cbe19b40148014800300bc03183f51dfa0814468818102fe013c00f800d00120f740218021012a0ae412d873f055e18a400e80008087011c02181d2804f203c40580268003013c00f800d0d86005400480030c6e034c6b18001004101be2ad81c280db013c00f800d00120b840318bff00aa0094024803707be0bf40b489fd00d71c5c74d80278c4202541e88020801b003400a802700360f2c170806300d60094009815b006d01ae71a80470042026c04080371d3e43dc879804480cf0184384406386de00ba030ce9b00a5017e2c1801a80bb011c764405b87a20b9432c831080af000c31b86c304d2394a026c24d077a0ffc3b68e9b00a60092023c2c5005d00061b082e107ea068c1e880010cb6147432c804701221fb201fc14f007d004e007801300ae3f7a009c0130172030c02640578026048408c401387e20f3c0da81bb0a2630540e680f302be004a02ac2e1220e05842b883d300f9014e790801a8007000c663402d800600b2028c00315dd013e00180d48097000c49f404980062d8a022c00316a900f60018b208077000c5a54039800627cc5b18003160607bc5ae4037800627ca018c00301ad003e002800e8057000c111402180062aca002c003000a006406a801e8033000c5814005800600c40028acd00422b0c00c8aeb0d7617244078e9f0ec62b7a00cc0030062))) (q (q (ReplayFast.packedGroup 4 0x6c01782b9012600840a9830d07a207b4461805300b617d438b80410e162f7c0fc400d800e00642b88035220e005c02280510c46030c01d843f086a38aa003c0050012000401e8357001a00dc00386b70022008401988090eea08b400d4007800a003401b8009000200f41ab80071cd6004401082b900350046000803d01920f540da803f002d001e002800d006e00240018011004a001c000803d000a327c004401180d20194070817700a2078a003c009000200f41ab82d7077a0f6c00381710091001e0378c5d000200f4003801a801b0bac00e400581be000e00d8015009200340028013000200f400f802b0d6e17244078037033200c40088001007a333c64b83cd0005004e00f802b0d6e000401e8a3b00490046006801f00561adc0248005006e150c1e48001007a00542e4880f1d3e1a7c3278031081a104c00880211dea00ba008c70b03320f9c12d80ab05061bb40d7891b0031003600a8049000200f402b80110d6e003400d802d0912004a008c01b00ae012400a8001007a0044010805d07e2004e16980248023000401e8015009217244098743101e3a7c38580570aaa0f9c12d83c704fa011487b80370332150c44b8ead0dda0a0c308860d0c9e0b5416e82db00320f2c189814f035e005c0538273016213840ab8861055a) (ReplayFast.packedGroup 3 0xb402382cd012608940078037004a00f400483db00420f1c15b871d0e2e1dcc385801d07fd003e0b083d3220e0c3c31f81950172030c1cf807105c500360028007003e00b407e8002800f000c01586c1001900160028007001b013c01586b70206000401e80090032003c16b8357006e32bc00b4007803e0014004800d006e0044009802f004a001c00c801500ce0076000803d003606641de857f04a2053c052820b0042096c02980ef034d005600f8005001200440268013800e0064001800100250046003801900060004008801387f2157c2288ff5175200bc0798c9500b10046002800d004a00dc00380190012)) (q (ReplayFast.packedGroup 2 0x3c0088025001600dc01a804501660122008c093005a11447fa8175051e3a84097400b8332001c00f8005001a011c010825b000200f400483db078e00b417582b7009608440308709009205c451a8717034e1bb407682db064212d4005400f8002000c5f4802500a60034000800317d21a54003801f000a) (ReplayFast.packedGroup 1 0x1070a00ba000c01b000200f40068009000e007c0028047004200b4001804b059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27387 : (runProg 6 (evenMask 217) (s27387,get4 s27387 0) p27387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h62 h76 h80 h87 h100 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s27387 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z933,(R Z5215 u106 106),Z933,Z933⟩,⟨Z1628,Z6148,Z1628,Z1628⟩,⟨(R u113 Z2708 113),(R (R Z7424 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4262 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1122,(R Z5436 u106 106),Z1122,Z1122⟩,⟨Z1937,(R (R Z6338 u16 16) u80 80),Z1937,Z1937⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7792,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4495 u112 112),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1335,(R (R (R Z5639 u56 56) u107 107) u120 120),Z1335,Z1335⟩,⟨(R Z2211 u44 44),Z6534,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3410⟩,⟨⟨Z555,(R Z4839 u100 100),Z555,Z555⟩,⟨(R u124 Z1457 124),Z5974,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2512 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3994 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,(R Z5279 u107 107),Z986,Z986⟩,⟨(R Z1658 u80 80),Z6214,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2783 u120 120),(R (R Z7442 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4323,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1154,Z1154⟩,⟨Z1976,Z6390,Z1976,Z1976⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨Z382,(R Z4588 u100 100),Z382,Z382⟩,⟨Z1364,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1364,Z1364⟩,⟨(R u109 Z2320 109),Z6578,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5066 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z6016,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2529 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4126 u20 20),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R (R Z5328 u20 20) u87 87),Z1030,Z1030⟩,⟨(R Z1761 u100 100),Z6264,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2902 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z282,(R (R Z4382 u87 87) u100 100),Z282,Z282⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5526 u87 87) u107 107),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z2002 39),Z6436,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R (R Z5749 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2338 45),Z6618,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3538⟩,⟨⟨(R Z745 u16 16),(R (R Z5109 u87 87) u107 107),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),Z6058,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2577 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4216 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5369 u20 20) u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1828,(R (R Z6308 u16 16) u80 80),Z1828,Z1828⟩,⟨Z3011,Z7576,Z3011,Z3011⟩⟩,⟨⟨Z299,Z4427,Z299,Z299⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5568 u56 56) u87 87) u106 106) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z6478,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351⟩,⟨⟨(R u76 Z497 76),(R (R Z4789 u20 20) u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1441,(R (R (R Z5849 u56 56) u106 106) u120 120),Z1441,Z1441⟩,⟨(R Z2456 u44 44),Z6694,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5153 u56 56) u100 100) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z6106,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2615 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R (R Z5229 u87 87) u107 107),Z954,Z954⟩,⟨(R Z1632 u16 16),Z6158,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2734,(R (R Z7429 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z4286 u20 20) u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1134,Z5443,Z1134,Z1134⟩,⟨Z1948,(R (R Z6344 u16 16) u80 80),Z1948,Z1948⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z359,(R Z4516 u100 100),Z359,Z359⟩,⟨Z1348,Z5654,Z1348,Z1348⟩,⟨(R u45 Z2299 45),Z6548,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4855 u56 56) u120 120),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1470 29),Z5986,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2516 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6236 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2787,(R (R Z7447 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z259,Z4335,Z259,Z259⟩,⟨Z1165,Z5480,Z1165,Z1165⟩,⟨(R u39 Z1983 39),Z6408,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R Z3234 u61 61)⟩,⟨⟨Z389,(R (R Z4606 u56 56) u120 120),Z389,Z389⟩,⟨Z1370,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z6586,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3495⟩,⟨⟨Z671,(R (R Z5074 u20 20) u87 87),Z671,Z671⟩,⟨(R u93 Z1494 93),Z6026,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2549 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4174 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1034,(R (R (R Z5334 u20 20) u87 87) u107 107),Z1034,Z1034⟩,⟨(R u39 Z1770 39),Z6280,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2933 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z287,(R Z4388 u87 87),Z287,Z287⟩,⟨Z1244,(R Z5533 u87 87),Z1244,Z1244⟩,⟨(R u39 Z2032 39),Z6444,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3319⟩,⟨⟨(R u65 Z446 65),(R Z4707 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),Z1407,Z1407⟩,⟨Z2382,Z6654,Z2382,Z2382⟩,Z3545⟩,⟨⟨(R Z771 u80 80),(R Z5122 u112 112),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6066,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2587 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4227 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),Z1102,Z1102⟩,⟨Z1837,(R (R Z6314 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u124 Z3026 124),Z7641,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u39 Z310 39),(R Z4449 u112 112),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1304,(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),Z1304,Z1304⟩,⟨(R (R Z2133 u106 106) u107 107),Z6494,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3359⟩,⟨⟨Z512,Z4804,Z512,Z512⟩,⟨(R u76 Z1445 76),Z5874,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R (R Z2460 u16 16) u44 44),Z6770,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3596⟩,⟨⟨(R Z907 u20 20),(R (R Z5173 u106 106) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z6114,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2628,(R (R Z7410 u16 16) u80 80),Z2628,Z2628⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),Z5238,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1645,Z6184,Z1645,Z1645⟩,⟨(R u62 Z2752 62),(R (R Z7433 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1142,(R Z5457 u106 106),Z1142,Z1142⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z366,(R Z4535 u112 112),Z366,Z366⟩,⟨Z1355,(R Z5673 u106 106),Z1355,Z1355⟩,⟨(R (R u45 Z2312 45) u61 61),Z6556,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3456⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4869 u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1480 29),Z5994,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u113 Z2521 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,(R Z5306 u112 112),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6248,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u39 Z2807 39),(R (R Z7453 u16 16) u80 80),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z264,(R (R Z4354 u56 56) u120 120),Z264,Z264⟩,⟨Z1171,(R (R (R Z5495 u56 56) u107 107) u120 120),Z1171,Z1171⟩,⟨(R u39 Z1990 39),Z6416,(R u39 Z1990 39),(R u39 Z1990 39)⟩,Z3260⟩,⟨⟨Z398,(R (R Z4654 u106 106) u112 112),Z398,Z398⟩,⟨Z1380,(R (R Z5732 u106 106) u107 107),Z1380,Z1380⟩,⟨(R u45 Z2330 45),Z6594,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3501⟩,⟨⟨Z714,Z5091,Z714,Z714⟩,⟨(R u93 Z1498 93),Z6038,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2553 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4194,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1038,(R (R Z5347 u20 20) u112 112),Z1038,Z1038⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6294 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u62 Z2952 62),(R (R Z7484 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z291,(R (R (R Z4405 u56 56) u87 87) u120 120),Z291,Z291⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5541 u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u39 Z2039 39),Z6456,(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3325⟩,⟨⟨Z465,Z4757,Z465,Z465⟩,⟨Z1411,(R Z5801 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2386 45),Z6666,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3559⟩,⟨⟨Z776,(R (R Z5134 u56 56) u120 120),Z776,Z776⟩,⟨(R u93 Z1531 93),Z6082,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2591 49),Z7323,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4239 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R Z5422 u87 87),Z1108,Z1108⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6320 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z3038,Z7684,Z3038,Z3038⟩⟩,⟨⟨Z321,(R (R Z4453 u56 56) u120 120),Z321,Z321⟩,⟨Z1316,(R (R Z5594 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2157 u44 44),Z6502,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3373⟩,⟨⟨Z531,(R (R Z4816 u87 87) u100 100),Z531,Z531⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5954,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u49 Z2497 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617⟩,⟨⟨Z922,(R Z5182 u107 107),Z922,Z922⟩,⟨(R u93 Z1582 93),Z6126,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7414 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R Z5254 u56 56) u120 120),Z972,Z972⟩,⟨Z1654,Z6198,Z1654,Z1654⟩,⟨Z2770,(R (R Z7438 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z4317,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,(R Z5464 u100 100),Z1146,Z1146⟩,⟨Z1972,Z6368,Z1972,Z1972⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z377 u16 16),Z4551,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1359,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6564,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4890 u56 56) u107 107) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z6008,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2525 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4034 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1026,(R Z5318 u20 20),Z1026,Z1026⟩,⟨Z1736,Z6256,Z1736,Z1736⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R Z7458 u16 16) u80 80),(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z275,(R Z4370 u87 87),Z275,Z275⟩,⟨Z1203,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1203,Z1203⟩,⟨(R u39 Z1996 39),Z6428,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u62 Z3267 62)⟩,⟨⟨(R Z403 u80 80),(R (R Z4674 u107 107) u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1388,(R (R (R Z5739 u56 56) u107 107) u120 120),Z1388,Z1388⟩,⟨(R u45 Z2334 45),Z6606,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3528⟩,⟨⟨(R Z720 u80 80),Z5101,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z6046,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2557 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4202,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1042,(R (R Z5358 u20 20) u112 112),Z1042,Z1042⟩,⟨Z1821,(R (R Z6302 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u124 Z2976 124),(R (R Z7488 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z295,(R Z4418 u87 87),Z295,Z295⟩,⟨(R u29 Z1261 29),(R (R Z5554 u87 87) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z6464,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,Z3335⟩,⟨⟨(R u76 Z486 76),(R Z4774 u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6676,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5142 u107 107),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u113 Z2605 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3797⟩⟩,⟨⟨⟨Z141,(R Z4254 u20 20),Z141,Z141⟩,⟨Z1116,(R (R (R Z5427 u56 56) u87 87) u120 120),Z1116,Z1116⟩,⟨Z1924,(R (R Z6332 u16 16) u80 80),Z1924,Z1924⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7742,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4479,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1322,Z5607,Z1322,Z1322⟩,⟨Z2205,Z6518,Z2205,Z2205⟩,Z3393⟩,⟨⟨(R u76 Z543 76),(R Z4825 u87 87),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1453 76),Z5962,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2507 113),Z6809,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨Z927,(R (R Z5194 u20 20) u87 87),Z927,Z927⟩,⟨(R u93 Z1595 93),Z6136,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7420 u16 16) u80 80),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3876,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z934,(R (R Z5218 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1629 u16 16),Z6150,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2719 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4274 u20 20) u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1124,(R Z5438 u112 112),Z1124,Z1124⟩,⟨Z1940,(R (R Z6340 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7838,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z353,(R (R Z4498 u56 56) u120 120),Z353,Z353⟩,⟨Z1341,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1341,Z1341⟩,⟨(R Z2212 u44 44),Z6536,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3417⟩,⟨⟨(R Z564 u107 107),Z4840,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5978,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2513 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3996 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),(R Z5280 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6218,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7443 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z244,Z4327,Z244,Z244⟩,⟨Z1155,(R Z5474 u106 106),Z1155,Z1155⟩,⟨(R u39 Z1978 39),Z6394,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z383,(R Z4594 u106 106),Z383,Z383⟩,⟨Z1365,(R Z5701 u112 112),Z1365,Z1365⟩,⟨(R u109 Z2321 109),Z6580,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5068 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z6018,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2530 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4134 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,(R (R Z5329 u20 20) u87 87),Z1031,Z1031⟩,⟨(R (R Z1762 u100 100) u106 106),Z6270,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2916 u61 61),(R (R Z7464 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z284,(R (R Z4384 u87 87) u100 100),Z284,Z284⟩,⟨Z1238,(R (R Z5527 u87 87) u112 112),Z1238,Z1238⟩,⟨(R u39 Z2003 39),Z6438,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z429,(R (R (R Z4695 u56 56) u112 112) u120 120),Z429,Z429⟩,⟨Z1402,(R (R Z5754 u100 100) u106 106),Z1402,Z1402⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6620,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3540⟩,⟨⟨(R Z747 u16 16),(R (R Z5110 u87 87) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6060,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2578 49),Z7237,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4218,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R (R (R Z5378 u20 20) u56 56) u100 100) u120 120),Z1095,Z1095⟩,⟨Z1830,(R (R Z6309 u16 16) u80 80),Z1830,Z1830⟩,⟨Z3016,Z7577,Z3016,Z3016⟩⟩,⟨⟨Z300,Z4434,Z300,Z300⟩,⟨(R u93 Z1286 93),(R (R Z5571 u87 87) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z6482,(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3352⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1442 76),(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6700,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3591⟩,⟨⟨Z883,(R Z5158 u106 106),Z883,Z883⟩,⟨(R u29 Z1564 29),Z6108,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2616 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u20 20),(R (R Z5230 u87 87) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1637,Z6162,Z1637,Z1637⟩,⟨(R u62 Z2742 62),(R (R Z7430 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z173,(R (R Z4288 u20 20) u106 106),Z173,Z173⟩,⟨Z1135,(R Z5447 u106 106),Z1135,Z1135⟩,⟨Z1949,(R (R Z6346 u16 16) u80 80),Z1949,Z1949⟩,(R u124 Z3093 124)⟩,⟨⟨Z360,Z4519,Z360,Z360⟩,⟨Z1350,(R Z5656 u106 106),Z1350,Z1350⟩,⟨(R u45 Z2301 45),Z6550,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3452⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4858,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1471 29),Z5988,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2517 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R (R Z5299 u56 56) u107 107) u120 120),Z1019,Z1019⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2802,(R (R Z7448 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z261,Z4336,Z261,Z261⟩,⟨Z1167,(R (R Z5488 u106 106) u107 107),Z1167,Z1167⟩,⟨(R u39 Z1984 39),Z6410,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z3235 u61 61)⟩,⟨⟨Z391,(R (R Z4608 u56 56) u120 120),Z391,Z391⟩,⟨Z1374,(R Z5718 u106 106),Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z6588,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3496⟩,⟨⟨(R Z694 u16 16),(R (R Z5083 u20 20) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),Z6028,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2550 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4175 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1035,(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),Z1035,Z1035⟩,⟨Z1789,Z6282,Z1789,Z1789⟩,⟨(R u113 Z2934 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z288,(R (R Z4395 u87 87) u106 106),Z288,Z288⟩,⟨(R Z1248 u87 87),(R (R Z5535 u87 87) u106 106),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u39 Z2034 39),Z6450,(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3320⟩,⟨⟨(R u65 Z447 65),(R (R Z4718 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2383 45),Z6658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3546⟩,⟨⟨(R Z772 u80 80),(R (R Z5123 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),Z6070,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2588 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4232 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1105,Z1105⟩,⟨Z1871,(R (R Z6316 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u124 Z3029 124),Z7642,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z314,(R Z4450 u112 112),Z314,Z314⟩,⟨Z1307,(R (R Z5580 u87 87) u112 112),Z1307,Z1307⟩,⟨Z2146,Z6496,Z2146,Z2146⟩,Z3361⟩,⟨⟨Z524,(R (R Z4809 u56 56) u120 120),Z524,Z524⟩,⟨(R u124 Z1446 124),Z5890,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z6779 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3613⟩,⟨⟨Z908,(R (R (R Z5174 u56 56) u106 106) u120 120),Z908,Z908⟩,⟨(R u29 Z1568 29),Z6118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7411 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R Z5242 u112 112),Z962,Z962⟩,⟨Z1647,Z6192,Z1647,Z1647⟩,⟨Z2753,(R (R Z7434 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u76 Z184 76),(R Z4314 u87 87),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1143,(R Z5459 u112 112),Z1143,Z1143⟩,⟨Z1967,Z6358,Z1967,Z1967⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z369,(R (R Z4538 u56 56) u120 120),Z369,Z369⟩,⟨Z1356,(R (R Z5676 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2313 109),Z6558,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3458⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4872 u56 56) u120 120),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5996,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2522,(R (R Z6941 u16 16) u80 80),Z2522,Z2522⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4023 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5309 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1712,Z6250,Z1712,Z1712⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7455 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z266,(R (R Z4355 u56 56) u120 120),Z266,Z266⟩,⟨Z1172,(R (R (R Z5499 u56 56) u112 112) u120 120),Z1172,Z1172⟩,⟨(R u39 Z1993 39),Z6418,(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z3261⟩,⟨⟨(R Z400 u80 80),(R (R Z4655 u106 106) u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1381,(R (R Z5733 u106 106) u112 112),Z1381,Z1381⟩,⟨(R u45 Z2331 45),Z6596,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3505⟩,⟨⟨Z715,Z5093,Z715,Z715⟩,⟨(R u93 Z1499 93),Z6040,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2554 113),Z7091,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4195,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1039,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1039,Z1039⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6296 u16 16) u80 80),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2956,(R (R Z7485 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z292,(R (R (R Z4406 u56 56) u87 87) u120 120),Z292,Z292⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5544 u87 87) u100 100) u106 106),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2041,Z6458,Z2041,Z2041⟩,Z3328⟩,⟨⟨Z477,(R (R Z4764 u56 56) u120 120),Z477,Z477⟩,⟨Z1412,(R (R (R Z5803 u56 56) u107 107) u120 120),Z1412,Z1412⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6668,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5138 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),Z6086,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2602 113),Z7332,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4240 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5424 u87 87) u106 106),Z1111,Z1111⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R Z3051 u107 107),Z7686,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z328,(R (R Z4454 u56 56) u120 120),Z328,Z328⟩,⟨Z1317,Z5597,Z1317,Z1317⟩,⟨(R Z2158 u44 44),Z6504,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3375⟩,⟨⟨(R Z533 u12 12),(R Z4817 u87 87),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1450,Z5956,Z1450,Z1450⟩,⟨(R u49 Z2500 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3618⟩,⟨⟨Z923,(R (R (R Z5183 u56 56) u112 112) u120 120),Z923,Z923⟩,⟨(R u93 Z1583 93),Z6130,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7415 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z983 u87 87),(R (R Z5264 u56 56) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1655 u80 80),Z6202,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2779,(R (R Z7439 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z218,Z4318,Z218,Z218⟩,⟨Z1147,(R (R Z5466 u100 100) u106 106),Z1147,Z1147⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,(R u62 Z3169 62)⟩,⟨⟨(R Z378 u16 16),(R Z4556 u100 100),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,(R Z5692 u106 106),Z1360,Z1360⟩,⟨(R u109 Z2317 109),Z6568,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3464⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),Z6010,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2526 49),Z6956,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R (R Z5320 u20 20) u106 106),Z1027,Z1027⟩,⟨Z1737,Z6258,Z1737,Z1737⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z7459 u16 16) u80 80),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z276,(R Z4376 u87 87),Z276,Z276⟩,⟨Z1204,(R (R Z5522 u87 87) u100 100),Z1204,Z1204⟩,⟨(R u39 Z1998 39),Z6430,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u62 Z3268 62)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4679 u56 56) u107 107) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1391,(R Z5742 u107 107),Z1391,Z1391⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6610,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3531⟩,⟨⟨(R Z721 u80 80),(R Z5103 u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),Z6050,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2558 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4203,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R (R Z6304 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u124 Z2987 124),Z7509,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨(R u29 Z1266 29),(R (R (R Z5555 u56 56) u87 87) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6470,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3337⟩,⟨⟨(R u76 Z488 76),(R (R Z4780 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5842 u106 106) u107 107),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6678,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5144 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),Z6094,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2612 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3799⟩⟩,⟨⟨⟨Z148,(R Z4256 u20 20),Z148,Z148⟩,⟨Z1117,(R Z5430 u87 87),Z1117,Z1117⟩,⟨Z1925,(R (R Z6334 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u124 Z3082 124),Z7743,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4486 u106 106),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1323,(R Z5608 u100 100),Z1323,Z1323⟩,⟨Z2207,Z6520,Z2207,Z2207⟩,Z3395⟩,⟨⟨(R u76 Z544 76),Z4829,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u124 Z1454 124),Z5968,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩,⟨⟨Z930,(R Z5197 u20 20),Z930,Z930⟩,⟨Z1606,Z6138,Z1606,Z1606⟩,⟨Z2681,(R (R Z7421 u16 16) u80 80),Z2681,Z2681⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z936,Z5221,Z936,Z936⟩,⟨(R Z1630 u16 16),Z6154,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2720 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4276 u20 20) u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1132,(R (R Z5439 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1943,(R (R Z6341 u16 16) u80 80),Z1943,Z1943⟩,(R u124 Z3089 124)⟩,⟨⟨Z354,(R (R Z4499 u56 56) u120 120),Z354,Z354⟩,⟨Z1344,(R Z5646 u112 112),Z1344,Z1344⟩,⟨Z2215,Z6538,Z2215,Z2215⟩,Z3422⟩,⟨⟨(R u76 Z593 76),(R (R Z4845 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u124 (R u76 Z1459 76) 124),Z5980,(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u113 Z2514 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3642⟩⟩,⟨⟨⟨Z35,Z3999,Z35,Z35⟩,⟨Z1016,(R (R Z5281 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6222,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2785 u126 126),(R (R Z7444 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z247,(R Z4332 u100 100),Z247,Z247⟩,⟨Z1158,(R Z5475 u107 107),Z1158,Z1158⟩,⟨(R u39 Z1980 39),Z6402,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z3211⟩,⟨⟨Z385,(R Z4595 u106 106),Z385,Z385⟩,⟨Z1368,(R (R Z5704 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z6582,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3491⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5069 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),Z6020,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2531 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4136 u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R (R Z5330 u20 20) u87 87) u100 100),Z1032,Z1032⟩,⟨(R Z1763 u106 106),Z6272,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2921 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z285,(R Z4386 u87 87),Z285,Z285⟩,⟨Z1239,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1239,Z1239⟩,⟨Z2030,Z6440,Z2030,Z2030⟩,Z3317⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R (R Z5755 u100 100) u107 107),Z1403,Z1403⟩,⟨(R u109 Z2364 109),Z6622,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3542⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5111 u56 56) u87 87) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1508 29),Z6062,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2579 49),Z7240,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4219,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,(R (R (R (R Z5399 u20 20) u56 56) u106 106) u120 120),Z1096,Z1096⟩,⟨Z1831,(R (R Z6310 u16 16) u80 80),Z1831,Z1831⟩,⟨Z3018,Z7638,Z3018,Z3018⟩⟩,⟨⟨Z308,Z4435,Z308,Z308⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5573 u56 56) u87 87) u107 107) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2095 45),Z6484,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3355⟩,⟨⟨Z502,(R Z4799 u87 87),Z502,Z502⟩,⟨(R u124 Z1443 124),(R (R (R Z5859 u56 56) u107 107) u120 120),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6704,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3594⟩,⟨⟨(R Z904 u20 20),(R Z5159 u107 107),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1565 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2617 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u20 20),(R (R (R Z5231 u56 56) u87 87) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1641,Z6178,Z1641,Z1641⟩,⟨(R u62 Z2743 62),(R (R Z7431 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4296 u20 20) u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1137,(R Z5448 u107 107),Z1137,Z1137⟩,⟨Z1962,(R (R Z6348 u16 16) u80 80),Z1962,Z1962⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z363,(R Z4527 u106 106),Z363,Z363⟩,⟨Z1353,(R (R Z5659 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2303 45),Z6552,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3454⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1474 29),Z5990,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2518 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4012 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R Z5302 u107 107),Z1020,Z1020⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u39 Z2803 39),(R (R Z7451 u16 16) u80 80),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z262,(R Z4343 u106 106),Z262,Z262⟩,⟨Z1169,(R (R (R Z5490 u56 56) u106 106) u120 120),Z1169,Z1169⟩,⟨(R u39 Z1987 39),Z6412,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z3237 u61 61)⟩,⟨⟨Z392,Z4619,Z392,Z392⟩,⟨Z1376,(R (R Z5721 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u109 Z2328 109),Z6590,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3498⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5084 u20 20) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),Z6030,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2551 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1036,(R (R Z5339 u20 20) u87 87),Z1036,Z1036⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6286,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2942,(R (R Z7480 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z289,(R (R Z4400 u87 87) u107 107),Z289,Z289⟩,⟨(R (R Z1249 u87 87) u120 120),(R (R Z5537 u87 87) u112 112),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u39 Z2035 39),Z6452,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3323⟩,⟨⟨Z455,(R (R Z4719 u56 56) u120 120),Z455,Z455⟩,⟨Z1409,(R (R Z5796 u106 106) u107 107),Z1409,Z1409⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6660,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3547⟩,⟨⟨(R Z773 u80 80),Z5127,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),Z6078,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2589 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4235 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1106,(R Z5418 u87 87),Z1106,Z1106⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6317 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z3032 124),Z7651,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z317,(R Z4451 u112 112),Z317,Z317⟩,⟨Z1309,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1309,Z1309⟩,⟨Z2153,Z6498,Z2153,Z2153⟩,Z3366⟩,⟨⟨Z525,Z4812,Z525,Z525⟩,⟨(R u76 Z1447 76),(R (R Z5894 u16 16) u80 80),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u49 Z2490 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3614⟩,⟨⟨Z920,(R (R Z5178 u107 107) u112 112),Z920,Z920⟩,⟨(R u29 Z1569 29),Z6120,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7412 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5243 u56 56) u120 120),Z970,Z970⟩,⟨Z1650,Z6194,Z1650,Z1650⟩,⟨(R u62 Z2754 62),(R (R Z7435 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4315 u87 87),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1144,(R (R Z5460 u56 56) u120 120),Z1144,Z1144⟩,⟨Z1969,Z6362,Z1969,Z1969⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z372,(R (R Z4540 u56 56) u120 120),Z372,Z372⟩,⟨Z1357,Z5679,Z1357,Z1357⟩,⟨(R u109 Z2314 109),Z6560,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3460⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4875,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1484 93),Z5998,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2523 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4031 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1024,(R (R Z5313 u20 20) u87 87),Z1024,Z1024⟩,⟨Z1723,Z6252,Z1723,Z1723⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R Z7456 u16 16) u80 80),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z267,(R (R Z4356 u56 56) u120 120),Z267,Z267⟩,⟨Z1173,(R (R Z5505 u56 56) u120 120),Z1173,Z1173⟩,⟨(R u39 Z1994 39),Z6420,(R u39 Z1994 39),(R u39 Z1994 39)⟩,Z3263⟩,⟨⟨(R Z401 u80 80),(R (R Z4656 u106 106) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1382,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1382,Z1382⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6598,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3506⟩,⟨⟨(R Z718 u80 80),(R Z5096 u107 107),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,(R (R Z6042 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u113 Z2555 113),Z7137,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4196,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1040,(R Z5352 u20 20),Z1040,Z1040⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z6298 u16 16) u80 80),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u62 Z2965 62),(R (R Z7486 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z293,(R (R (R Z4407 u56 56) u87 87) u120 120),Z293,Z293⟩,⟨Z1254,(R (R (R (R Z5547 u56 56) u87 87) u100 100) u120 120),Z1254,Z1254⟩,⟨Z2045,Z6460,Z2045,Z2045⟩,Z3331⟩,⟨⟨Z478,(R Z4768 u20 20),Z478,Z478⟩,⟨Z1413,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2394 45),Z6672,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3570⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5139,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2603 113),Z7341,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4250,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1113,(R (R Z5425 u87 87) u107 107),Z1113,Z1113⟩,⟨(R u109 Z1906 109),(R (R Z6328 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z3079 124),Z7687,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z331,Z4472,Z331,Z331⟩,⟨Z1318,Z5599,Z1318,Z1318⟩,⟨(R Z2159 u44 44),Z6512,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3378⟩,⟨⟨(R u76 Z539 76),(R (R Z4821 u87 87) u112 112),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u76 Z1451 76),Z5958,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u49 Z2505 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3619⟩,⟨⟨Z924,(R Z5186 u112 112),Z924,Z924⟩,⟨(R u93 Z1591 93),Z6132,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u124 Z2663 124),(R (R Z7418 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z984 u87 87),(R (R (R Z5273 u56 56) u100 100) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1656 u80 80),Z6204,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7440 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z4319,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1149,(R (R Z5467 u100 100) u107 107),Z1149,Z1149⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R Z379 u16 16),(R (R Z4568 u100 100) u107 107),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,(R (R (R Z5694 u56 56) u107 107) u120 120),Z1362,Z1362⟩,⟨(R u109 Z2318 109),Z6570,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4900 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),Z6012,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2527 49),Z6979,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1028,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1028,Z1028⟩,⟨(R (R Z1759 u100 100) u106 106),Z6260,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2893,(R (R Z7460 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z277,(R Z4378 u87 87),Z277,Z277⟩,⟨Z1209,(R Z5523 u87 87),Z1209,Z1209⟩,⟨(R u39 Z1999 39),Z6432,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3274⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4680 u56 56) u107 107) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1394,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2336 45),Z6614,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3533⟩,⟨⟨Z722,(R Z5106 u87 87),Z722,Z722⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6052,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2575,(R (R Z7196 u16 16) u80 80),Z2575,Z2575⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4210,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z6305 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R Z2997 u106 106) u126 126),Z7511,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z297,Z4423,Z297,Z297⟩,⟨(R u29 Z1267 29),(R (R (R Z5566 u87 87) u106 106) u107 107),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6472,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3339⟩,⟨⟨Z491,Z4783,Z491,Z491⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u45 Z2398 45),Z6680,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5147,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z6096,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2613 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4258 u20 20) u87 87),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1119,Z5432,Z1119,Z1119⟩,⟨Z1931,(R (R Z6336 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u124 Z3083 124),Z7770,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4487 u106 106),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1327,(R (R (R Z5613 u56 56) u100 100) u120 120),Z1327,Z1327⟩,⟨Z2209,Z6524,Z2209,Z2209⟩,Z3397⟩,⟨⟨(R u76 Z546 76),(R (R Z4834 u56 56) u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R (R Z5970 u16 16) u80 80),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u113 Z2510 113),Z6848,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩,⟨⟨Z931,(R (R Z5198 u20 20) u100 100),Z931,Z931⟩,⟨Z1624,Z6140,Z1624,Z1624⟩,⟨(R u49 Z2682 49),(R (R Z7422 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3878,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z953,(R (R Z5228 u87 87) u106 106),Z953,Z953⟩,⟨(R Z1631 u16 16),Z6156,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2731,(R (R Z7428 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4278 u20 20),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1133,Z5442,Z1133,Z1133⟩,⟨Z1946,(R (R Z6342 u16 16) u80 80),Z1946,Z1946⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z356,(R (R Z4500 u56 56) u120 120),Z356,Z356⟩,⟨Z1347,(R (R Z5649 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u45 Z2297 45),Z6546,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3424⟩,⟨⟨(R u76 Z594 76),Z4850,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1468 29),Z5982,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2515 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,Z5284,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6228,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7445 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z255,Z4334,Z255,Z255⟩,⟨Z1160,(R (R Z5477 u56 56) u120 120),Z1160,Z1160⟩,⟨(R u39 Z1981 39),Z6404,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R Z3232 u61 61)⟩,⟨⟨Z386,(R Z4603 u112 112),Z386,Z386⟩,⟨Z1369,(R (R Z5712 u100 100) u112 112),Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z6584,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3493⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5072,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),Z6024,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2532 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4164 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1033,(R (R Z5331 u20 20) u87 87),Z1033,Z1033⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u113 Z2927 113),(R (R Z7467 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z286,(R Z4387 u87 87),Z286,Z286⟩,⟨Z1241,(R Z5531 u87 87),Z1241,Z1241⟩,⟨(R u39 Z2031 39),Z6442,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3318⟩,⟨⟨(R u65 Z440 65),(R Z4706 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1406,Z1406⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),Z6624,(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,Z3543⟩,⟨⟨Z750,(R Z5114 u87 87),Z750,Z750⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6064,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2586 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4226 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R (R (R (R Z5404 u20 20) u56 56) u107 107) u120 120),Z1099,Z1099⟩,⟨Z1834,(R (R Z6312 u16 16) u80 80),Z1834,Z1834⟩,⟨(R Z3023 u60 60),Z7640,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u39 Z309 39),(R Z4443 u106 106),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1292 93),(R (R Z5576 u87 87) u107 107),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2096 45),Z6486,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3357⟩,⟨⟨(R Z510 u106 106),Z4800,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1444,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1444,Z1444⟩,⟨(R Z2459 u16 16),Z6766,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3595⟩,⟨⟨(R Z906 u20 20),(R (R Z5161 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2626,(R (R Z7409 u16 16) u80 80),Z2626,Z2626⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u20 20),(R Z5234 u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1643,Z6182,Z1643,Z1643⟩,⟨Z2744,(R (R Z7432 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z179,(R (R (R Z4298 u20 20) u56 56) u120 120),Z179,Z179⟩,⟨Z1140,(R (R Z5450 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z365,(R Z4534 u112 112),Z365,Z365⟩,⟨Z1354,(R (R (R Z5668 u56 56) u100 100) u120 120),Z1354,Z1354⟩,⟨(R u45 Z2306 45),Z6554,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3455⟩,⟨⟨(R u76 Z605 76),(R Z4867 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1475 29),Z5992,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2519 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4015,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6246,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2805,(R (R Z7452 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z263,(R Z4351 u112 112),Z263,Z263⟩,⟨Z1170,(R Z5493 u106 106),Z1170,Z1170⟩,⟨(R u39 Z1989 39),Z6414,(R u39 Z1989 39),(R u39 Z1989 39)⟩,Z3259⟩,⟨⟨Z395,(R (R Z4650 u106 106) u107 107),Z395,Z395⟩,⟨Z1377,Z5724,Z1377,Z1377⟩,⟨Z2329,Z6592,Z2329,Z2329⟩,Z3500⟩,⟨⟨Z696,Z5089,Z696,Z696⟩,⟨(R u93 Z1497 93),Z6034,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2552 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4188,Z88,Z88⟩,⟨Z1037,(R (R Z5345 u20 20) u106 106),Z1037,Z1037⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6288,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2946,(R (R Z7481 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z290,(R (R Z4403 u87 87) u112 112),Z290,Z290⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R Z5538 u56 56) u87 87) u120 120),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u39 Z2037 39),Z6454,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3324⟩,⟨⟨Z459,(R (R Z4720 u56 56) u120 120),Z459,Z459⟩,⟨Z1410,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2385 45),Z6662,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3555⟩,⟨⟨(R Z774 u80 80),Z5129,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),Z6080,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2590 49),Z7320,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4238 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R Z5419 u87 87),Z1107,Z1107⟩,⟨(R u45 Z1879 45),(R (R Z6318 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z3034 124),Z7662,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4452 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1310,(R Z5593 u112 112),Z1310,Z1310⟩,⟨Z2156,Z6500,Z2156,Z2156⟩,Z3372⟩,⟨⟨Z528,(R Z4815 u87 87),Z528,Z528⟩,⟨(R u124 Z1448 124),Z5902,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2493 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3615⟩,⟨⟨Z921,(R (R (R Z5179 u56 56) u107 107) u120 120),Z921,Z921⟩,⟨(R u93 Z1580 93),Z6122,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7413 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z5249,Z971,Z971⟩,⟨(R Z1653 u80 80),Z6196,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2757 u56 56),(R (R Z7436 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z194,(R Z4316 u87 87),Z194,Z194⟩,⟨Z1145,Z5463,Z1145,Z1145⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z374 u16 16),Z4550,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1358,(R (R Z5687 u106 106) u107 107),Z1358,Z1358⟩,⟨(R u109 Z2315 109),Z6562,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3462⟩,⟨⟨Z618,(R (R (R Z4885 u56 56) u106 106) u120 120),Z618,Z618⟩,⟨(R u93 Z1485 93),Z6000,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2524 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4032 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5317 u20 20) u100 100),Z1025,Z1025⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z7457 u16 16) u80 80),(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z270,Z4367,Z270,Z270⟩,⟨Z1201,(R (R Z5516 u87 87) u112 112),Z1201,Z1201⟩,⟨(R u39 Z1995 39),Z6426,(R u39 Z1995 39),(R u39 Z1995 39)⟩,Z3264⟩,⟨⟨Z402,(R Z4671 u106 106),Z402,Z402⟩,⟨Z1383,(R Z5737 u106 106),Z1383,Z1383⟩,⟨(R u45 Z2333 45),Z6600,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3527⟩,⟨⟨(R Z719 u80 80),(R (R Z5098 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2556 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4198 u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1041,(R (R Z5353 u20 20) u100 100),Z1041,Z1041⟩,⟨Z1819,(R (R Z6300 u16 16) u80 80),Z1819,Z1819⟩,⟨(R Z2970 u60 60),(R (R Z7487 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z294,(R (R (R Z4408 u56 56) u87 87) u120 120),Z294,Z294⟩,⟨(R u29 Z1255 29),(R (R Z5552 u87 87) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2048,Z6462,Z2048,Z2048⟩,Z3333⟩,⟨⟨(R Z483 u12 12),(R Z4770 u87 87),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1414,(R (R Z5813 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2395 45),Z6674,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1552 u126 126),Z6090,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2604 113),Z7342,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3794⟩⟩,⟨⟨⟨Z139,Z4251,Z139,Z139⟩,⟨Z1114,(R (R Z5426 u87 87) u112 112),Z1114,Z1114⟩,⟨(R Z1920 u103 103),(R (R Z6330 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z3080 124),Z7733,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4476 u100 100),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1321,(R (R Z5604 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2204,Z6516,Z2204,Z2204⟩,Z3382⟩,⟨⟨(R u76 Z541 76),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u124 Z1452 124),Z5960,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2506 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3620⟩,⟨⟨Z926,(R (R Z5189 u56 56) u120 120),Z926,Z926⟩,⟨(R u93 Z1592 93),Z6134,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u124 Z2669 124),(R (R Z7419 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3991,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z985 u87 87),(R Z5278 u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1657 u80 80),Z6210,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z4320,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,(R (R Z5468 u100 100) u112 112),Z1151,Z1151⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨Z380,(R (R (R Z4576 u56 56) u100 100) u120 120),Z380,Z380⟩,⟨Z1363,(R Z5697 u107 107),Z1363,Z1363⟩,⟨(R u109 Z2319 109),Z6572,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3467⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5059 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1489 93),Z6014,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2528 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R (R Z5327 u20 20) u87 87),Z1029,Z1029⟩,⟨(R (R Z1760 u100 100) u106 106),Z6262,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2895 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z281,(R Z4380 u87 87),Z281,Z281⟩,⟨Z1215,(R (R Z5525 u87 87) u106 106),Z1215,Z1215⟩,⟨(R u39 Z2001 39),Z6434,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u62 Z3280 62)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R Z5746 u112 112),Z1396,Z1396⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6616,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3536⟩,⟨⟨Z724,(R (R Z5108 u87 87) u106 106),Z724,Z724⟩,⟨(R u29 Z1505 29),Z6054,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2576 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4211,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5368 u20 20) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,(R (R Z6306 u16 16) u80 80),Z1825,Z1825⟩,⟨Z2999,Z7567,Z2999,Z2999⟩⟩,⟨⟨Z298,Z4426,Z298,Z298⟩,⟨Z1278,(R (R (R Z5567 u87 87) u106 106) u112 112),Z1278,Z1278⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z6474,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,Z3341⟩,⟨⟨(R u76 Z496 76),(R (R Z4785 u20 20) u87 87),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1440,(R (R Z5846 u106 106) u112 112),Z1440,Z1440⟩,⟨(R u109 Z2424 109),Z6690,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3585⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5152 u100 100) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),Z6102,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2614 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3808⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4260 u20 20) u87 87),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1120,Z5434,Z1120,Z1120⟩,⟨Z1936,(R (R Z6337 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7773,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4492 u107 107),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1330,(R (R Z5621 u56 56) u120 120),Z1330,Z1330⟩,⟨(R Z2210 u44 44),Z6528,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3399⟩,⟨⟨Z550,Z4837,Z550,Z550⟩,⟨(R u76 Z1456 76),(R (R Z5972 u16 16) u80 80),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3637⟩,⟨⟨Z932,(R (R (R Z5204 u20 20) u56 56) u120 120),Z932,Z932⟩,⟨(R Z1627 u16 16),Z6146,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2705 u61 61),(R (R Z7423 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27387 ok27387)
