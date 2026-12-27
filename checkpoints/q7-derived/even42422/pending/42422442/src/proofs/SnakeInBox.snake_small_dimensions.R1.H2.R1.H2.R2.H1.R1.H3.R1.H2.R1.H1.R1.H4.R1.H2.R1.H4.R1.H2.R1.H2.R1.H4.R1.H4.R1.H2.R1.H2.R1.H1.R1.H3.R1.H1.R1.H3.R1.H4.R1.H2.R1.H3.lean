import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s37121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 8707908156658962727000) (lf 57349)) (node (lf 101715094462601) (lf 786499) (lf 101715094462601) (lf 101715094462601)) (node (lf 532541) (lf 810742497369554988) (lf 532541) (lf 532541)) (node (lf 1663131) (lf 16510050422) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3244399) (lf 40133852274697) (lf 40133852274697)) (node (lf 819750800901554310) (lf 954842291477413904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035937878814244998) (lf 963869282075672628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1130522267014070342) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 10201096216) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015105872015) (lf 819738701508034584) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990771) (lf 7969633027961332547596) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424767508531) (lf 7896125283639350624284) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002017000365523092) (lf 9932333076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 114361557975096) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 1269907) (lf 7822104113566684741648) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 1130511269750145062) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803498022609028) (lf 3342711) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 303113) (lf 7379400274593406222360) (lf 303113) (lf 303113)) (node (lf 44535120437257) (lf 12214337590) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 1130531064315183192) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 368657) (lf 10201333784) (lf 368657) (lf 368657)) (node (lf 8707800064226900869260) (lf 1130533257969762312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443547861) (lf 91268994875406) (lf 16443547861) (lf 16443547861))) (node (node (lf 17044108140563) (lf 107214464090164) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015642742935) (lf 774706003769131038) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164807) (lf 1098963531162615828) (lf 135804116164807) (lf 135804116164807)) (node (lf 3227913) (lf 118761215164496) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 105014031999119) (lf 711647910256951312) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663171) (lf 7379517380278345973806) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 882806692436803640) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772016811) (lf 711652310450946072) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 954873077803057216) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315742797) (lf 81372987424776) (lf 7315742797) (lf 7315742797))) (node (node (lf 936828446616682632) (lf 963857187447529502) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 94568469331996) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 90169885884436) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985504407) (lf 116553870213155) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 7896026205547059920926) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 1130531059885998102) (lf 53332287332425) (lf 53332287332425)) (node (lf 3375389) (lf 7969741127546529169444) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 2617368583) (lf 2617368583)) (node (lf 55528894275589) (lf 95667175669776) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 112161863598126) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 9664225296) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 95667712540696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443753096) (lf 117661166649416) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927727) (lf 7231952413996934955016) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 918828887084392492) (lf 29139004465171) (lf 29139004465171)) (node (lf 103916265447589) (lf 7527091322972686172188) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1130504671069667342) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443580601) (lf 107763145932836) (lf 16443580601) (lf 16443580601))) (node (node (lf 7896026205551489900678) (lf 13690830915) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 117658348077086) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 13288128539) (lf 778315) (lf 778315)) (node (lf 3195187) (lf 8560262118987189125158) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 119307280490633) (lf 116561319559252) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 100067101294636) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130504672546062372) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432583) (lf 3342703) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 7896107262643771342864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 7822320306140008218676) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1071965573368102982) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 711654505380560924) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664260774) (lf 954846689523925016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12249124497688531386380) (lf 1130493675550572552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 900827139937992756) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 7896161312436369653788) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 747682760227078164) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227907) (lf 108864805060676) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 1279055281468424212) (lf 6420169578360718196752) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 516127) (lf 116559775957036) (lf 516127) (lf 516127)) (node (lf 193520556769360) (lf 1130517866820010022) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 7046733833) (lf 7895909108658213191704) (lf 7046733833) (lf 7046733833)) (node (lf 57730333810761) (lf 7527172402059630149686) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908965) (lf 1062977065811017832) (lf 1908965) (lf 1908965))) (node (node (lf 1140973577) (lf 810734798842003486) (lf 1140973577) (lf 1140973577)) (node (lf 7717953587) (lf 6420178592157042720796) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 698136016963354636) (lf 1712209) (lf 1712209)) (node (lf 1103514964915290292) (lf 118756785979406) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 127557845188696) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 999903581552459918) (lf 6420241635954756255760) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 55531042086981) (lf 7896026214343152943150) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 936849887965347896) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 711647910458277904) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403964965) (lf 774702703086764056) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 963882476215304256) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315497005) (lf 107761266884616) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 7379481341585722294300) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1062934733606715404) (lf 16309199059) (lf 16309199059)) (node (lf 16577896681) (lf 127553281785876) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782161559) (lf 6442999872) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 954849988058808350) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764553) (lf 1107970730551590934) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 7969876235535350530084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436549) (lf 7379508356586416799760) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 116559910174766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 1130522266879852612) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 963849490866397200) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 6715425574329711493144) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12175328511995280900106) (lf 117661435084876) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 131407344877742) (lf 7674728314962298044424) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 13087637548) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 819740900531290140) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308436063486623764) (lf 1130512367651176462) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1777849) (lf 127554355527716) (lf 1777849) (lf 1777849))) (node (node (lf 31337759301653) (lf 954875284275494988) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 783720897457799212) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 16846028880) (lf 1810643) (lf 1810643)) (node (lf 3424567) (lf 8560226100085774745656) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 972878684850667668) (lf 6346364587667236257808) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 918828887084367916) (lf 12685058205) (lf 12685058205)) (node (lf 794719) (lf 1044925283906158628) (lf 794719) (lf 794719))) (node (node (lf 110510650499205) (lf 3228021) (lf 110510650499205) (lf 110510650499205)) (node (lf 7046750245) (lf 117657408552976) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852103) (lf 7896125296833490157620) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 878301993364799516) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 109961363914776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 1130504670667014152) (lf 130305886871749) (lf 130305886871749)) (node (lf 7852679221) (lf 7969732107153134878732) (lf 7852679221) (lf 7852679221))) (node (node (lf 117108525670533) (lf 12080144436) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 6641602572536254922782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426781003799) (lf 891797948303196180) (lf 65426781003799) (lf 65426781003799)) (node (lf 3318163) (lf 129755526299716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 846763051944411276) (lf 7379400270195359711248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015575691422) (lf 954857685445673004) (lf 105015575691422) (lf 105015575691422)) (node (lf 942183) (lf 1130531060959739942) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3473789) (lf 11476787339) (lf 11476787339)) (node (lf 7046897673) (lf 6641539518842936737816) (lf 7046897673) (lf 7046897673)) (node (lf 99135164195684672269221896) (lf 7896125297933001785398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 1099005862830047336) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 900806791725080606) (lf 5435957261) (lf 5435957261)) (node (lf 16308936883) (lf 86871887822876) (lf 16308936883) (lf 16308936883)) (node (lf 1513254010118275088) (lf 10403020812) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798679) (lf 6125057700878335901710) (lf 7986798679) (lf 7986798679))) (node (node (lf 47830836371463) (lf 107214598307894) (lf 47830836371463) (lf 47830836371463)) (node (lf 1515577) (lf 7379508364282998194206) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1130504671606538262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195157) (lf 135254426697816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 352291) (lf 7527046280379342618640) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 11677466670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1044936279022436408) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787531) (lf 783705503086960656) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234829) (lf 7822194189957278826520) (lf 7315234829) (lf 7315234829)) (node (lf 119311039013001) (lf 786496) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307900154029) (lf 127552476479496) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 878300894926897196) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 7895990175650529263644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 698139315632504846) (lf 16309182611) (lf 16309182611)) (node (lf 2023609) (lf 90170020102166) (lf 2023609) (lf 2023609))) (node (node (lf 100615985488007) (lf 13422362659) (lf 100615985488007) (lf 100615985488007)) (node (lf 499739) (lf 109961766567966) (lf 499739) (lf 499739)) (node (lf 119311441666201) (lf 16845668388) (lf 119311441666201) (lf 119311441666201)) (node (lf 3440927) (lf 8560262117887677497380) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 1026919682161262724) (lf 819734301314039824) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858498) (lf 954858784957300782) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046280383705464964) (lf 711652308504789016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 7896017195049270280216) (lf 7449468967) (lf 7449468967)) (node (lf 1053954476615417994) (lf 963882476886474828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1958121) (lf 7969885227341442498568) (lf 1958121) (lf 1958121))) (node (node (lf 83418980840616371656237074) (lf 94564442988588) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 6936804533563976614036) (lf 954848888547180572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 1044920335231418382) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 101166210285606) (lf 2056427) (lf 2056427))) (node (node (lf 48929945329673) (lf 112156629106755) (lf 48929945329673) (lf 48929945329673)) (node (lf 1400987) (lf 783720899605282860) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 15570526312) (lf 1827027) (lf 1827027)) (node (lf 3522875) (lf 8560181070686570725444) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 237595) (lf 684626312492679184) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 94564442964012) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 1107975678689460260) (lf 778271) (lf 778271))) (node (node (lf 7379382255801213173892) (lf 3211639) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825524745) (lf 6420169582758764707864) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964745) (lf 12080382004) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1130531063778312272) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 13087506460) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 532527) (lf 7822338305145354944536) (lf 532527) (lf 532527)) (node (lf 130306960629957) (lf 1130522262853320712) (lf 130306960629957) (lf 130306960629957)) (node (lf 13724904574675183108148) (lf 8707836057283482812428) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 963869282075574307) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107859607) (lf 7527046288075924013086) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1130522263658627092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 114362497499206) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 6346391609265000529936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7527082325669036064814) (lf 614467) (lf 614467)) (node (lf 876611) (lf 1130534359494672422) (lf 876611) (lf 876611))) (node (node (lf 15944059559947) (lf 3383707) (lf 15944059559947) (lf 15944059559947)) (node (lf 11745468587) (lf 7526983234382605828120) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 12214599734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 10603749406) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 828747552983023628) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577880279) (lf 8560027918612425900046) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301523) (lf 112163272884288) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 819741997895434270) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 1130512368188047382) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227927) (lf 135255768875116) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 1400995) (lf 6715398548333900709904) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 7527172397661583638574) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1130534360702631992) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 900799095143686160) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 6715398552731947221016) (lf 103915460010125) (lf 103915460010125)) (node (lf 7969930299079227113608) (lf 112163608428616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307497500845) (lf 7969732104954111623176) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 107213926957100) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 7896017197248293535772) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135158341) (lf 738675560569667598) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007273) (lf 127553416003606) (lf 2007273) (lf 2007273))) (node (node (lf 6715326495144419672198) (lf 963880284506996808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 7822338308443889827870) (lf 1564861) (lf 1564861)) (node (lf 14564368537) (lf 16845832248) (lf 14564368537) (lf 14564368537)) (node (lf 3326247) (lf 7969876236634862157862) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952352403462) (lf 7822239221555506102288) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 819754094670823476) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 1130538759554515012) (lf 7449944167) (lf 7449944167))) (node (node (lf 1171471) (lf 83567380529176) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7527091320773662916632) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921869) (lf 698134917183275016) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709713) (lf 8560262102494514708488) (lf 15906709713) (lf 15906709713))) (node (node (lf 99516071190675) (lf 11677319203) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 109961632350236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1130534357884059662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 208914994790460) (lf 130853024677926) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10330573028832560988168) (lf 14228676692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548349) (lf 7527082324569524437036) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 15973179502) (lf 1728715) (lf 1728715)) (node (lf 3506497) (lf 7969930297422576746566) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 119307280507017) (lf 1597536) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074925) (lf 819749694476828716) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 16846340214) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 4899086345) (lf 3260783) (lf 4899086345) (lf 4899086345)) (node (lf 1035927981531652258) (lf 7527172381168909221904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8486466154191170060422) (lf 98962489475124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1044943975603830854) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 13087473688) (lf 25840603750407) (lf 25840603750407)) (node (lf 131404458746023) (lf 900803493190172696) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 10402988040) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986913395) (lf 90169349013516) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321931657349) (lf 95663954616366) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339772698647) (lf 116558702215196) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834291348) (lf 10403086356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 118759604551736) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 1269899) (lf 7895891089861657165840) (lf 1269899) (lf 1269899)) (node (lf 516151) (lf 112161729380396) (lf 516151) (lf 516151)) (node (lf 1585320401457315920) (lf 891803996086911014) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 860197) (lf 7526974227183351070744) (lf 860197) (lf 860197)) (node (lf 57730333745221) (lf 954863182198341686) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908967) (lf 1130533263338471512) (lf 1908967) (lf 1908967))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362444817) (lf 7896161310237346398232) (lf 4362444817) (lf 4362444817)) (node (lf 8707854109071898132620) (lf 1130534357481406472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547829) (lf 101164599672846) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044108140551) (lf 100059853537315) (lf 17044108140551) (lf 17044108140551)) (node (lf 135801968320663) (lf 6715398556030482104350) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 1130537656821645332) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 127557308317776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 855771350710796430) (lf 7379409277394614468624) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 7527091332868290822190) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130511270958104632) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 684626312694005776) (lf 42334217707533) (lf 42334217707533)) (node (lf 1417261) (lf 6420241640352802766872) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 963880277192015936) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742765) (lf 90169080578056) (lf 7315742765) (lf 7315742765))) (node (node (lf 114358941237388) (lf 963857187447791646) (lf 114358941237388) (lf 114358941237388)) (node (lf 64324987412501) (lf 7822194192156302082076) (lf 64324987412501) (lf 64324987412501)) (node (lf 5839167571) (lf 936833944040112140) (lf 5839167571) (lf 5839167571)) (node (lf 135805995245751) (lf 101165002326036) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171548823) (lf 116553870237760) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639449) (lf 900806791725056030) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 1071941933532561430) (lf 53332287332377) (lf 53332287332377)) (node (lf 3391773) (lf 8560036937906308562980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 7822203192758487072784) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 7822338317239982850094) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 13087408144) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 7822203197156533583896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 13422559304) (lf 1663051) (lf 1663051)) (node (lf 1648378493627318318) (lf 7305739390291907379208) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46731190509587) (lf 918841537910636588) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447573) (lf 100066027552796) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443449529) (lf 108862657576996) (lf 16443449529) (lf 16443449529))) (node (node (lf 7896026205551422750854) (lf 13691805772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 10603986974) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 13288824902) (lf 680011) (lf 680011)) (node (lf 3277107) (lf 8707836071577133973542) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 90119) (lf 90119)) (node (lf 119309428007049) (lf 117660831187030) (lf 119309428007049) (lf 119309428007049)) (node (lf 499757) (lf 7822239236948668891180) (lf 499757) (lf 499757)) (node (lf 121510263619740) (lf 882795697320525860) (lf 121510263619740) (lf 121510263619740))) (node (node (lf 110510650499207) (lf 3482023) (lf 110510650499207) (lf 110510650499207)) (node (lf 319525) (lf 112159850332176) (lf 319525) (lf 319525)) (node (lf 48933166964805) (lf 7896107282434980642868) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 1130534361642156102) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 878288799225069596) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071952929991475342) (lf 963853888912883736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12249124496039062568972) (lf 747682759421771784) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 918833285130903604) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 954848889352650780) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254343) (lf 1130494775867523092) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260675) (lf 114362363281476) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3293523) (lf 1204363) (lf 1204363)) (node (lf 1279055281468424204) (lf 6641530507245635469328) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 466953) (lf 702645111196188696) (lf 466953) (lf 466953)) (node (lf 48933703852041) (lf 109963377180726) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241481) (lf 1130533264412213352) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957263) (lf 878301993499017246) (lf 5435957263) (lf 5435957263)) (node (lf 92487031301390908245950482) (lf 711654507326717980) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750395977) (lf 1130481581190922252) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 127552879132686) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 954863182198366262) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 7822203200455068467230) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 747682760361295894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 129756868477016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 6641602564839673528336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412128261) (lf 819750796135940142) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1130517868027969592) (lf 1990887) (lf 1990887))) (node (node (lf 81000834017446539126980612) (lf 878288798419763216) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 7379472332187444281368) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906181) (lf 112156629106752) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429720636300764741676) (lf 108860778528776) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 878297596391964716) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1098963530625744908) (lf 14295916691) (lf 14295916691)) (node (lf 16577896665) (lf 134150351650836) (lf 16577896665) (lf 16577896665))) (node (node (lf 100615985488019) (lf 13087014976) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639129) (lf 963857187447767070) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 1130538756467507222) (lf 14564384981) (lf 14564384981)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 10134560903) (lf 10134560903)) (node (lf 810742502000967812) (lf 7527082309176361648144) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 117659421818926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 963877532305375248) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 810731500105793560) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 13690994764) (lf 15772262603) (lf 15772262603)) (node (lf 16040960233) (lf 7969876220142187741192) (lf 16040960233) (lf 16040960233))) (node (node (lf 29139004465157) (lf 954857684640038947) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915996881045) (lf 900805692213428252) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470319301) (lf 1130517865209397262) (lf 134704470319301) (lf 134704470319301)) (node (lf 15638143161) (lf 129753378816036) (lf 15638143161) (lf 15638143161))) (node (node (lf 48929945346069) (lf 963882476215304227) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 14496235547) (lf 1810635) (lf 1810635)) (node (lf 3359035) (lf 8560262128882793775160) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 7969822186296669536392) (lf 6420151563962208682000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12684992669) (lf 11543248940) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 1062939682415673380) (lf 6510338079) (lf 6510338079))) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 466983) (lf 9664462864) (lf 466983) (lf 466983)) (node (lf 57729796874311) (lf 918833286473154612) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 972891879123910736) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 107212853215260) (lf 96217938911367) (lf 96217938911367)) (node (lf 385069) (lf 7822320290746845429784) (lf 385069) (lf 385069)) (node (lf 130306155323589) (lf 882790748243132424) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564565) (lf 7969741114352389636108) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 13087703092) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 6715389548831227346974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1130512368053829652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326211) (lf 130855037943876) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 7526974222785304559632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047702584) (lf 963864884700430380) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843843) (lf 1062940781927301158) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 6715326495137909162008) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 918834385984782390) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742795) (lf 1130537662458789992) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957257) (lf 900827138461597726) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 711654509474201628) (lf 12282388627) (lf 12282388627)) (node (lf 1513262256791027728) (lf 738675560435449868) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 7986798647) (lf 6789140487533087719438) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 109955995164736) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 7527082316872943042590) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 882790749182656534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277077) (lf 129757942218856) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 94567664025616) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 954858784151830574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 1130531062167699512) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293049483) (lf 878297594512916496) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421238057828838834188) (lf 7895981166252251250712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 963886874261880896) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676941) (lf 134149546344456) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 878301994438541356) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 810733699129049116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 698140415144149006) (lf 1744981) (lf 1744981)) (node (lf 16577798361) (lf 101165136543766) (lf 16577798361) (lf 16577798361))) (node (node (lf 118208171532423) (lf 13423108168) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 7822320294045380313118) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 11141341222) (lf 14564384921) (lf 14564384921)) (node (lf 3490079) (lf 8707836070477622345764) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736542807803314182) (lf 819754092523339828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 878296495538143256) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468943) (lf 810731502253277208) (lf 7449468943) (lf 7449468943)) (node (lf 1679437) (lf 117661971955796) (lf 1679437) (lf 1679437)) (node (lf 16040927441) (lf 8560181037701221892104) (lf 16040927441) (lf 16040927441))) (node (node (lf 83418980840614172431630340) (lf 819750793317302307) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 963856087936139292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 1130531059349127182) (lf 134705007206597) (lf 134705007206597)) (node (lf 25502318700) (lf 107763280150566) (lf 25502318700) (lf 25502318700))) (node (node (lf 48932092846101) (lf 112163273048140) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056363) (lf 6715425585324827770924) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 16846225512) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 7969930296323065118788) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 1138821) (lf 1138821)) (node (lf 253979) (lf 7379382255796850196496) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 7527172396562072010796) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 828753601303609382) (lf 14967038111) (lf 14967038111))) (node (node (lf 900799099506311300) (lf 3228023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897703) (lf 6641530511643681980440) (lf 7046897703) (lf 7046897703)) (node (lf 57729259986953) (lf 7896161325630509187124) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1062963871671484496) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908618) (lf 954870333855924252) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 385041) (lf 7896125281440327368728) (lf 385041) (lf 385041)) (node (lf 130305886822541) (lf 1044920334828765192) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662549) (lf 6051198666989325418510) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 963877534721294388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 94568603549726) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1044920335634071572) (lf 119311441748167) (lf 119311441748167)) (node (lf 3547567) (lf 118760544075846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 6420178585559972954128) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 98967723868206) (lf 680003) (lf 680003)) (node (lf 942147) (lf 1130537658029604902) (lf 942147) (lf 942147))) (node (node (lf 24740957888523) (lf 3408255) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234443) (lf 86871619387416) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013063) (lf 7896161326730020814902) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943787) (lf 7969624018563054534664) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697043081) (lf 13087522846) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 774704902110019612) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1130504670935449612) (lf 14027432081) (lf 14027432081)) (node (lf 16577880247) (lf 9002749776382260445198) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 524323) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 7527091324072197799966) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 972862741730230294) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277079) (lf 135255903092846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 1466531) (lf 783705504295010320) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 109962840309806) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1130537659237564472) (lf 7852630117) (lf 7852630117))) (node (node (lf 95117487743109) (lf 918813493921603600) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 783709902341521432) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 7822338331533634011208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 7231871349203642138632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7748434236364146507923) (lf 900814488306475052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 810733701276532764) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158293) (lf 747682759824424974) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007257) (lf 135249997512726) (lf 2007257) (lf 2007257))) (node (node (lf 7895918115861830975622) (lf 109964249792584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 7896125284738862252062) (lf 1548467) (lf 1548467)) (node (lf 14564270233) (lf 13153894427) (lf 14564270233) (lf 14564270233)) (node (lf 3195179) (lf 8560172046994641551398) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 100617059360903) (lf 900799095143661584) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 918833285130879028) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 936857584546742342) (lf 7986815079) (lf 7986815079))) (node (node (lf 17043571204107) (lf 900803493190197272) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218744414351) (lf 100065759117336) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 1130480481410842632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941713) (lf 9002983960264349253640) (lf 1941713) (lf 1941713))) (node (node (lf 117108257235091) (lf 11678277678) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 7822320292945868685340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 1107970730014720014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 210014640521278) (lf 135251071254566) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10330573028832560971784) (lf 14362001475) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575925) (lf 98967589650476) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 16846274670) (lf 2056403) (lf 2056403)) (node (lf 3522881) (lf 8560226107782356140102) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 119309428007063) (lf 963886881576763476) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074909) (lf 7379517379178834346028) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 747687708499165220) (lf 14832804045) (lf 14832804045))) (node (node (lf 4899151881) (lf 3285391) (lf 4899151881) (lf 4899151881)) (node (lf 1035923583015338118) (lf 109960827043856) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 7527172400960118521908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1130531063107223622) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961448974183116652550) (lf 954846689523949592) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 918817891968090136) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 16845438984) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 101164465455116) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 878301994975412276) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 127555697705016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 1286173) (lf 5829873768000938803216) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 7822338316140471222316) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818520) (lf 1130512369261789222) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 3825508361) (lf 85772107743256) (lf 3825508361) (lf 3825508361)) (node (lf 48933166948361) (lf 963870381587300406) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257865) (lf 1130537661385048152) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140973581) (lf 783713199668355102) (lf 1140973581) (lf 1140973581)) (node (lf 532497) (lf 963853889584152600) (lf 532497) (lf 532497)) (node (lf 8707854107422429315212) (lf 1130537656016338952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443416757) (lf 107761669537806) (lf 16443416757) (lf 16443416757))) (node (node (lf 30238650343447) (lf 900819985864613942) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 783713200876404766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068487) (lf 10403102742) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 129756331606096) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 891813891691561016) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888517) (lf 878285499884830736) (lf 24740957888517) (lf 24740957888517)) (node (lf 3020251149) (lf 6641602569237720039448) (lf 3020251149) (lf 3020251149)) (node (lf 119311039013061) (lf 13690830912) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693645) (lf 91268592222216) (lf 7315693645) (lf 7315693645))) (node (node (lf 114358941237384) (lf 963877533244899358) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 6715398554930970476572) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 1044920335097200652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1112522164304265398) (lf 107762072190996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615582834823) (lf 116561319460928) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543129) (lf 918821190502973470) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 1098963531296833558) (lf 53332287234073) (lf 53332287234073)) (node (lf 3440925) (lf 8560118002699601379364) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 4764917767) (lf 4764917767)) (node (lf 99517413499013) (lf 6715425569931664982032) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 7896125293534955274286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 954842291477438480) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 7895990173451506008088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7181279307) (lf 7896161336625625464904) (lf 7181279307) (lf 7181279307)) (node (lf 16040943791) (lf 7969822176946659196936) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004497941) (lf 11544059948) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 7822239228152575868956) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623812) (lf 1130511268139532302) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1908953) (lf 114360215797796) (lf 1908953) (lf 1908953))) (node (node (lf 1253401) (lf 954875276826345507) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 7896161313535881281566) (lf 1564843) (lf 1564843)) (node (lf 1558297153620230170) (lf 16845946950) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3424565) (lf 7969876246530466807864) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 548871) (lf 548871)) (node (lf 828746454143238280) (lf 5756068777307456864272) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499741) (lf 7896026213243641315372) (lf 499741) (lf 499741)) (node (lf 1826911) (lf 891802896575283236) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370119) (lf 3178869) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825524773) (lf 7822338300747308433424) (lf 3825524773) (lf 3825524773)) (node (lf 57729259987013) (lf 112162266251316) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1130537660177088582) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 878296495806578716) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260750) (lf 83569326686232) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12249124497688531337228) (lf 1130494775062216712) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 918841538447507508) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 963856088607408156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 1130504671472320532) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 118760409858116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 103914386137229) (lf 6715317483540607893520) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 11543511084) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 1130522264866586662) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 860217) (lf 6346391613663047041048) (lf 860217) (lf 860217)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1071984265065775208) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 86865915412510) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 7379409283991684235292) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 698139315498287116) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896983) (lf 130851414065166) (lf 7986896983) (lf 7986896983))) (node (node (lf 47830836371475) (lf 954870335600754742) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 7895990176750040891422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130494776001740822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 130856380121176) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 97926681115943860034904130) (lf 900815587818078254) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892547) (lf 972878684984377400) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720907) (lf 774698305241579536) (lf 86321394720907) (lf 86321394720907)) (node (lf 3020201997) (lf 7527046284777389129752) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 14227767360) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 114358336749576) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422724115) (lf 810742501865848876) (lf 3422724115) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 95667980976156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1130537656284774412) (lf 16309215443) (lf 16309215443)) (node (lf 2023657) (lf 135249863294996) (lf 2023657) (lf 2023657))) (node (node (lf 118208171532435) (lf 918844280247222307) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 86867861569566) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 11006148635) (lf 119311441764505) (lf 119311441764505)) (node (lf 3359007) (lf 7969885242734605287460) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682631049378) (lf 98965710602256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172895966150788) (lf 11677728814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901))) (node (node (lf 6346382602072256233604) (lf 107212048171024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 7527082313574408159256) (lf 7449468971) (lf 7449468971)) (node (lf 13758980235) (lf 7896161338824648720460) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 8560172030501967134728) (lf 1958125) (lf 1958125))) (node (node (lf 46731190509573) (lf 954857684640227372) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702859460773) (lf 918820090991345692) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 972862741193359374) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019664322756792) (lf 134151425392676) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48929945346057) (lf 963882483530252364) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466523) (lf 7822203208151649861676) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 14496784472) (lf 2056413) (lf 2056413)) (node (lf 3391803) (lf 7674737355146901635140) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3457353) (lf 548883) (lf 548883)) (node (lf 972878684850667656) (lf 6641512492847125954576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 103915929829532) (lf 954857684640202796) (lf 103915929829532) (lf 103915929829532)) (node (lf 778327) (lf 1071946881670430756) (lf 778327) (lf 778327))) (node (node (lf 110511187435657) (lf 3309941) (lf 110511187435657) (lf 110511187435657)) (node (lf 319497) (lf 5829873772398985314328) (lf 319497) (lf 319497)) (node (lf 44535120453641) (lf 116560312827956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1130522267685158992) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 900827138327379996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362461229) (lf 7896107267041817853976) (lf 4362461229) (lf 4362461229)) (node (lf 114912724033677) (lf 1130511267736879112) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 7231952416195958210572) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283269) (lf 954862082686738484) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 774706001621647390) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 936833944576983060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 134153572876356) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 990895282651873428) (lf 85771570872336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 843811) (lf 1130533259983028262) (lf 843811) (lf 843811))) (node (node (lf 7453250302387237781643) (lf 3539325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 711652308303462424) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 116560447045686) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960523) (lf 1108013062084804712) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 918821190502998046) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 747682759690207244) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986667575) (lf 7231862345302922264590) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 109964249595968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3825655861) (lf 98966650126366) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 130857453863016) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 1351843) (lf 7822194185559232315408) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 963865983540789294) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 810727102260609040) (lf 112710479093899) (lf 112710479093899)) (node (lf 95119232770189) (lf 774702705234247704) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906121) (lf 116554675683392) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 135249057988616) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 94562295316515) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610195) (lf 1130485979371716622) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577798329) (lf 108861718052886) (lf 16577798329) (lf 16577798329))) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 7896107270340352737310) (lf 516123) (lf 516123)) (node (lf 14564368585) (lf 16845684774) (lf 14564368585) (lf 14564368585)) (node (lf 3522847) (lf 7231952430489609371686) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 7527091316375616405520) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980775231620) (lf 819738698689306648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 819738699360550936) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 14227865684) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958097) (lf 7969930263337716285448) (lf 1958097) (lf 1958097))) (node (node (lf 83418980840616371656237060) (lf 900815593925050414) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 85768349941788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 1130533258372415502) (lf 121510330671253) (lf 121510330671253)) (node (lf 25502318652) (lf 118758396592166) (lf 25502318652) (lf 25502318652))) (node (node (lf 10330573011789929414664) (lf 14227767331) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056347) (lf 810742495222071340) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 15838961772) (lf 2056415) (lf 2056415)) (node (lf 3375425) (lf 8560226106682844512324) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 1204357) (lf 1204357)) (node (lf 1286299) (lf 7526956208386795044880) (lf 1286299) (lf 1286299)) (node (lf 4362592287) (lf 109962706092076) (lf 4362592287) (lf 4362592287)) (node (lf 14967029918) (lf 1130504672680280102) (lf 14967029918) (lf 14967029918))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046750217) (lf 6715317487938654404632) (lf 7046750217) (lf 7046750217)) (node (lf 48933703852101) (lf 900819985864589366) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 1130537660848177232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206245908614) (lf 963877533110681628) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 4362461201) (lf 116558433779736) (lf 4362461201) (lf 4362461201)) (node (lf 8707854109071898132676) (lf 1130531058946473992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662517) (lf 6051207674188580175886) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 98962489376803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 7822194193255813709854) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 1130531059751780372) (lf 122610110881991) (lf 122610110881991)) (node (lf 3178761) (lf 127556637229126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 810743596881182766) (lf 1614019) (lf 1614019)) (node (lf 548899) (lf 1107976778201088038) (lf 548899) (lf 548899))) (node (node (lf 42333143932939) (lf 3441023) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772000427) (lf 7822131139562495524888) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 918844280247222336) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 78074452492296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79724123619464) (lf 954849988058570782) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 7379472334386467536924) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 882790748511567884) (lf 14027399313) (lf 14027399313)) (node (lf 16577781975) (lf 7969930266636251168782) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879251) (lf 548928) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655833) (lf 100066161770526) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348809) (lf 1130522263792844822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326231) (lf 135256305746036) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 7379481334988652527632) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7822320302841473335342) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262138234951729288) (lf 7896125307828606435400) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 918828887084204067) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 819740898383806492) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1130494775464869902) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007225) (lf 91270471270436) (lf 2007225) (lf 2007225))) (node (node (lf 7896026205551489900690) (lf 13690830883) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 918821191845249054) (lf 1548459) (lf 1548459)) (node (lf 977398781112287384) (lf 13154607172) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3244331) (lf 7969930279830390702118) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 918813493921579024) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 12080119860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130517868967493702) (lf 7047274567) (lf 7047274567))) (node (node (lf 17043571204103) (lf 900827138058944536) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384971431) (lf 7822239225953552613400) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710733) (lf 1130481580922486792) (lf 59928551710733) (lf 59928551710733)) (node (lf 1908945) (lf 78074720927756) (lf 1908945) (lf 1908945))) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 7896107269240841109532) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 1130538755930636302) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 210014103650366) (lf 107764488110136) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575917) (lf 7822230229749414133804) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 16375513115) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293509) (lf 286725) (lf 286725)) (node (lf 101715094446217) (lf 116554675683395) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 7527091331768779194412) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 828752501791981604) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 7822320286348798918672) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1130533262130511942) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 107212585041944) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780147877691534) (lf 10201071640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12249124497688531386436) (lf 738675560167014408) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 900818886352986164) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258007) (lf 10469769244) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254355) (lf 1130493676355878932) (lf 65426915254355) (lf 65426915254355)) (node (lf 3219847) (lf 135252279214136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 10478020865789331144716) (lf 6346382602065745772560) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516143) (lf 7896125292435443646508) (lf 516143) (lf 516143)) (node (lf 193520556818512) (lf 936839992360697894) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 7046897701) (lf 7822122132363240767512) (lf 7046897701) (lf 7046897701)) (node (lf 57729259970569) (lf 100062001102902) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130538760896692312) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361898509) (lf 810734797835231262) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898083468) (lf 1130538755527983112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 134705544077493) (lf 114358739402766) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830836387863) (lf 900827140072210486) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 7379481342685233922078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 16845553686) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 135253889826896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459926) (lf 7822131135164449013776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 46734412161093) (lf 7822239238048180518958) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 1130512370469748792) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932933) (lf 878287698908119056) (lf 42333143932933) (lf 42333143932933)) (node (lf 7315234859) (lf 6715389545532692463640) (lf 7315234859) (lf 7315234859)) (node (lf 128107132035269) (lf 954875276826345536) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693613) (lf 101164197019656) (lf 7315693613) (lf 7315693613))) (node (node (lf 114358941221000) (lf 86867861594142) (lf 114358941221000) (lf 114358941221000)) (node (lf 64325255864357) (lf 783712101364776988) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130531059214909452) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 118757188632596) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879239) (lf 117653516083264) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 10603724830) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691760790363645214744) (lf 1130537656955863062) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3473693) (lf 7305793448880598712356) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 4765048839) (lf 4765048839)) (node (lf 125906229502117) (lf 810727102059282448) (lf 125906229502117) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 918829987938271278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 972885282054144068) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 954870333050617872) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 783709904489005080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996939) (lf 116561923440716) (lf 5167996939) (lf 5167996939)) (node (lf 16040911023) (lf 7305793433487435923464) (lf 16040911023) (lf 16040911023))) (node (node (lf 46731190542357) (lf 11543273516) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544182333624451366932) (lf 891797947900542990) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1908921) (lf 118758262374436) (lf 1908921) (lf 1908921))) (node (node (lf 13745439023113) (lf 954875276826345539) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 6715398563727063498796) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 13959913552) (lf 1827037) (lf 1827037)) (node (lf 3522869) (lf 7969930289725995352120) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 972861642219094152) (lf 5829855753602429288464) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 819749696624312364) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1130512369127571492) (lf 6510338135) (lf 6510338135))) (node (node (lf 84122371432581) (lf 3195253) (lf 84122371432581) (lf 84122371432581)) (node (lf 2617548809) (lf 116557896908816) (lf 2617548809) (lf 2617548809)) (node (lf 40136939708425) (lf 7822338320538517733428) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1107994370387132486) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 783715955829489692) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664227982) (lf 7527172385566955733016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 828747552714588168) (lf 114912724082829) (lf 114912724082829)) (node (lf 7852679253) (lf 135249326424076) (lf 7852679253) (lf 7852679253))) (node (node (lf 99516339626117) (lf 12080021539) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254295) (lf 1130511268542185492) (lf 65426915254295) (lf 65426915254295)) (node (lf 3293443) (lf 127556503011396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 121506572181645) (lf 702640711002193936) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 7896161321232462676012) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 1044926383417786406) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 860169) (lf 6420178589958019465240) (lf 860169) (lf 860169)) (node (lf 57730333745161) (lf 7822338321638029361206) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908937) (lf 1130534363923857512) (lf 1908937) (lf 1908937))) (node (node (lf 44531361882121) (lf 900806791724818462) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148170899) (lf 7526983236581629083676) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 1130484879725854732) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896951) (lf 135249460641806) (lf 7986896951) (lf 7986896951))) (node (node (lf 30238650327047) (lf 963877534855512118) (lf 30238650327047) (lf 30238650327047)) (node (lf 9076653868811560468630) (lf 810734798640676894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 828747553654112278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326223) (lf 134154915053656) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 319523) (lf 774698305040252944) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 918829986595995694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 1130522266074546232) (lf 1892515) (lf 1892515))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 95117487743115) (lf 95117487743115)) (node (lf 7315234853) (lf 94568200896536) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 14362001472) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726061) (lf 118756383326216) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422740499) (lf 810742495423397932) (lf 3422740499) (lf 3422740499)) (node (lf 93091568025198314593337380) (lf 7822203199355556839452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1130538755796418572) (lf 14430134419) (lf 14430134419)) (node (lf 2023641) (lf 6789140490831622602772) (lf 2023641) (lf 2023641))) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717040857240) (lf 7527172388865490616350) (lf 101717040857240) (lf 101717040857240)) (node (lf 14564384969) (lf 11007123492) (lf 14564384969) (lf 14564384969)) (node (lf 3408159) (lf 8560181053094384680996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3228009) (lf 13355786375) (lf 13355786375)) (node (lf 1026915284114751620) (lf 7822230214356251344912) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 7896161322331974303790) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 7526974222789667537028) (lf 878287699444989976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154436111) (lf 98966247473176) (lf 3154436111) (lf 3154436111)) (node (lf 15772246155) (lf 954875277631717452) (lf 15772246155) (lf 15772246155)) (node (lf 16040960209) (lf 7674737322161552801800) (lf 16040960209) (lf 16040960209))) (node (node (lf 46732801187861) (lf 94564442800163) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 10469507100) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 1130522263255973902) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846103) (lf 112161125564492) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 7895990184446622285868) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 16846094424) (lf 1810587) (lf 1810587)) (node (lf 3506491) (lf 7969885260326791331908) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850651272) (lf 6715299469142098378768) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 963864884029161516) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1130537657895387172) (lf 6376054815) (lf 6376054815))) (node (node (lf 684626317392527492) (lf 3162487) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 860199) (lf 6346382606463792283672) (lf 860199) (lf 860199)) (node (lf 57730333745223) (lf 117659824472116) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 1044949473161969744) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 10469531676) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3154485265) (lf 112160387203096) (lf 3154485265) (lf 3154485265)) (node (lf 121510062301325) (lf 1130512367248523272) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852433461) (lf 8560262104693537964044) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 954870335466537012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 7379472335485979164702) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 972862741596012564) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3449251) (lf 135253084520516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 990895282651873420) (lf 7822122127965194256400) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 581699) (lf 810743594733699118) (lf 581699) (lf 581699)) (node (lf 942187) (lf 1071947981182058534) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 7379409281792660979736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 117659958689846) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 1130538761970434152) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 918841536971112478) (lf 114908697059469) (lf 114908697059469)) (node (lf 16308920467) (lf 6641602571436743295004) (lf 16308920467) (lf 16308920467)) (node (lf 14027432137) (lf 1130494775330652172) (lf 14027432137) (lf 14027432137)) (node (lf 13798700558169410289718) (lf 7305649321597894688782) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546404981246148614) (lf 112155286855744) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 810734800788160542) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 891797948437413910) (lf 1777753) (lf 1777753)) (node (lf 3211543) (lf 135255500439656) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368227) (lf 6641611572038928285712) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 95663954591790) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 878301992559493136) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125925) (lf 6641611576436974796824) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769540) (lf 117654187327552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906480301) (lf 6789140484234552836104) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 94562496806956) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 7822230220953321111580) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972369429) (lf 10403037198) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577667257) (lf 118757322850326) (lf 16577667257) (lf 16577667257))) (node (node (lf 118209782145159) (lf 954873085252239432) (lf 118209782145159) (lf 118209782145159)) (node (lf 11584834534455200006170) (lf 112160789856286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 119311307448473) (lf 12349300792) (lf 119311307448473) (lf 119311307448473)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 56628540203047) (lf 100065222246416) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 100067638165556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1130537660042870852) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980976582788) (lf 83567178965016) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026049810447) (lf 7379517368183718068248) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162635) (lf 14362083414) (lf 59928820162635) (lf 59928820162635)) (node (lf 1941737) (lf 8560226073697495678984) (lf 1941737) (lf 1941737))) (node (node (lf 86321931657363) (lf 918829992434565166) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 1071941932995690510) (lf 134704470204565) (lf 134704470204565)) (node (lf 25502253116) (lf 127554489745446) (lf 25502253116) (lf 25502253116))) (node (node (lf 10330573028832560988180) (lf 14227767363) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150015983770) (lf 7379508371979579588652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 16846258284) (lf 1826971) (lf 1826971)) (node (lf 3408193) (lf 8560262135479863541828) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 1302683) (lf 83572547584016) (lf 1302683) (lf 1302683)) (node (lf 532543) (lf 7822320301741961707564) (lf 532543) (lf 532543)) (node (lf 53332690018385) (lf 882796796832153638) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 900803498022609030) (lf 3277175) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 466981) (lf 702645109048705048) (lf 466981) (lf 466981)) (node (lf 57729796874309) (lf 918834384642506806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1044953871208480856) (lf 1908841) (lf 1908841))) (node (node (lf 783713206178758790) (lf 107212853477404) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 532525) (lf 117657945423896) (lf 532525) (lf 532525)) (node (lf 8117504253868195217548) (lf 1062934733338279944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 134706483601589) (lf 90169483231246) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 98962489499700) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7895981169550786134046) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1130533258775068692) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 135253218738246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3211609) (lf 4630683653) (lf 4630683653)) (node (lf 10551960982613777399822) (lf 6715326490739862650896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 819750793988456494) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1130538757541249062) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452171) (lf 7895918115857467949080) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 13422362688) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 7969633025762309292040) (lf 1941613) (lf 1941613))) (node (node (lf 936828446616682632) (lf 954849988058832926) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864371) (lf 7527046286976412385308) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912656949392) (lf 1130511268005314572) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577781943) (lf 82473304375316) (lf 16577781943) (lf 16577781943))) (node (node (lf 87421443301511) (lf 1597504) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543157) (lf 7822239229252087496734) (lf 4362543157) (lf 4362543157)) (node (lf 53332287348761) (lf 1044920335768289302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424537) (lf 6789149506826970382372) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1543626759) (lf 1543626759)) (node (lf 3557138469) (lf 7527055287578597376016) (lf 3557138469) (lf 3557138469)) (node (lf 117111478853765) (lf 7896107279136445759534) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 891820488761327684) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293082253) (lf 9663963152) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 7527055291976643887128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262142083443769480) (lf 116561655005256) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960495) (lf 8560036922513145774088) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944596496403) (lf 918828892922937388) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702322573461) (lf 7379517370382741323804) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 828747553117241358) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443580633) (lf 101166076067876) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026202252887867526) (lf 13691543628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 116558836432926) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 16845930564) (lf 778323) (lf 778323)) (node (lf 3457325) (lf 8560226090190170095654) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3211631) (lf 1677860873) (lf 1677860873)) (node (lf 127005338427527) (lf 9664200720) (lf 127005338427527) (lf 127005338427527)) (node (lf 963880284776317062) (lf 954862082686713908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 972886381565771846) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 918841536568459288) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 7896026202248525037592) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1130484879457419272) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857723298000) (lf 6051171644292049518604) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117108525670547) (lf 954858784151683107) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772796951) (lf 112160655638556) (lf 31339772796951) (lf 31339772796951)) (node (lf 9002984002601856041108) (lf 698140415546802196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720439936224313406) (lf 108863999754296) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 119307280507029) (lf 786467) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 7896017206044386557996) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 16846323828) (lf 2056395) (lf 2056395)) (node (lf 3178821) (lf 8560262142076933308496) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p37121 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x176404e51578cbe158c38c47a9914a1ea2440c89d11014556168865d0a0a44e28a9c20922914476333857122391fae45c87eb07ad454610480450131453e21f868d098612028a6c25720bd452e3a083aa8b0707f404e457f8afe17a42c148438296157c0db85c70f7a1fcc4215149808a02728a3c7410b6111ae21e846aa28b11cc8a1c1050f5a20328a0c607046544fe2fc85f30b5544f61f583068f6b22943da513b870a1cda89ac43d009e44d21b1c36306b20fda89cc6b10d9544de326864f006544d628d84688b43168430151338d0611ca898c05d2235201e45388610c7d1e463c88806a25f223444bc8a5112d44b640886e3109e221a895c2f10dc544a61cd8286807310d401c8452a23b10f488e51278f861f3a867c2c107ed20068678800a24b08b40ce512380721c2288ec0532239448634790a2a23f095c143511d899611aa88dc4370d0a162c23a5119a0c2202a88ac811222a1a8288bc5f30a39445642788708e1310d432f855d08a516ce21f84b90e1116c62d885f10b6541d603d9074a2271734888c5470b5d443e2af8452a21b19bc2b787d6823b10f408e510b8d0a164c23a51098406441e035809c875b1a5c037848287570eac1f183aca20b010c09a80f08f5b22743d65103803a00640ec51018032076a23ec43f08f91eee44287ba86f701d4240437786f60f6c1bb50ff84361844214877b202a08f282fc07b20bd43f60e1861b0b5d3d5e0c386070af90786200840b17e907760f0802503b93d4e7a98f571ed20a947c24f5785520ac47af4f539da23b1c1538ec29e8f0954026826a9e7f3cfc7a38f8303d23d5a79fcf531e8607bc79f4f5383e607ac7a950fb82a2065a87cc02b01aa409a3efc88b0fbd43de33982728adb15b430150f58dd21bfa879c42b074943c60a881daa1df05440cd50ed83260dd2875c0ad02310456056811481e302b407850e782fe439a3f8c3d70ffa1fc2874c38f117a1fa645187e8a1cf181c80550e585c20ba415d80ee846f087411b50e3815a03ba870c5490e15223e453888ea1bf02b408b50dd84b20aec01950db804e194a86cc68708e710dc23950d7886e019c23a4893910a224a86ac32d07ed434e12b86950ca5434634a806d0509433e453879e9013431c412479d901222943ce43459cb60d146d150cd8aca22ae4578831914620c23ebc43d099a1c26024846a84c7194c3b787090c05093612687d704c51e5645587952197214c31250c987fe10ca228c43508a111c621b8470a18f229440450c5a18a3ddc1458f68a18b0a8c14b8f5ca18717bc300851ea18301ac04c50bf9446285c0d98a0e8e0b1dbc38250bd886a196424f84508e0b1c1430150bb857202c408a4efd9dfa04c40928f269dfb3bf40958f08a17305440cc40f78386186c12540f381e6006c07b485f885a217a85bc60508ae147a85ac21b0842069411e50b388161b243bb50b190b2216c3fc4247843e091a857c5c10c4116662cc87970fa108a610c86250ac208a2050c255008e19c41b38270813f028400c809e8f0f014c2334785802e1e1c3c244f18d7213c2242c079090942b631390ab8efa42a645b88508f7f228c3df5057801a000482b4485887e16a434b8484a14f095c14250a384ae428a852c2570d360a12851c399050d15ce2b585730c05428612b868f0509427e19a83f6a13b1814291509b8e4a1db2420c32d074d1e363c688410b8d426612b8280a12f10f412a8055006542562a3860286db0d741b683f6a12712dc846489585720b7a3d8c8a70f6121f6452887c8f231e4444a4d779af235dc30150918ce60154234508f909e201a846c68d2105422e2af8b12a113054c1fb5087806602d611180b4a0af171c82b8452a10b2214420447f887e11fa841c43f090141f6349869b061141d621f907c8f371f54313879b10b91f3683a87cca1031b74186507f90a2189a83ec69b090141ee34c8286a0f305440ec5077882608d283ac8b910a141ce0c8817f006541c60bd818b006541be15c830c846b181c11a506d8c0a15ea835c43f090941a621f869b09090a2612b869b0511419e2a38580a0cb200c3d3c89d0f4d418e0b988050f6722143d94877913a21da3f3c79b0fcd41864538800a0bf1a6c1434835917220d282ec7c310a5416e80d8852907720d445c88a89073216c41d47978f2e20e23ebc807109e1f5a82cc5c720af2004453883ea01b182480650559002229c4365053843e088c08b50518fca228c457504f85720c22826c7991165412e05b90498d7e40fa823c19508c6160a822c8b71151410e1d783eb0621410612c825b07ed40fe15c82e4a07b40ac219503b8fee1f0e45687c28493044c12450398882110c30150378a86166281ac0e904ca0b9a819c15d0e1a15f2818c32d205f0ae420783f6a05b0864114502ba0361fda814c411030a402a813c237046610440cd5025831a085a42fc21f0382091a08ec66f08d5046e08d802302391fee3cd87fa8f071e0c42f863ea0470544019502181d20b9280fc21f049140762a3857ca03722b445550198fea405e45c87cca02b22fc3e9c85b0fa522de45c88b6a02702dc1725011881e0b82807c8b711721fd2806c21d01d6104c11b47998f321f2211ac21d030e08d2805c21d0469402610c83ff0451401e10d8613083a08f2802c4eb0a39400e35e83f10c05) (ReplayFast.packedGroup 6 0xf7411b4f3b8cae1a8279cc6550d413cde4048501100620a4298436986d215e279ac69320d53c760f783850b1e2bfa44ec7ff218e4362432c18102b5202601e8fc28f031e044048865113a3d42453c65f08a522765888ce10352069c6558f1d17a11e263c4810490cb229c44e876b10c93cce024889f8cce11a2432cf5f114e442c44e878110123d447b2917f221a44747b683771e8207a444f478190ca082c10487811e661d7c8bd4f3384163d7c1568f689e3b10b41214f1b865e056a3c0cf650f02460277fcc6b036631124e9c06d01351e063c0804320852296199815a913b442c4524813913a3f1414b8fbe8f0320247b2908710ca0824105918122161e0477f8f351e3a3c6c7998f3710263ce43af8f3b06ee0d242b185d91911274630482329027019486847819e063d94404908710ca08248c08fc722163d847a880a5007a140421a805f19c227444e98a8513aa023c044904717a206b47b187810f261ffc409862aa307158c66d5181a21645fe7b184891ec11e263d68788a2b31814887c57b0bf2147a868c03d1f8619f48684865a2163d948438865221d400e414880290cb2214037886520063f2424f8fd0a10f421c8ac8209041644348bdc377190e45ec7af5047848a17c4823517b9e820d247b65159a216421c887c80919c23d8c7b3858d1ea104762bb811ca21701bc23f50878092410e453866708d61764821806f1149411e121824507c60f942f9815b210d410e4538859114e2194452c8a51ec9229e7b2904300de229a821cf6508fe229a7e7c4ed0169383e7068e0f0c0522e621590428c571144315847290133f3c0358809003a077c0ed842d1172010c024910a9f9f22e440480431f9e3d9245cc06b117221944048045009200747b288850406076c0ef842d203e17c42f385dd0ebe160245cd04700d6202400e81df03b610b47b28049008622e4885cf65203e179c2f9851f19b23d842808f02a08f3d944048049008622e47e7c08f150a3f1e78f81271e0522e6035847f11723f3c24f8fc6a00712a424e8fca901301ac801809d04023d7a299c67d08e620242995003a212400c7b25027858a0cf41eb500380d611fc7b388a51ec633842c58f6f20f63f361498f5c9f87140485e48b9892612247e548ad8cd611a2453cf6909263d8a452cf6709223d8a451c0cd0065227e1a48aee913b0ab41498fc291171a548534885910a3f342448fc8910b12742488fc68f671ecc00b486991021b8a433c69b090521963468482908707ac42141dd80ee0772431c0692105216e10e902690b3132c8ac484f8ee2400a426c43d22f5212e21b910a90931814823423f843608fa115c2190455089e10c8226889b10d4226444f886a113a22ac43508a908f610d823c84f3093c13c4475886e11d2124c42f04911ff6251910e8fab1ff43ea47cb8ffa1f2a40bc85b102d1fce42d88588f271fcc3c947af8fe61eba2a2c84f0a891f7642787dc8f1f213c3c74811909e2042411c88b1045205644588148fcb228c3f247ed915a1fb21ebc8ad07ad20864568820903322e440c47db910a1f6a423c885113d13a644e84e8856f227415b4829913a20a23f1c8a70fc50cae453832a8f17229c3c547a5914e1e923f0c8a50fc11e0645287808c7f21a431f484590ce18fa415c8650c7d2076431863e8bcb21342f2481b9092179240cc8450bc9205e42585e48fdb211c2f2454590561512274c81b09d11f8e40c84e88fc3205c27447dd903a13a21ebc7ed07ad0cae3f0832a8fb71f8c19542b78fba0ada3c5c7db056d005e3c580168f131e2400b47818f02005a3c7c78f002d1e4e3c98016a28308748a0513380c644ca898c49922610dee21f837aa1ef095487b50e18ede438286cc06721b103de10f80f689e311042784787887a1e1a851c0772145056e110815a8e171dbc385428384ae0a0a118c21d046108ce10e82328473087411c427384aa09ca138c25504e109b612a826c84df09541374467887a119a236c43d08d91af63b886bc890710fc241433984b60ce2135c25504d5091610f82448497087c1254243843e090a8bec40d0ee911a621e846888cb10f4232507b80ee41ea890c07722410a2603d8288a12310f48484f3180c6019c798517b8a2a11a2142c3eb07ca0e9a140c0330c9a0a120eec25703ba043c14042e9837200ca171c2e307ba0ba28bcc7410ed945de0ae8210a2eb12e4841517380de41aa887c03f221d44d603791198d26420a1d6c4c1087e167c1d650d1a23211ca818c66b22691fbe21590308f93012404e43038f920f5c42d87ee850f01b412b90d10d2a0bf41818286a2e301b489447d98fe61f62143c28722df0e541fb516d80da02728b5c01b023141ee12b83a320f5417e12b83cb20bd0e6e12b839b0d320a0a87cc60921f144a612b9128a2d31594429882f915a20ba887c4350cb2443a8b1c43722c5459e03d90688aeb0554301456d8aea15b2229c43508a5459633e8472a2bf095c8af51638b1a11d28b0c2570736417a8afc39920bd45760578602a29301d483551298d3244a22d2c207229116862d285a090c31b8c31f887f114e21828adc6050af9003e0078104a15b1a34240c43f00de1202450c89f110a220a3dec6112159004e34086b10e6e226445088a70fe621843de863f002606da43ac8a710e9456602486670fae)) (q (ReplayFast.packedGroup 6 0x8841118d491c6600cc12a8e13059a2592719c3df07e20b947548e3325760a2c7094ea98c0208842f7822304ae00cc21e86470a4a4b046a48ea904de384a754c43d1cde0b344b185011d360a8c3798ea8a58317bc300843d0a4a4b04167896325864b14963c2a31a894b162f78601087a14941678963258634f427f86f31a854b0e21e85050a06398c15186f31cd54b06323843d25820b444b1850504de382a95fc3df07e20b941108223257e095c01982a30c8e4b061378d32a57f0a5c69a494b8442088c4a5894900654af61678d32a577191c13752b98a7a414a3c6c58b0f1a446a8f4c69b00f647a2136c36704d94ade064822aa56b1b9c84146cd8d9a1b4c32952b3a07a1dda958c61b0e8207542d746b98ee21ae430140b38c0e02cc056860307c208da8d9c19523654abe29b845b09c14ab60e681d300654aae30882190fd94aa62a385c90af54a9e15f830ca54b10f4220851ca54710b430d81d5048d4a8627084d90d1a41aa94fc42d0382090a94ec61b0386091294dc61b0386091a94cc42d03a2090a94bd28320ba189294ad2832527417431352918d4a11dc26b528f8cde0474235928d81ce08e2945c5f90be616ba944c23f250f1f3431252858b9a49da941c409017e08aa940cff51dee123c7fd527f816e03e40a145698a8616ec2b4527d830a0dda187c5e309ea159a185c30f07ca0c2a93dc187228149962089264a4f348748595277830e15ea93ac285061149ce0e38214a4e322f43bd526f81c208ca936c699050549ae2a7815aa4d301cc84c525ba4b622ba933c4290c321df2932c185046148a60ae9228a10303e4840526380ee4262930c66d04d9497e0ae8230a4bb1b243bc525b906215a292cc27b21e51b3e36a86cf0ca5495e0478146a4ab1c348be5253883e1dea928c4070e2e1dd2927c41301be08c40bb8183011243749195177833e45da926c0db019e00ca925c32d06e949262f98522a48f13b4291851f248b19ac2355243902e22ca920c72b033e0eaa91fc5f90a4548f60c6857ca4770c9c1a8c40706a21dd291cc66f08d148de039830ca46b152c0ad4833821a0c1a3f3c8330fce0d52919c0df046248cc172523185ca48c416f523385be060c918c66d04e148be20686bf0eed48b60c28374a457151c2d652298e1a0dd2913c0df04614896044811ea44706341ba522180e600ca90fc069023d487645987f30c41486e1b2921980a209c290bc143028e0b7c0349202a42b1b5c07182e4a42710a43bd9211a02a08fa828c16520590d468288350a41f0f94170520d8326402a905c817117d4826418856486831cd43bd42d386820b4a113c403019205bc1135207821e0c32902c68f0505480e023809c907320e445f52018d2e1202284c8b1104614228ffc0df046d47f6028826aa3f7067c39583a8a3f319a413651f780f211fa8fac1fd21e141660f9855f007e416422951f38cd247c6023826ea04701c481151ef80ea4462453c563114d4636039918ca24b012c892819d2082228a8f6c04d04dd47ae25a846aa3a719c4136459d8ce61672383c05123a50ce63838338a24b012c89251e98ce601548d451e7a14e1fbc88f51e580a20dac135841321f5478e028867106de09c28f0c8370b29477e2d3906aa3bb19cc02a846c89e302bc27851db82a20d940cd51d986ce09c22cec05508d5166e2ce859b0c05475e33384c71099475602a91aa823b014c08e484d809e213225bc667096d474e334836504e1424e03d9092a3a301e484644bd8d1a12f28e7c4eb0d791e7619683a8897b12f41bd44b7896e11a2091c0370246016a097c68300ba00dc097879d08e5016e02d91330f3b1e7404351af86c246ba860c2032181473626a80472211472e3388270a1a3434404d51c9865a10ac1d451c78bce16ba8e2c6412105470e320826ea383103c81f51bf81c614828dec1bd02b546ee0358201013946e6023806d235546de334826ea36b157c22951b38e4a15fa8d8c1fd012d46be16c826aa35b16342488474a3571a3c33491a9a23e429c13887ef04dd469e3398270a34b0c5450851a387ca0b928d0c67304dd467e78f858d0f1b1e34407519d80d6080404b519b808e09aa8ccc0490135465e0368096a29f01bc8a75195876208428c9c069012d46460c285278822182480545218a4217ac293518f8dae1bfa8c6c3051115462e21683a8a2c7196482a88089e3f01948b147818f023c7a8c4c03d0a0218aa8c3c6250fda214a315c531104e209483090c70c55450e031913305e6450a8c2c32d06e1460634c90a6a2ff0cd4870517b8582194a834c86d0d413f1641285308f0341a47e280630f02121c7b384d5099a3da47b0867d2217196488a8472a1a3176c04b45778aee11b2834cfc508de1e042db9069088a42f635784d6a0d341a43c08f61099e3da2834cfc500c61e04243867d08e6431c43590690f02121c33e86a10cae3db63ae8f6ca0d30ab47af4fc59f8a3d8a3fec7fd20ab41543504fc59f8a01b48344fc59f8a3c7a843c7250af13f167ae8f6502563f143c08487210e13542678f611ece018c86c82ef101a1eb408280031016418438482931ebe1d847b65087852e3da2832d0031011411e32e80a5007a0b44065906508a13f163c08fc52189410e14b8fd09f8f13fc85e4fc589863d8a7e1c65522293efe3e190089ea3) (q (ReplayFast.packedGroup 6 0x122401e85312312209c00587a5019520067398d63231a387a227cd2d1b2a3864227879f8dee007a227c601044208742f78223043e351468d8e971d0600dc68f8495086e01747138801059a384412a90970a3e136c7358b77139a273c05d803300a2366c227879f010e0a5415581e503ce38bc6cb8e50889f41843c28163089d20066a28d1b1d2e3a0c68f8e2700ba125401b8601044208742f782230542384412a90970a3e136c7358b771836273c019805104ca366c642816502de021c400844e9c4f088411185011cd6425c6894e199a5a37c470ac6af2119384e33183ed0bfa1adc32987610eaa1c2a703ce271c3e381428082cd183536566968d951be136861558e509b2f25946df4d958df2007a6c8c55f0f19361615082ab1c0d35de1e483749a1f0a7c3b38d0e9aa3431c2c284749a9702948a248eb91d616e44734d2d855e340a68fc133025a350a685c0a5024a450a5fec0632289294602990fa88eb017423a494b8d6e434a1b4c221043a17bc2fe819906d2065a467c26505bd1c062898468897b08841119136860b192436d424d888a121c380824d08a109b6098850114a1007e6fa88cf07be0fc417286010bde17f400f8305097a0b44136894b00920114292857b17fa024468f8d0b1a5a398c961813114a134b626982a31cd5347e1688505184a29446968125026235447548d9497fb17f42f78049008a15ec3008525097a0b4468f8505184a34b46cb8bfd22323642696c55f1bd9347e0248ddc99f3029409280ca97fb18042f784450916149460d494b860a340a136c3df07e20b94467801f060a340c25e80491bba17bc30080490a4a011402382d10a0a252c6c2826d1b2a04c4528809118360a2c2448d891b221a5495a90a684db14142f786010a4a0f7c1f684d12232306c6c8848d1b361d7c1bc826c9297243426891191836252c4afcde3091a37c2486c94b0092011c022890d043a2cfc829918d12be2b340b2816717f21c94612495f811e3bf4528494b8092011c022875f121b087459f83df0bde0fb42fe83790b022fe40b78c24897b33e40248047008a35dc69982a31a8a1d646968d331a7a0f7c2f783ed0bfa352c1bc858117f90c16698801f119e0f7c1f882e5097a252c486895f055e35c49658305052a38ba4afc2af12be39ac02a8d13854238424afc12d091e00d2486c90d055e3a0a486c12d0c0217bc3499083090e12cc292890d25720b446b185050a7a2942486c12d006a24324a5c4bd1296140c1578e96929718042f78523025a0b4403e83df07e20b940a38a50909f213c73d84ab1cfd213e24a84991d251c0610e8b3f0bde17f40b78165184a2b342eb857a84db17bc3008525043a17f42c0826d17f22cfc612871702de368225ec6f1003d09b637992c2806b1414823401f919e007c01083df07e20b9430085f707ce17bc1f685fd109e252c184895f05420abc15584bd006a3854756826d1cad12f61f685fd1a66351469c826d8cd21a3c894826c806b17bc30088cf0bee17f442783f107ce252c184895f05420abc1558d130a4a0c3401a801f00420f7c17287011be2347c28292c3097a397a68fc2d118451c063808e6b0cba4554282848f10f721ec84784508e031a0c21b82d10d621a3c68f8e071c8219a432e91550a0a194c439895d0e021e0a68fc68f07da17f489091291a3e19a4136c65304da1c2a68fc5f708de17f42da8e0b1b5238642828593184d344e00f802107da17f402a8e111a26381a4afc3f107ce252c18485ef0bee18042fe884f119e007c01083ed1a3e257c2228d0b05460a7c68d8d0f1a271a3c33391290ca61d84385495f9a3e33e416883df07e20b9430085ef0a4a257c6894d1f87be0fc417288cf07ce252c18686010bde012402385251aee347c09c92c31845347e111821f07e20f9c4a5811706192ff62b1834b17f9342e68580550092341a685cd13008e382a4b2c3992205252e4a589651a3e342a6a4c6132511342e6838d0b055e429c3478e109a3f25944a58d0b05420a8c853868f1a35259669885ef0c02233c024852507be0fc4172894b1aee01244b2895f1c15259602482a30516308c2828e6b2142387a4a5c5ef0c02088c11090970a4a233c02383df07e20b944a58cf9052a34d4853868f055e35124a5c2d11296257e2828c229297344c14a8e1f214e1a3c486c2af1cd5233e1ef83f105ca38cc4b283df07e20b9411083e7044638dc6bb895f12960c341848257006610f446792c3121a4afc37e8d44921b10f42828ddc919f35dc10e890d087a35247098e6f018214044678e9b02720a8468f494b9aee252c111821f023e08841118d5b04ae4b026bbcd77257a352271bc96507be0fc4172860104420f9c2f782230a4a10f4019825706124b2c6ad894b1aee4b246a44d77859a0b447094d5b9ab60bcc1778e369ab718042fb85ef0bfa356c1788d76a597088c10f811ea59334d46948d3305de0b3c4a54e338442088c96449659c660f7c1f882e50442088c4b282cf05a234cc964c26f04aa191c019496587be0fc41728964a58b1074219495f8442088c4af896300654b0e961850309fe34f2961cd430a0a398a4b2c22104462594960c96900654aee82984cf1a174aec14582a11a154aee70282951a0d414e82982a3052e3812829ce11051638ba754c13920a538ce1ef83f105ca) (ReplayFast.packedGroup 6 0x16341c48cb6873b0be477f8ba886d317dc1f883e7062217f42d68dbb1aa636ac6db8dc31b92162c17c8c6a803f0fc41f385ef0bfa007c1b4801900d201b403583071b56354c14b828b05de36fc6d48707014235646bf8dc50b0236cc2b18c6886d3007c110821f049a010c04e84bd09861ecc6d281db03b20e741b447b3a0a6428c6d482a31b7d130e16e89cc86d317dc2fe84c309aa16aa00fc01f0086200200fc7b31a86362400f806900da01bc829876b033e17dc2fe8368803f36243d98d43033e17dc2fe809d012e007c09a8d9520a6130c26a83698b5a0da46a5828b0f0136560cf82210bee17f41118257225200cc21f85b50f020a8c3b38df09b131ecc6a18d89013a277c12b92ba9b13067c1f885f707ce17f4034806d00de0c1c82980270eaa16d43c0828b1ab6388c71e8d638b2631aa3d9cd430cda1ecc1374d598bde17f426792450ed615f23d9c2dd049a01a41f383f100da0c1c32787b3004e35646ad808b14c11ece3d9824c9ab30fc41ef9217013d350e6a1813b049a01b46abc7670f3d350e227819f0bee17bc2fe809f012e134426984bf00da16b41b4857b1a960a5c7358d9b1d06350c74f4d4b8bfa17bc2bd85f7033e16b47158e231c3e36246a1c58d0abe07ac5914965840225948ce4d3d8ce2476269ac76b06e934ce1f883df043a088c07780f3009a0b82698c48f08e534b609d8043013534a6110822304ae01ec0194d1f8baa137a68dc3650af925ee30c823e92ef006408f4975a0061142486c073023d200640086ed1219257e206877692934064219490d87e20f9c1268073061201a410f890d028e046a486c24d00e601a468186f90e01200637d880091bb01ec8524863a25216ba400c6ed07e20f9c126864f061a2004036814114c20c6453f480187e21bb41f3830d0c9e20040a0886290030fc437683e7061a193c12688010112218e6ad8a609003050c126809f0d5e1eca299c4930a651ece036879f9be20a5c6e94701852a0abc71746618556386a013c02700521a2470941738f6605ca327c24d1a6204940968d5700d2340a136c64f04da12342518e7e8c9f397c73584971ccd09b61368e82889f19ac02484c90e0109363cf824d04aa095c829424d889e193c023890d0499193e126844f0442088c01982ad05460a5c33080970c8e193a330c24d044608840198647003e113c29e829705460ab404e864f897a373c6e98dd704e20f1c88f460192be3772136c48b1d3d09363cf8df0803f007c327824d04da1bac74b426d889e09b4126864f0d2a007c88f86010cda011c13882ad07923922300c24d05463d92126c44f04da095c4ef824d12921804249849f1cbd18064a4824d04da193c34a90a705d6218c09886dd089e095c4ef82750c02397c400867d00c6352a300c223044209b412b86610066193c8c68863026218042f7844f13be147c280814311b91986126801f04da113c12b89df0c9e1bac43181311e6e19824a4c24d04da113c12b8221044610fc0198047121b0a8c6e74661808e25d2126c01f04da18042f7844f04ae277c28f864f0dd6218c09883f104420f7c1118e6b0a0200f44a4843f0066011c02282df1c22366c1668661049a243460d849d1d3d25264ef8e6b0442088c741848913c6336454580910065218e327801f10c61bac6a2486384da193c8c68d290256113c12b82210446218c02380330286238a431c2a31a65193e6f3844f04da193c431825713be0fc411083e70446087c4bb8047097a00cc853830d022e048421f894892ef113c136864f10c6095c4ef83f107be0b7c30085ef0a3e308c4ba850112f525d673582a31c15218e16189cd12ee095c4ef897510c6127c6a282cd1c21218e12b89df12ea218c4bdd2c71a65218e09882cd0a02384483285308c9f113c43182c323e6193a4bbcd43059a3d924bacd971a7925361e581c90e820ea2431c3f107ce09b4347844f214e0c3412b89df0446087c4318117024225266f38d311bc63774005c5010015243e6e7829f1bad218e261886284db347c136464f9c3234c2136cd1b003e34b44a683e707e20c1c13683df1a360b7c227821d12ea193c4a4890f059a0324706897722ea430a4bac26d1a36113c4ef897b090e414c30085f70bde17f4846897493bf0884111843d009200ca4bdc94d07e209b41ef8d1b05be113c30085f70bde17f428f905312f6130c4bac9751c4525ee82986010bee17bc2fe908d1c0e25d61458e0e929b346c4a6426d9a3609b44a6cd35051634ca136c3e707e2347c18386011b2a0f7c68d82df1bce113c00f85ef129a25d428f8d630a0225ec4ef82cd1836024413649df826238147988d590d0e0294177914492f7088411189df006525d61f383f1060e25341108223009200cc69692bb12e9253611082230912358c0248033129a1bac6ad897a9ac7382c6b18e1f059a0bbc5f54e19859a373a4a6c3df07da121c2498491248a384474f856f0ae20b347588d9b06f20d2c4a64d959b2a347e1f88d1b003e0f9c9658d1f0611365e1668e0a9b2b0fc468d801f07ce0c1c4be8d2d9ab6347e37590529a37379c1118221212e18042f7851f04aa113c02380331a3634c4111822104aa011c01990971bba17bc2fe85010912273c6e98297052637c46eb84d50e0e15ec6f68d830abe27a268dc43f1bc527360238e328017)))) (q (q (ReplayFast.packedGroup 6 0x884197902ea28b103488c902ca26f1ab4391876ca063044c818512384ca06241bb5121831e4a3270fc0ff084a387a88cd04d22f9436e86d9264a20714dc8c750f984ca438a87bc703097943b622c8520a1b7407c0568e6ea187103c36a826705cd42960be818f0065423e22b8520a11710448765065a03208fa829c0b71b55414622c8e569d3f0fac1ee83f11d3d411e1f583dd06e540c60888032a00705e40194f3786621c2a25ec4bd114d3cce1b983751e6301441374eff8bb61db277ec32f00653ad61dc89b09c1f181422b8e0f0af13ac630482389d5b395c00c804920d6137a754c3091d360c3274fd04122f60fda74dc073223d3a5e11b900b009603c2749c33107ed3a3e21e843f09ad3a2607f823e9d07117439386749c0b38141bc4e7f87ee410415e86529cf7099c1714e73929242d2737c247203e01c408c4e6b809e11b2731c02b03bd397e3358e5789c245cc26b4e5180da4262726c4570a39392613282e29c8b0d5c1fb4e41832608e271ec40f0c1203ac11c836505c535b63038d6c9c6f0af48e74e0b8baa382a719c419207938be3fd84329c5745f40ae8e278e1a15fa711c5d724ed387e30b823e9c37107411f4e19882603ac1724e13885a0fda6cac4111b2938460d986170479383e2fc851c9c1b06342bf4e0b88ae15fa703c6531bea09f41d34e0587d60b9a6fcc70f100d37d639d873f0ca537c6196918a9bdb10448054de7881e099c15c82e09bc71b9437386529bbb277c9274dd7891246226b3c6071acd1e4625787908c9f134c32741e7894a079a299c12b0a6502ce10e80b29ba710049594dcf803643e26afc7251abd344e3378d129a07181c68147c98c1e1f226e4c6791e7134c602e8d309b8b151c9424035824a00d26e1c619242536fe208922c9b771014828412f892a04ba6dbc065235936ce01f91b48a8b10ec2a247db84a61f6a195c25306550ade12882b68f1709443c544e9887213a23f1c4390fc51f7621c87dc8fc310e43f04daf88124ada6a9c6191aa50d0621183408f5b17643d64dab881a08aa3aac06f0ea936a62529122914f00fc4534da58d26477a6d0c06b23e9366e205925c9b2f104c8ff4d958c0e48326c8c04d235d212e032884a86bf1a0c17986b10dc5092610f824882a70d7c0a945778cde15da694c43f1a51362602a91a09b0b133c7994d8380aa43da6bfc429202e22dc30c8d7b9aa608f4395819f0b5d35de219903b256d35c6848903105bd35b68058237015a41ca6b3c26d0cda09c46b1c1910471357e19681931aed356e20087751ab318644549017116e08fc6abc2f324cd354e214877a9a9710343e1901b205a48a48be4d4582ce350e206902c868318541a04d398e761cfc3664d1388ca18249474d0f8c32405c45b823d070a1dea683c6110c49340e0c987250af9277e06f9264939b2144312490f81c249ea433c60f0c4916662cc823c90b3104411a4173814a00ec0b9484f8c2e069c11e48438c4a2006854877a8f9316e481b47ad8bce17c43d5c72524791e9685886268f43070421683a48a330c2418680ad2441144630482368727030411543918a221464301433987260f4c1c8415382a60ce23c8c65920aa448a3aac4bf1a591c0633682db04dd15de02985768d6f13243e44663899e42b2330c06d10b1193e29d89d28c6b01ac0a881fd03bd021e1108223010d17f617c839a87db0fb473f8e7b093a397a1f6c3ed1cce124473143ed89161224749439b871231121b4c02921b5079e0f8908a8247048c50a81671455048e0b781691419021e12a804d006500de25980278a26424200fcdf5003e0da4380808704da093403d801f06d2021c136824d004e1c04039807707e217dc1f385fd055e3a0c6df8d71006e1e441868ead0b6a3ad41798d62810f0abc68940378d6e007c1f685fd0e021a5401390a3055e0a847418d711b7e384421b805d025219b4136824d1a8a00a400c8037014a434c138826f06ca0d9c1618d9b0e16079c0a5839b05d604143d587ad0f4a1e1440687a119f218d4698808709e639ac2439090804f0abc6d0401f8dd6007c6818663004e0aac72b4027803e20041368d030cc60934330807b0c9e009c37c8753109d009e400826d049a007c68186630cc201cc03d864f004e1d4c15581228cc71d54327c663004f007c400826d1a06093403b8661004e093403883e700ee0fc4183864f1ab604f453046638cc6007c681868f0ece1982331c7670cc62004136824d003209c4014801f1a0609541f883e707da17f41d4866100e60a0c18686b70ca61c743854661852a1982136c04d04d9200600f88011a0e007c68748018ece36123c8c3f107ce0e6c91b9128824736bc6af8e451c9a34e40f681228987224c38c400f801e06da25ec79122ad0da600f8d0284db19b416e826e803f09b46e9806d003e0934261890e84db007c1498dd6803f17dc2fe801f03ca081c105820106d2355c12b912913be16bc40084bd10ce09b46d28de31bda360c6ee8e0100ca364225ec25713be080410582070442088c2438093097a00cc88f843f06fa36946f18d8300ca37746f6858d1085200634787b38796447a1b4c01f0402082c034806d00de1e7c2fb85fd0b5a0fc41f383ed004e1d5418883af06d2374c3d98d671d1e3a2473f82f90712163c62447b39bf2087c1ce8d6d1af6) (ReplayFast.packedGroup 6 0x360c8fe9376a7d7014416f53e981ce08ca9f3c1c104214f962008776a7c71ce439e86cea7c30bb43f542638d2e098a2b4c1690ad14f7e159840307ad386636b8e188ef3101c3bc53dd803600ac0cd53dba1d21f3a9ced39d20594f66015802502314f5e2318056a7ab1afc17153d3880a05941a68dbaa7a3412c3fb53cf88524ef420282b908560f2c9d490810fea1f3c8748432a57710a495d43a7866a0e9a1a7c327069d4f3620f9358a79712fc04c45518aa21c2a9e4c74f0eb61c2a9e3d3bd0ef94f1680b88b721014f0e38b816906a11dfe30a877ea64740b48be815d26452e2e0b48b8aa7834e6c8269250a77b10349de53bf87824c846dd53bd917623049ddd0e91c5d4ee60d4816aa7430ccc1d4468d8d1a194a993c42d264d4c8e386901ca1d310349d047938e9a3e120b5c4230e6a43a41a0416182c205ac3c947a1a53e070499187a0a76f0b7c33693aaa76b09ec18353b385c201349d8c66904e14ebe19a93ad8e3643829d5c04704e14ea680b88b723f60fac84053a7a02e22dc11e858f0ef54e963a081c922962374982508f8a6e423a9d1d3630bf242da9d0c7c3203640b49cfc34922f94e761a5917ca73710140b7902ca7331064219504b881a1f0c80d904aa10310a48404e1188423842825cdab20961dda9cbc8b70e56494a9cac7c320594e4e9bb91a780aa469a1a6c7c50fca0d329c8c06902314e3e9c78c79077e329a9c7c3b50772320a9c6c01d004a025a9c5c7210ca54bfe20692ff1b55472e02691caa713110c21e8578a70f01340258370a70b17cc80f532fa65e1fd29c1c01903314e0685c9352a6ff0dd40288372a6fb0c34184807321bd343e2118d0f0f814dee30c842904794de62148d0e92f710a44bd506d88c6065483652f7885e4bda9bbc6050a4a17e42c053758bb6138297bd2f7022601ac121537381e2085c3ad9344a6e34d4c0238370a6df06148f69264a57710cc80c92c2877b4aec65383bd16194db62f8824aa6d70afc06a8fcea6d3362429053678dba03e418553658b92151c9b1c45720d94d860e89258a6bf063c9aec26906ed4d6e03b830aa6b348b43be425984b2095c184535784f64964038830aa6ab1044720819323d9484693384290c3248429a9c371267609ba924c5db24911dfe39a877ea6a30cb4391871d1c0d433e3b890cea69f151c2e4860508ae15e29a6c5290dfd4d2e0e881cb00654d269a18077060d4d1e302901c870f108c30c8d53070e08f2749c76f1d254d16025804d06ed4d0e18683070d2a447a84ac60521294d067688ec505223b0a99fc01902314cf69778043004603b2890c60908224482964c42d259127be4f789f30065422e392908aa66b1c943039334a3db4cec8f68370a3f718642149017116e47ea99dc3710ce20dd299cc72b0b694cde30a8cf69c270cb470945998c2e16ec2cc533583264072999d1730f9d4cc61b9866d1e654cbe45b8d52a03b172c80e532d8c36092a995d02b22f94ca6302851ca64f186c0ea824aa64b1e6445f5119a2324a0a97fc7cb25fd4c8e8fa83a8a61b17ec2f6857aa5d34ba49868ec6a64340ec219531f8d4a1bfa437c87710dd4c761ff931b82ce40b298cc06900da0c1a98bc1c524b14c561f5835d05c14bf6207835725f94c4e23691dd009e0b7a965c40f04ca4b2a96dc40f04ca4b6a988c5f301a602d2987c40d07254c3615782951fad3b6e1498edaa617153439c871d1e6d16662a18598a45310a430c922924cd4c261928cd0a60f428c74d8242a60b174c2d85303891a3bba80ac42920294836206920ca6030cb41d252e1816e4b8297fc8b50ef14bf616b83f6a5f7091c038901ea5f3103c0c780e504614bde04b92ef008a08c297ac8a925e722dc1a052f18be2091a875d0eb04854bbe0218096a17734441568d1c822b42ec08a82e4a3eb1a648fa52ed91760d02975c61708520d040d99228854b4bac15282991eb94bae762828d1d854ba6974829b05323b42974cf7705623b12973c35b07ed4b962e992bea5c7057410952e18f3236aa96fc40f04ca063c1b852dd80d6077a19cc7e906714b6e02182dea02b0ae4183904f01f21b7480a897aa5b309f418452d7861a0c1c34a92d580da447a969c04506ed405680a9266a5a315843ba52cf8b6e1db2817c42f205d379e36a8de6a59b0f1448352cb81ca0b7a81bc5bb206d4b263a081d507514b1e43e88729c83181c72052c38c3242d2960c5030eed4afe9368289213201dc2d8528d865a47643f7876f25194af620c83bb08654aee1e283b916014ae6197815106e14ade2008774a56b067c11e528f8e56354a946c32d0fde10ac3b88e06a50b174c0e18210a4ef36241bb525d8e4a06341bb524f8d221d12924c6af09bd491636b82e2a47b013c2bd523780d201c4107522d9c5e23020bad14d0b6105c60e384790b6100160ba800502e148a680a823ca3f7354c8fd823ca44317a42fc8524a42f176c109425b84b63bf28d7c41f235d4206933908112f5484e8268daaa41b406c3e18dab0eee02dc35f91c0a3ff179c92451f580e6429a8efc771057a0fda8ecc40f04ce1c8c1b94e898c323a228dac6dd0dfd46be45488b5235b343c7174eff8d5e3bfa174c1bf05d13ac6034809a81d703ac75851a184ce1c8c1bb518b837248d28c4c5cd0a8e3d5a8bdc425047d45ce80d8776a2af)) (q (ReplayFast.packedGroup 6 0x171c38c888f107d160e03580450b05435e070852083db07b42c685c69d8f1a1c86b487b8a0a00f443d9154854b0a947af8f71051e3b1aa78cd4316d553be2dc8866a9db1e6480454eb8f86350aa1cc6112872494aa74c15d0afd539e2fc85eb0af152ae30894aaa9cb18142bc54e380da429a9c1c0252705538682e8622a9bf06942109286a9bb350c893823ca7730c9c9dc54db8c22100420f862710a2214c42e88b720361fec929877508661cac38683b10ed9488e19683c72445496e928871724b55366202902ca9af01cc8505337884e210a8c5c8990e6d388e3038e228a67018c2994dcf843a373a6d2c611266d357e0bd918a8aa310446af4337866e15421f8c0791b490f7e1f8801f0d7e0f7c172451984b21462919c413246518ae244862a9ab7109c6ad43798822429412d8378a9ab535466085c3160553562e285c1161150d62118c3e9fab0ffc7ea4fdf85460a2c7ef4959937250d44ac54d38e8216aa6acc41b1ab142ae30890ab0c49516e392845f28b615f2a68ceeb093e3be2a67c40b0ee95336204822aa99707248a354c9a64a4022a63d1af216553168598b3aa9870d045dc54bfa97e27642dc89d6a2e710048b9525d879a4972a60c023003203d2a5fc5bd0b822812140c257050146f66d78c029fab4c841154ee182f246f276dcedb1faa0a547704edb85563b6aa5ec571265115be2b78374a84b03fca1254bba09a42caa5cc41d109d52de3e18dab016e103c17283eb1a95404e6a58dab07d6404a864c41d219152d6179897aa96742cc527517b81fe45eaa58c43107ed521e42986268aef15dc82347cd8f9a189aa1bc69b0ca5506e60192eb182d3c0630987c10f86405c4298ebf847e04ac3134ebba3f622a2735c04f08d104b675d8ebf025a3c02544c51b1cd5288e5118a1b0b7e2a2279ed48728353c9e2e285c10a562c62766d07b0b553af67668ebd02663c9a702d4371e7a04cc75f46758e4619d2233ce0508cd19d613386749e7b50dc79e54619fde3baca308ef8890719042414ebb824a04a475d54af8bf217ac2be54ad881240b2a1cd439117d52ae4008626a9530f8c1ec8372a94f061410b54a58a0a3c2287cc40f05c243e417254a38bae137aa50c5db09bd527e20f87bca93b4d148714a238b8a288aa4dc0b107ed52661f5832d1d51525e00e832f03024d4a720c4111c8121962a5886483f302040fc471f86621c7aa4ac4a71fe5384e10f8e12a837506c50d549383b216b285dd0bb05560abc7295491a14a402aa47c40f04ca448c98a8370a91b02dca45c3ff04553fbe7f78ff7091e3ff2a30c48d1de13fbe24d84a71fdd50aea15832528c152262ce8520a90f17142e08a2099b7170c66d5485a68a03c2a41c19f0b61288e2de8a22a37b153c8de52698b3a0dda8c0d26923021e727f5d0b314711e1e84884650f0e19bc1bb4ee59dca0aac1568ef89dcb3b941578fea8ccb19943348372a8ff51fc2335481a9022c242df8cd2a903170c2dc8b0a9c0b01547025315881e4c526bbc4091aed210e3088842a8ff10440c7804f046151f63ae8378a8f7104412d837506e609548524edda8f63b741458ed8a8f70a8414a8fc0a8f3182428e547788024b12a3ac19f250d51ce0608b26a8e34e1c07a546f972a36bc595546d81ba00ca432c32f10c951ae33691f0a37b0cbc8de43058c820c12a34c3eb07ba4dc2a33cd890b015176848945ca0830d948205465a70e03ba766c12902563b32a31cc4f168e0e4c52d546194720c7ca15471f8e3e4382a2fcd8928bb15ec1b78578a8b7060401954598a5a32f2a2bd457064a0c6c626545794f60c6452e5455881e0dd273fc40f1cfd400e02590029ff33fe47ff849b1de9514e33584649cd719ac7355451808a400c04e544f808a0de2a26c3b10865512ea2390c4a89306cc943544780de5116023809a8f9b1f3411e52878c264a1c11e5443818602fc5975065883a4192722c0471d610d861b08e44a883083c1b282149c0b103c02780531c0950fe1f583dd06f150f61d88214a60301c40399300a86b14ac93c4321a86a0c82820d09106ce15fa77ed0411dfa0fdaa1dc06f02893de617982ef1ef150e63f98626a86f04a40958ef4864350545f4832114b550d61928a48a86701c40348212947728ec1929432947728ec18c8a40a8670c6c5d2451181c21442a18d01b21652e3ea188b8f063a28e2a18c315064628eaa17c613083a50b631387cd047d50ae5ca8321148150a61dc8ba2a84f252411f5425884a3522491c9372166248aa11c52f0a5a3162a10c5e902b5507e18c941d863e2e3a944c613083a4a22524c319063e2922a0dc5c3150d50663648dd2a82f0c741918ac28b2b183c2ca4e638046398aa0ac31b0626293aa09c8b7202e0ae42159080a823181c6cb540f804a00640ce538b8e364e2aa06cd8924c23d1c29053d5881a1f0c80d8dab0eee02dc9ea540ba08a1ddaa04c32727bd501e0e2827b075550160c382389b8b181c6e254038c0e08daa00cd8304e619b428e53ff81ca060c118533f80364cfa9fed38d25b94fee0238096a7f34264728807704194fa6304818327d14fde3929222a7eb06cc0b553f3838e01a410a53f180860832075c41301d5358e303841301ca358a3bfc4230efd3a262138e88971705945c553ef8c3644429f6c42b2751474e8e992611e8e) (q (ReplayFast.packedGroup 6 0x469c02393b100c201b401b84870292226c09d809f1bbe12342458ea1041621e21cec29b1c850526a888148873701840348037073a01ac03683f307d20fbc18383a51a0254442228d691c4a36e474282ef0ea60e6a222c061006e0e741d2951100521dc43b78255029219a43518652874b0184036839d088a121c6c49507212217f404f8d791a821674034806b1b260e926a0ce29092238b41058e4a874b121c04f83e907e60c1c2fa824b07de35546b58491092635bc6f9820b0ea6173434483a51a81364e24380611b1242442fe83e907e601a4036830705de29841928c509af3121c01b8061073a362484885fd07d20fcc034806d060e39f46b48e2505de346e0958a608bfb0fcc1f09214873b00dc24383f307c217f404f813b1bca0e742468ddf1b12113c172439d806e0184034806d00d617f4243809f027637941f483f3060e00a43b8876f07c217d42fd8255073a37048f9866905ca194c227868b0d1236d42da848b1b261dac6de439d9baa37941f483f3060e1dc43b785f507de17ec12a839d1ae619a4329868b0d120ebc2da8d7d2a2635e21cec3e907e60c1c1f485f504961dc43b783ef0bf609546f986690ca61a2c34483af0b6a0e746fd45fd87d20184034806b00da00a401b877107e61dbc1f782550bfa35a47128db91a363a143348653060e1a2c177839b875e0e6c7484d1b80c200dc0368e250536391c1058d1a8bfb018403685fd092e123474083b10536392e1f083ef1c5a38841048e4a9d030f841f78d1b041608247218e4ba21a0dd268dc037090e17b42fd950f2a2a16740508d1a8bfb01841f480690bea01ac036803707e617ec18385fd1be61a2c34485b5079a364e1f483ef075e17d41258d411b5a0a4c6d84d419a8235741498d609a83350470e8e3f1c72164c1c282f3189135061ce82931cb121e671882931ca517f61f483f300c201a40368307011200a43b8876f04aa194c133832080c3011c01b848707e60f8404e8061087a191c13782710bfa34b417288792a1e1be47508e85091639b243cc487013a0f841f791c50ebe37cc43c848d1bc921e621e8dde8bfb121c1f083ef1a0254448e2875f1d0a052673684891d3101862438047013602741f985ff07c20fbc03081490bfa3a0443c91a68bfb17fc1f98487008e026c03081490056027401b83e107de09546809153041617f492691ed04d517f60238487013a00dc2ff83f3013601840a48d01041644241f480b50212226c8c085fd1bbe12246f245fd9c960a4c71441499a5a04e405a4061808e121c04e81e5013600dc1f983e107d20fbc2fd8255006605242fe8e811a5a04e444d833b28a2056c10081bb26e24d0c17293f9089e018472782931c59018674a8e251a8235a47308d93049e018421a855f02e53a562458e210526390a740c487008e027401b85ed0bf634048d38d3d8f561672680cd011a7a3a042448e949a7b12742458e7c9a03398473284911cd1226e1f983e104d609c433682e48bfb44248a9815a806f17f46ef8487006e3404a2383f307c2362490a909090f344348e240378bfa1a3401b8e6d10d31a3412a8673286e098e14a8e308023223444887830f4e004406540378bfa121c25684af006e0ac414e826320ea3882261c7370d6221a444d4263887e11bc3b885ff07ea17d42f6825500aa362433991a72a0e42442ce82c3286e098c19d869309e6154ca8c8e1d1c7e38e469e91391c7621e438184c2806f17f42378487006e39a43ad8974806f469c2ce8725006d340612a85fd1a2a19cc3ecd4371a1a1a3414b8d1c8bfb10fc3b883f30bfe1dbc1fa85f507d217b41f782552a4e129c3ec943704c6194c349951700f201d40378d01075e0c4467e8d0d1a4e17f46915517aa4e129c12a87d9286e121c251849f2a2e547614b8d0caa2f095421f943707e617fc1f785fb008e511c13795172212454c0ad8033249a02d409c82971c51545e14b8e2ca38b454c10583748fb3549c25184a7090e09e6338866d0c82196421a83e907de0dec8e2805900f201ec0378d011a1a34646908d2519fa19fca8e8d230d620be413c8d270eae0e94a8b4279849e1c0c1c4863f0fb209e2a94c43f07e617fc1f082550eaa027405a82e500663b8413555278d1a37caa92c24f067602740f2843507e617fc1f785fb027204ec6b98d47016a018401994510292056c6ce81732212157c750468d84aa19a434655178ede1a5ca8b5523961e1b2456554378ee21dbc21f9436aa431b0400388068adf16742b8856ea3b701448ed551f891a229a746c659094e00e201bc6550cae3ae474e80371d1954763b883f307d21a4c8f783070dd11a363b8876f087e1a32a8dc56f0b3954667148e211c4a00dc71a55178b3e1d12a89c3890b26544aa8ace4f092e391aa89c2f118915446a888493093e3982a88ce7d091a3992a87d50f091a125c734550f9d02128c730550d8b9e16aaa85ce4700ce3872877c1fd21dd542634886e8aa0f1dc43b78255087a19cc32955058cb6157427f844c92eb196432b8e768a6b13fc32e89750a69540e0319164aa030b3c788544580da5112a7fc58b0d0a1cdaa7ec48909fe1974239800108a13d769a082a9053a3d72a7dcd0721624e62a7cc7f70ff253de3e1901b0fe653d6114917ca9e7059c6a191cba0ba53ba8aac3672395223e8cf858d0c62) (ReplayFast.packedGroup 6 0x1b6c161800b00b21b3c4ea89e309b614041568d3b243602842c081e71a9a158c4fc405980ca09b400083a50ee219b436d82c3001600dc32680590a020ab415782971a7633ec69b921b0142011c34c81e71a9a09c46a7833b21ed0166032826d00020e943b8866d0db60b0c005865908de00dc66c84d709b61a0c228906100b1002e6a3813100151a0e336826d007e00f4697879124360ab469d4059808e1a0c01b880b104e11cc298805902424342402c0010dfe045e01b87710ede095433486a3107901964028e6d00ca1bdc738406592ea39d43418001101e201473686691cca0e9401b87710ede0954030889b0a06221c69f8811015a43642398e2100b20174032868f1d3634546da813527f6070408b4975901e1afc4028e6d0cd21dc41f9876f07c209543448653004209bc17288051cda19a412a876f0ee21a24329802104e209bc8c68e2106d200041d283f30bda0a5468a813527f640a487c489b900a39b4334803704aa226c33b86890d1e39d471086b12255226e3b8876f107b20f4329406199b2278c030480f900a39b433480371aca226c407880c91371dc43b790d92266388473a90d3107b1abc4ea480f91020d7c3788e74900b00dc33e88051aca540c4088871006e0ab41578e431a2a02844ba86a0900b19f401b82ad055e0a5c7218d151c42011c03480a1225225d473c86a110d6431c238884b0b0a162c6da8e69040646740eec39903b91ffe04d87fd8416135a3c8c7710ede0954136866d00c2351a222c0011bd107b6436886b20c2431ca7e41e789fe14046cf826d1a5d00e63578e8e800300e42db86fd08de00dc3b7800109ba11147368d1d00ba07b433891e3261a367439481e703e2157c1b382130f1a394c75b829920f638c20f6c6fd088a39b40008d1d007200dc759855d1b521ffc40290c7210a44c40f68eb71b8241ec71882990ea2394a222c001088a1c261578d14888b1bf401c85b700021dbc85d84450ce2478c342c367261a1ca2222c6fd000219f485d8659006e1114336921b055e3542222c0390dfa000433e90bb086e00dc22282af1a4911162ae87910ea211d46934205855e3482000c6fd0002478c0508df3088a08141568d8c888b1bf400080a1088a37ca102c0370dfa00e46f986590cfa1ff2000c6fd1be600e42db85fb0bda15e4023803707e60fa433e8975000239dc1028f1f1b8e1a1444d82971c751a160008684840b00dc40590611b66368c1028685855a396a102d21b06ca0814336814923f9000634280010e121d4401c80370cfa0a5c70e8e210aba093a384c6850e121d4e6ea829b1bb11c26407804700d608048ce853d01390e7614b8e2080031a1401c85b70bf617b42bc8753000215742b08db51b1e0e7410091da80031a143a985f508de00e42db85fb0b5617b42bc80470dfa00dc9678d350b1633940008db50a7a4672000c58b006e340441f883d20c2431c3848001223534062fa846f0b6e17ec2d58d011a6134d614b8e3e9a63011c01b8ce51a62171a680c06b101f0a5c6d64753807225d433e8037222a3c7a342c03912ea19f42db85fb0bda15e401b806d0d0a1d4c78f880f108e34042ae85611cf2363c38194ff06fa0e1496a8e430c82486a680c58d0bea11bc2db85fb0b56011c01b919f1a6233923a9c5f508de00e42db85fb0bda15e44ba86850b5601b4023803707e60fa43a9889b1b9636d42c5855d19ca3404698c1e50a7a025a680c58b20ae1e3244dc06d233a0e6409c93431ca11d4e01c85b712ea1a1437e876c8d0b19f401c803722e241ec3428f1f055a36c2342c67d006e4452222c2ad1c85093e0f7919e8073093c2228039055a393a01cc445049e00e43a782ad1cb9093e01c8e030eae00e43a88ea6840b011c1b28207271a066a01cc6fd08de340401c82051d42226c26e42058ed2340201ccd011a6a377c3b186850dfa00dc6a08753040a093c32c80390aa6476c6b58d251ade21ac8638d309adf00dc3504d318d0a34c26b5c6590d0a158c350886b218e34c467f4039849e196437e8d41040a1d4c3b18685086e00dc2f685fb1ad6486c2c080391aa3349467f9055114d00e601c85dd1aa21ffa6b5c0370c8219b485184751a4a0a7471d44758cb21c0c350886d20c23a34229844d2a423482127c6fd1a8208143a987630d0a10dc01b85ed0bf63acc68e865f0e0635ac3ff90c708ea16142ee85812436190433690a31d5638c412787830d621bd47574d6b8cbe00dc45380391b3a154c8ed4d419be600dc34286590d4221ac863884b1b4d34d637e8ea11a02226c1578d189a0334046f74d0590f6351a680c4451a021bf432c8685006e1a8443590c7109642ec3a98da69a03390c37e82ad1cd90e761ce8e209137011c73486590d0a00dc2f685fb014215e475286a110da21ac83090c72a3e212c6cc8dbd06ca43ba43ccd751ce2018c8854753808e134488445fd9caa0ac469044458dfa37ca0a4c3f307c21112030c6a70ca500de0a485fd234e121c2ce8061006e0e6c88e8de51a0a12646f745fd80c200dc6f28d05091e377a1d2c5ff0bda147c136851c87370f842f683ef0bf61c9469a857c829337cc01b80611bca126c6824061806e121c1f983e1008e01841cd93b104d6469c138866d02923a14a88950f074a027c222c13b05c90e960368e2504160a6c72341498736))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc2f685fb014201f2033c3c92135001e032869f00023624339843d0ee21dbc2ce91dd000e434c8814007800247742ce80650d3e3624881800123ba19cc03087d7000e362403386d71d45019e000867300c216cca83869123ba019400386771b1200dc03380a10ea5019e03386d71d71019e32b86a10dae21ac7438e351f72431c033911a80cb01840008065099e37ca032c0610002469c6c490910b3a033c1f983e1025e0634032412f87c20fbc3928374819f00042ce909100c219cc6c483f307c217ec050921b22b6082c032d215013d0186000806100ca033c43480012a0e3a1434782951c49033e15780658002018433982550fb2345a030c46f0a520004a838673087a1dc43b780610d1e434c03284df00023624294918f21210196000950700c21a3c3b490ba80c300dc000950700ca033c23780070a52362409786891d561b5c0309090825f04cc02e80070002541c33b8037052a38c471a8e3904da0aac69b84731c3a04bc40687071052362c29881f109e638b42659090819f0fcc1f48d0d1a3a1a241848d2305e21a9462d4065855e5472003c0010d7e10f4339800704c6019468e85290ee21dbc14b8d0d21a61bfa032c0012a0e0e9434886951b121afc1f983e105ca0e7413191a700aa10f42f685fb04aa0e6c03280e3019e42448ee84cd0116516a032c2ef233a0192177c3e907e60c1c2fa83ef0bf6092c2da83af075a0e2468d812b05de291454881b31b590e266ae8d55071235f21d6cc45063629da1d2c6bf04c64d321cdc001234e015421e83ef0bf609541cd439d8002362425c944701c642421cdc069026a02b486f8097212e0ba4801815a84c700046c486bf07e60f8417280072a0e19dc8d380370d1a1a243478263099e36142ce80e3013e06341cd42f999c232ac9758bd084c7345c6918d0d0d620bc489690d8824f426c8d34117a436456a03ed21b0af901966ec8dd5053637ca030cd1f23b9001e00086bf0a52541c00380610d1e1bfa030c2951ba9001e00095070d2a1a240034001822e14a4000807d024e1a34030869b00f641d483585cf09c1018600081270d1a001e131829d1ba9000608b8529074a000401b87710ede095400386690d1a398437b8e8709fe0182003c127000e019417c8df7087e1dc43b782550cda50dc3298693052e38e217cc25505f239c4336943707390be601b8679022e1964350886d20c2202412a8df704da19b4a1b845080cb001c21f81170a520e9401b877107e61dbc1f485ed0bf609547558e6d1a3a09b43368d47286e194c2808e310d2604c4757830905e2316452f84c108ee02541498ea118ca2b7c72985bb00ca15e46314007800e37cc6ef804707d20fbc17c914d089a01bc26083ad013a442410583a8889b0be40378255286e19c48a6869b20d645e42fa85fb22be218a17cc11709fe195435f843f0a520e9401b87710ede17b42fd82550dfe1a4c3298671052e38ec17c8e2d0af254142ae81e7100618bc43b86cb063e331a17cce3b00de17b42fd84c122a6362c2c09182840b082c04e41e7840a5412003c1e7087e045c01b87710ede095468e8d231a2a1954349843509fe194c3388d2505f23ce4436886b20c2225c7e39505089a001c68c8df90c6e5474349914d00f60df483585850b3e1cdc69342f99a3a19fc33d8d0d1a4e01ec89490ba840b418410242799b9221bc89c420590da3ce20f3c6bf0dba4d3408bc001006e37a408b86bf03ce0be41028e851cda347432e87551a0a09e2102c68d1a2e134c8f986f30292081474542f983ce000417c8e850ece00041558e46888b391c34782991c490be63468df303cf079c6f482af05f10c4603591b085f300046f282790dea348a13cc4bf226a37ea032c76f0ce2478c0324205808e1b7401b83f307d251147588e251ad20c4417c8c5a83cf37a408b86bf024e079c023806f097e511c09c81492a52120c13741e78e1237a40938679022e195435f803710f6079c1578cfb22aa349482a84350cf200dc4538cff243608142ae84751a4e0a5c8b08d0c840b346425d827883cf1a7c85d41278002379208bc001022e1bec743411784aa10fc34681171cda3aac33694371c620a5468e804700de12fca23952504e1045e12a8117286e19b483a84bf0409045e14b8dd480cb1d8c34240598cb2229c25e90610c6241a2000c0010889002e28289e2800300dc3b8876f04aa002c00086690d1220f2000c065000213fc28080591d5609b46a3405980161bb4005806500021404341867d09fe00dc43c40018016019401b8059000209b46a381e70d0634aa000c05900160194000846f006e045c7558d47024e35cc8c68e31052a0a4c68e8e5300d204d49fd87fd1c89049e32e8063025614c43158827104a000c43a9061218e1ea4a7e81050c5e0c4c36541178016016403280370cfa196434181270cfa00dc6ba81170d2a0abc1568cfd1ac245c48518d7d1aaa3f0c4254683800211bc8c68451009a0a5c15782ad1a1a387403481350ffe4fea228c2971a6d079e32c867d024f4454a81405983ce01940058001074a00dc05b83f307c20b94093846f00b23aac6b982d1231a306c71884d705261da472941e78dda002a093c063024e375a08bcd73052e357202cc67d22c5002e6fd8001074a01942378117006e1dc43b785ed0bf60954402826d0cda) (ReplayFast.packedGroup 6 0xc40148021005e173c11789ef13da183c31289b909eb45cc429445588aa158c7a182ad1e91115630486510c8e10f47c886db082608c416e8377132508be2ed86090aa61da43b285ef0bda19443268647006200a4010843d033608bc7c88f7d1f1e0a6c36d91e71ee508be11785db09ea22d43fd84551396107c966843289eb1ddc22ac401139508be11786110ab216dc312885110a6406c3bb83d1103213d427d8f0d0df63c22228c03712310106217901e806f0104243864d0c8e10fc0148021087a16cc2fe860108a2377c7c48f8f0936125c7648f8d08aa082c7be829b1ee646a401b8f6088ab00a4010809c88a301042d985fd0c56123c245848d1f463b4422880b7027636ac3e1845488a30104315848d0b6617f42438fa309163ea42478ed10c5e3e1401480211e1600f431b863122a2430404c8f491eb207940a5845108ab214c31484d288a31144874906308a918c602085b30bfa18ac2468f0b1f4619c416886308ce30104315848d0b6617f42478ed11f4604e47958f0b0c6e00f42458cf90f4e200c22a88530c52280a22ad01b08a245f432f84548c6f1414318c6fb1f6518be0148021040918ae020843f0b6617f47ce84a31f3610fc3b482ad1efd17f621f85fd0dfa3e622fec5fd09161d9437e8fa08bfb10f437e8f8a8b67010421f843d0b4a1d942d98f8909223e322d9c49d09123e6a2d2c43f087a16947c484931f1d1696244849f1f39167e253930288df11bc6a1458d881e488a29ad4bb1b5d120e128825307ad01060208a0288e710742af444d8e1a4512020c0410ab6120c239844d087a214c3e1901b08a2350c6d5917d12be057405b870d0d7e4ddc4fc4483889a120c42987c3203636ac282895e890701042ad44738082156c22689d5087a214c228848313d1113602089d5087a113424188530ab6280a226c535089a11cc02089d5081a28244f486110c4e214c29e87c30726239a2adc6110c4d14d6239853713a9113623989d50a6e154c29a804113aa089410c843d0c16280c308862710a2214c3e1901b1a8636ac8be895f0ab6158440c84fd089a39a473390388a6b010410c8441087a179c3068a030c4e214442987c32036350c6d5917d12be02dc35f85250a6a156c40c84fd13c514d6220843d0c1a01042f38a030c4e214c80d895f0d7e1f0c6d580b70a4a2754241847313d2030429e88e6890717542414473808210f47c5404193aa1034259804108e616dc2e785db0baa282c4838a090a864c6c0b387c51062159a239c4b30b6e11cc25d853488e712cc2db84730a6b214c2e7858a88e714a421e87c31b5602dc80d895f0d7e1484259858d089b35142ed88fe8083275425984730a520104226853510a6406c4af843d0f8636ac05b86bf0a4216362ea89e88a6b16dc2c585c913f1113650489f30c0a1132020c47313aa12cc2db8529081a08943238031004210f42a9845110a6173c2ed858b033227cc269890702424c6c0b387cb116a257c35f91bf0a6a01041378f408b1712f4312456f883e10ca2afc3c50865134e98488ec898b140c7c844bd8c1e27f225dc40d0f86406c9608daa896714a401c44838f86406c7158d4288eb232c296893688e7140427f83ac88df41344af44518f86406c6a1856322f9113e386815d22891136220843d254a147c35f8445816e0eb6909895e874b17e4994439da3721be41714397872e45ba1cdc13b25dd0e2603685a486cf158c453834920c50bbe10092dc84f33be41518ed884c73d9c1508ece82933b3c0948f2880bb01747d48fa109263e6a099c2a31f3904be0978f550b1e3e7a097c58d0b163d6a093c1271e8a15747a541278ac2157c7ca407d9f520ab47c140658bb215fa030d09101c6362202ec05d1f46125c7cc405d895212447ce403785460a7c7c24027853e3fa2003c055000234a48f44001800e37a401b8001234e009c289872523b900de030806500ba00048d3802706ce36241618673087a00dc3b8876f0e4a477427985fd05620a6c32a8d0d21a609e469140618002469c0308d890bda17ec264844f029234f404f4065800201942ce84c71be5019600091a70e4a009a02ec0650002469c013836723c6541c01b8d8d00fa344402e81f11ca61a34345868f098e111472e950b0b3a154c3c6407d80ca00048d3802706ce541c33b8d8900aa00dc264844f0292027ca23809b0b3a0794723806b0aa6467c6d8405d8002469c013836700ba391c25987250b39017601391e30002469c1b38d8d1a2201940f88673087a00dc3b8876f00ba01f472e91310f1a20442a9887123ba0a742898e1d0bfa434c6e48e5880fb009c00091a706ce541c34c829d1c39019600091a7004e1c940308001234e009c1b38e4f0b3a13242638d1905623a82013c00100c2009c339921b0bda17ec2be859d0a6e4772013c001004e131c26490ba804f00046c4802707e60f84339884d05c9018600091a707c20fbc3b48061098a15ba030c065000e018474c40658ed200048d383e107de132c88e951a80c3001c3ad8e9d0d3e1da400091a70ce60f841f7870d06ea15c43eb90ba800f00048d38d8900aa0f841f7852900c2001c03284cd221a15c484883750416027404f806901c6050a032c0650002541c03e81270d321d4a093c07d000e019434f81270001033e206903d12bd01f600380610002)) (q (ReplayFast.packedGroup 6 0x2472491c21d1b2e40e449183e907e642024d0c9a10bce26b44ea45b38c4a16dc2d949ad88821944323897508a2365c36d853d13112686020897d863225f24c4c6af0dfd23b630888ec92eb1ecc22848ed8c4e189429488ec8f6714e43d9496987fe15ba47fc0df05bd1a0e308868291e723fc93c88f292c710a4427481390260a7c151828b1fad254e5028341135925169e2907e90f714bc471465d8cba21ea49bc7950eed24ce4f186c912d1234e1f988d29257124c2568ee6923f150c0b4925a9237414c0a1491980020b7a485d2670efa18544a244419406110448543ed87da26d2220c4410dea244c47686dd137e107c855491393c614ac4ea4911833608e2485c6dd293e26fa483c69f1b751106220843d120e1bd43769478920f00dc48386dd0f7a107c4894907888210f429486ed28f21142477c0f924210106087804091db16dc01c48eba816499a473c0b70285140628084ff1e191ece220843d0f65235e7c594a51f49234e00082e0919700dc48548c788120b4411547b38c121eca44dc6072711225ea5c9019258922264c4925113ad22162d2843f087a3e2c7cc848d1f4521e601b88ee90df53849cd486989363ba2431c82310ad213612f8780909716fc0d39286907b42c421948298a7a02540a2480f8bce1602013c2a3004d202621f843d0a7a42f2402c1d90b61200e00091a88fff10b40e0879c8ffb1c942ec8e0c8bfb10fc22185d30c3617f23ecc351116a0f4c71747af8062008420987ae8f9b110421e86090a761ece070851e8f5f037ca08819b046111d62ec84748f4f176c3464455887e00c401484430b9e1154a4947918c12038411c478d8c1249ba247c48f1da11d5604a82168ea740ec816470988024af234fd05d0c511a3623a89be89a7067c39585b088eb134c23a800b13122684345c43f087a1abc26b852929b51a16429901b24a111d623a867f877e1806200856e88eb134c005843d08861fdc80d845108ea276c4d08e2324a2282223ac4510ff21fcc3fb901b09a611d422192b70e1a3d5c2d9860f140a49444cd45b38c4a180431344d388ea00dc21e84d3123e247430785b30fee1fe480d87f3256e189438685b91c1a246a2d9c4010b65180625994be89a711d41e684431a06134c33f870d004249f4323826f13be06140758601097a1a12300c4010c022172342c43d0c4a189c09388eb0a5a27a2269c00b13b61a14269467f88024adc45a86018ff616ce2d983b9273116ce1e680370cfe0cb42d9868b064a1804463468b865a008410e8411030a36fc1b8935327ce1c3400089df0fde28ec6ad832511a516ce1e68475006e002c22189db122a18446818dbf297e1c342d9467f88ea00dc0058647004210f422189a7136224444d78e230c1e26b42dc862510a6406c95b870d24fa09bc4ef832511ad11d62008037087e532c23a89110cfe15bc1df831f064a26144a989df11ad19fe21f94cb0016269c221843d1222388c4d689b10fea1fdc33f901b24a2261223ac43f299611d42008037001610f422189db123e388c75a8a0927321fdc80d92511342134c1e68685812a529a23ac3b90c221064200800b087e110421e84432732374c3fa87f90d7e405c45b87f324a6189c39585290b5643f42d885e7033e147480384750c0224ca341c52d0c4d19fe45b9017087e532c1e68911030a184492992850e5624ac2d8819f200d19c630892528c570a8c1458fe08bfb070c2d6400b801619fc24886710d0617f4315410591121ebc0824683801619fc24b8671087a1bf47c7467f887a19c421f8f888ce3002c24584a3093a10fc2fe8f9c8c5710fc21e862b1fe212a47f6462b892e12447fa4505885e4a6a1f6c9b9088e27121cec5e72015002e33886470042141413880290c56121c04e867f079a09bc000809b0d060fb469686f90a7609341ce800b05263e0a005cf1300163f8a1f6c487004200a4315809d0a0a191c138864d079a1a0c2448001087e10f41f68fe723520a4c7ee46838c8e00843268001005210f47338fe523520a4c7ec467f887a3e34338848d1f5119c621f8f9a8a0b10fc7cd85050ce21be433f4671887a3ea42468f8c8a0b10f428286711f51141628286f30cff0084014862b090e0274326843f087a19fc24488850d060a2c1e5911f1fb119fe32680291eca0a2c14f8fdd0f663f9a282c62b090e00a421e86710a0a1a1469682e30cfd1a163b3868309123d9414f8fe68d073f2414f8fe48cff19fc7e98f1105a225a233fc969059e19ee1668f188a0b008401484870c56026c21e86ff1fee3f448008d2d0a760b3c1718f170a0a258a338c48d05463f2231bcfef093212bc2528ff08c5f122c24b8eec8c5718ac3178499091610f4764463189463bca317c62b0c5e10fc21e84a51f1118be21f8eca8c5710fc21e8f8d1f36123c7674601887e10f435785db012a13722d9c6250ac7416c95b45598ba643f227dc61308421f3222ac43f0886534a117c5b708aa173c117877311661fcc2c58a0288ab18242a9875b0ed21d943a785b7006200a4010802f0ab2273c4f785a50c52214c80d92510ee613ec22a45598eca275421e85a5088e3e4437d8f8a89f7057430485b70bce10fc01880290042110c01789cf13de26342d281850c52177447f88550b6a1efc0cf808503e908be3b287690eb61c5c22a86090b6e) (q (ReplayFast.packedGroup 6 0x14bc31449af885e043c12149ad833e1b7491449a98a9e07342d749a78056009448a49a18b7e219a4cdc6110f2a49424cbc3cd0421041608286e293274e5c3fa475387fe1d4c4b4498d8f86406c991498582ba53aa4c0c57d14a215e24bed017200d25d620f895987f64efa4a9c7c32036350c819877492a3107c4214599834e166216dc2d705b60fda4a5c093011a00ca32cc74103924c12229c67d0cb21234350403d807a114a065c2d101951ca6056804b00151c1680f864b87b208da324c64907920cb4325864110ad15ce03a847e86ff1c142b98728829f053c1bf832b0f6e06da49dc6b3015604ac27b85310fc2209249bc8bb117e1f0c3e9823f02e7350c0b98daa88b7116c073851e9267150c307859687df0fbc1f0800106e21ca2491c1bb038a09ca005c00b204524760059490922b002ca3d437980160de2489c00b1cfd096e005825a9217002c77e49038016400a47ec00b28a123ce00590a491db002c9c548e380164d2a174c00b05d1232e00593e2918b002c9a848a3801640c244dc00b1d3d2226005928c910b002c6b645198016146243dc00b1a7121e6005894a8d9f002c36748578016381a410c00b1bc520560058df49013002c95647e3801641c2366c00b0d991f3600590728f67002c89247a7801649323b1c00b1bb91a3600590dc8ca7002c3294033801600ca008c0110e31045e05081168d1704e4758467f80de45d2326c3c91081191e03b8241074241e22d9c611126d162e1e285e286d3150c92d43458772374a016c58b005902661d99398805b00b42d980010132344414f8d088133000415082ab1c1100b66f985b300020f841f7802d0eb20dca016c5b31be600b43b2806b0eb20f842f685fb068a199c0248d8508d615f40fe80990a2243ea1a2c06b0eb20d142fd85ed0af2377c6ff8def0aba3224245908d1bc900b62d987650e9a00b21a5c3bb25750d163b2833b0eb20d1402283e10bda17ec3a6802d00d607f40a890fb0132066c2888d850af100b600585fb0bea16bc1f783e90752091c000877107e61dbc37886fd0d521a8c75492d50ca60da4016811f0c8e1e021a2c001068a382470b83491b0d0d161a2834706963632323c29f051638722d9c58b0b6517f637a830c8b671d9c6f94593a8621fda2c5c2a300023742258c5dd0ec6160223ac41d07fe3c0411544518782225a221c00b08560ae419687ef22ae088c1ef938700664c049da443f87d60f741b8427380160344a36422f80160364451402fa90200ba043c00b010e0932094c01d220100be66a8cd70b762c32014c0291da20a547bb4029855e0a5c7624021878e4722005c02f0f4e275409489bf0016214c80d8029088600843e68450801700bc00585d90ba6280c30885b2805300bc00585d90ba6280c308802910a216ca014c02f0016174c01489fd25d626a2014c9bf1406405c45b86710e56401c0cf802f0c9a00a41e59413045d0086501887b004204a6139893a8043280c4df800b0b6e18a442888b7202e107c308821b047e401c4718e8901f604a40cf89bf140619c4395802f001617642e98487087e00a40108a0512a626042c983cb2392026c4cb8083077e3b8a094c02f0016174c4fe8a03137e09cc017800b0ba6107c2db862910a222dc48586710d02215c40a86110a86164c8c386b50dc621fc3f18447025212c2139c273137e11d401744b3885a07041e3879c84e71144017868d0b6e00bc50185fd0b16214442988b72036176c25987690eb61d94442868b04e6217c4a9925113360d044c24273940626fc01785fd0bb616dc2c58851116e214c80d84b30ed21d6c3b288850d1621743fd85e704e6365c33f831f12a109ce0178a030bfa176c2db858b10a222dc429901b09661da43b288850eb61a2c3238029004214fc806827301363d4a345c02f232240a49328dbf0bce0f8c80f81370a7d12ce01785fd1112276481483410bce217c4d3422fa14e0eaa01bc10f253d00be5018037005e16dc00589bf045e1a2c48a422f805e16dc259889b045d12ce259802f0e4a08ba259c70d137e00bc2db800b0f6623f430892b711661fcc25986268f6726fc20092b7116a1fec4df841f08660f044c9402f937e00bc20f8325118a1ebe20086519a0e187642e87fb0abd178e68390b112d1134e7df885288ab043c217906e887b0fec21e4441a02e22dc80384d324a510f61e0843287db10bc90342818ff610ac96283b1275100e694482f3215500c630d8040805f114450184410072121c00585b70c8e00c40148021087a00bc3e689130c3a27144dc83ed0c22188422a88530826037c410882f046205742b385e30a0e1afc171903f243602741408eda8c3b240c01c8a03090e002c22887cd122618442db86210bdf107c2d2c85d0ff612f6200855e888710044998776888300e400585cb08a250443038d95140612f421e84430eb616040ae87cd0882115600585b712b111065018039001616dc3b285a50c5221543df87cd11e602140fd83c112a249e44c64039940626fc4d0803913a908be4fc85c3120500e630e85e708aa23b4428901710f218744768851116e25f430387b30bce11542f785ed08821944323853d0d5e00e437f86bf0db61ebc3f7822f12a5187630e85cf101118764ba861d12fa23b44288853202e22dc80d892310f321e446594b9006e) (ReplayFast.packedGroup 6 0x19a420780cb00063e5c70191e31f7a15741278f5b0c6a36841428e128197028c76a80031f2e121c3b28fb1091642b47cf40a38146018408a40a38ece3e1a030c76700c2077476a40619c0234ec7b7829f1f0d000e700800300a607c476a82051f3e01847db911d099e36147d8811d1f7a028c7bd868f1a76193c1c4806d214e4b547b78fa71f0e02742c180210cb20d1c248812f1915028e00180611f6e0a2c7b787070d150186031800300c2478c7de406180c2121c1028f9f0cfa07c476a84cd1f62028c7ad8f1f102221c479d40a38ce607c476a8061090e08147cf867d0006014c7008e0302a201ac0fe90970146032c7bd809704de09c48f281210d1a0d6c1fb83a10c8e394479782eb17f9032e001829b01963e1a102c1f11daa198c14a41f180060abc7db82a11ede1c1c0eec2ab1f0d045614c8f7a80c3000c0308f8701963dbc15482911daa0e247bd40cb8ce6486a030c00300a60ac4153829b1daa3dbc7bd8d690ce616740c6827080ab41d47bd400380063edc12b8f6f01960b347cf867d022a161402a8fb1092e07742384055822a018479780cb00d2095c7b7867300aa13343eb85cd013904560018fb704ae3dbc02a80cb00c23cbc0348115099a045e1568204822b0b3406582571ede19cc02a80611e5e000c08b84c91f4e07c48ee8fb71f3e3ec424b867d022a3d6c6db81dd902221c479d8fbd01420d7a08ac27104de3edc0348e011c0607748ce840f04aa1db438e835d22061b5c410811502320904a4d41dd83ba0d7e1568f8683bb02540ee41f180063edc065811709923e9c1668f9f1f62125c33e80611e5e095c7b7867300aa131c0508fbd0cae1a8443590c71b6e3d6c8ce820103bb07740f841178006032c12b8f6f0ce601542ce909106be045c263d09b04e10d7e12b8f6f0b3a154c1668f9f00063edc7d8849700c23cbc06580690ce601542b58fbd0cae1db48dd8271013a3d6c19d81e5111d0b360658003052b3edc33f869b03e1032e0658ed484af000c1518fb680c3000c7db806100c70a8c7b740618ce6015407c80031f6e38040658ed504ae01b400388031f3e1a540318fbb00c2121c8b28d0b101a3c3c440826d06be3ee2030d091288a018429d814284af000c7db81f1852e3dea065c00300b70abc7db400380063e7c3318ed521260a52001c2cd1e5e3d340018fa723ae131c787803b00b636148488ed505423dba02dd1d71e1e029409284f30a263ee406587a310fa1bcc1af8fba80071bc41668f2f02563d347dd8257090e133c26591431daa3ec400181f100b5095e16685291e5e04ac3af8d3f0092361433089d30286274c036868f04ae4b5404e83cb1246084269fcf2f025614a476a8145092a2a123afcf2f1f760bcc7bd830b051629847b781450286133c03042cd859a01a403982951da908161028f86859b0b347b7875f1daa380469f8295852a3dea3afce011a7e3dec02a84cf013a19a41e6868b85263e1a166c2cd1f4e131c1508ed500921a2a166c28b1ef60b343af82a123323b526b7d18d1f750b36166875f899e1d7a166cd6f1f6209741508ed50cc604d46c28f9f1e1e346c24882cd183935be330875f85423b52229c75f1f7907b60f684529adb1cec19a83a88c97091412185e70c9535ae00e801903bd35a6023916c87bf08843d383de9acb184420f83c526b133fe67f8dba9ac3107c30893c69abb0b8c6add1a70a41009e0138f649aaf0574a7688b29aab067c9144d518b121fb26a7c3ff0fea1fdc80b87c3200e07ac8164d4d8a76435a462c3c91189351e4ef923293e718144f943ef8ede0fba499c5b912650b6e00082da88b7182422d445187f6114232ac21f205d18be24c862e8b3f195489c449f893e167a6a0c3b7277134fe00091d49a7b00048d549d987962762188c045062126a630d89a8934f00744d3489b87ca226a69dc001237119a633493aa91a70f844694d398da238da69bc40d2645215e21588569a6b10149ce48c588562312698c189291d119ea298466923b104448e4d2f87c65262696c00125f922261e488888f5717643d54d2b9b2a51fa1b0c00106c1349e1e693f691370fcc44d4d25866a1c2a691d3ed0fe903ae0c380ea9a430ae470c4d1fa4ba36243fe483d907a189268ec333037643ca68dc0e3248934661d88e2e9a2f45cc3fb48ff882623fa67eccfd258934566ab897a9a230c9c9fa42f19ef23cb41788f2093ab095412b89d50ece43124eac25704aa275414f8fcc872710141c94d0d88560eba684c6ef061534161e593a49a0716e49434d01881a0ee42194cff8f86214c4d047578b7a219a3a5c7570e960dda67ec7f5202e22dc5284cfb8f8636ea4ebc9d71e1a0b441678f0299f30c9c9e14c898c2642d262cd32b0865297e1ff9321263929464bd936724cd282e30984331faa1fd43fc80b7202e1fcc11f862701f228262948140940b18443be4a038d7e374a4fec5c30c490bb645b87eb05da1df24fcc61322f50c0e181822693e714dc72649ef821e0c1a4f6d0431f810a3e7ae93411eee0a3c7b449e9833e05aa4f1c41f13b74944815843c93b307248a549d785a20b347b549d584ae09547af828b1ee121e61868879060d273e3178ee684b30c3412c88a29397008c00c80ee9293252411e49c58ffa424492e49bf865a49624dcc32d078e0dd24dac5bd1363)))) (q (q (ReplayFast.packedGroup 6 0x366a3eac0d9019a037c1748971135e0c544c147cd8c1e10ec21b876b24ca08c420987cd106e165c0cf81ed0cf224a23e6c435087620bc80d85650e2e262c859894e8ed702dc06f89e112ce197621a84390cb9177e21a84391242197449a450b8ebe12d430b821b086a10ec21c85df24ca277c05b8819103e14044b8850b13e1177e30b821b0a02281c2ef899e8ebf12d4304875f121e0384814878d27d205dc3528a0102ba1dac3c446a5846e0f643d182430e0a06fc35282e88f47042c3d147a7a53e1b3c3d1c10700651e2621d893f24b624a23b5c60f0a011d7e25a8a010c1e14043af80eb0ed61ca4496832312411ca60c387288ed7061c4648729846a4fa4394475f93ee2804307919127d210d421b89910bbe1c5c6ed8deb1bc237f433791ea8e5349ec1ed80d51abe0ba401983d90bb248dc1214707885e0b5c12145df886a10ec21c87170bbd12d625a89008e031b3c21686070486407c0e585f3045e054436646cf82164a62280c43b0872086c8c343d58c1e10ec21b85950a021e5c1ea92708ae310ec21c86250e0221441e88818896b1614500860f0d9e26f421a843b087210048c38701096a376c6f581e90ae23602380c43b087220f41ea91868a171b2428546cf940210dc21d860f0b2e1e5c42a86248d9b09b48a046a58be6054234ac10b0d2912d621a84371bd637846ed84b50bb9140621d84370a011a8627582548d3f46446ca89048d2b041c136878c8d170a3401984630af5194e32986878b1e354a324c401087210ec10d881711661dd420f87ed0f9e1fe431d862d109e10f4324912f0e3119fe1d891768cfb1fec4b44679886a10ec92887172199198e87e85ad0e7a0dea280c50123c119863e190528cbf0cb496444d588ae13543868e0f29ce1afc22290b68cbb42cc36488b11046142a32bc70d0eee1afc7074653843610ec21c85e50faa08f2327c095041d192620e863b0c6622ec3e787f71aa608f489d92c48c8f0ec410b462b812a084a2efd2091035160e30d922a8ad701fc1e181fa8abb18ac4f642d59c82064c208935505aa0dc2026c2b907b60ccc170903f009a00ca289d017116e34521c9c68320ba0e4a280c43908761fb20f8c4570bae18140c38e2303e2443c2a58549050e03541cf86a509c11356302914522fa057445992e1221d1346357853709c1133e2e1925124b622cc2ef87f313f9133620980df207d132e2008e33256d05461178f510169047608e8150899305dc11744c7868e091a262c1c1253e0834083810b051913066a285c30d3d12fe1969454832f00cc0cb819b01a6500a245c413046d11c6087830a88a71cd44a844438e1643842f485f90a464772052c9d50149018e4ea806287bf27541ef43a193aa1ca21cfc9d512950e764ea892287372754324439793aa110a117c9d5045d09ce4ea827280172754005438993aa24721bcc9d506f10e0e4ea890286cf275447e435f93aa23ca1aec9d511d90d1e4ea88e285d32754174431193aa232a16dc9d511890b5e4ea88a2859b275444442b193aa2212154c9d510f50a864ea86ce853f275442b429b93aa208214ac9d510290a464ea8808851b27543f1428793aa1b32136c9d50f99095e4ea87a684ab2754329403393aa00ca127c2db04dd081635f91b483e327cc2fc936283db08c411983d90bce091a0f3c539028d0776208851082a314047834127877e35da08ec8d70a021312065c8b7202e1864065823c822f48749284115a02e22dc9bd80cba482354a052c8ed00c502863b3802880c7181c3e6901c80c34534766405b84ca096a02ac3a1073e0fda01ec25500660afc34691c3214d00d602f80a50f11000e01e8fb700063e5c01a84a71daa12347cf806f09463ec424380ca807f0e741234035807e00d476a403f807a016a01ac03d1f6e018c01a8fb900c23dec036803f1f7600f47db8e011c0609b4336804728d63c3c13888030e020b5c156869b1f0e3e7c69683971a1639441808f2e807f00f47db8e011c060abc14b82a3055a3b547bd8f6f1f0e011c3808286806b00f47db80031f2e0abc14b82a3055a3b547bd8f6f1f0e00fc78780350cba35bc797403f81423ef40368055007a3edc0018f971c02380c6c882871f7619e408a8f9f097e130401f8fa6822b00f47db867900aa000c7cb81151f4e13441cd8fb103ca08042ae919f1eb5045601e8fb70cf2000c0f68f9680ab00f47db8055055e3b5202ac03d1f6e018c02a80611ef601b401e8fb70006011c15681171f0e3ec405091bb071204bc2bf81270b623392065c2a3022e011c7b7405580c20152051c33324d5018601e82971f6d00fe0f38fb0807b01847bd803d1ede1d9c1468f86807b00f47d8876b01463b5401e8fb1239a3d6c08a8f4d0296000c7cb803f01963e1c0f4836708a504560518ed5007a3ec48e68f5b09aa032c0308f7b0e0e08247c383ab07062bdc1e28c9c807b028c76a914f1f3e47cc12a80cb00c23dec0018f970b6e04747a6870723c604547de85850b62197c2ae8ec700d60544188880b0f4e418401e411d8eb2032c0018f97023a3e1c7de865f20b216140ee411d81463b548a78f9f019601847bd80031f2e028408e403d807a3c3a0eec0a31daa01847bd914f1f3e032c0018f97022a3d343ac811d9f7a227445341159f0e01847bd80a31daa453c7cf868723e6) (ReplayFast.packedGroup 6 0x5dc45243d587aa1b8a450c41327fd22762948522912700d489c488fa08a4942444c7dd10691e3e3c78834910b189c82d90b29103175c26a487d8f86404a43dc63d056f0adc40e48718dc6220440e486b8cb6218638c889310551dbe3b7909e90af056c019484f8e06211639b8847105500d643b881c8013002401a483b801224da0b9c00902e520de0048df882c300240b040178012005a009c00900252076004881c906b002442248078012201a31fc0090c7d20ae004882a8f0700243c1478f80121e3a3c2c0090f0920b615d834690430eec65b481f883a106c5d6411d823a235a3bcc7170ef1206e217821f0dae103c15c8de723823a4c46980e90536455c12c481582ce5372408c09f1d9d203626b86971cad202e22b85d509a1202658a85c116451f5e15c8413085e087c6f38e9325960a6c1868259022604443eb91568fc74484208832d0792492c9b089a706be1f6616b936a83f317140fc47d78bda0e223eaca91064a333a3e6c3bb1ce51ee64289017025625ea32bc6570ee911d6004840b0852189c3de885110a622dc80d8d53299e1ddc38186810cb61b0c430412588ea0494098942e8f6f412c4294789865a352a3b5c6af19b91d7e19687a08e7322dc94746a58e1a4ada1d4c42f03820f2c6b6827d07521a7e150804c83bf0f348d0415782ae077a32ec5b3040a42aa0efc07703bd18f6214821b202e22dc1c387ea8c7717648d3857e8c730ae421587ef202a3a4c469827d054118ce3e088a9118e257a316c17f26c518ae2148fd51a1e522a2f2c3d923f510ee302827308c6443a21cc7c110a222a46d592c10c4d00462eb862a801b1c949a74009937a2804308800d087610e495588530c4e086440b88b30bca1f2c3fb863d0c760024319862d0c720ffc20f84332012522c098917d0eee4b041148349118e00422f2c00d1402086421d84390c221792329c73d0e7209522cac15d0b071c344dc422d845a06441f483a1056201d42c1450b8c360a4412545019a2e10f2006c00d140112d622b84d0801b003448b40e781aa039c019443588ae14e4a73851e87a307bca3b41b588021f6495b40b38c26107475f400d801a184405989fb0b7206d41e88595086a279c25a9077136e0c8c4b044358c2227ec2ca83d10b7a16dc280907724f602dc32e8957086a256c29686af29b514064fd85b913ed10d683b823524f6233421a8920896b279c49a88db086f08d493d843587b60f6406c80cd0a150f462df8900836b27ec2de85b90b7e10dc0da875f07a223e20dac9fb0b7e16e42de84370d4a1a7c80681b5096a10d46ed8d831b9a25b412f8994896b403421a8ddb08ae2364191895a836b184421d8439103206d43fa84b511b214040f8c53703e110de30889fb0b2a16f42df84350ca610dc49880e108ae23244968ddb0369165621d84390436482c2ca475f93a2270c0c388f887a3035407385b705d20f4411a818713660f6497893628d4b14441ec80e10c92241447d86950a724e1485b46498f1a038430486488ca710dc93d88f08c934fa40bb86a48b2b10a4329450191d216e44724437928616e449f43d1938e16e44e141b58802107c308843b0c6618b431c843910321fb442888a911760c7434187770efa0c8c37192c7227102ce0598611087610e40da823523120f641fc870d25360f443ba41b58166184400685b713ee14040e1929b253a07b41ec8417085e06d421b8075023202b411b85e921fa1cac3bd88bb203616522efc3b3099510de308843b086e10e42d8872b0ef622ec6f087ec8b2f02b41079237008600ca280c5c10b6e140481485e70bd23b842ef85971261177e308843b0872086c21487ed11761f3c6bd4597a4ca02dc8c881850bbe0f34069839f042d0f461e888a88a03184428088a90b2b49444c84501887610e41e8c819043624e21bfc1851dc2499411781c70112083a0f6c1ed253a060c0bb87a2816700342db89010b8a170c4fb8611016619244de40b38166108c20f892d254602bc4d240b38a8e181c308843b08720dfc3fa87f7116e206480d877b07a21dd4395870d0afa064449c85470c364fbc1f480b305210dfe6ca8501015e261c21e89b2815f186c6ca85470c0e08742ca901d201615ec119872107b20f8422f837f048e02bc14845958c36151c0bf819107d202cc148803308f2160a1f4c61b0a8e181c10e8245203e1c1414883e922b91406494843d125900360068a0113f614044808611087610e48c385d31bd515c6209922683db070c94d929d03da0f8c1ec810b201650841174501937a18441e28570896b107c46a843d11850f564508736836b070c2e98185132d00562a781cd02fa3c6a006c917096a0f5450088e103ca26f43078015001a10ec319862d0c7210dc2008501064618942b8885110a620d480d85950b2e1ddc18e8385036a1edc3dc887511021b2c29686e3293d0f563af84b507aa1dac93d467983760714117450b9abe1e8c174824287ab12d43af850b0f9a05dc0c1815d086a10ec1ea8567105a20d43b581850f1219e44cf4789830a05dc0c1815d086e24cc0cf87890c971e8c32543d5940e24fc3d389ab0e6a0f523e6c43b086e1f34503893f13ce183c3b5823103da104c0cf896d0b2e20ec85947cd8f9a27c44a387d70faa27223ebc43508764994118899f08261c5c4b885651156)) (q (ReplayFast.packedGroup 6 0x24142ff841f08024f9421986bf207e0efc46b47ef883e1004a6d85290cb917fe540925114cd16be4d4861b0826092c2d889970b5e0f9423c812b12224fac11c41538b9e1fbc0a983e511c24be414841538b9e1fbc48289a90826054c11c85eb0bfe099435647ef9352186c209824b0b624a2c4cb83e508f204ac11c80b506bd090695180350482173c209899f0e5626a44d289050462066c49987ee848300d4120872b0e82267a120c0150c36173c20992f9125a2694482824112b608c24d2c5b1132e01d4095848a933f210c4a8842314e126464c88dc48293104c0c28ee10291265e2f491c6932b1af412a4991a47246224c5ca1f14da261e2678a8e9307099c82390c28db30cb41d746d18db21b4412a4939927200ca4b8c41f087925b6276826c92cf104c689846692c31d6c3b4837492b7104c10e895785be253e00092e690d34a0424f88691fd9252e20f8947884e50d2356c2df07d651f421f45ff83a60a44173c68d0169054e985801503a624140ea8413043a063c1af868d016a17fc277836307ee0d6c0a982e7062244fc3b686ad211924160698904922317a42a789108d5b1a9c3568254899f05a426747ef804a4f643f746b98d7234e24a1c54706ba194c49fc46129c924e63468fce926f16dc9f749218a5e14b466c490581ca0a422fdc5fb2a1a00b2464c52f28b122e62f580b48987184434184c3162d21ee83a91ef209d1fbe8b5819a8f73241463e429783920082059c8a91166405c3f980b281330fec04c41bd838e06f20a4c2390257034c4644035806a0a5c8068413025605243038d9521ce358c2e5900b032e10a430985850fde21ec3dc844090f71fd4428843d0d0632323dcc07508f201bc29f8ebc89871a0c4fe8ce6829304ac14b8429006a184c8068585029216dc9448625108642ac07f8853203622e4a6f83d18d024adc9f287030985052614b8035025621ec97c900d043a22e41e88613063a10041a581490f7227f465782cd18c50526309942f0292189a1e8c6130a5a1a0ca17814990a2217407c901708821fec80383d1029122e62c287ee90f740342c284290fde21ec2968c8d13b6339a43dc31d0852184ca4f862710a2214c42e88b720361fec6a9843d192a0f5464647ef92722c5a095c035052e4034209812b0c0e36548738d632016065c43d85cb0fde24749bd819f12f603e421486130f7a189c36e8851116e354c5838c510e5606942d88ca100f622e243dc61322f61fbe80b88510d063312095c035052e40344908851202e22dc4fc897b26f6354c07c872b025624743f7412b9242214445b92671aa61a0480b937b10a6406c2c2812b18f91fbe0cf8035052e087497c887b0b9e00b458381a519421fbc628487b8b622c1c0a485c3199905267d0814900de4f2a095c40724a21dd43bb8b09198e270432d87110d8206944224035852e21ec806841311ca0b0c49f823503ca161449b8c8d025625ec6e187cf0fa6406c45f92b727ca494493387030e2a1ac489c89e50d0200d249bc613293e24dc313493f83ca161449cc52d0d06527c49bd42f10a2214c42e80fd20361fec47648fd8d1a238401948ed916e354c80b9007256e4f94a3b87030cb64de4009487b852e23942e988a1082608d480682c3126e27e44bd80f911fa0ae4470887b0e820f2ca0388ed006521ee49b897b01f627e466284290a5a1a0c3de885110a622dc80d8d530d0231f420392510eea1ddc4e08ca30e2a1c44360887a91fb30dc62988fd189d24de3e79017203621443418935998e494463d48cd8a5a2c5a14bc325052d0f5634093e5256e1c24360870f07a90a5e4668297178d24ce0288894852f0c9414b49318782245e2e1883c852f245c14b92f918f90a5e48b8296925301a41224297924608b49518c7d160e33348068cc50b860a5c494492d87ca4bec3464929923a34ac29f8f8b088e32fa14bc5cf0d5e3ea495f82971ee9248e30d842f203e091c0e682d6922f40341168916924318443418625198e170c5824917922e24762968cc4922f18443138853203624169288ccc92034a6c20b929d0386186c45080152052061493285e901a6165c01985b700ea4ce442148cd919a23944808325175d24062098235201a0c9448049038a5a2f5a480cbc9178a23f6928905b0d0523ee1d98717099523e62a386050f5523ce01985d302e21d4447448f18a5642ba0dec1bd0065136623c84d891db06f40bb821091cb4be447248e98ba200cc1cf927291cb0614770926501a600cc0e388e38ba6265a116c4130c0e172c245822d2015238606980b50bd6122a46dc3b719f12366069838891af0c6452b48d5882648c2466c8cb11424a742e9929b07ca104c3a8928527e605dc01980ad06220b92465c5d311424a740e19305135243f403a85e9006602b42454863842a08440228eb0804b009400c819a8c4709f4686415782ae0c1a286c5c1088e188c431850c9193039401947bb87fe0fec5ac41b7836e1eec00b462d8a9618b2462c3c923911e6e309879b13f1230e20090e9258919f6429885d21d219f2455d30f20ba1a0a453c42f0572104c450803f0e0e0b5c1749311203d00fe0dc8177007d0ce619c88bc914b1afc91048838ac240b20c5c18b0421211e45b865b0ce21df438186810d621b8c43f8883100e211c12889410c7a1cda451c7070be2) (q (ReplayFast.packedGroup 6 0x214c04c8a35126e29b24a3c5470b964ac249bca772782341c3a081d5126e2a3a4a1ca3514da0fec3e1948b14da28d43e1893ba736406c547898d258218145454123806a07e449d86130c4e214480b900710ba1fec42987c30246230c51a4123833e28ac1ff9009258a057409183b103d2084450a493b806a07e453689391469048e2e585d3024524e652293c1151e151c2e592b114ee0264483c7f90fe6156a0fcc1f9006a241c2978cbf17a204945bc4907920e00d40fc83250c2224ce2e585470c4e214442987c3203624cc6bf8b6f0bce34da499d01b0f862cac4558d370c0a2f12490d39b18f923f61928c7c91931704666460381fe31420fcc02d043e186c483854703f214a449086050dae1ae4499860310f713b414887a58b9624e49f741f9920e151c30d821f0b964ac40fc866321fa03dc395842f128623220fcc9070b9600d43d285470c36087c0fc842f203e21ec2d589430a7e23f43a6805c8f4b241c2a3861b043e172c49d866321fa03dc395842f12861e9249dc5470b96186c10f81f9085e407c43d85ab062224ec4a1c6050d7224e249dc53f0e9a1bfc36e949e83f300d42e585470c36087c01681f90c0a1ae430184ed1cde0f641f2893927de0a4423180e927d615ea49cc5cb0e7a250a499c46301d21482483c035120e14bc5bc8c872782337a496c5c11639244630d8245203e07340e983d907ca40844654907864a184431388530f73406c3dc46638386186c331490588d64012480c52d0f352396429885d0ff6230a464c7a51192200630888008f4b184492988bf0fe6239431341f98a8e172c95881f90f4a299c53d8a1914fa28bc2e2852b120d1e9620f8611120224141ff891112b2285c50e83b30a561e942194911942a29942e283bb29f524165158a0d145a0f041fd85c529f5240650d8a3112ea29a20fcc5470b964ac419288c90c2223f44a3862710a2214c42a88b70f861efc3bd872b27de067c0fc930f1a862c140b28c7a83f32d4c5ae8a9f076e07e2400c627128e200247eccbd11562daa472c31d284523665d78bc9099e2ad246ac0e91ab9129e5e985c3156d126e22f84dc891f126c253848d091d129e7ce84a71d95126e7c48f8f09363b22468c9470ef5232e49c80d70065048e0918a3714420594537489f882600cc09581830471155617282e300a21a321d5c613285909061e7876c845b075c0e780328153184c5eb4035848202a401a900d119608b41d58d631322172c30385470aaa2a142e28a1e8aab100420f86111a0e254441e88530e560ec480d92b70e1a15e444f876c875716141d585550cb3196483a89d88aab23642aa88e511fa100430891af0cbe189c2958a8724a229a232fc41f10a246b442e45558802107c3088d07107a155448043ab883e184479e8d0712a242ac42888530d02406c200865f0b664adc46a8513107a0df4358865b0e060ec439b93ed11322344403422d845a186c4658241015200d42098401075624143a0932710be4ac40ea914713523cf42f480750b6604ac35f891105c6014411c4905806a090446583ab0152197c45381c3253a228495f8eb10142218a32fc401083e184479e8d07107a240442e87fb0cbd0eae200841f0c22104c2db85d31a0e25442d9883d10ba1cac35f83b10ff6197c480932703aa4b241d5807307d60ccc09582e4920329e44cd8a648cbf1c241d98a148aab4de44284241843a00d405493350aaa197c2c2824106fa0b3446b8d051e79090601a80a9266a090247eca790b8229ca472ca8d0b822a0a470ca430b82291a46bcd0710ba1fec429901b083e42ac4a88401256e4f9421987030cb628ec9438d49078a017c009465f8152403499a8967006a2a0453d8a7d088e14ac29f8f8a8aab02a499a80350292090646588e5032f3cf40a9cd0710ba1fec20f8401048210ca0a4c3c90cbd02a62098153046a054c01a82c3032e05242438a7f11ae02a41e58a451dfe1c3495b88a91ab20ade9f68a608153121c53f88d70b9e121c2aa88d90802107c30888fd14ee46bc1c2872f0e664adc9f28433279a196c3fa86b1202e18f44bd825105ee02a415b48d9948e28fc47d8a3c91af1cac3a08555933e184433888bf0fe6189c46087fb1176406c20f8401256e4f9421988d50436370c49d88170aaa29bc1d98a7891ab291c9288a3c8293054c2e78035119623540b88149132e067c47e48d5830a077c1e685cf0e56194c33882bd1176406c770818508264adc9f2870d0d7e448c17280d3037a0e7c10948cb806a29fa0cbc153006a4a6c453929d1142240446583e5082e1cac53f93d911aa19c406988c111ae23a43fd83fb2899054e0a993351ac6181c2e7803508262384873900b032e11e446c85b1033e29fc47ec5ff1489236699a872b0e822362470c1530b9e02ba46cca7f083e19c446087fb143e1c2421e8a6482a700d40a98a1f0b862a3a2ffc41f0c2210049bd89490f9e0ec480d85afa56e1c34357876c84830f141dc8a1682a7173c01a81530c221894428885310ba1abc80b901b0ff6090407c86af0b9e16bc3f785fe8b5f173c97c88d90e8216bc0eb81cf11f923664cf872b0b5e067c9bd8a0f14821c2451f45af8b62265c23c88d909150906308862510a2405c4bd87ef1481054e12093270b9e00d42098611133e1894395885310ba406c3fd81530b5e) (ReplayFast.packedGroup 6 0x66429f8cbf0b8a3e820ccc0050246065c01a891d0d5e184449985cb25461ab495f802881df046c0778f28832f00d40028ccd16de2c1c308815393fa41746a240839f423eac37a86fd1f5a3ea42cf887510da37240418810823b001453f40ef8c062f1a04dc4d70092137a015c40f2069001600281231bce0ae401a832526160a6c01586d7103634e48e0861104aa02dc9be86a30856463c294862710a61f0ca458a2d144a01f6200865e805700140918de726160a6c207803500560b3419683c926ae088ca32824c80570c9401585b70ba6054a015c32500fa1844091930b000a379c15c840f00560f3404d83110df61bdc150909b0eda4c4c386929108024adc45987f30c4a189c47091af08cd026e09183cd000a379c985829b057200d420791c105c243e469889cb1a660c2c4018d3d0e7a1bfc3b685290e1a158c313402b80fa00140918de726160a6c15c8325006a00ac18886fb0dee0a8404d909b01de11dc2d884df12ca1a72077c7250a8e103c6b890410afe421c16f8181132e272c0ec409b881e4c4c94881968057379c985829b0572103c8e082e121f2272c6998265061603bc401914d00561cf4402407d806a048c0028de726160a6c15c8325081e186c2178923203e413c13292db21f20b7c37d86f70542013c34d84db091e2a1202ec32d0e8210ac1e482970f3a0dd49bf90b8800b00142db8325006a172c2e985cf0ed21d940118f5325d2167483a848f1436162c51840238ba6173c04f40058246001402e807d079a3b8498580e90236232c01181c711e6238c10a802d0cb201bc0368431260a1cf43a6879f1026099c1ad891280fb1b5c1e68ee1081e070c94e88e327e6062401980d70aa901760028123081e017408d807d0a8e1814392915b1272421c9a78849000f0604016809f1196026c19687410792075c1b985b1000e452a04dc431257e0284152835b01361d34974409ba61621ec2fb909b0d46244a03ec123064a026c0a983c90e8218443128853203616bc03e41198d4a1db204dca8f0b860c64509407d864a01742c28f3d02320df446b405d82460c94002856d25461b5c985840f02321abc29b86ad09a2137c22c847908ee095415e82e5127e2442002c12303320f3477081e5006a0c9419d858500ba121c3578d05257e107c04d872b0e8e0c4489188e9057611ec08e8553031a238ca57819f0386046c05a807d016e171c41f87b1000a0ee487f8a3e800b3d0c7ea8004823b4ba4305811d053911ee2949438853b135c8ee8812823b088c25c86750ca61dc427785a081370664091805d1a0a4afc35783cd26163b8401a8eff02e244dc84d92e901260e7c236868d013611dc94886f50d39026e111840f054209543b890f9262a4a74a58405d824606641e68325006a27143c3853f0cb20a743a3874d0622448c93692e92402026c02e89cb023a2a0a14ec12303320f3498592bf053a4c1489f81c708f61aa435186f112760af412a447ba5d24314132809a853b0a748e8908d00de085214ed44b25d10a6613386ab1d05066614c80350246103c14e87410e8e1d343a88431033249b4974809f0a06272c23c806b130648ac32985e70bee0af44ab901c83330a743a8874d0e82048c192840f006a241423d84dd0a064e3400c806b03323cfc50f429d824624a414e86af21360f2495f80290a0611e403585b0853b1c942a3930b081e027c14e92bf11ba0cb41e485ab06e6179ca2e429d853a1aa435187670de2095415282bd28ba17ac49d4929824600d4192840f120a1abc49483c91286140c23c806b228d250e26e88dd25d124a601a8123064a2414357840f08f616c426e806b0a05241679e86110c4a214c3e18a1f146a3514547429985324a8c091874d0ea24afc97486ad8c36140c0e9892885330a64951861b02461ab42a3887b0b560a24357909b0a060282356c2992546048c20780350d5e11ec2d881d30a06137626f84dd0df64774171804f21c911ee20f86af024600d419284790512140c97483b108f5140e207809725de4fec02286ac88f7184451a840129b6033c7ea89690a0653e4546429982460c94951861b0532151c88885ab0512027c8e8829da13641041474299a546046679e809f257e3b3c7ba8299053a3e0c3b38fa881ef070c2d8928b132e43f436b8ee101d203dc29b81710a4624fc46540f78a9a1b5c77080f70c8211ec23588cb0232035c91040f7879a0dec48280f707c64762074c40f04ca03a40c486ac920b1b5c12a90831a72006437a8904927f035c08c446794e614ac53a446588ca19bc233493b8dee1a8c4ca49398e4e24fa43dc5470b5601e488846b98dae539469c91c104aa145435186fe8adb186c10f85cb0e4a151c9a7915b0c0a5394424802d0ada1ae443d493788be46ca47ec52d16fd048e47e8a7f006a23f451a8a6d126e048c49c8611148a10741fd85c9277a1dec39585ff033e265c4c687f7077e10ca49cc03511fa28d45368123126e17242a3823b256224e453b81f908320ecc5458fd50a06374a49bc03511fa29b451a93c1151d23f649b88fd064a048c01a8b6f03f20e4c6624937806a0c9447e844f999a4f045b741f9a69e113c9b2412383f229fc01a81f9024628d45368937148a10744ac893b0132287c32c8a7692770fec3fb87c31276522a49bc1f9024629b401a89430fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c4ee84010c2214c43578577104e170c6738547256232b41dd870909964f346e987f50cb61b8436f88b7100e1cbc33842f587fe20f2057c44b0a5a032c0578005149102be22580cb0a52173c17a838b015e107c19486af0c2210042bb85c3192a166e1e08205840a14022bbc4010cb90ca62bb8ae085eb173c29482f50d5e107c19484010c2219742e18b830a8e4ac45b183bb089b08146e94329883e1abc2e783ff097622ec3fb8433076219c43f7872b03e611343b642f586322b8214cc3bb0b35032e22580cb04c333142958cbe834742cc56440cb88962c1c14c8cc50d76184448e8a7f178e3144212821b1376173c2c280cb199a151c99a8c7d080e1a9c17a8705115222bc80b88b70fca08f44bd92671aa6068c0d081ef03d6040417b86df0dc21fac19487371132201c3c2871504c20d52382cc7d080e181c85987770eea304c35f870d01be0b8c8d3857885eb109410d92c3034a0c9c1db87cf0fa248a41eb87e905e91a9e212862529be4cdc85588530dbe1b8480d86a68197314421285c3099e27f4a6f928718fa2144650819f0792451c46e80ca8d77173c3578cc50c2214a42c28bc718a22dbc212840d0cba170c66684bb11761f3c9338d53047a42d436f86e10e5607ac6508d4300ce4134353466182ca537214cc44b160e247453f829907164a8c2e780af0ac50a662258b07123a29fc66286af0b9e14a46288b6f0432103429a8611084e304c32e85c3199a151c9588ca1053231f46dd832705da1f0214cc6af0b9e4c2c207870508ee0a8414c86ff04aa1b7435d877d05ca198445d47058a8e186c91585ab039a074c1888257049913066d78c12889713042c2844b0e0a18743c3478f8d821b14427461d883e1844200861d0c4d1e1e557841f0c22527ca17862710a2214c42e901720361fec11e874380be23b2063c3c528ed02f68be87031b56257c06380bd0d821b143c7470598a2112e18c844a8d73103c2ce89688d5b0ffc80481e925891a9e4dd8cc518fa101c3bb87750d8a1c44422444b8c22189c42885130d4d112622584490f1d1a9e2608bc68147028c117469f8c26189c42890170cea214c80d85c7216a1a6e8598c028ceb2c1485a8c9e8c3f2cac6dd8bae8a13221485986c90bc214222e3cb05110a2b22181c2b30605167e6d78dbb17e9140e8de8b5c8983140c260831915be107c308862710ba1fec21e87091872052462144c18a0613042e3859f17d6180e30888848b3f167c301855a8b3f106c2cf460390a6406c859831d14a517de18a8ace8b8f140c260800528220e2c951841f0b3e171c483843d0e1230d22e3cae315ae23ec56c459fa5460e2c2bb86110c4e21743fd843d0e1231da260c4c10632167a260c31915c2107c5a684c10ab625641ff885310ba406c3fd93e508661c2435f83b1296e32544a38c768b5f103c233459f97d614d45a6459d8762119a2cdc3ff2731140e583859b198a18444428c13000a50441c585028b372c1c62889bb16de184421387bd2956189c26086df0dc2214c3e1901b1b7645f44af865b0e0621822bbc61b0aee0fa4085810705621b341ec80d905230a44123457787164a8c2bb8afb07662bba2bbc31515f62bbc58e8acf0e2e0c9c20980df24be0d422b6c25702850fa6303861b07d203643824563999a328446d8c7c8a07333463e85c3022d0e2e30d80150716036406687a3052209121c5c61b002a063c32582910f46140a181c40904320c9c18142f585ea0e2a0c7c411031e08c22a6c323184514fe18b8c128a2f14d4529450f95161b245294503a03e0f9445c8704840b08149e644ef880e078226ec7510ed216c2268c4011079021e15c80868973287c2678a6c88cf406c233437586ea00a2251cd0525c911ee7ef8f6488cf48bc43e443188ee1a9c39e869c810f09ec218808707ed10c619a827d0d3d0dd69fd90c486b7179c88b42a5a5d2237426f429d87d6056c3464267a3ba15da126c2e50dfe0af4a8441d980d601bc91541978a9a065a0ccc52d1919028e0e780a2832f1d0c6924171a7660b92091c1c7042504763e790170f86406c42894f48237088484440f795c203fc55d40e995c6170456e40d785ca19b416f408384f6075c8a54035806604ac05a402b8b8221ba011c4af09463ba2003c40d0331001600381231bce00142a3930b0e4a172c14d86b9032d00160028a7f000a048c003811d1036184401a86d711a60ae401591c11bce103c985829b1a724df412a83e307ce1a8c88186ff01de11ac28b850f0c4e214c3e180830046166c4b0848f02ba53c2041c005023a001c0918de726160a6c69c82550d46440c07786530dae470406b82b9202200ac27982c3010606f4a2094470b61020ea6a8082800f001453f8007024603a40c68005081e23e439283cd138a24744dc8eff0e562002077c52f197d03a60028a7f0246001c0cb80e9006a00140778d0501ee1cac0ec933718a103de2e98ee101ee05c408d88ca83b3200430f8ccd16de314420684270ef6066645d94f7117d03be0cb8123000e174c0028cbf0cb206640ec80f701dd0766297862910a222dc395861111a106664648cbe832f001453f811d806a001448e8611198a189c42987c3261e2dba003c11d0246065c0cc8547081e1c942e5856d001a456ca7288491272046c0034199800a065c48e85cb160e) (ReplayFast.packedGroup 6 0x4f945834301a02e22dc9e28a51060205046b485cf02e923a6402861311d210e455248e98c26161480b88b726f625ec9338d5300be1cac47486250b6e05d2402c8f3100923b6057842927da0ec45839419159d20163098805154a232456748758b0a21d2474c851202e4dec429901b0f861a044748a9f11ee2bd40d580bc91d321743fd8853203623b4428487588520eac309862710a2405c9bd805f10ba1fec429901b0f7a23b458345ef8a5a22122cfd127250507be0f7859f10ea17bc2ad48758b3e07bc0028853203621d48598325172921d6429901b1fd5167e0f780050c26167c31286270a5a294c3cf841d21661b2445488751ba5167e30981ef000a02bc175858510a2214c42e9017116e406c3fd90b511d214b42cf869f0ce20f44a4f459f8e824dec0cf88c50b3e24168598c1291d3184c80b90b5296610042b783b127da42cc5264175916e405c9bd8a51033e05d22f7c52d14890f5621590d483df07bc05783d5120e23a42f7841f0c2227f45de83bb120a374c20980df209109fe13f830a91ff0ae447f490787aa07bc05785ef11d223ec308841f13fa24165cd8bdf0d924cd42808bb48bdf17bc47448fb843a104c15c80df059a23fc06b9219046123a61ea8bc691c30644468c17f0f0f042408680328b3f107421e88e087ab07bc05788d10b3e184c1ea89fd0f0e107446b8cb48f0f184c1ea86250b8a189c99a841d0c2610043e68cab18ee1abc1e0878687ab214480b841d10ba1fec21e8613216a214c80d88b705d616149338d5311d20f5465a48e9a66a31da2cfc6130e8223a431289fd0c4e16dc2cf88f311f622a48598c2891f7405c45b844127da294403d83b104fa420c357878691e710ac20982b90c72405447f81090002021a2cfc41d266a028c2cf87f5115210f48598bfa91d31074309885110ba405c3fd9007047e10f40cf80f9118a18e4470c1e108e5234630988d113fa238466688e90d7e1b242668c1291d34cd46508c7d216a101c99948e191c233340518c1311c722a485948e18b3e3332468c61310a2405c85a8ca110a223441e493ec91a321440518c7d0d4f133c66646398856087420982b901be13343b780d710f1167e10e84130572133431c8d6711fd13c627885a0865310ac18592a704f609b2051c42b0c0e405c45b93c514a20f7415f827b04da028c11c41ef815e0ca40f78611166202bc19481ef0b3e1a9c429885d20361fec35690b3164d1ab61e289688b3f2e5429a8b2a83df184c0f7862513fa16dc2e28503083a232c2cf841d11c1167e3a08b4117062de435780670d9214045aa4503982614d45b741ef8c262144429885d202e1f0c80d87fb216a140c80386ad08024b140f7859f113342cc59c459f87622262281c61310a2405c85a88530f86140c9f683c90b3e2dba065c3c90195232e1ff88d11a9e4b143e0887583de25f2194c0af065212f45e3861116621a9e31286270b6e17145e8841f0d5e1a9a25ec85310ba1fec43a841f097921d63e18b2b241a187a194c61310ea031c31286271196107c19488e196c6235e20087cc91972dbc3098439202e42d465040c78c262144429885d202e1fec85a80c705722d749e283d9209521d630982b908561d0445c86250c4e232c19485c50b6e21d45bc85ff88021fd42ff81ef2589234680483ff1a9e07cc96248cb8c262dbc464d413087122e6a0988508b3f21743fd88530f86214480b859f0d5a401a44cc6130c4a4fb4428487d8dea0c2a21cc40d087121d69e28b308fbf050c0a2804301e91f1e2e0811685a7102c3648daf01921f043e392ff0fd61f7c169486f8a5614b4542486d8a5a287a427c52b162120fe2139408906f00146114827962e2f5c6738cad0b86537a408c00514a5201e0619472900b14d45524803955e17145d34801976a133c5ef47efa0ea520a3e8c6d51cf51c9e393819526b9129e25385c5157503a607485c50b8631723d8cb4d1b5e2faa269c5c519b507a60f484d28f3f247453f40358d1a00d221ac6050869093e336824e86d70dac4a745fb8bea17ea16ac3eb05a916ee2dd891e8f0b00143ea439b88560e6a39bc40d13191c1632d88368d770ffc62c444b883a2522220c61108810e5e20694f884b31064680424d885e0962065c40f072d02be05780cb06323182057c0cb089614ac057831918b502be12680af090e032c225852918c22c5c4ee8bd7063a10042e785310d5e209c3828d590696170c9f292b7195a339c32d874100ce32343888d650dc21b7c403424d8b9e093406580af089614a435d86af0e6e100438283290f0a4cd41a58787078207bc63b87410bfd1e1e200841d0c2614a422647858b9e1abc38284010c262d346ac834b27ca2d8c35f87410dfe17fc36e81ef27991cde30984010e0a170c6348d5906964f9495b8cb50d7e1c343a086ff0eda1b741d893cc8e0b10742bb46bb8b9e14a45d4841b08021abc30885770b862f7c3538b31266a166c5da46a78a5215dc2e18bdf080212ec4ba88bb0fee2ed433884330e560ec484d4329880212ec6a792c50f9e07bc803424d819602bc225852d0a522b8455d8a1f062a184c2008acf0b9e1abc6ac93e5256e1afc38686ff0dba499c9e688bb076212ec3b68aa501be104c12640af815e0ca40658c610cbb0c745454329815e032c22585cf0242121c294841f18c2)) (q (ReplayFast.packedGroup 6 0x234c069808707ee0c1c089804c807b018406387d50c220f442df862510a6214445b8341032221543df85ff007a22ac5ae403d885a0f2419691d9081e087c8ef82950f3a072c0e8819f108201fc0fa815d24960dc439283ef04ca00f470945ff8bfe0e4c5b745ff91562d4a0c8c7c3145e29c46dd819114cd16ae1e4878887a31f541db83d11156290225bc8b7096d15161228635027911ce216901f0486179c23944d3a16630aa261c10f269226ba25bc34116c511ce3678701039608bc42d813d008a08ca063c0c700c218442398ccf0b7e1894429901b120a18442df862510a222dc20980df1b2e08c42f382c9085a1b3c80f8247020e002c0e580450aaa1bec0a34473999e0edc5e34269811605020eac07710fa0512063c06104d22dbc0638ccf1342214c3e184c0818f031c087842f043e0ae48378ccf1342214c3e18dbb08e631f2063c0c703aa26844288853202e1f0c4b1946e83ab14d460b40c7896e26844288853018e504c0ea44b78c222f2c21c901728264b0c65244739bce103c226ce93053509a61348b6e87a32dcc59583b78852212a134c06104d20a044d08851116e0b261a08ca0850301846674269999e26842df88530f86406c6dd8daf04d210344aa8be929e616cc3ba93370d821b14396873110c109a60c88c7c83ab1f0c6d78b950c3e06461e485ae8197109442540af8c6610048d7863d058e257a030c1d500c22c5a054c2cd07ea032a030c1d5050209a420083d1015e09a420f80a904d2075403093350592100421987f720361fd445b86710e561a940c840af83aa0a040028269080202a420f8611015e12dc2e1883d077611ca057c1d504d201840579335089902a605481d504d20a0400280af00c2020c1db83d18c22107c1e28433107a1fe42e187f309862a32054c1d504d20a0400280af00c2020c1db874106fa0bac2c285470b964ac420f8003078a02a421993cd0fee406c1e84281850209a420f81d504d202bc0308031089a4cd441344bd8e061c148c5444d8c2210041648433279a13443fa87f90dba16dc2e288b70fe619c4313872b0a5211340ba84bc85930f041644281815e09a4030841f0502020e3a0842b043a10441e4839b065a4c2c4628083219e09540e782db26764d7c0198373057e0daa140c1d504d2100405780610062184414083c112e24f343fa87f90dba1fcc4fe84bd0146339a25ec5010c4a189c35f85c50a521bfc3578bce850318443a0803117660a0468389fd0b6e17146478c85014617fa194c2bf07ba181c11c8329021a09b225bccaf06962f62239ca750646301a1dbc3fd07f62fe2180c41d0f99064630d85470c0e4cd42e5901d0b5615e40c884b7048101860ea8b7f00c202bc0ea826903d22f5c49192a3000a0c041db841f12b2184468389fd0b6e171466c8837064629ac49b8a8e88bb20d42a292aa83d30ffc309841d1196189441e81e9250d09a60ea8cc480c302bc0ea8473021e4c9c3088269083e10040308b610e120eec3fc93cd107a374c3f986dd0b8a1afc3138b770a522622030c41f0c2210bc087932d03a64c9c4ac84bd076e341c31389fd0b6e1714294844d00c20eec9e68fd50dba02dc95381410a16012404891b309a50186985842f021e4cb40e99327195e32a43578060889b107c3088c75190a0eec22643b790a621743e187fb201225a41dd81f3180e231c2d942c9877631d2134c611085e043c99681d3264e2db464f81530846331c2e584bd1822180c313852904c21abc1648c7b26160186030873d0b52135c22e889b2685018698586af0b96151c217810f265a074c993861b0b5601849a1847708e20afc44d86ed0a1609a474142c9881a08646dd83b7064e1f043e593d30fd622d4164895e8c07172c2a3810f264e327c211842f265a186c42888b70efa1b740308470897b0ae49a14473897a075423984010c06107c308858b0b8a232c5dd8bcf077614f4226c6af089911ce30884bd08e607545b68bc50cea327c34f87cf034a537c294901b245217144af86dd197a164e35f8988897b11cc0ea8cc5097a0c7c59f428190a20a0442e44bd883e18443a089590d7221743fd86ac88e702bc0ea8473018e075405786110b26107c2008d07097a180e597834b16c112f64ac88cb17662eec20793d10e11031e06384bc8b272db45e286750f9e1f0c8258dbb081e31ea239c74108560ae42c984010c062cbc9e287f508e5180e2c9841f0c22256430186b99a0e27f42db85c511962f645e78bb30c3b1abc03346038b26107c4ac885310ba22e43fd86b91765164e21582b916da2f149e290150f8209ec6dd83df059a31ea180c3fd07fe2cfa0f7cacd143a4a5455141d58602075430181ef0c060c0400281d5064a28420f7c323143d075630181ef0602187440283fd03aa0ff42968a770776164c9cc41d5883e184429681d510de05243a085cf14da4fbc1e08917151d21b62a088188c3b1874301481187fa0fec525460386021e7c30148058a5a2042301c3010c060014609430183de186c02080ae83df0c040f78aba8e87064446883288b8f1aa444d430183de0c04002858510da10a430986270f7a0eac2e3885110a6217480b901b0ff61d0c9bd430183de0c0456790b3081622a458388ed235e2bea180c0af03de21d429482b9100a23a406f84cd11fe1afc18883011152) (q (ReplayFast.packedGroup 6 0x1b5c6ad8d1a926743ec025c04b008a04f247fd3e90f1a14440bb83db262e23fa07ac145027a14ec07a49298a7603840a148e18c0e4074470936b00c5247e29e93749233226c18449178a7a5282345c6050d150e761ce884704e5244e29d940c90af023c103885692233d1c418490783764e82482c42b23f523fe019810926d50fa634a83e8898f10b426346a18a42427423086a091db008c47648f787b6056a479c01d0032078a011c8f300461292479c49d095212ac77644979dee3fe424b8eee91db534477a48e9803625da41cc091011600ca3bfc08b023d122e24588390efd236606d8e4891a3022429e85d109b1232e17182e504ca0f9415d82e9048e090c2f8810b0ede0a7245cd29d1dc21e8a1c1c2e90bd2179c123824507c6042c3d1838302b5122e30a848a90fb4dc4106487591761f3c68a486da98203d4146923c90b704249534847866605ec91a4841a65e25a2419c53b106520de139882c906710b436782431066050a41acf47233604f239cc3cb0e7120ce0e58272858b0b143f548319b064984292482d8a42148c23184ed006506de0b181b6905709f412a4827a27a0eba3afc3c7085a1d7a331c663253920861f5833110f1201669184328fe30a34107464b885a1e8227ec2b909f900d606f87a30c9606fc01a47db830608ca3e2c3cb0cf2085239cc1c90e711eee0e187398ba608520bac73902e91ebe2ec927b030e19e410844fd806e13f23aac5d90ea91e7604480328f1f02542ed94a68f1327142ec83cd012a40923b7c179031200ca3b5c19f25c5094e12882530fd51cf6206840b152d1c16203840d1535005e3ed801689f34b0427c92428e034bd485942918c360a4236ac2b305a51b361df8a9a8d73186410d886d1afd1ab61dc8a9c8d4b4f44a3b469f881a254a30fc5130f8111f630f847c8d2710446f6817d0ceb08bc11b438b87fa531a0c7c38b031d195691692528ca34f342ce88ba87cf0ecc54e43df87be006415c83e707be34a441944a59fea3ffc2528ef686f7420c1bd943a8c3f15cc2d24601a8c218dc4e745a58d2641d418540c18b4a030c0608a968b4b28340648a108ad7052c0b943d1883e4ef493388c30f9e52d2120c3bf28ed07ae2df84230e6a210a0dac56b07a200f403081b503d60dc43ea818f063e309a0f5c1b5083e184401e806107ee107c3088bdb08021f3465883c90aa233b42e18625007221449f68c64836b107c0da85a5134106d6030803d036a107c30887d5192210044f183c112e233b441e87f50fee0ac42db85c5116e406c66e8671256e1abc395870d048106d60da83b713422ecc42e87fb12e106d620f86110faa27ac6488bdb024210041e089710a0220f49e6844b0fea1fe435885c503d622dc3f981b50ce2189c38a87110d021e0c7e243d180c200f42b584010c020f445c04601880218042c5c5bf0b151876358886a8c0327ac308841f12ea054c3008cb107761c2426593cd019e1fd432d86b1116e19c4301c72f0e662182300c975192218440a98ced0e4a07a45ed836b184e18cc45b86710e5617fc2db85c50ed6019a2ffcd070b66214c3e188c68ad700f46624569884e4cdc3f8872d0e6211722a2c2bf006513062608b6e891706a439a903685631b3c380810705621b3413683db01b208bc1a3923487df1c5c2b440c78f821f140638818831f104c06f848b031e08c46cb817d0bce1e8c2a2436b881e087c21683c9065a492c9bf837323be47641b5829507dd157e2e28ce089ff0afc1ea44fd885e130a269c10f00821b3c4d785e70be6072c0a8838888e7043c239448b81be104c97c848b04621b3c2f6817d0d1a384a043c40f0572246432a403d807a0c9401e8371010d11763ed882a810f021c01e8061078a18043fb901b09a50fbe4168df0810f021c01e841f0c2201841f783f78b7e0c3a1f7c61115220fbc18c83f70fea1fdc3fc87f30c4e27f422e80df1c8233ca22ec3c5083e184445b877d0dba406c2008dd3256e12ec423845516a10fde410860087df184418c83c50c021fd43fb87f9116e1fcc3388d0713fa1cac2db85c507de037c47d8e4118dd0fbe1e485af16fa18745c44087807a100401e808700c204843ea83d18b7e107c3284087807a018404383718b7e0c6e20f87ae861f0f1426840879522325c18780870c220f041fd8971279a1fdc36e901b09a6107c06f83fb078214a428092c10d7e13fc37f82e30ece469c78a430f8c2250e4313949f0d02214c42e901b0ff625c44cc84010e121ddc3c78774810f1eec043852b0a52184418787bb010e107c5ac84bb0fee157a187c41f078225649e68b7d0dba164c28040878f761844a1c8627293e214c42e86810f86406c3fd897116b22664804931b0456257c8be815f09fa1b04362870308b900f6043803d0d06214c0fad01b1209031e418830e810f031c03087d50c2200f42df862510a6406ca59404d949e36bc517403d807a031c03087d514fe1a0c42888b70682328402680610faa104c10e83b707920cb496f91d9178e10b48ef82951be207440e5868d0256384c2f6848a809b01843ea8a7f0d06214445b83411942018453f868310aa1efc0438413043a10b40fa82b9009a1dbc36a82a105364b620facc5103230c6c53f408788261f541db85bf175e2364303900b02ba15aa026c2b9085a104c10e903f05c2) (ReplayFast.packedGroup 6 0x448446b832d07924f9495b86bf0e1a269c1b9832101c214ec6a68523028219cc23584ed1071235e309862510a6406ca6f841d1096235c4b98be712a242ac9f292b70d0212f636184bc91af107446b8c4693632d240068b4e82cf3154626800d18a503960b380e518a122e6158869502fe090c96e813e914b173c04d47c99026466c97440e582ce039463e479794da14bc643478984b64d4a3afcb6f0f86351466641918d56414209acdab12be02dc45240e582ce064409a80e4848b16e46664135917226c4308875f026a1a443c489bc826b0f3468f8ca1199a304c4de8735068214ec45d88bd20361e5ca67895f0f921c3435f819f026a0914121835b1b1252a24decca1199a33141a085430b7222ec45f92ab20361fcc4af84f70c4122e645c8cce93630e0c5b740e58322059c072869b0faa50543ff8a7f084e18446508735068210344559337295622ec0038cc50b7a14a480d8ccd12ce32fa34dc005282903965b781851bda179c20883cd01ca436c1f1936e86d7214442988b720360d0434d8c9e8323059c1b589b1032126de58b90b3159d26c64d88b06936700345b549b1836a07745b7419182ce06424d5c00d16f1267e30284d50e6e330a1b5c16706d6255e0da8b06905b0d0457a436b82ce2c1c0b3861112ae1844392882d199e07ac4cf8ca106d6304a416c6050e6e0034429882d197d267e2df814c92af054c66648a1a546333a2b4cacf0b86171461481f91839053621382b30812086443390ab266e16cc428885310ba1b7c39a86c70fd61f0c2418569029a40b22f5c52f2529059e0b38319187500d62b88d97114205dc2f580348877042c0838d5f051a10ec3d1494f90a620b62e286248f63038c36b94891a350fde3e1901b12ad059e18c83f702ce20b44c68383169a1d7c3c4899f0f120f343af89ab0b5e1d7c3c489ab0f860e0c3d8860f1886253c63149ab9176214c1a094ef188d267e6248c6f0c22263e1cb8258931b06d4570482d917201820b3c31907ee07740b38b4d11720f343af83ff0d2214ec68f882d1a0e214c3e1822b201202dc0ae8143028e041c085808f0066096c174935302b60f64978482d98d616e45f68c47068222dc319416787ee0c640b3882c918f107c187482d83ba2d3214cc6571691059e18c83f7131a14ec1ff8299105a267c68388530f8640244c78167083e16cc32888c71585263e1ff841f0b6619444638bec905b0ffc4d58d0710a61f0c80d822b016e232c41688cb0c0a10b49f286bf23fe20dc0e8824a905b0ffc68388530f8608ac05b901b0c0a042c41686bf27c90a661ff841f1362267c683898f10ba1f0c3fd900908660a641dc8ad8933f267c2df85c318dd26c620f83ff0e4a26ac683898f10ba1f0c3fd822b201210cc0ae83b11c160ee462485b312a60b445f349ab8b6e26ac57284d50b7a2b724d5c5b70b7e171426a8c5e935321940c0815922b5269615490ed0529267e57185b915c926562309328931b0c644c6429982ce0a64623498da5462654683885d0ff626324cac995201205745708719111926563e1898f8fee263657082991889262618a8c2a930714e426a497d8c1e2c7a465c1cb10c91ba65c285b917051a46071840f0dae232a344c54f0f45110e0da8aa48233038c2008611081e48543e883eb057a110c36e86e9140a42ac9e686910d1222ec2db83b1203604624bbc6051a6d194607183ff0c22103c90a87d107d60af422186dd0ca22812221c0e30a761b5c2908d1b231e1a8c3a68759088609524b2c061163d04d6083810b0ede0ddc4b28273026a06e410649678baa195a4b0c5b70b7216f45538657154122e62e988b8870740a493280d9019a0e0a45cc8b9031225824b2c53b26d1258645c81c3011e083a4adc315168107ce30890ab279a28140f994c892af231c9f24955a67e03c24a7c007068104c61a08735117650e43e1813129150fde18c83f7187625243ff83cd01ca103c3c28325145229644a783408fff103c1e6821f085a0cb43ff91d923be0a524a9c40f08ce22ec42983410eae31024a7c46711752526530832317d5251e39d93ae9287119c429493f868222dc21c40e5830a49946f680e501a6179c174824527220832448c34114f122362e18c688e331c949a343f78e320fdc4468ad7142605243ea889110a6406c95b870d06d6505a448c6110d06341c31394ef15be16dc2de852915c62b746ca84d51531223618e8a151122214c80d92b70e1a2232448c1490faa53bc5108725111b0dac49f43f78e322234192841f14ae18440a483f70fa9223638c831d14da05243ea89a110a6406c18a92b70e1a0dac529471991222bec1e281b509e6107c448888d0802374c21987f50fee1fe445b901b0fe64adc4d087d50c221c6468389fd0b8a311c0068c408833184420c84011ba64e6426593cd0cb61fd435888b70ce21c0c3998870912322341dc8890927f0c748d24891883210046e9939909961afc3fa87f90e1a22dc3f986110efa0d0431386dd0faa1e14294806126161bfc35486a304aa473c1f583dd0ece3cca43bc5c513611c6632d86110efa19c44fe87030e32224443b83152271223663b888d07762bba446c4190802374c9cc84cb0fea1fe445b87f306821e1461d841915de2fec32d86c30c221df433889fd0dc21c0c38c888d131e1e0a49bc53b01c6)))) (q (q (ReplayFast.packedGroup 6 0x47ec42840f781ee287a34dc69b15791ff6a3383768fa317c40ca84630b011dfe24383190efe2c1a3d6d325036d1e3e9758af48eff046424380e50632032c5e3476b92c22a8a3afcab51c222bd2368d2eb15f11a6e9758afc8cbb07ac5dc4651870e06d429a8ad28b5305140a1808904e515a68e782548a1b023c3ce43a18742085208cc48702320c646674467879a1f544ef9265182e02dc364850d0f1e330a1c3c1b51635046608c848701ca0c640308569178e24042d48467031a174c1e68387199a170465f86af012a0a9629e82a48b5301842ce869a8ad333145eb80610cba063468285690c26339c5bf898f195906361e68725138a063435780950a7a004477f85a9294515a6030859d0cb9119e0028a2f0a6a293a1bfc40d0c263524943862520ba06da0ecc40f0802214c42e8d1908cd071e17a83b110f9046624381d9038e04621b7cb890b862aa208cc7d5199e109408c8988857b184c0a9840d0c4a235c1bf8852823b103408e42298b8208a459e41c786de0af498581d9090e1b442b48ee111f2071c2008d590c3e1dd418a8c2911062d022b4c6d106de0af424380e50ca2256c18a85688da30af40ec872f090d0dbe1b79335057a076424386d10b3a0c82368c6d10e270c5461446d18d1a170c2fb46bd863a287a1b7d33506de1e12346c6130ce71894289c51310a10af624381d90d7a4c2c3898ee1079a174c47c8ccd070e17043af81c7881e1e1436b921501c623643e8868d0a760af40e386730ca61b423afc4250c262dbc65f8c13000e1dec3958eff0e1a533c88c8565012a29fa1c3c4250c26086c6a486251a0a21444298b6f1942405c45b8a05081a0e1c17b83d68e272c1c389800d0a8e172c302875f0b8a32fa3afc6130c4a214c34f8b6e8e27184c66689fd0ebe214a35ec487266a44843048411199a1c4c77083cd0ba616740c286bd0472170406a81bd04260e7c65f4713a66a333458385c30d7a0dbc212861304361894943885110a626ec5838c13116e406c50294df03420acc20594cf0dc21b7c3f587130e1e1172397c42500711af6a128a7e83b303940ec8be0857714ec07181e70f610766072848705761c942e588491352076433b8bc683b3103c3c286d7242a038c346853b23fe07640a346738f621e1215dc0e5090e2f1c339853b0cee103c90a80e30f620aec0a3877f02850dbe07084110f2214ec36b92150fa21ec417182bd1c7a173c357836f0ca61db233bc315173519ce0028b8e8a4349a42904651881e1e1490a80e30a760aec0a1921f028d167e0da8abe829f053c3f54565915222cc80b8799047a1dac6a1448782ce30ea1bfc7c30075079e04a81e683bf0cb4693416d8b3e25ea0b3c167079a0dfc2078c51083e19dc0b686bd13be121c0ef8565065a349c5a78c6f0ad6119c45d87cf1aa6163c8034565881e0f345a28c471892119c392895311764a3c77f41df8c26174c68281df188e19443d685470aca310a243c16706fe314433b86bd13be05b41e6837d090e19cc0ef8b50890f103c23382658fee09620efc9df079a2d3c4a7818d24ba1ff447c848703be099423446bd82da103c35e872f111a0cb46938b4f024a298a397d2eb0f091af620781850d7a15444dc8a630e1a02cc95b46bd8f0a4bac622416d8c26103c1e686bd13be1cbc5a6856b072e119c2db85b90b8251dc42986270a5205b46828c5f012a0a4e35782a482db1af44ef816d18820a4c15582ad094602543578ede8e5f1af44ef8401079a0df4397865f129e1704683472f8c26263a35ec3cd0f0a250c2dc94ef065a15ac429901b256e1c346df8325145119de072816706fe314420f8401081e24943088949175606342ec87251a4e52bc0ef922307d60cc45d194291ba6132c2b793cd0d7e1ac432d87f50dba1af445b82550ce219dc39788609293184420083cd1476277c594887d072e16e42b78bad1a0a50a22b2cd7f08711126224856482db05b45a28c490b7215aa0b6c41d0c2605b42dc944892871e1420e85b9250e06cc446c32514b11b462e9928b132e4c1429184770da121f620789430c490dfe0b38d1f111a059c6288613079a25241bf897317da31bc9758c47065a19e45a78633202e22dc8fd90071aa60f642c785ab219519e61968411030a499433c887c92e7048420e84010c26086c18f8bef0b72150c94492870b662544855918700be1ac439880ab02090dfe2e9837f1a0a25cc5f68b4f015e311a4b9c4010c260c7c5f38b350cbe46bc1cb90c9256e4de43e08228929f2d2404a86af122e0a2497449499292314246bc6130b66189442888530c7a1f0c1658daa918f184c2f78429043616e42a185b3108635248c386c70d861cb439880fb11112236072941d174905b64c78b5080131074309885110a6405c3e19007047e002480441638d5e245a004d48b02da058c004450d8a561432339d2eb168918ae064862a8b3b174c1bf456b881e1074309862505ea167442941b780be15ac81640bb8c26405c9bc9007047e3f543a981ab0ce500ee20494cd017640b401d81b682cf059c61d4673807600220b3cae101ca06d43398ba902ce07a420e884b16a222342e285c31361223630988c682cf184c0da8b4702a6314c30283b718aa059c39b894e8ce7365444681b5201a2ea430981b51b2a1894429901b0822314494480f90c12) (ReplayFast.packedGroup 6 0x5f43124149805e16e418f8ad0825b06d40c840158006009c19d877f0582113404e801507ba0fac4e59381135d03760da806112fa0cec3bf842f13a61db42db888d0c49005619d877f089a043c391871d002a037436d829b0d464d3204ec1b500c21944554408b885e134c2614027804e4e3419d877f000606d403088cd013a0f24177808b05724b6c383409d813a009c19d877f085e272408981492631009e001806106761dfc3ea81b5085e087c01383c9119a022c15c8361025a1da4131412f85722752045c0610faa06d4097808a804f000c0da8027119a027419d877f02ae044c088840f0fae527444a805b010d055e0da88cd00c21f5430788d8825f183c3138851116e055a04ec00300c20cec3bf87d50c1e06d410f870d0c4e214442988b7203604bc04582cd013904be03087d50c1e189c429901b299d022e50883251591009e00181b5119a000c0d4812f00c20cec3bf842f02920c3418386f122ce022c8ee80268117136c0454149939605220d4c0610faa06d446680dc825f000c19d877f085e14a409785fd0293000c030833b0efe1f5430781b5085e0fac1ee82b9057e052449281918c4e05f642888b71312055e18f882c82934e04121412f80c20cec3bf87d50a52037421789cb0bf90376307833b0efe06d4217870d0e461c7414d8627061a214442982c1116e406c16d809da56e20b204dc42f1ad6090a045c0610bba027c0da87d507fa38147f98a1d1442111c50d407fa0fa452202cd16725d10056391871d11360a6c1f640038006077419d877f021e206c217807f002a01641e4875d25ae0fac1ee850b237626ba02cc059013a4e0ca34931880b314ec06e8142802b01fc001853b06761dfc087842f0d5e024404581cd002a0f2496b85450ed2016418586ff22ce135c28d814280b30cec3bf875d0ed21b9c0c8889b0ea20cda00ac33b0efe000c03f8091039a1abc0ee853b021e206c217809b002a01643b683ed25ae1cfc37281910529005619d877f000601fc04881cd01161abc0ee853b021e206c217870d0e461c74137829b07da216c37f83dd087e1afc441815d0496183409780150b7216fc8a28aa6825f00548a2836e8137077429d810f103610bc3ad805910664b5a04bc4951ff901fe19d877f0006043c29d814480b30fac1ee9047136e4cc46c48960802b1e543b940038006104419d877f1036005435486a30ece1bc43ac8d2f1e65005619d877f00061f8c00a87d52242026c1d887690eba1d4404b805900fe04b62dc85bf163901fe19d877f0fc600543ea881b00fe00b423e812f1c0a04b4a308d8904f2021450f412fa242104440d897305fe1b4c37f407f89be13848a68d891db9016619d877f002a1f5429b812f06761dfc00a853708fa14a43f187d522421824208881b0c52214442a88b70f7e016409694611b121454235855d00fe190474d412d94e607ac50d407f847207dc0ae81a880b34484304833b064a04b4416851500fe07eca308ef91df601647754097885e027c9fe8097232614dc125827f00da0c2c2f881911e6e0a6a096c411047204b40be82d681370cec3bf80030fc600543ea912110361e2404d92e9229a092429b85dd025e254a04dc41125ed000e19d877f1036000c19683c901361aa43a686f10dee1bf43ac88c5139e072c8e7824d053e4d1469285e9247d026e19d877f0006052419683c926c20e6c835881b0faa055c04d82499ea6362426d85dd025e3b920abc7d50a6e0abc097c5bf07f9026e04f809701361d6c4de400386761dfc40d842f00061a8c3b386f10eb2273c754400386761dfc40d824906da1f5419d877f085e00a409781570ed21d4498380030c8209bc13185b90b7e1cd457e41578052055c7a991c31d3504be014914d085e087c00c8d6b223e090c12386410d320bec2fa812f05561da41b0826286db10bc04f938d267a4ff429b82470e0e179c2f9851e855f14dc2ee894e84930cec3bf861b049210bc1238923261627741ba914d223e41ec2fd8641055e027c29b88a4855f0cec3bf842f0c3609241ba901f05f6248c40d821f0b9e0aac3b4836104c653541928f3c85570cec7a98d891e62123c1b682ab138e3b02155c2ab055e3e124eec6a90d461bc444d8ea88b9f173c95742ff885e087c088811305fe242a3f1c32d085e087c20887e313b7433c16d49d5885e4d241214157885e407c121861b26920f740ab450b808e513a0e6c10f085e4cb40e981cd0a162186139886093a7191479983eb0662493c186478988220444089835f0f11273e1f583dd0cc9272e1f583dd26fd19963328f32939326f404b49c79da23b4c02c8ec893874c2c2188254937b4fec96949b7a6fe4e024d8caf707722c0a4c4c341158d0ff62dc85bd162507de0968a191422285c1fe94fa835321543df81f703f606a40428a7292e70444089826f06f125861ad824a889b10bc10f82b91bce103c2268454924b0cb42089361124903ce07981ef01823c222a2c545268523364668a1e84ff1b9c13f495b87d647b24a9c6fd0dea3b948cb830a929f14dc37e809f1dc925260778a7a9287064414d492586be4d4a46cc627111b214c80d89b69107096c9c041579ad64e041f5815690fb0ae420788ce8a3f012428f4861857e3f3a3a2c54720d90056217801522420b5c9b5850a8c8b191432087449093)) (q (ReplayFast.packedGroup 6 0x120c35886810e5a164440e9187015613a201dc00d06761dfc00185850076020c09686130c4a214c80d80ed04361614583840127ca4adc32f8483035104b6556831f156900ee06e86130c4a214480b885304361cf4214803b26f625ec2418ac916122a7c02f82bc81bb1cf455685ff1529034605a852701c20d7c08680d08077184c3128851202e4dec4bd805f0852214c3e18401107a197c1d893ed153a2bf447a803b158d003619d877f032a16dc2df85c30b8a04b40068d9501ba184c20e84010f9a0684208821d19761f54672842b065a0f2400a80e10a761abc86789a50ed906860418cb481bb170c2df800306761dfc49e81ef08020692006c12d032a17142e185bf0b6e0cec3bf8401001a184c0f4841d0f9a068439289a913561f5406e8b7c83432dec5b281eb1711003600185bf0b8617140d085b706761dfc0d281ef0e4a26a400687d517aa037605a80dc801b1c64006815d165a0f143a941ef8b6e129c5df81eb17c9069620f861107761c242658dd3279a1fd432d86b1116e180c92941a1928224f448481f9125d04b60ca85c3025a3654666412d832a16fc2e185c50006068430985b706761dfc0d281ef0c0a1c94096842b065a0f241cd91fb0f82214445486270a52022c22b8b6b1a6e330a096cb5d025a07e464e41ef8b6e00bca6a8ca303d71abc0eac3c9002a45e20d2c1950b7e170c2e28003034216dc0d28c8909f648a43e785290dba406c0ea899f13662dca0eacb7129aa164c4af41a197922f0c0068bca832b065430981a1083a0c3a0d4c65b12a242ac34087030d6221120d0c1950c261894429901b10a2405ca6f821b06761dfc21483b72156210c9bd897b0e561a040cf81a101f207546ca852726d60d7c0d48c031346328c20594cf097a16ca0eac72b0676231480d87c318062d740c88dab0596257a0d4c42b04f61b620cac00306362f1a0c8c681203645f4381901b081a257c8be84830fd6196c358845c83031a6c0768d0282af06d403086d1070d05260018aba825f1e3c585412d876e3292089caf921662b1a079cab921662ab2076c41d08422bd2068c53904d102d615f810909da034405a40dd8a7220e40a28147021a09ca060c539216d028634c85b0813718246e78388804f0cb41ea800106e500561cd87230e3a0b6c005c89b050e0a6c8e7400386761dfc001800b004e1134030821f059a103c15c8725085e026c0888113002a0d8416f80a11ac60de2050d0e3032a35ac02782470be2203a00ac113022200546b18914802b103c15c949d119e005204dc21f059a04ba013c33b0efe206c0054015881e0ae4217821f025e044408982d71216219400092b8801700541e4800300160cec3bf842f0136043c6ca809d0c1e05240968529057e365408787de802b000c00581b506761dfc3928027021e521430888cd1c8207bc00a80c10dfa3c2c1568f04804f0cec3bf80a1135e0374196833b0efe4d8400188cb001602846ca809d0c1e06d4392842f043e009c01982bf10b60c1c1d186f10dea426c2db85d522121894016814110a60f5405b87c307f208ac55180ed152d009e39389cb060e0c341d1802681db213c93c40dd8016000c0508d95013a183c19d877f0e4a10bc0a483dd139e0372050c00b02ad026e03087d50c1e06d44668190804f1c7c14d400b86761dfc00186050e4a10bc10f800b0792009c08780f303d6026c432824b0a8a17c42fa827f0ed215f449c835906c6226c3a893ac8137087c21787250792043c07981eb0a7607dc6ca93491cc650fc31a80f481171814a7294e701161472013c00b0792000c19d877f0e4a10bc013809b05ae1da44d4409b8c0a118c0ca90670b0235ac978402786761dfc217824306761dfc001872500160f24013842f233a026c4d4854500ee028204dc7690015009e3028463032a419c04d400b86761dfc00186050e4a10bc10f800b021e365407981810352009c12585f101da24e4a72945f08ae411c18692d70dba0a6c74983f90de218440ea8ee503e616f458f41f393624f3458141d59dca16fc2e28cc316fa064e20f81f281db0cec3bf80030016043c2178725030206a401388650a8a09fc12585f10a7603b4369828710424f22076c5f306b652f493b402786761dfc001800b085e1c940878181035203cc9a483dd139e525c2a292dd00ee4ba2005c725085e002c196839b1196009c16b901f0be21c1c2178347057e13b495383070dca0e8c6928287053e1bd44ca40278c0a118c0ca80270b02022e2a4828680171814392842f0016064c89082d50f120ddc9a48d8903a9002e3028725085e098c0058865048e1f44383400b8c0a10bc6b58e63011603b41f583dd208e4d4c9988d8900164e1429242638b961d14491424fa72a214a124d4610c0218dc317863083f7115c29c84d683ef18141ab8365049e36241d2858083d7181423181951ad607569b685808353043c19688cb26c2218401941818c0a118c0ca87271396009c2c0854910f103ce2e587450399022e4ea82d70a9606043fe402788c606549a29376802b06d4079400386761dfc00a8027000606d4226808b013a22340bec1b529de2c64553853515a105269a192d7025a5304504401586761dfc013810f085e005412180410bce1a4c03581d4802b000c0da833b0efe0184013844d12fa027400a83c90292) (q (ReplayFast.packedGroup 6 0x206435986cb0fc221ca079c65b032903b607680f3025e2d02098c5b9185104be0928c1281e703cc096c32316dd03ce07692830f9622d43e08613252a22dc297812500060f3492a80f282270cb448240f39aa61cac77f8cbe81db011c5cd804706462f1a06ec741052d034644492aa8143201ca218b98813b06cc225409ba29a447c34784de81274534050911e80ef23cc9a983e3065e01da038c07126b501de47981e326a650cc03b913c80fb088c27f40478006011c04583cd135e06fc0dc8037085e043c03e82170312151203ec003008e022c1e689af006e10bc08781ff26920f7403e408b935e06fc0dc8037021e10bc047854480fb4d244ad813c808f10bc0018047232249940c290290bce407c88283cd26e5011e001807d065a070425983c7262e217c94f85f102221dbc108820d02b61c1c023874a80fb000c0458093013610bc94d83cd00fa0272049c1790312034203ec003085e4a6c3ea8d1f0136022c1e6870d0e461d648f8807d012605e4068c1fd0e0d024e001842f25361f541e6808b0136347c38687590e4647c403e871d0536084421f81b9049901f6049807d1f063ea41538f6680fb16f403e409b8116000c21782030486000c10485db079a39143ad83768117000c217929b0faa0f34308808b042e08540bc8189037e0b5c2a2408b8b6e176c312885110a6217445b87c30ff6022c3b28f5325d236248a6848e8117026c0458dab017f0c945b5407d8b7201f204ec377008e09bc8db86450ed9026e5188a7b04b229ca045c341180a02fc5af407d950e2dec88c8c1e80d70d0464f4067a9de150c8b4404d809a29f2006c89916c1000e006833b0efe02a402e803b001a103c19d877f0572000c90a80610c22019c6ca84cd0d7e01ac076812f1ba610043bb88a91166405c45b87f3200e189478e8d5280d701842cf8ab500d601f2033c05d001a0cec3bf80030572103c90a80610076019c097808b00760174006833b0efe0ae4207921500c2000c033812f01da055c3088aff153a10e49d381c68117103c9758aa907721a92033c0610c222ae42cf8ab3127e2a5202ec00d06761dfc0548003001a00143c2803b00ba365434d85b929de214480b875f00fa060419290be80bb003419d877f000a1e1401d840f0006019c045809b153a017450b409b8076003419d877f00061e14207806725d6022e5078ab302622a5203ec4531565019e3af8a9f20961f3a02ec125025d00ee0da800d081e0cec3bf82b9242a348405487850b7e017401d841f10950176006833b0efe0ae40da840f242a1e142df80a900060c6c32e403b8c26537c31287b716b900be0d18b04801b0034017805d0aa2027401d85bd0b6e000c0da807d04360f24196833b0efe10ac3088553085247ec42487c11152189c39e87772a461abc033872b21fe354c6e181b10b1206b445d88bf102e120c27b8173154501f655c8aad0a6a2a5202ec00d036a000c02e807d001a06d49758afa80fb03cc97a8ab280bb01842cf8b1b00fa2c2a017c33b0efe003403080030c2206d401d85b7005e01ac02e821d0822022c215832d0792433c8fd82db10a222a492580270cca189c9f282670eda14a4793880d2a45022e030806b02ae037403ecad307162bfa02ec003001a06d4030803b00d60cec3bf802f00ba10ac19683c923f60274428817c80bb0184035815701ba2aa4569862b15fd00ee19d877f001a01840018611036a18944288853116e406c0798429250e354c0cf872b118a04bc03e8112801b003401d805d0e4a000c19d877f1b2a034430885b7034a075404d842b065a0f241cd91fb10a2189c294808b08c204b439d93ac813704bc0d085bd0135075655f85bd156d0696392853708ae13540458aa9152a0e6c9758a9c81a30034001833b0efe01746ca803b0b6e4c2c2a38939025a2aec0688b06825b0a6c19683c907360a7c143889b239d03465528afb015e2b3a02ec03b06761dfc006805d025a069406883fd1011069601d805d001a00bc3ea85b915a20c8c510412d86761dfc01d805d005e000c006806b080218442db812d08560cb41e4839b002a47ec3e0885111521dd418f8ad10452052635785370eda1cec15489430dfd04b6035809b01bb16e434d409b95522b4c0578afe80d72af42dc8abe80bb0cec3bf803b0b6e017403594d50106448406e800d125a10043098acb15ee46bc32f87770c4e1afc29483231436435c23586670dfe1b740f9406ba2421824208930b0d5e14dc11b809b08f2135c26f8459151201ac036829b0b6209bc4e187470ea2411c8e7405d81ba0cec3bf803b0b6e01740068b07025a052202ed30b07920e6c00a874100ba0a1c3b683dd0d521bc42b44149834217040a48ad083432b2c57b80af154104b601d85b706761dfc35781d5001a00ec583873d0b6e06840968ad0834304b40a4caa7015e2bf2096c5370d5e0cec3bf812d0dfe1afc9f28175115104b630986dd24ce4f3400386ac81bb00340a4403b800604b4006800306761dfc01d8d950e4a154c98585470b9624e46f58faf05363eb439e80dd0c26189421488430b66214c24186810e06187201dc003007604b6308800d09e604b431288532036214480b833b0efe10a4421937b0e56067c462812f08024f9495b865f0cb62bfc0cac21b0c4a214480b8853085242ac421897b26f6) (ReplayFast.packedGroup 6 0x53bc42987c3291a04f20f5c273027906962828037021e022c0d241e3800e2d520e3c8b7068232d20dbc007192d031e06381c71142001c0db8cc51826252c650830318a1071e2828cce836f03942828c80818f001c63e816f0a8616e43078219036e331460980c7044d06de3108853198a304c3e18226834b2e1430885b9028a14a431084b710a106860038a6c8303070410a87a1011e0ccc3d3417d86661e8a0a7c5b906d1053618f8b3482633284667883f25d9048e45b82c9199d03b62958bd681770ce41a04017816a16a4086827324ae00ca003c0bb002e0cec0018007023203940b380ed1a3e16e418a8bc881db183c19d80030c4a214c80d8315216605345e29191165502ee00b833b000e03940b386771729005e05d833b0006005c0c28411000e04642c281670246347c076878d02260c5409840ed8b72000c0c08e1f0f9e406c18a81a10b06533a05dc0170676001c08c8003024602ec42c811301d902ee19d80070232048c2dc80170b0a059c05d855128360c749758a4c817702ec18e8a5482470cec00381670232183c3394017829e0cec00381670232000c0f2817d06fa048c00b41a3862a2dba091c33b000e04642dc8167062a000c68f8ccc802f183c312885320360c5400b94c5081603162d986c70329005e307862510a6406c3e18851084a4a1c0d68d4902020acc2068dab024603148be870f002d060618a8a8082fb0cec003811902ce053c0be85b90006347c18a818882fb109494381b3062a05345ae414f8676001c0b3842500060f3408c860f0b0a068c2de85b9034a100468f85b703ca307c0c08b4312d605f40a741a58676001c08c81a30006161468f80ba8347068c19d800702ce000c1e681190c1e1894397885310a20cb459d85e50b55068e19d8007023216140b380032836347c21280ed007106269758ca2830302ec52a81251685048e206804680ef22a445990170f3201da08ec7c3008d01de11e8047a02e086c11f8253036d001e0018d1f008e000c0038411030a048c1e6811d03021e342ce81890c22068c31285b700ee08420d1c85110a622dc80d90b317760d045ed4189973a2e4c5cf94ef25e621420c0c0472856048e0018007030a104409192650f1a033406c8113079a1674098841d0302022412d93708303085c10685b728e904c63098189000633242338cd2824706040038003023a048c3ea813103434bac65189a314e2102c4634189a5d60daca778ca283030c7c098412382620c7c0988007030229fc00180070ba60f347708613030a10440c48ccd0c12170411c8cbf01ce03541cf8122831317bc662418180060474309862510a2174c0ba4131800e000c0c087d5023a304c20e8131250e06cc60441818006001c08e8c090006001c0c28ee1079a047460985d308220604890860926a608e41f183eb01aa039c0de9319042506061758189030225741dc8418831305d442841818d06294a08ec18508220874196842b13b626e2089c3c70cf103b62dc92eb181502ee60a85b9182d0056092841d0176094431e4007802a001c0238b9a800f00545a08613002a03b4175833b000607942068181083a00242db8189000e25ac0a7872b079a05e460f85bd185e03749858c0b0cbe46bc31387750eee14ac38686bf184a044c3b6400783120cec00181e505d603b400a8181001216dc20e8613000e04741cb85c1200e51dc0cf83b11aa61cac1c291c902f230120c4c33b0006079417580ed002a0604004861314aa001c08e83970b72354c803947715220e1406e8a4c8303184c0018a4f182a10a4003811d1aa629449bd872b033e0f348e48c031c22305c2e9930502f241d20bec72b02f101ee20687c320364b448164009883a1034309821b0c4a4a2494388530f86120c00481b6802b011c03d8b31002a341c0adc40910a61f0c80d8149a99a0b443bb407b802a000c309862510a6406c03d840b299e1ddc859870d0cb60f3418f86130c4a214445b90170852210c9bd819514a21cac0cf8b73260a3bfc83a407b802a184c312885320361f0c428901704360cec20494cd295a1ddc165807b0852210c855937b0296064200bc6130c4a214c428821b250e352424187eb00be005a03dc40911ad0056023807b166201ec076804717be14d42db85b90b82052400a831f1785005600183cd02b618445e58bdb002a0e5c12c8bc082b7000c04a853d0d5e492477080dd08f2056c3088bc5131e2eea0a4c5b900062a4406e8a410c22263c51f407b80f60c7c5b741138d521a8c4e7829b0ad101ee076807a802b0e6c00a814880f7000c1e6807b02260c7c29a833b00060f3420486130b6e07944e08cc7085214ec0a7872b02f233042de8cd301ba328c0be87cf0f86406ca6694ad22fa257c05b815d0e1a1afc290417d829e1cac214861326f625ec0cf805f035616c441d907514a105e604a8eff0aca49520a7d0ff1b861eb46a94113950218cc057811314f101ee29a80030c2616dc2dc85c1000e04740a7831f00f6330c0b9cd5326f6294439587ee80f70f343578095122e05cc664937b14a202d40cf807b0ede084a0b9c0950d5e245c06e847926f629440cf809282b702d49578032829f184c1cb811d0676000c1e684090436079453f841d0c66401c219823f033e017c0a78d570421053e204917d12be1c3c163814e825f))))) (q (q (q (ReplayFast.packedGroup 6 0xc82097c5d9030e181c7ab857b0e4239aa096ca6b0e022992064c03f0e520136096804d019206dc2968c228193013409680c90a5a0c8c66240c9819204b429a800d15150326096804d11fa04ba026c0c9009a04b4307800d000e05240d183250261068e2028a4f0c4e214c0d1885c82932fe44558a4a819301340068a27064a2cea026c60f02924a5410c812d001a001c064862710a621743e187fb009a52b40a894cc81934a545358a6701924a4ca454149825a183c09785ef06462db2097c00d146904b601f8149025a07bc09785290a5e220460e412f83de183c0a4862710a6406c3e18851043204b401f860509e6001c2ec84ef1b5602e44af87750d3e196c2a0812e83df2d04096c14903de04b41918529007e07fe44080ee83eb0c8c63e41ef8292183c94a812c838f14dc32b4149829206de0068a5283471fec0bdd0e90add0546201841f204e15ba0a4c00d14fe001c00684ef029228d401f85d90a520034003815103e6135453b81c1253e0f2c43141518a5213543cb41498c1e189c429901b0f86052451a4131800e30441c98bf480371c1c0bd8210801b068c0068151026200fc06a84370bb206046588c0d16ce006c0db41a3801a0544098803f01aa10dc0d1929f0d9e07043088107083e211c1468033011e131410783b10b6e13420d1ccb1181a14d45b3400d801a006c0a88131007e17640c081a3195a300c0dbc0e50432252c36a8c3e834704c40a8801b001a00fc2ec8181034614d460441a398860c54603400d82a204c401f84370bb2060400684b71151006e01f81310035054601f80d50262068c0a880e5086e2e1421186110432101c19381b7184e2fbc60b843927c235820dbc423043203940db8cc905a60acc62a41a3834603941a088bb038e0c9c21181f501ca00fc21b8131203607bc10c8c1127be313a0f7d4c516d9071e0a881f301c9035694e810b020e0a340e185cd0c9e035200dc5d90036060601b8180836f108c30883b303de0c547ea8d77040602dc6328627021e022c50441a383460c9c1a088bd0fd21cd421189af033e0ed41c741a386fa04c401f801b01c906061e5818082a30df4098803f003710bc02089af021e054404585f10bce06fc0dc85d9027a21b400d854483431fdc04c4131834600fc09885d9034230ac18a8cce834700fc2ec81a10262001c0638c6a8343035429c81a08263001c01f81b7018e039432481c7034604c460441fd8bb2025425a413196c608642c283150261068e213840709e60c9c39a8341117622f480d87e90eee1dd438a871103462d0410c848307ae0ad436588730f0609dc1da838c83470d0445d883f0432068a0e3c03f000e031c07281b7188a07cc62841b78c0a217c94f86cf038217cc083839d108e2444019828d011e4f5a063c605008226bc04580b5018e17cc0df81b905d207fc13984631062015a0d0d29b253a0f8c21d40d58a8e198a063c041135e02d42f881bf03721a2a01fc0c7007e0354614831718d1031e06a81c7151d00fe06a80c7007e06840db852d19cd06de06a80c7007e071c28287d5000e325420381ed0ab6214442988b720360d043bb8caf0d92302a0d0c1c701aa031c01f85050faa295454690b3115222dc0f6889081ab071c06a81a1036e1f54063929d25360f6474b85e92546252c07286110ab21cac447877a834303540e385050faa16e40d081a503f907b642f81c1079607b42f3818327e208ca0fec611000e066431088532036001c192893521662fd20d0c5430b7206840fe925124b622a40ae88b706822a2c53b886f0bb6088e1e593e683fb16e411181a081ab071c0638609007e035494e929b27b20f6411b80e700d201d40e181fc81ab031c0e387d50a8616e401f80e501aa057492d40d5807e4fa430489d1201603541ec82e9048643ac03492370ed20832111c611022d07f626e87ba807f4fa401f81b90fb20ba201fc42f0e0e091c0bb803f0be223da0f6c85f0382228a0e3c0c703da08f46148cf3018e088c11e81fd0c92092c0e388a8849742cc663423d8446031c0f68ccf0446031c0fe823d194216e439a9336847b088c063815118a1088e063822302a20c645f54223818e088c18a815103da31aa111c31503fa05443248c610e0231120fec15110be1b3c21683cb0bce1e841ed83330ce9054602089af021e179c2f981bf037208bc0a887db0065031e06381fd1999031e0fe80c7064630a2063c1fd018e2a3a0fec1fd044608a69e08227800e31f2111c1fd018e4f0400381a104130c8c5fd4203883e0ffc10c885110a6217445b87c30ff619c4115896907020b120fecb6f03ef0c7c5a041eb86822d720c0c42d0301031e0f580c7199a1c4c63441ef8c224a6c20b83e303864a743a982f502ba16dc93581ef041d07ce1a0900f013107ae0638007085e14140458041135e043c01b85f5033e06fc0dc81f30c22001c0f58c9503fa32ec6768c2f19a6107c0fb41fd843e3334003841f03fa219c31385b70a5204fc05b87b30c8e3f520fec85110a622dc3e183412916302c0648cae83ef0ecc6bb41f396ae2d945c4814d864e0ed40b540c7818e05349e080e483df023c3d1414d96de031c0a68319166905360638315029906de07281a58d0a53ba063c1a5135e06e40df8505006e043c04581eb018e07bc0db939b0f861fdc04c8cb683df) (ReplayFast.packedGroup 6 0x3bc01f81e70fa903be0f880ef0c4d079e009800f000e003401f813129de3332098ca7f0c2213cc4288853202e22dc80d8bc722f625ec6a9926701f61a040ca87b903ce04c48c441e7916e405c9bd8d5304361f542c887ec832b1ad437187dd110d003e0ca81e70026003c18f820303e2184c313852f1839080e00686110c4e14bc0f88b96832b214c80d8851116e405c007803f09e6004c00684012856184c95b93e50e1a196c8c487d503de06520f3c03f063e294a007c31f001a003c5cd8007016605da0f1d01b02ef2fec9288c28801f0c7c01f800d03ca28e452a8613000e292c40884f302ee341ca7786270b82494445491af1ab2405c0074177800e1a14525416d883e20f208fc459052a0132078c3b5069d00fe0788c130026243c078800d0c2214441ee83f90f1a05dc0ae93e901c2001c29d803f01f21e1c63e811f199a1c5c92888a9115e405c3f2823f07a6097c1a9411f86262e92078c0130a220f743c6817727d203844878609001a03c420e816d01f21e1c1d5852903ce051c0449247023d05b67e78033011204f2078c00d002614441ee878d02ee4fa4070853b007e1e1ca0f403f9f9e1e7409f4013801a091c0788bc7002603e44bd803f0f9d03c607882030496091c00980f914fe05b460940f1800e091c125820301e213bc0f180130496080c07886050a7603e4084810d051a10a44bd8d490f9e16dc3e18dab016e456423180330a961a7a126c7c312423332101c2470405092e5b7824783ee004c119861301f2107411f87cf202e1fd4123800711862fea123c41d0c2603e411f83f70f9d08ce0068199863e2e6a0a8c1bb108d028645d87cf10a607bc312401382a2004c050879f0c22189c429803f8f8600fa050c01302a200340cc80a1024a145c54540a18c222914050948b0f86214c4818626833328d41918b4082a3004c00381510c222dbc53f8c7d18264a5429480ef278222046664151801a004c11981511736049452941518466004c0038247024a29b430981510a5204940cc8a7707fe13cc1e5824b151e176426a8a850cb205ac548424b824a4e6c3e0861f056d091e191800d00262912119cb410646004c51a42238d92052645481f50b65004e0098149029b140c6624149829a0034078801302922f1c00384ef03c707f430284f30c2231446098cbf056605ac6678659194218f43e088a91a6d052600980f10292053460984090c0a13cc30881fd197e05ac667873711761f3c5288d5320ea1cac9828429256905ae2de80c4829b004c5b74149801a004c5e340eda85e0bcca4f40138026032618c831f17d502be2958c86802720a406480ed0c26004c057814918462394313852b183905260b5853519b20bac2de8015195a196467440af800e2fec00381490a6a321405785bd18ea1964648414987fe107430980070c4a0bd442888530cbe0ec43e193ed1b5e31d2009c0c901da107430981e5000e13bc0f1814910a2214c42e831f202e22dc80d87fb029a401c11f92670ce21dd43bb80990446017c38a87110025052630982330c4903b600680070292091c5cd861102a203b429a8bce82a3189c429885d0ff60542123cb910a6a2eca0a8c7c32916402410c8150847b067c22542378c2616f40f683bf190d0886635865918890326078822103ee07f4309853b01921f0c42987c1202e401c3fb8007046e0ffc96283bf192e2fec057865918ed08de31288b70b1e19c2119c223170a196420e821b000e2d545a08b6301320c9c1d987f707ae0b1c6e942298cbe189a111c5bd063e2cf2110c53b001a001c0a480c90f861fdc42981fd04422ed45f080990cb22ef2110c75717620efc4b441c5879607141094203801a2f1a0f6c3ff0896163c42040f181e23334078822903d907d680b88b703df1a1c9bd41ed96de03c607881f7063e068c61483ff27361f0c3fb81b7877e4b120d1c00717f506761e583bf1009066618a801587fe026400a87f482d70ffc20e861304360bd4312885110a61f0c816822b067a0b120a6c007166e0fec20e8613077e20f204ec3b30139003e20e8613200e08fc02f8531104a1ea43da800e81e300340788b3127822f7a0a4c00d166103c6006800717690326473948a80ff06741108574809b0f2ca03842b120e00ca01fc4c11989003601f804d001a1f5430d81c3222601fc06480f10a5a153448e40f18e561d04a1c94ab08463282064c07f007e013400687d5000e13bc30d81c322261cac308929b082e1dec45d901b0a1e1dda03fc03f009a00343ea85d90c0a087c30d81c30a8e16b488987a50ee213ac2d0404d829201fc02680c902d600fc11a83db1abe0f640c3927b0bb2088c078819f064a0534601416b800e03940cc8bf528721cd40f68bf282930134064807f000e00fc0fa81870bb2088c1918ca124f6061c11a83d907b6357c2ec80f1033e0d0419388bb02d6406c1d88217220a407c2f88f5702631c34a67407f807e013411a83db1abe0f640c3927b001a001c03f8a4b149e176411180f10262293203fc0c900fe0132096c327076605aa078c597048501fe01f800d046a0f640c3927b000e1764111812d01e201fc09785f114ee091c098c327076627a2078ca7d29664bd4538407fa4f6061c35785d9044608d41ee83d90b0a04c44aa910501e201fc24d4131846a0f741ec82432692)) (q (ReplayFast.packedGroup 6 0x3c27e81c917ae2ef425d81a082471abc2ed94da822f08a400784fd0c220a3431388532096103c33e8bb4820f1f0c804815d2036003c2ec93d522fa424471341058c4203561228cce80ff01fc007833b020a059c18c8bc680ff003c49b8117020e2f1c007807f012a068c2ed86af0a7a051c0be80db04b101fe03f808f01aa174c14f407f805a003c114822500fe0356130861101aa1884085ccbf0b7a333a06ac12310a101fe2e9866325364a7430d80d5038617a42fc854f07b20f94085807f04ae4faa083c107012a1abc0b182890051041e11481070c220832083c41f0452003c0828107011e09e4308800f020a189c31285b7052e0a7e331868925390a5e1478ce103e632aa147c7570a5633a2083c00f020a08a413c86110452003c31386250a5216dc0a28147020e02dc06d82e9287a3f520bec145028e041c08580db05d21fc208bc3cb02fa0a3c308800f04c22f1c0c085b70bb2333408b810482fb0f2c0be828f812a176c35782a482fb08a4308817d041b0a3c5da417d84520f2c0c0929f038216dc31288530f8640240ae820d011e05f4325428f851a107c13c8626851b2f5c2958bd084ff0cf413441c98a7a042621582b9012a05440848141060e09ec12b4109821a042404a85d7051a05443c3845f254215fc27081c925521d244cb4279880a214c9dd885c8387070c107411d823a1fda13bc611128908a600782290ec6037c0a3813d0a5203e413b8429075509de13b800f045200d45e34277801e08a483b80df0ec6051c29e813d01f214a44ef8035285e2f445da86110f8e2f7a137d14d25d109a621382ec84cf1b5c68d82350576038c29d825b213a1a440a1814709da4892131c9c508c909662368a890c82190c87a422984522dbc18c8b4c8453003c27e8229012a20a429e86af02c603e4084814701b62cc46e180290e5601348a6422996f22dbc308800f04b62dfc29582590452189c428941316c508a6200822884b71b5c68d823501c6470212cc00f09fa2cc205dc7350175019e2dc806684a31abc2e7418d91f20632127c605106d08fe2159274826b1aa409a423d8a761ec2011c5b7004508d649b8912806f00dc2394233919a2c82089c9df0225088e06d887c842f121c61e42158586003a01dc1e50075080e19d877e82330cec08c41678676059a01ec4f3007906d60f281b483c7186423a41bd883e15da0bbc3ff141504d6378893a820b13f407240f18a52189c42987c3203604d434f40ef87ba4f1206cc40502de004a061c0c305a25402061c67b1fa502b61d08216813b02542e8853d1052051c05680d9037a083c26488d108f211b435584de8027184c1278624801f003c04e8c12801f0274007800d020a004c3cf88850a12184c0618a4080270274007801301de080c66680ef020a027400390b30d9222bc45888b30fca208c3f9823f197e025439c80f081df004c082809d001a001c0bb81e321662214454852b202e085404a86af122e247c6c1822301de45341474223813a333210accc31786330470880ef1939078e006809d02ee041400390b3110a22cc29587f329de32046618717012a1abc48f8d8304be3db47a941b7812a068e357891e82ef183c3098bca81e331f438b8ca10806097c0784105813a003c662409d813a08cc309831f001e308c08286270a5a294a097c7f5036d04162008233063e078c0d1409d813a041404a8739012a001c29e86af24924dd423c84771b06447c147410582ee041404e801304660c7c007812f042a307c38b85df0cb2301210ac4010c2614ac31381e390ba1fec0db4177800e0c7c5fd4105813a004c18f800f000e2fe40828095019a309438b85df0e72301a082c007001e0c7c5fc82330c26004c0978c1b0446309204ec401002608cc309831f046a05dc08285db012a078c04e8c2f0a7a1c5c2ef8c0d0f8a051a0f1c095030e1d5410783b10479027620082330c26004c18f823502ee027408280950bb609641e58215033e0efc225410580260c7c119823502ee184c0828c210a56189c3e3885d185e1fec077809918190416009831f046608d40bb8401083a184c04e81e3030e176407781050b7a30120f1c0070c260944295862703c6214a12cc1a5181509460d28c1e82ef001c5ff817717ee025429e86af24924dd46c18f5320be0a3a0bbc0070c26107429585bd0c4e4a1c42981b320362fcc0778176846b001c20082330c260c7c007801317f2309c04e81a5180e03bc61240cd830e371411a914108be03340de424ba1664fb4454424790de189a11ac1870b9a151c11a91410422083c1ed80cd0112215a097c1870a8e04bc8a0423f8a56111c47885e10a0d05b6308816c844749442e087948407061c2e68dc52282013c0668991037a193a0f8c1a5148d079ea778ce6820b4a1c41e819f2329017e11190b28073107410d94ef0a8616e4428881900724a248558951250e1394273805f0d020412098c1f50fe903be1e587ae807f183c53d85bd0c49003e0078c13001a003c308803f0026001c53f813101de079c003800d002600fc007861114fe04c45e386270c4a14a429785b7043613cc2148cbf18fa333492887171152405c45b917b047e4dec6a9926718a203e407d819f0e561a049b5928b032a116c40c804d0aae32849bc923a83cf001c0068013007e003c3088a7f0262) (q (ReplayFast.packedGroup 6 0x752021c0110a7604bc021409b821e24a2021c0090006004429d858502de043c02089af028a050c41985e70be6067c02180b701c6026c08394010f020b3c1d6416f8292055e0048b06829304fc0a48315029f0024570414980122b3a09fc009000624dc008406981c214ec4948069028d04be008851107ba0f643c6815d01c21614004814f025e3f3c121813f0c6a01141a3412f8d2a2c72083ca9f025a2a7202fc40700bd00560b78b1c802300240da8b07002a0024001801100c206d40838aed1636055c1fd8127826204ba083c009036a0054001801100c2049c57892eb08022ba4083813111c62b12093c009036a25941fd8107024d04c60fa93ed076205b2093c1b50012042618f8ace820f00540088107099a1afc0a493e4820f005400892eb0c2606d40048aa511922bea00ac009036a2c1c18c8108802300240da8abb0012000c0da8aef0022005402085e71b2e26bc0cf8037020d005600481b502ea0a04093801102620ac400a882c826304c40084175824e00240da85f715c1049e00894110261004600481b5157600240da8011024e000c577412782ea00240da8177036a110c58b81b5159e107c0934175801206d422a86dd160e06d46b08aa4802300240da8175002105de5828ac90a6a2a7a0bac00900c206d44be81750c4e2a945708b17160e12ec08b87f712d105d6429885d0ff6101c552817b160d059e0048aba826300240da8061163e00240da8011026200240da8ae102c72b3c18a8b06826300240da857102ba053c58e410980122632083c009036a01840838b1b160a04b457c4107801206d4030809b216622a445b8107105a0a02083c009036a018418f809b95a62b240968ac680ff35a41714015a08a00ba008c20301ca2ac2004c00f002a096c008800f002a002403f86130452041c04a85db0a7a068c0b191dd27aa22ec3e788530c4a0354662847914a210e4a09809a820f005400782b9001201fc309822904c2189c429904b07b209da008c107012a058c0d1800f002a08a403f8011079a0f2c8d3914d27aa22ec3e78a50820f003c00a825b020d00ae24393c118a50056084802b001e04c429c8014826304240c6802a8213003c015853b046d004603f84290bb6184c11481790e5643fc6a9819f117626140084067849a214a015c02b0bb60254004807f0c2608a4214853d0d5e10340338109198a354c93384bb08721cac62887cf02f225ec1e582f70c7a3282084c8bb09763312033c00f0852184c11486270f7a0eac42986dd01f24f5437f82dd028100ae004807f0c2608a400782610c4e21444299017105e041c6628cbf199a1704223802b18fa103c08c85431c22019c2b385951941041e03f861304520024130862710a6406c3e1800f0bb210348be87771a8636ac38686bf02ba02dc2bf909105c502be20e85bd0eae23941bf40478e5e04c41e84015838608f2004c00f002a096c00780150572041c00480950346059c00780150012025403f85db045210740bb83b10c26011c31381070a52058c1ef81a323ba089430586af02f2159434b848527ca042435f940f11a61bfc17184f120d5011e4288853202e1f0c8039009033e05740844009802a041c03f800f045205f429481c90012088c0548de7008e4c2c770829b0f0e0c2c83a85af0f9e401c0cf930506221d3437f4047883a08ec0ec828f05f100260be8229015e00249e086590ba6184c0ba843919cd00260be80af0c2608a40048625051e4f041df81ed19c9002609081e504520bac42987c32012214480b9007203610741ff861304f245f40048561008d05f611486130c4e21743fd90c90762214c3e1900902ba214480b9007033e0bac0f28121042216dc004c41d04f2002200ac10700fe003c00a817d0a5206840e1c09501c61b5c357816302821bfc03a8f350b0a046449b41a180fe041c00a818d847a003a0bec2290c26003c313885110a6217480b87c30ff6401c80490c9033e05741d881090479005600a8095031a05f429481c90d5e128c9744015845206342c2811902fa02bc18c8015044106360be85290392063404a85db05250636007817d0452068405781190ad616f42dc8cde82fb08a4309862711ca03b42434109812a485a083c00f041a041c47c8936820f05f4106807f038614a400781c9020e025408486af04de058a083c18d020e070a0bec20d0b0a003c08c893700fe083412c85d9012a05f429481c9052509660be85850232041e0838228841b01fc0e18529041a003c11bc60501c61b5c49b909d0bf21eaa106c07f038614a40e4820d00b30254357805902c5083611489c5020f041c1df80af815e3232083c3ff258a041c3fb41c9883a08a41ff86130762509c93f8fd48387176430982290c4e2144429885d202e1f0c3fd9007201219fc86441a18676184c4728625051e08dc670417d8c2608a4313885110a6217480b87c30ff6401c80490c9033e05741d88011020d048e2c384f91faa045e1ff8219022e09a43e088a9273e402208bc33d067e451203fc00f00fe13f412d8117178d01960ae870d00c9045e114800f00fe13f415c8117012a068c0918bdf27822ed40b3c40f1bce4c4a091c229001e01fc27e81170d5e176c308812302ce05f421c88b7176a19c41e6872b213505f6114800f09fa2ecc20780a9209609945dd41678452) (ReplayFast.packedGroup 6 0x7e439b87cf10a625ec31280f70b8a2a12057c3b7143d011e017802b0c26003c3c28047015e121c214840700ee02cc3e1901b0d0626d431286270b6e14a405c865718b502e62438b4b024a05f2057c047001e1e14017802b0c26086c21289f9120203fc3e790170fa6214445f89b51b861df4398872d0dbe0c74a1285870fda138c05080af0dae27cc5b540af8436109448089f90f9e003c3c280ff1b861cc439687d3117e184c3be86df284a161c3f680a1063a2db2050d01b0f8610346d5917d12be120c05c4047801e1e14017802b0c26011c2438a2925d601dc52c90e90bb20f2c52d805f83da3e0a023c02f001e1e140f2802b0aa6086c21285d9008e017c51a8077150a103424180af14fd01de30980a080bf14dc26a8a34808f00ac0178047001e1e1421292eb03ca154c30980c5081a01dc8be870d00be29ac2c68a7480bf10342128613043610e4129805e818b28ac20781de808f00ac017800f0f0a07942a98047146a237c02f40478f0a28cc0238a7c80bf10342128613043610e480b88b703ea4dec4bd877d0ef6219c2d9837f0362040437086df0e5a214c36281610c7d00be015802f00be031453080cb0faa01840378beb12f2316c29781e28197121c3098429019613cc037840710962b740b58ac2818b00ac017805f0f0a031480680cb8852121c0da8adf01661a0a062c3b71425017e24386070c26003c07581870f0a104c214823901a6176402f92eb01661a0c3138c4302a204ac0e2839f284502ce20386130436214442988b703ea094c80d877d0ef616cc3ba87310e5a1ac438a887080bf003c20985d90c0e061c11c80d30f0a184c9758a590796054409581c5073e01b452e81150b7a2732017c02b005e1e143ea806100be01bc18e879b0a5e252202fc061001e01bc50f8a850b8a1cbc53f402f805602cc02f802f00de032c4fc901710a226d40078317159500be4fc87cf2036003c0da831d005d017e059800f000e161401580e700be13cc0378a230196003c50884070189017e00781b5143a017c50840b3805640340da80b30d7a0722059c0d913f2240480b92eb10a226d418e841302f6034c2ec8187193e02cc65e40d9807e036439785bd28ad0366209817b01a617640c386070d5e356420094db0eea1cbc294870d03ea15f43fa854b0ade04ac1cf83b1042601e4924403fa5d6104c0bd80d30bb2061c53883cb02a204ac0e2839f00da00fc08a885081670544095839f038901ee5b79283182500ae05980ed00f603645a781250055036624380d90f0a003c26793c11531036624380d9044501ee07680b313f250943e7807b045102e605c865b111101ee80d85b90b8604643c2800f00f6494454d40ed816603b42438a63278228a2076ca8f01da001c00784b881db08943c240b381da04140598c69090e133c57040b3838602ca082c0ed0166070c101810504530c746664105838627e480b88510f9e406c30989fd24a22bba059c0610faa041424384290452318c4bf8c530a5a02cc9f292b70f7a52ac36286c10e221a044384229834a121a082c61313f2405c428831d020903b607681c30406262a076c0610faa08a407680610faa06d41018a21034a2852114c487034a298a076c0610faa4bac309821b04522a345408a791ab24f9495b80ed07961cbc386852b09ee2a1c77f872b10ea354487f422980c21f54112c51329dd034620684270c22189c3de94ab10a61b8436f872d0f86406c34f822b22fa150405c871501a1077e0ef8a2c82c31f0c20294d909060582111c487034a2d3a075c0eb001d088639687310dbe1dd43bb87151125039e0738a14841b002457741fb9206291206cc5b901b107be30883c1002203841fd881f087a13443fb85b70b8a406c3ba870d086a33820ecc3c107f6184c20e92c50896140426887f9033e1afc2db87f32516227431341d5a0ee003a0e4c1b5160a2ad450c890115b5070e806800e83470694540410580c204120d0d00d036905f65a3840528c5030606084ed02f901860308005001d06360078ac9252e2a7a0bed3650b92115c316883909b209b2073c0cb1479017602e8a1480df1abc29b880b08ae175431684d700de039c85b896d274504163cf810482f7181ca024175880a0cec12e91a729d205d20bcc52d195905de201825f07860d520bac34d29b105be2df8aa480eb11fc8fb807504850526357853b01c2202c22b85d5216e07ec037896d22b104be1e0841b09a1041e0048b1c8087010c083812f007616fc307862510a2405c1b88963175d04be008810701ca096c0038c7d0022041c07280430b7e183c31288530f86043c29d891b020e0044072809b04b6001c18f8b36820f161402185bf0b76183c312885d0ff604bc08383b712e22f1a083c971020d04be02185bf0c1e189442e87fb19fe049e4b88b6e820f004429d8009199a038e28883d90f1a038445c40438012000c5778009160e010c0718107025e0c7c09340c58c1e0312093c1f3002234841fd8009024e2b1a09fc7f5048104be0088d2100120c7c5564107834a00240b38b1d07f6004429d8009027e041c6ac872f062a259c2de8aca820f002418f8ac281c7010c0a4860f083e038c083812f04f24ef431281ef27b607b2097c009063e2a5a083c25b0021038e0d2860f0b0a00440048a95157a09e431285b71306)))) (q (q (ReplayFast.packedGroup 6 0x358c01f8a65079a1c944e28d27134e3bfc1f18331249e146201cc0d125d6003410e800f114e00ac01e860f00ce40341668a75007229e2033c0772036183c53784010eee1dd42dc803901e500f65338a41059a4bac538402b801a003c45380d1005607cc01e803f147e003400788a701a200ac1fd833b007a104c0c382b900ee406c3bb87750d7e1c3431d82e0807f003c209817b01a617640c38607001a0ae421581510026227a01ec0d103e203440f9841f07f600340d2819d14f100ae006800f114e03440d1803f1481004e98c81c4801b03540da800d002603940158611018a0fec1e0841f12e21fdc3fc87c320361fcc6dd89fd169e134431385b70b8a14a414c402b81aa06d40f28013018a039c015853b01420314073802b01aa06d4009851107b2107c308803d03ca0034033807b1b9e03a4148809104a1039e06a8611002603944b887f90fe627f40da800d10ee039c0378c5a81cf0034634402b883e004c07280d5078218440da800d005613442e2806f14b9019e03380d5801a00f457080d1801e00243c2403d80860314192803c818b0034628403d801a2982015c00d002603942678a62801b00ac00681b50c22004c072803d01a2035443b86250b6e16fc06c83fb12e21fdc3e1901b1b76071c5bc403d805600340da80c5007a171418e80ca80c71c3403140cb80de32fa01ec02b001a184400980e5025e048401e87850a7d00f6308812f03ca00f430889bb0c4a0c5c07340c5801a06d421386110026039406285c30b8a333466f86af07f60f0429b8204818b0034033c611002603940628624805700340da86110026039401580670a76035407683fb12e21fdc3e1901b1b76032c09740ed81aa03440da80430c2218942e280d9999e2dbc0fc8cbe81ab184406889fd084e33344ac8b8281a3214c42e87c30ff636ec09340678056003400980e5084e29fc4ac8a34805700340da81e50026034403380d1001a06d4308801301ca00ac31285c500de2a12068c00d036a0794308801301ca261c02185110f1a373c1ec80c513fa341c2e28cf319be0a440228250818b21743fd89710d4d00ae42e87fb12e229fa006c00d018a035400980e5063a0484007878516de26ec1c9802b198a333430285d901a214a40ff40c5801a004c07280ed018a036450f85f70026039419d8936818b004c07284270c22003c0048785018a069454785d9146a09e43ab86270a52135454240c58012003c3c283fb084e184451a8219018a341c31393bd0ef6048c54540ed960e002453f40e7880e109c4288853116e406c3be82210ef5038e663839316e1036620384270c22004450e8a0d143210e410c811704d21d4c1a186ba818b08641fd842710a2214c42e87c30ff6536413f8432801b003406281c301ab0c7458340c5801a031418e8956818b0484030801301ca075418e80d50173266c66640af8d06079a006c00d00120044806816281430fa4071400d8026039400681a5151e075450f400d8f0a003450f406787d214ec071402ba3964e6a009c02b0012004c0338487155e02845948dbb0f861fdc4b88ba48143004c033861100560024557848700222e9420f897107821fe43f989fd1756010c5d6802f10061342033c013005600241018bb50142019c0098bc712e21fdc67d8b308143004c015800904062ed4015801101c2028403384270c22004c5e3812f0a02171435f908f17a10286033801300560024101880080cf00ac0b380138056004403384870852101c0a7884b014202bc0b2801318d617140fc8c5a815f019c5a6802b0022019c0508605029e121c30980e1015e00bc29d80b912e2264c0ec40b98a8e121c2038613189a172c2e285b30c4a1afc0628850815f00ac03380a10852053c425848703de3152050c14f090e133c634407b890e31bc03d8c5480cf184c10d802b0012080c00884250142103405783b700ce02e464b81f9190e171400990ab0c4a537c99b8d4902be214442982f7032102e601580a1015e019c0f4840d0022059400985b70b8a260c65f40678012080c03340af8012080c0088aef27822c743028043163e1cdc3fb83d1160d0286015800904060044050853b015e02e45aa840716de356439780cb92ce03062e28b78817300ac0048203014202bc1db80110172325c63e802f0e5e171464340b980560044070800904060284057853b084a101c05c802f0a8e030439789710a0216dc3fa86bf018b47fc6bf40c1884a32fc2e585c5266e4a1c2d9872b033e1afc945909c81730edc0088ccf0292157c39740af815e2d542678b82815f0edc00880e10c1202bc64a85c30d1902be3098407099e33cc666830103b21d0465a40a18012080c0088aa515de03843048407160e356439787750eee49442db853b00861c3435f8b1d163e40746a6909d23fe05fc23084eb049e194c43d406783d2184c666806713f901ee1fd8930805f038429c80c0805700ac5d4802b005e0c745e34047975e06945e4402f948a00ae309802b005e011c057807b01421e143ea8061169a2fac0fc85eb18b502861db8ae080f702bc01789f90f9e1f0c0508785063a01ea050c02f008e02bc4fc87d3117e184c212877d0dbe03fc6e186810f9e406c480820304361cb4a12879b076e161c29487050fda02843b540af805e011c0158613015e1f540308605146a) (ReplayFast.packedGroup 6 0x1400d85b700c206d451186af0466536c50c403f836a00045068aa3154214b435794db153d001601f806501a2183c006800f0572001436b8067083e35849de82790ef61b74313872b1a7214a446a918f0d461aa43ac8171276209541ec82e3066e1462033c01b0b6e01bc033810a80df09140684065807e01bc1c980d10c1e003400782b900ca107c0f981251ac24ef413c877b0dba189c3958903085e413c1868cad04f6018a032c00f003600fc037840501a216e4307800101c6247431388530f86406c9ea94d900ca1dd2037c01b007e03442de860f00de2a0c53d841f04f2091a037c00d003600fc202821901a2183c2db82eb0d5e29fc20f8d6129b64ef43bd86dd0a521a042c386ff0d7e257c1d688a909f22064053819480cb469c03240678c0a0344307845701e2220201fc01b01a216f42db803f00de003c002800100ce2de2037c00f000a0004374406788ae202c3578537011a463c79a84d6807f006c06885bd0076000405f85b700021abc47e94db16dd00ee0008a348057002458f401b803600ac308862510a61f0c9cd8dbb2036004400490e90086178c5848977161500ae00d8009005500e60008b30805f0024023401b8076006c01780390c22189442987c31b7621743fd8851116e000401f90e90bc606344168784807300ec00d8038808f000455240398c2200bc000800d080e1894428885310ba22dc80d87fb0eea1c3401c8b5d03d62a7ca6f87d505022cac2a385cb1246118ca724039800200e42b7402f81a200bc43388530f86536480d90e91a6a45f43868343007b17640ba8f66805f034430780010c4a214445b834103d60c94516401b8c22006c01786250cfa184431288530f8636ec583402f803600ae017802a803700ec023803d064a006a031c1110751006e01d85d90796003430880010c4a21449f68b2b0382062c00d403d8002101c01e8a2e808f03444338853079617648748f82807f286404c8a1680771844312803b0cfa02e201dc03b07f600f61df816c807700044cd8b7080730f041f3402f87f600040b683c10d9900ae5b78001800206d401d802b008e00f401c85bf0b8a00bc0a48c8a805f00bc643403d8056000401d803d007300fc00081b5008e038401586090076003401c81e1008614ec04d841f1a0e05b442888530776406c2d981bd256e1afc0d4852323fe249c4cc84e30eca1ae2023c03f064a00fc0068001036a3484015803b063e292a01fc001007600ac63e403d8b863252015c001036a003401583c1008e00f404d803f0c22107c4b887f50fee1fe445b901b0fe6494c39584d1256e26842db870d0faa4fbc2a381d304da456a01ec047007a00ac1fd8001078206d403180e1008614ec308841f12e24f343fa87f70dba22dc80d92530e5613446e985b70b8a1afc32b909d23fe1bfc5ea913f10f64232031c047007a00ac00081b512e21fe43f9806310ee01bc5e84063807a2912023c00d000200ac1fd83c105d6184420f8971279a1fd43fb87f9116e406c3f9925313fa1a046e992b70d62196c38889f510e100fe088936a807b00ac1fd8001078206d40068613083a4b14a1387f501f24dac01e803f01c214ec0a08cfd00da09b43c883d901dd00fe01e800d000206d401583fb07824b143fa84510faa01bc2e5844120ea33f201ec00d000206d4690861300560f041fd92c50ff21fcc4fe87f5116e1074a1380f908a2182401d803d01c214ec0a092530e56076429d8c2f046a213201ec02b0002184c1e083fb258a1fe43f989fd064a2a3a01cc1a1000100ae00081b50056171406586a6805700ac000800d036a3484353806f0076304c0da91d30242079404f8cbf01020f0c01c402b880e000426781b5001a00ac2db85bf0b8a00f405a809b199a01bc6618bc3007e1afc3bb88a9202e028c6448c9c807f151c29d80e10c12353429191ff08c213ac6bf8653115221ec0318774807b2a040378a7a8057003400081b51a42101c308803b0c4a16cc42888530d7e405c45b901b0eea1c340158a7f01c2010c29d809b1a9a423c84e91ff08c2360c2fc84eb007a00fc5e58b950b96030a01fc001001a32249bd8a511aa632940cf9075267100f600081b5001a026c14a8bc722fe20ac528403984be3b5c3b48ed880571a9c00040138c22189c428800d05d6086c214825303c62b3a000c02b064a2c1c0158039064a003c806800d001e229c0688013007a229c15c8413043a2ebc0c283c7230a00041ea4013801a003c45380d1002600f65e294c321521a0a009c33b001e003445382b9082603442158047030e05ec0a885d9002604aa01cc1c30056086c068860f001a0854175842925d600f401c949f287250bc313803f0d021cb407d8851202e4dec0d6859110321ad4371887f06561e2c20087ea807300e406892eb02f100fe06884290c1e003417580b30c4d00f601c800f001a034403b882f08524bac10d860f05720bac4d18c9f0a5a1a0c1d594ab0f7a214405980fd01f61cc4396901703ea4f14639937b07c60f340d68591211636fc40c81890e1a1ad42244039801e003406882b908564f14428803f015d00ae006802b0012004401c8d21021100e60ab802b943e0874006800f01a2229c015803d083e00e451e900d059a28fc39a81fb295500e6006800f01a200ac15c8413000a4bac01c80eb02f6)) (q (ReplayFast.packedGroup 6 0x25e25684ab012d048624b8ff9095e12647fd405591ba01542da4119823221a424f892a823b03a424580e4823321a408c84a109123bca08cceed092a3fc202ac05524c5045e044808f027604e4173850c822b22a445990170f32386c93f948a8223107c32a40d9816603dc06c8d410135010602085e71b2d042e5a08975013103be07788db042d017e09d854f011e0224935829d07b6017c1724109913604d2083c617034e2052000c00117150416000938e820300041de40ff800214ca07ec001158103ee000896e81ef000456a40f380022b9a078c00119d503be0008c4a81db00045b440eb800231e2074c001194d039e0008cee81cb000466a40e3800231c206cc001186503560008cf681a700045c640d1800233c2065c00119ad031e0008b32818b00045db40c380022f32060c001161902fe0008cca817300044ce40b380023002057c001192502ae0008af2814f000464140a380022c92050c0011601027e0008aaa81370004607409980023062046c0011861021e0008b74810300045ad407b800227fa03bc00118cd01ce0008c5680df000459040678536226c186405d87b2468a02dc003000900f636e906e8007000c009806327820042001c05b0bb2000c0c08001063200f413380c7063e2fc201ec00100ce319a001c001083e016c031801300ba000c5ee8267063e2e82001c5d9007a000a02ec00119e20efc1338fd5019e0b446194003800207cc030805d1966099c001405d8796017201ec001007a33da02dc5d900c6016c0c084f300ce01ae18c800880cf10bc0878041011613f4261813d0be2179c15f886c80b700040338be30002154c0f28619271e016c0008cb91a2233da033c00b079617640008c9900ba33da032c0f9008d01761df805c80c700045c340618c2a08643198535202e22dc9bd897b1aa6499c3988591103202ac0ca405f82764eda02ec61500bd00f66ac861f07a245f469a8d430fea1c341a1834903ea00f200bc907002d016e20e83ff2192112c08e87f4808f186470d402391da008c02384a509423fda023c4ad2929010e0008c1904be320a01fc00119c500e639d8d24800700040018c0e805f0004984800680370004984401380023262008c00119e9003e0008c2c801b000465c400b80022f8a004c00118d9001e0008a92800b00046684003876a3442000c00d000200140038003081e0ae4004800b043e10bc7498de710360a6c827830d00e643e408886bf001e111415c840f010e016c16f400f801e0004002800b001a001c40d82b900060024217821f081e3a4c6f3829b061a43e435f80d10c1e004447e84f50c4d0046007841f0016087c006842f000a001c15c881b0002000c004840f1d26379c14d830d21f21afc3ff83451459003e000800500160034003881b000600243ff80d10c1e1e7c3138851116e0d0403581eb115629c2005c005000603440048007001a103c005800f0022412c45d834129860c9451f40118072003e00280070006003400080090016034420792eb00ee412c516832516b9002e002800701520032002c00f001a006c018800b0c22004c0a9840d001e0034008801b04b614ec021800519022ffc64d841f032618cc36e88b707da494c1f582c10e564eb401586a30dfe0f14501402b850e095435486fe803700140098bb5001600140f48c7c80270014106800f800a004c0078209005d003e009801b0c22003c002805d149606d40a98a6f0c0a00ac3ea81f90e6e1e5ca43402b82b62682009c01b081a086400780050f0a004c20f802b29e616fc4d0819312a216cc42888530d621cc43968253203621ac8be40138f0a006c01f80130dae0034206800f000a2baca7989a118fe214c3e1901b20964f54816917d05b205743869392807f1e1400d800f000a01742c58a66805f0014113401b800a00045a98001000a0c94515400f801e0c9400d4013915600141928c7a801f002c068860f000a003c428843910ce53bc3ab8a6b0b6e29bc0098a68801f00140058a67083e1034068860f001a003c15c88b70682494c5028a650e561b7421583cb026208fc186940700c628f2015c00515dd006e0028c7c801700045aa8005801a006c2db80050022002c0178605130600ac2e28dbb02ca25d43e09145202e22dc386803f0a8e05cc2be857900a607345e1403f80863382015c0110b6e260c302800d0056151c34f88bb0f9e05cc004800d00622aea015c043005500be017800b12ea4f04666402f80164f0408380048017006c002802f001500ee203841f0b3500be2e285c30b6e00040328b79080e004400085390cae22d43fd8126801700bc002c01b00020014308803f001600ec02387850faa018430281f90e6e214c313852f183a0c8c06c4061a7822c744ba86a6808f4f0430885b70b7e16f458e8013162100ee005801b000a00fc9e0861100761f5450f85c512ea2a140fc8a80807716dc2c285bf14462884009c4d50c0a115c078400b807e001400d8001080e00ec03087850faa002c060802d0c2216dc0008aa10b8214bc5538627002618142a38853152a406c10f861b0eea425438684eb13021e92005c5b7001a14dc02385c300ca115c9a792910e421c6c005835c80cb00045c14061800205ba01fc005003616dc0da80610faa16f401f806507262c3c35781b5160a06d411994da80cb) (q (ReplayFast.packedGroup 6 0x46bc22587330fea1fdc18c81af0356094c3e180bd00ed014e00280310036001c4ef83cd00c600342d78110806300140378401007a00c2025c01b000e027432c4041807a014a01fc0b9001d00f60358004806b1dc41f983f507c20f2416d802680630014006834b0015007600e803c805f0f140554029928e171a00ec6fb005e0074063802920ea14ec37a86fd0082424417180c9026e41ba017c01d027204ec37d86f501290076014801d00da42844458139018e41d401786b71ad200fc0998f62805f031c29d8029003a538c320806d2142222c09c907500be023c234803f1efe0ab47ce401d818e14ec0148031003a535c09e80df0022001200ec0c70a7600d4848801d00de01e476182a31da1007601a80c70a7600a400e8031005e098c682805a806b031c0149075008100be83a821d01be104ca088d97046204f42f485e70bda012c8fa890d0162351c06b8055005d00c683a8034803b031c01490750a7600740188035a40a42641418e51003219042348040805300a409c80750dea00d2014c6fd005101d603a81390276031203ac0290df21bcc827830b026e0172029c429083e030a01fc075007e3e4c0298f2480eb3ed4795805385e6002201ac2f100110076002801d002100be2ee846b02b5009607280cb014e02ec04c401d805e00c40398413282215c46cb80df006a179c0c7802527ba026c21692a3098e007402280530aaa051c37c80c70bba01d40ad409b831e00c401a941101360c6407140c987b2483a049c367082a046a03dc0232406024a010c7410c990046064800f0646001c008803101990046008841f00c60c8c003807b07fe0df400585350c6618640789017116e1df4929853b0d021cac010806f297204548be87770cb61c0c3618844804318cc80b937b033e0084066c315001100460318323000e004c4ba806f00064f0429a801101e207f432c40c9819201ae017803100d5032606480a900d50326031800b0192004c4ba93c100de004430280cd0012187c18e8d591a6e000c00340cd92ea4f3c03740c98192002c004842b057202a49e2813f00250326005806307fe01ec07886190c3e35646a1917d019a21049e6844b01921a040a5810301790336386815d07620d2425f8012819341948644069816a1e34034826c818f14f401740c59a120ae408540bb8816097c1e181690e2e1f9c1f740b98d9203c2059c3c500dd028600283b90019025602e906e80bf0f2c02f40938aba11ec05980a10171017e02f801b000e080401e8763000a0f3400184dd007a006c003808904ae082c1008763000a0f340018093011e02548a7920109024a2c320811704e2157423d82e30166028405c8937115902e67ed828b1f95017e105801b000e0224100803d0ec600141e680030126023c04a820700be02e48a7837b0c8209c486240b98036001c01e8763000a0f34001820109b901ce0648099062601ca01fc48d007d02ce254803e815b080409440ab8852201204ec0cd0139028624e803e813f031407e8959018d026e2b180c0812f075c086827b01dd01462d185a70721012e028804b01b62254474408b815a051a011c02309c200fa043cf7f1e4603fc7c0408581ba3412040c47f1e6a4c7c835407f8e461c740334079810a00fa038c015024e0302027c4df012d0106247803e806300c4226803d800a00de18f800e8063013c4d7810f085e01c4018803703a2072c499806f002a00f4053808702ca010441a80431e9d010683782b904ae15b43778307027a14f403f403d806201c4087883300de005401b8135085e407c3068041279a00f40794041883e01c4087803100de26bc0e581d1006e10bc4ac81f720de1bd42b6403180e226bc0cf803100820202038c031135e043c04581b9037e049402d4041800a0794217810f203e18344d7819f006201c401881e500820c7c06c407180e201e4040c0ab0182028409680a280f301e420f89590172027c0754079814e048c06540718102021c076812d01a5013e217810f203e179c2f88031135e04c40388037079220cc1cc893300de11c44f783f105720afc41a87df01660d1c29e8d090de6013c09d89d6809f00fc09e804f09620922038c131085e043c80f85e7006226bc1e7809b03ba37b46ca86930c6a01e403881450de614f401f8d2b0bba092204dc10f085e04c4226901f0c1a02ec07d8099168203dc04f809a8177043c0988d6b1cc6113407a91bb0a7a1f7c0cf814902020c7c06080cb01d202ec1a08275117611c480d86dd12ce0472098c10f085e4a7c94d808b135e04f40dc81bf045e016c1e681308233136c08c803e82b7092401f4157915e05a43f2817682231fdc1dc90c8813f0eec20f840112b2044200ac3c50786029a000c001013e005405541298252441a0a9c6a30e7e1b9c13e869c812f025c01f4151883e5062088c6bb14be4f3408880cf0e061ac4399886a829f4e6c8268778829310042058098826b101c05383ff010104c61c184fd0116043c4ea8145027a0fac1ee82bf0a7651c2085c05d060d02ce08580b2800300040094125845e04f2091cd4101d104862d28480812f04840918097024a3bc2057c0b3216602ba097c2fd050903ce05980810a6a02ba077c42b104d038e07980ef01c504ae22780a6824f0efc05541258246124c77c41238242025c25484911de5) (ReplayFast.packedGroup 6 0x100120c6400240018036001c00782eb007a004400086dd0006096c0a4800b01fa030405180f7083e499c03088c100c61fec0ee80710865002e001801b000e0074006842b0796002c3a780168017000437880110036001c00e800d00021b943738003001611f41e588ff016a096c215804f0112143401681bb1a3a0bf40498028801702d400e86af0bb606dc756811e8007006c003800d001e01bc00086dd002200140018401007a002c01f88ea800702a447d80028003006c003801d0002003421586ff10b61d343b287670d521a8c00989070a1a00540458066802b006c0038001003a003437f80230e9a1d9c11f827b0856004c483885b009a004401c85e9000a005411787da802b006c003800d0026000c05480368027003c03740118036001c00e8001001a1d0404b8015001a003c00886af0cb201ba008c6dd0036001c006800f007a004400980fd018201c420f9267080248b2009c6e70e8210ac4ec83cb0ba6253432c918d0eda0cd40db866f00cd00460068741001e00f404283c92392355407e400f8036001c00e81e50022004c006842b0e820f2405480830042025c8e481cf00324634007814304e6053200cc0110036001c00e8001001a1d0404b80158dfe385400a401380261abc00d8007002200343a08097211a1bc400ac6a30d520004006874100461d940cb913f0211004e00d8007003a0004006801103ca00f437f86dd0dca1b9c00a88fb00260064015800a8033006c003800d0e82025c01e80c30132499c45d901b24a242cc07280bf06ba238200ac03d00c6004c0b294d90f821f0c45b87f712e2499c0614011801a00541e480a9002200f40cc8149005d004600880150036001c054839b003a000401e80c30196026421489630f9e1f0c00c8063020e36bc6d580e5017e02dc4a386a08033006c003801d000200f4061842901520cb41e4821d0aa2104407280270cca166437f872b025d005600d80070002079401e8015004a030c06580a7085218640d3866100c623ec00c801e804b006c003803d083e100421980250fea23eca09809e804b006c003801d083e052421987f5202e00f400780f9008e066200cc01d1b0609ac8cd91f90032020408c401f8036001c47d80250086026400d800700023dac03480b880230044006800100461b9416d80128023000401186e50dce0d7436e870d03ca006c003801d007a0034008806311f6007c0b480e500562f7a011c01b000e00743ac86fe803f0cec00a840706761dd41a888af116a0f4c3f287fb0866010c1aa401182ca4512000c00d000a006c003801f04fa000401180310d7e00f49f288a90022251c15093ed033100c6215801d0552005a008c0110036001c35f800100464f9445488b7083e007c13d801d0226016c025926100b2514c215801b000e36943be92530dba1cac42d8907009a1434117818300ad008e0118401083e000435f93e5007a22a445a87fb08664fb41e280fc8047000421586bf004600c401980988063006c00380a911f600c2019c03d01860b0c20580330eee0cb475d4023807a030c000801f04fa251c15082870132092c05f40018ece0f241e583b10036001c35f8023006a23ec031800108dd00d60a48033083e4aca019c0c10132029c07287790e2e055a011c01b000e10ac376885b0eba1da400f8399072a09ec13e86bf003a008c2bf92350066012422f9083009d008e00d800702ba1d0c2378062803f1bb401a8751003e006c003830b021a10ac18483eb10b600d41e5801d075e0104116803b0ed21d740cb889b0cd6008c048807a807710ac3b081970075010600d80070616043418483eb007a45240ed815900821d84385803a80830fac00d8007003a00f43b4875d009e1c2c0568e5f1135007e00d800706160434215830907e60f741f5904f006a0f241e583b10d7e00f439f8153060a188c3ae801f0ae643c470587910256018c20f80ce803f006c003801d0d461da41e586bf003e0144218807a806b00d439f86e7047d00d62158041006a00ee35486eb123100d62158041007600d2020c73b074d00ee14d866d102500d62158309209e08fc1f583dd0e8e4cc43e4403180c603940a780a6805723bc00740298422017c107400f807a002c0078619080202cc9e6400f805200c400686dd043a006c00380091ab20c549f2800f0d7e037c02e82e30dfe050469d874d0c9a19a2014c031001a015401a842b083e100421987f5278a1fdc80d86190802006c00380ab079233f413e93cd0dba18e4014875d005500a6200801b000e02ac1e482c108564f3436e885b19fa09ec13e806f015e225c4f1802901a20294073402993c6054401d8029011900ae16083dd01c21e440158141065201140cd8155007100d600d8007001a18e4215821d076201c4208832d073600d41ea807d00fe269c99889cb0cca00cc37f89ad137d00c6008800d814201540028031001a100430c844b03660352018c0550036001c00e8005080200c4020805300be10cc3fa8145202e0192029c0550c32014c00d8007003a001420080310082112c219819f0fea405c02380f9028a20a409085d3010e1e4c2d84055807a002a029c03d001601cc00d80070062014c00e805b126e018c082805480b7037c3b1814680ab001430c821b0802010442090c9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37121 : (runProg 6 (evenMask 217) (s37121,get4 s37121 0) p37121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h24 h39 h46 h56 h62 h63 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have good : Claims4 f s37121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7818,(R u1 Z3 1)⟩,⟨Z599,(R (R (R Z4631 u39 39) u103 103) u112 112),Z599,Z599⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5438 u112 112),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2326 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3821,Z159,Z159⟩,⟨(R Z983 u84 84),(R Z4852 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5602 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6576,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,(R (R Z4091 u39 39) u103 103),Z314,Z314⟩,⟨Z1191,(R Z4997 u112 112),Z1191,Z1191⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨Z2893,Z6894,Z2893,Z2893⟩⟩,⟨⟨Z495,Z4396,Z495,Z495⟩,⟨Z1364,Z5159,Z1364,Z1364⟩,⟨Z2187,(R (R Z6173 u16 16) u80 80),Z2187,Z2187⟩,⟨Z3317,(R (R Z7436 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4744,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5467,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6412,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3857,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4911,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1831,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1831,Z1831⟩,⟨(R (R Z2649 u56 56) u60 60),Z6632,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z353,Z4195,Z353,Z353⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R (R Z5031 u39 39) u103 103) u112 112),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨(R u124 Z2986 124),(R (R Z7069 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z513,(R Z4452 u112 112),Z513,Z513⟩,⟨Z1403,(R Z5217 u112 112),Z1403,Z1403⟩,⟨Z2229,Z6222,Z2229,Z2229⟩,⟨Z3353,(R (R Z7461 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z767,(R Z4773 u96 96),Z767,Z767⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6494,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3886,Z262,Z262⟩,⟨(R u93 Z1083 93),(R Z4932 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z5710 u96 96),Z1853,Z1853⟩,⟨(R u62 Z2742 62),(R (R Z6749 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4229,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1316,(R (R Z5094 u39 39) u103 103),Z1316,Z1316⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨(R u124 Z3035 124),(R (R Z7188 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z544,(R Z4525 u96 96),Z544,Z544⟩,⟨Z1425,Z5252,Z1425,Z1425⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨Z3451,Z7494,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z903,(R (R Z4818 u39 39) u103 103),Z903,Z903⟩,⟨Z1755,(R (R Z5551 u39 39) u103 103),Z1755,Z1755⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z288,(R (R Z4019 u39 39) u103 103),Z288,Z288⟩,⟨(R Z1143 u88 88),(R (R Z4971 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1870,(R (R Z5762 u39 39) u103 103),Z1870,Z1870⟩,⟨(R u63 Z2805 63),Z6829,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z465,Z4335,Z465,Z465⟩,⟨Z1344,Z5129,Z1344,Z1344⟩,⟨Z2152,Z6128,Z2152,Z2152⟩,⟨(R u124 Z3093 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z563,(R (R Z4591 u39 39) u103 103),Z563,Z563⟩,⟨(R u93 Z1488 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3555,Z7612,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z606,(R Z4656 u112 112),Z606,Z606⟩,⟨(R u29 Z1508 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2364 109),Z6360,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z172,Z3825,Z172,Z172⟩,⟨Z988,Z4862,Z988,Z988⟩,⟨Z1819,Z5610,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6586,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,Z4121,Z329,Z329⟩,⟨(R Z1196 u88 88),(R Z5005 u96 96),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1948 u46 46),Z5976,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2933 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4432,Z499,Z499⟩,⟨Z1380,Z5172,Z1380,Z1380⟩,⟨Z2193,Z6182,Z2193,Z2193⟩,⟨Z3321,(R (R Z7444 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4754,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5481 u39 39) u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6420,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1005 20),Z4915,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1835,Z5663,Z1835,Z1835⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6654,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u24 Z359 24),Z4203,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1261 29),Z5059,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z6030,Z2030,Z2030⟩,⟨(R Z2997 u126 126),(R (R Z7075 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z522,(R (R Z4484 u39 39) u103 103),Z522,Z522⟩,⟨Z1409,(R (R Z5227 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨Z3382,(R (R Z7468 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z774 u80 80),Z4799,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1729,Z5526,Z1729,Z1729⟩,⟨(R u113 Z2511 113),Z6502,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3983,Z267,Z267⟩,⟨Z1102,(R Z4955 u96 96),Z1102,Z1102⟩,⟨Z1857,(R Z5719 u96 96),Z1857,Z1857⟩,⟨(R u62 Z2754 62),(R (R Z6783 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1323,Z5105,Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6082,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3080 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z548,(R (R Z4535 u96 96) u112 112),Z548,Z548⟩,⟨(R u124 Z1443 124),(R Z5261 u96 96),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2270,Z6286,Z2270,Z2270⟩,⟨Z3456,Z7524,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z929,Z4828,Z929,Z929⟩,⟨Z1761,(R (R Z5559 u39 39) u103 103),Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6544,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z4027,Z292,Z292⟩,⟨(R Z1147 u88 88),Z4979,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1894 u39 39),(R (R Z5790 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6840,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4340 u39 39) u103 103),Z475,Z475⟩,⟨Z1349,(R Z5133 u112 112),Z1349,Z1349⟩,⟨(R Z2159 u46 46),Z6136,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7405 u16 16) u80 80),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z568,Z4596,Z568,Z568⟩,⟨(R u93 Z1492 93),(R Z5420 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3575,Z7706,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z614 u80 80),Z4736,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),(R Z5455 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6378,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z180,Z3845,Z180,Z180⟩,⟨(R u20 Z993 20),(R (R Z4877 u39 39) u103 103),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1823,Z5619,Z1823,Z1823⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z4144,Z340,Z340⟩,⟨Z1200,(R (R Z5013 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1956,Z5988,Z1956,Z1956⟩,⟨(R u62 Z2953 62),Z6952,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z503,(R (R Z4439 u39 39) u103 103),Z503,Z503⟩,⟨Z1384,Z5209,Z1384,Z1384⟩,⟨Z2205,Z6198,Z2205,Z2205⟩,⟨Z3326,(R (R Z7448 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z718 u80 80),Z4758,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5489 u112 112),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u49 Z2496 49),Z6428,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3877,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1009 20),Z4924,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1840,Z5674,Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z6662,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z369 24),Z4215,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1287 93),(R (R Z5065 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6042 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u63 Z3016 63),Z7082,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z530,(R Z4496 u112 112),Z530,Z530⟩,⟨Z1413,Z5237,Z1413,Z1413⟩,⟨Z2239,Z6252,Z2239,Z2239⟩,⟨Z3413,(R (R Z7472 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4804,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2516 113),Z6510,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z277,Z3993,Z277,Z277⟩,⟨(R u24 Z1111 24),Z4959,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1862,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z1862,Z1862⟩,⟨Z2770,(R (R Z6787 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z4320,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5109,Z1330,Z1330⟩,⟨(R u109 Z2128 109),Z6102,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7293 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z555,(R (R Z4557 u39 39) u103 103),Z555,Z555⟩,⟨(R u29 Z1471 29),(R (R Z5269 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2277,(R (R Z6296 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3463,Z7546,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z933 u84 84),(R Z4838 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1786 u39 39),(R Z5567 u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z296,Z4055,Z296,Z296⟩,⟨(R u24 Z1155 24),Z4985,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1920 u103 103),(R Z5802 u112 112),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6849,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z482,(R Z4351 u112 112),Z482,Z482⟩,⟨Z1354,(R Z5141 u96 96),Z1354,Z1354⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7412 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z580,(R Z4603 u112 112),Z580,Z580⟩,⟨(R u93 Z1496 93),(R Z5426 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3596,Z7735,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4740 u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6394,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z189,Z3852,Z189,Z189⟩,⟨(R u20 Z997 20),Z4907,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1827,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6608,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4160 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5022,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1967,Z6004,Z1967,Z1967⟩,⟨(R Z2970 u60 60),Z7017,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,Z4445,Z507,Z507⟩,⟨Z1394,Z5213,Z1394,Z1394⟩,⟨Z2212,Z6208,Z2212,Z2212⟩,⟨Z3337,(R (R Z7453 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z4769,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5512,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2500 49),Z6436,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z249,Z3881,Z249,Z249⟩,⟨(R u93 Z1070 93),Z4928,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1848,Z1848⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,(R (R Z4223 u39 39) u103 103),Z386,Z386⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨Z2069,Z6058,Z2069,Z2069⟩,⟨(R u124 Z3028 124),Z7089,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z539,(R Z4520 u96 96),Z539,Z539⟩,⟨(R u20 Z1418 20),(R Z5247 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,Z6260,Z2243,Z2243⟩,⟨Z3425,(R (R Z7481 u16 16) u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨(R u113 (R u65 Z875 65) 113),Z4814,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,Z5542,Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6520,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,⟨Z1138,Z4967,Z1138,Z1138⟩,⟨Z1866,(R (R Z5753 u39 39) u103 103),Z1866,Z1866⟩,⟨Z2779,Z6799,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R Z4328 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1336,Z5121,Z1336,Z1336⟩,⟨Z2144,Z6114,Z2144,Z2144⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7301 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z559,Z4568,Z559,Z559⟩,⟨(R u93 Z1484 93),Z5278,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2284 124),(R (R Z6308 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3506,Z7590,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z962,Z4842,Z962,Z962⟩,⟨Z1800,(R Z5593 u112 112),Z1800,Z1800⟩,⟨(R u49 Z2576 49),Z6564,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z300,(R Z4079 u96 96),Z300,Z300⟩,⟨Z1167,Z4993,Z1167,Z1167⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨(R u120 Z2878 120),Z6863,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z488,(R (R Z4389 u39 39) u103 103),Z488,Z488⟩,⟨Z1358,(R (R Z5149 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2183,Z6156,Z2183,Z2183⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7419 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4624 u39 39) u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1500,Z5434,Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3618,Z7769,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z600,(R (R (R Z4632 u39 39) u103 103) u112 112),Z600,Z600⟩,⟨(R u29 Z1505 29),(R Z5443 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3822,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z984 u84 84),Z4859,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1815,(R (R Z5603 u96 96) u112 112),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6578,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,(R (R Z4092 u39 39) u103 103),Z317,Z317⟩,⟨Z1192,(R Z5002 u96 96),Z1192,Z1192⟩,⟨Z1940,(R (R Z5970 u16 16) u80 80),Z1940,Z1940⟩,⟨(R u49 Z2895 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z496,(R Z4403 u112 112),Z496,Z496⟩,⟨Z1368,(R (R Z5165 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2188,(R (R Z6174 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3318,(R (R Z7437 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4745,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5473 u39 39) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6414,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4912,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1832,(R Z5656 u96 96),Z1832,Z1832⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6636,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨(R u24 Z1215 24),Z5036,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1974,Z6016,Z1974,Z1974⟩,⟨(R u124 Z2987 124),(R (R Z7071 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z517,(R Z4469 u96 96),Z517,Z517⟩,⟨Z1406,Z5223,Z1406,Z1406⟩,⟨Z2230,Z6224,Z2230,Z2230⟩,⟨Z3372,(R (R Z7462 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z771 u80 80),Z4774,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5523,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6496,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3975,Z263,Z263⟩,⟨Z1095,Z4952,Z1095,Z1095⟩,⟨Z1854,(R Z5711 u96 96),Z1854,Z1854⟩,⟨(R u62 Z2743 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4231,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1317,Z5095,Z1317,Z1317⟩,⟨(R u45 Z2084 45),Z6070,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3041,(R (R Z7191 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z545,(R Z4527 u96 96),Z545,Z545⟩,⟨(R u20 Z1427 20),(R Z5258 u96 96),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2255,Z6278,Z2255,Z2255⟩,⟨Z3452,Z7495,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z908,Z4819,Z908,Z908⟩,⟨Z1756,Z5552,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,(R (R Z4020 u39 39) u103 103),Z289,Z289⟩,⟨(R Z1144 u88 88),Z4972,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,(R (R (R Z5763 u39 39) u103 103) u112 112),Z1871,Z1871⟩,⟨(R (R Z2810 u39 39) u56 56),Z6830,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z466,Z4336,Z466,Z466⟩,⟨Z1345,(R (R Z5130 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨(R u124 Z3094 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z564,(R (R Z4592 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1489 93),(R (R (R Z5287 u39 39) u103 103) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3559,Z7613,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z611,(R Z4676 u112 112),Z611,Z611⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5447,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2381 u112 112) u126 126),Z6362,(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩⟩,⟨⟨Z174,Z3830,Z174,Z174⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z4868 u39 39) u103 103),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1820,Z5611,Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6588,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z4124,Z331,Z331⟩,⟨(R Z1197 u88 88),(R Z5006 u96 96),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1949 u46 46),Z5978,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2942,(R (R Z6940 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z500,Z4435,Z500,Z500⟩,⟨Z1381,(R Z5173 u112 112),Z1381,Z1381⟩,⟨Z2197,Z6184,Z2197,Z2197⟩,⟨Z3323,(R (R Z7445 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4755,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1590 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4916 u112 112),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1836,(R (R Z5664 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u120 Z2666 120),Z6656,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u24 Z363 24),Z4208,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1278,(R Z5062 u96 96),Z1278,Z1278⟩,⟨Z2041,Z6032,Z2041,Z2041⟩,⟨Z2999,(R (R Z7076 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z524,Z4487,Z524,Z524⟩,⟨Z1410,Z5228,Z1410,Z1410⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨Z3384,(R (R Z7469 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,Z4800,Z776,Z776⟩,⟨Z1730,(R Z5527 u112 112),Z1730,Z1730⟩,⟨(R u113 Z2512 113),Z6504,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z270,Z3984,Z270,Z270⟩,⟨Z1105,Z4956,Z1105,Z1105⟩,⟨Z1858,(R (R Z5720 u96 96) u112 112),Z1858,Z1858⟩,⟨(R Z2757 u56 56),(R (R Z6784 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4316,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5106,Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6090,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3081 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z550,(R (R Z4536 u96 96) u112 112),Z550,Z550⟩,⟨(R u124 Z1449 124),(R Z5262 u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2271 124),Z6288,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3458,Z7525,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u84 84),Z4829,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,(R (R Z5560 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z4028,Z293,Z293⟩,⟨Z1148,(R Z4980 u96 96),Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2867 120),Z6841,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z476,Z4341,Z476,Z476⟩,⟨Z1350,(R Z5138 u96 96),Z1350,Z1350⟩,⟨Z2170,Z6140,Z2170,Z2170⟩,⟨(R u124 Z3098 124),(R (R Z7406 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z569,Z4597,Z569,Z569⟩,⟨(R u93 Z1493 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3589,Z7712,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z615,Z4737,Z615,Z615⟩,⟨(R u93 Z1534 93),(R (R (R Z5456 u39 39) u96 96) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2386 45),Z6382,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R (R Z4878 u39 39) u103 103) u112 112),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1824,(R Z5620 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6602,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R Z4148 u96 96),Z343,Z343⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5014,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,⟨(R u62 Z2963 62),Z6964,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z504,(R (R Z4440 u39 39) u103 103),Z504,Z504⟩,⟨Z1385,Z5210,Z1385,Z1385⟩,⟨Z2209,Z6200,Z2209,Z2209⟩,⟨Z3327,(R (R Z7449 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z719 u80 80),Z4759,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5494 u112 112),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2497 49),Z6430,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),Z4925,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R Z5675 u112 112),Z1845,Z1845⟩,⟨(R u49 Z2687 49),Z6664,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u24 Z372 24),Z4216,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1292 93),(R Z5068 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2055 u39 39) u56 56),Z6046,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u63 Z3017 63),Z7084,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z531,(R Z4515 u96 96),Z531,Z531⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨Z2240,Z6254,Z2240,Z2240⟩,⟨Z3417,(R (R Z7474 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4805 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R Z5535 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z6512,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z281,Z3996,Z281,Z281⟩,⟨Z1120,Z4960,Z1120,Z1120⟩,⟨Z1863,(R Z5732 u96 96),Z1863,Z1863⟩,⟨(R u120 Z2772 120),(R (R Z6790 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4324,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1332,(R Z5116 u96 96),Z1332,Z1332⟩,⟨Z2136,Z6106,Z2136,Z2136⟩,⟨(R u124 Z3086 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z556,(R (R Z4558 u39 39) u103 103),Z556,Z556⟩,⟨(R u29 Z1473 29),Z5270,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2278 124),(R (R Z6298 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3465,Z7547,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z934,Z4839,Z934,Z934⟩,⟨(R Z1788 u39 39),(R Z5587 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z297,Z4064,Z297,Z297⟩,⟨(R u24 Z1158 24),(R Z4986 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1924,(R (R Z5817 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u120 Z2872 120),Z6850,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z483,Z4373,Z483,Z483⟩,⟨Z1355,(R Z5142 u96 96),Z1355,Z1355⟩,⟨Z2179,Z6148,Z2179,Z2179⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z7413 u16 16) u80 80),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,(R Z4604 u112 112),Z581,Z581⟩,⟨(R u93 Z1497 93),Z5431,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3613,Z7741,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4741,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z5464,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6406,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3853,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z998 20),Z4908,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1828,Z5632,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z6610,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4164,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5023,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u124 Z2975 124),Z7039,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨Z1395,(R (R Z5214 u39 39) u103 103),Z1395,Z1395⟩,⟨Z2217,Z6210,Z2217,Z2217⟩,⟨Z3339,(R (R Z7454 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z4770,Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5513 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z6440,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z255,Z3882,Z255,Z255⟩,⟨(R u93 Z1076 93),(R (R Z4929 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1849,Z5687,Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z6724,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z392,(R (R Z4224 u39 39) u103 103),Z392,Z392⟩,⟨Z1307,(R Z5091 u96 96),Z1307,Z1307⟩,⟨(R u120 Z2072 120),Z6060,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3029 124),Z7092,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,(R (R (R Z4521 u39 39) u96 96) u103 103),Z541,Z541⟩,⟨Z1419,Z5249,Z1419,Z1419⟩,⟨Z2246,Z6266,Z2246,Z2246⟩,⟨Z3427,(R (R Z7484 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1751,(R (R Z5543 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z6524,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z285,Z4015,Z285,Z285⟩,⟨Z1139,(R Z4968 u96 96),Z1139,Z1139⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨(R Z2785 u126 126),Z6808,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z455,Z4331,Z455,Z455⟩,⟨Z1341,(R Z5122 u112 112),Z1341,Z1341⟩,⟨Z2146,Z6118,Z2146,Z2146⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7305 u16 16) u80 80),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z560,(R Z4572 u112 112),Z560,Z560⟩,⟨(R u93 Z1485 93),Z5279,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2288 124),(R (R Z6309 u16 16) u80 80),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3519,Z7591,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z979,(R Z4849 u96 96),Z979,Z979⟩,⟨Z1811,(R Z5599 u96 96),Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6570,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z302,Z4083,Z302,Z302⟩,⟨Z1186,(R (R Z4994 u39 39) u103 103),Z1186,Z1186⟩,⟨Z1931,Z5956,Z1931,Z1931⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6866,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z489,(R (R Z4390 u39 39) u103 103),Z489,Z489⟩,⟨Z1359,Z5150,Z1359,Z1359⟩,⟨Z2184,Z6162,Z2184,Z2184⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7421 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4627 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3619,Z7770,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z601,Z4652,Z601,Z601⟩,⟨(R u29 Z1506 29),Z5444,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),Z6350,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3823,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z985 u84 84),(R (R Z4860 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),Z5608,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6580,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4095,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,(R Z5003 u96 96),Z1193,Z1193⟩,⟨Z1943,(R (R Z5972 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4424,Z497,Z497⟩,⟨Z1370,(R (R Z5166 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨Z3319,(R (R Z7438 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z671,Z4751,Z671,Z671⟩,⟨(R u29 Z1567 29),Z5474,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6416,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1003 20),(R (R Z4913 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1833,(R Z5657 u96 96),Z1833,Z1833⟩,⟨(R u120 Z2660 120),Z6644,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u24 Z356 24),Z4197,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z5042 u112 112),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R u124 Z2988 124),(R (R Z7072 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z518,Z4475,Z518,Z518⟩,⟨Z1407,(R Z5224 u96 96),Z1407,Z1407⟩,⟨Z2232,(R (R Z6234 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3373,(R (R Z7463 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z772 u80 80),(R (R Z4776 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1712,(R (R Z5524 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6498,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z264,Z3976,Z264,Z264⟩,⟨(R u24 Z1098 24),Z4953,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1855,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1855,Z1855⟩,⟨(R u62 Z2751 62),(R (R Z6780 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4232,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1321,Z5103,Z1321,Z1321⟩,⟨Z2107,Z6078,Z2107,Z2107⟩,⟨(R Z3051 u127 127),(R (R Z7192 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z546,(R Z4528 u96 96),Z546,Z546⟩,⟨(R u20 Z1430 20),(R Z5259 u96 96),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2260,Z6282,Z2260,Z2260⟩,⟨Z3454,Z7516,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z926,Z4826,Z926,Z926⟩,⟨Z1759,Z5553,Z1759,Z1759⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z4023,Z290,Z290⟩,⟨(R Z1145 u88 88),Z4973,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1879 45),Z5768,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u120 Z2817 120),Z6832,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z471,(R (R Z4338 u39 39) u103 103),Z471,Z471⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨(R Z2157 u46 46),Z6132,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7403 u16 16) u80 80),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z565,Z4593,Z565,Z565⟩,⟨(R u93 Z1490 93),Z5292,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6316 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3566,Z7690,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),Z4733,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5448,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2382,Z6366,Z2382,Z2382⟩⟩,⟨⟨Z176,Z3842,Z176,Z176⟩,⟨(R u20 Z991 20),Z4869,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1821,(R (R Z5617 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z6592,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,⟨(R Z1198 u88 88),(R (R Z5007 u96 96) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1950 u46 46),Z5980,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2946,(R (R Z6941 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z501,Z4436,Z501,Z501⟩,⟨Z1382,(R Z5178 u112 112),Z1382,Z1382⟩,⟨Z2198,Z6192,Z2198,Z2198⟩,⟨Z3324,(R (R Z7446 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z714,Z4756,Z714,Z714⟩,⟨(R u93 Z1591 93),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z6424,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4922,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1837,(R (R Z5672 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u124 Z2668 124),Z6658,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4211 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1281 93),Z5063,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2045,Z6034,Z2045,Z2045⟩,⟨(R u63 Z3011 63),(R (R Z7078 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z525,Z4488,Z525,Z525⟩,⟨Z1411,Z5229,Z1411,Z1411⟩,⟨Z2237,Z6244,Z2237,Z2237⟩,⟨Z3385,(R (R Z7470 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4801,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1733,(R Z5532 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2513 113),Z6506,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z275,Z3991,Z275,Z275⟩,⟨(R u24 Z1107 24),Z4957,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1859,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1859,Z1859⟩,⟨(R u120 Z2763 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4318,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1328,(R (R Z5107 u39 39) u103 103),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6092,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7200 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z551,Z4553,Z551,Z551⟩,⟨(R u124 Z1455 124),(R (R Z5263 u96 96) u112 112),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,(R (R Z6293 u16 16) u80 80),Z2272,Z2272⟩,⟨Z3460,Z7532,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u84 84),(R (R Z4830 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1763,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1763,Z1763⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z294,(R Z4032 u112 112),Z294,Z294⟩,⟨(R u24 Z1152 24),Z4982,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 Z1906 109),Z5796,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6842,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z477,Z4343,Z477,Z477⟩,⟨Z1351,(R Z5139 u96 96),Z1351,Z1351⟩,⟨Z2171,Z6142,Z2171,Z2171⟩,⟨(R u124 Z3102 124),(R (R Z7408 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z574,Z4600,Z574,Z574⟩,⟨(R u93 Z1494 93),Z5424,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3591,Z7733,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3656,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z616 u80 80),Z4738,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5457 u96 96),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6386,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z185,Z3848,Z185,Z185⟩,⟨(R u24 (R u20 Z995 20) 24),Z4904,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1825,(R (R Z5625 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z6604,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,Z4152,Z347,Z347⟩,⟨(R u24 Z1203 24),Z5015,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1963,Z5992,Z1963,Z1963⟩,⟨(R u62 Z2964 62),Z6982,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z505,Z4443,Z505,Z505⟩,⟨Z1388,(R Z5211 u96 96),Z1388,Z1388⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,⟨Z3331,(R (R Z7450 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R Z720 u80 80),(R (R Z4760 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),Z6432,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z244,Z3879,Z244,Z244⟩,⟨(R u29 Z1057 29),(R Z4926 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R (R Z5680 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u49 Z2693 49),Z6666,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z380,Z4219,Z380,Z380⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u56 56),Z6050,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u63 Z3018 63),Z7085,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z533,(R Z4516 u96 96),Z533,Z533⟩,⟨(R u20 Z1415 20),(R (R Z5239 u39 39) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3422,(R (R Z7475 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4806,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R Z5536 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3999,Z282,Z282⟩,⟨Z1127,(R Z4961 u112 112),Z1127,Z1127⟩,⟨Z1864,(R (R Z5733 u96 96) u112 112),Z1864,Z1864⟩,⟨(R u120 Z2773 120),(R (R Z6791 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4325 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1333,(R (R Z5119 u39 39) u103 103),Z1333,Z1333⟩,⟨Z2139,Z6108,Z2139,Z2139⟩,⟨(R u124 Z3087 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z557,(R (R Z4560 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1475 29),Z5271,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2282 124),(R (R Z6300 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4840,Z936,Z936⟩,⟨Z1789,Z5589,Z1789,Z1789⟩,⟨Z2574,Z6556,Z2574,Z2574⟩⟩,⟨⟨Z298,Z4073,Z298,Z298⟩,⟨Z1161,(R Z4991 u96 96),Z1161,Z1161⟩,⟨Z1925,(R (R (R Z5818 u39 39) u103 103) u112 112),Z1925,Z1925⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6856,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z485,Z4382,Z485,Z485⟩,⟨Z1356,(R (R Z5143 u96 96) u112 112),Z1356,Z1356⟩,⟨Z2180,Z6152,Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7416 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4621 u39 39) u103 103),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5432 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3614,Z7742,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4742,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),Z6408,(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩⟩,⟨⟨(R Z191 u84 84),Z3854,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z999 20),Z4909,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1829,(R Z5653 u96 96),Z1829,Z1829⟩,⟨Z2626,Z6620,Z2626,Z2626⟩⟩,⟨⟨(R Z351 u103 103),Z4168,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u24 Z1209 24),(R (R Z5029 u39 39) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1971,Z6008,Z1971,Z1971⟩,⟨(R u124 Z2976 124),Z7054,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,(R Z4449 u112 112),Z510,Z510⟩,⟨Z1396,Z5215,Z1396,Z1396⟩,⟨Z2220,Z6212,Z2220,Z2220⟩,⟨Z3351,(R (R Z7455 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5516 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2504 49),Z6442,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨Z256,Z3883,Z256,Z256⟩,⟨(R u93 Z1077 93),Z4930,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R Z5708 u96 96),Z1850,Z1850⟩,⟨Z2731,(R (R Z6733 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4225,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1310,Z5092,Z1310,Z1310⟩,⟨(R u120 Z2075 120),Z6062,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3033 124),Z7145,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z542,(R (R (R Z4523 u39 39) u96 96) u103 103),Z542,Z542⟩,⟨(R u20 Z1421 20),(R (R Z5250 u39 39) u103 103),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2247,Z6268,Z2247,Z2247⟩,⟨Z3430,(R (R Z7486 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,Z4816,Z883,Z883⟩,⟨Z1752,Z5544,Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,⟨Z1140,Z4969,Z1140,Z1140⟩,⟨Z1868,Z5755,Z1868,Z1868⟩,⟨Z2787,Z6811,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4333,Z459,Z459⟩,⟨Z1342,(R Z5127 u96 96),Z1342,Z1342⟩,⟨Z2150,Z6120,Z2150,Z2150⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7398 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z561,(R (R Z4589 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1486 93),(R Z5280 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2290 u112 112),(R (R Z6310 u16 16) u80 80),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨Z980,(R Z4850 u96 96),Z980,Z980⟩,⟨(R Z1812 u103 103),(R (R (R Z5600 u39 39) u96 96) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6572,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z305,Z4084,Z305,Z305⟩,⟨Z1187,Z4995,Z1187,Z1187⟩,⟨Z1934,Z5960,Z1934,Z1934⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z6886 u16 16) u80 80),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z491,(R (R Z4392 u39 39) u103 103),Z491,Z491⟩,⟨Z1360,Z5151,Z1360,Z1360⟩,⟨Z2185,Z6164,Z2185,Z2185⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4628 u39 39) u103 103),Z593,Z593⟩,⟨(R u29 Z1502 29),Z5436,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3620,Z7776,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3639,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z605,(R Z4655 u112 112),Z605,Z605⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5445,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),Z6358,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z163,Z3824,Z163,Z163⟩,⟨(R Z986 u84 84),Z4861,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R (R Z5609 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6584,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,(R Z4104 u112 112),Z328,Z328⟩,⟨(R Z1195 u88 88),(R (R (R Z5004 u39 39) u96 96) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1945 u46 46),Z5974,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2928 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,Z4431,Z498,Z498⟩,⟨Z1376,(R (R (R Z5167 u39 39) u103 103) u112 112),Z1376,Z1376⟩,⟨Z2192,Z6180,Z2192,Z2192⟩,⟨Z3320,(R (R Z7442 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z692 u16 16),Z4753,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5475,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6418,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z1004 20),Z4914,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1834,(R (R Z5658 u96 96) u112 112),Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z6648,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z357,Z4201,Z357,Z357⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1976,Z6024,Z1976,Z1976⟩,⟨Z2992,(R (R Z7074 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z519,Z4476,Z519,Z519⟩,⟨Z1408,Z5225,Z1408,Z1408⟩,⟨Z2233,(R (R Z6236 u16 16) u80 80),Z2233,Z2233⟩,⟨Z3375,(R (R Z7466 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z773 u80 80),Z4777,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1723,Z5525,Z1723,Z1723⟩,⟨(R u113 Z2509 113),Z6500,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z265,Z3980,Z265,Z265⟩,⟨(R u24 Z1099 24),Z4954,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1856,(R Z5718 u96 96),Z1856,Z1856⟩,⟨(R u62 Z2752 62),(R (R Z6782 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4235 u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1322,(R Z5104 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6080,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7195 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z547,(R Z4531 u96 96),Z547,Z547⟩,⟨Z1442,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1442,Z1442⟩,⟨(R Z2266 u60 60),Z6284,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3455,Z7522,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z927,(R Z4827 u96 96),Z927,Z927⟩,⟨Z1760,(R Z5554 u112 112),Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6542,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,⟨Z1146,(R Z4974 u112 112),Z1146,Z1146⟩,⟨(R u45 Z1880 45),(R (R Z5789 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u120 Z2820 120),Z6839,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z472,(R (R Z4339 u39 39) u103 103),Z472,Z472⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨(R Z2158 u46 46),Z6134,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7404 u16 16) u80 80),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z567,Z4595,Z567,Z567⟩,⟨(R u93 Z1491 93),Z5419,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3570,Z7705,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z613 u80 80),Z4734,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5449 u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6368,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z178,Z3843,Z178,Z178⟩,⟨(R u20 Z992 20),(R (R Z4876 u39 39) u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z5618,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z6594,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,⟨(R Z1199 u88 88),Z5012,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,Z5986,Z1954,Z1954⟩,⟨(R u62 Z2952 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z502,(R (R Z4437 u39 39) u103 103),Z502,Z502⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨Z2199,Z6196,Z2199,Z2199⟩,⟨Z3325,(R (R Z7447 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z715,(R Z4757 u96 96),Z715,Z715⟩,⟨(R u93 Z1593 93),Z5488,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),Z6426,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4923,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1838,Z5673,Z1838,Z1838⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6660,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z366,Z4213,Z366,Z366⟩,⟨(R u93 Z1286 93),Z5064,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z6036,Z2048,Z2048⟩,⟨(R u63 Z3012 63),(R (R Z7080 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z529,Z4492,Z529,Z529⟩,⟨Z1412,(R Z5236 u96 96),Z1412,Z1412⟩,⟨Z2238,Z6250,Z2238,Z2238⟩,⟨Z3390,(R (R Z7471 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R Z5533 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6508,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z276,Z3992,Z276,Z276⟩,⟨(R u24 Z1108 24),(R (R Z4958 u39 39) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1860,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1860,Z1860⟩,⟨(R u120 Z2764 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4319,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1329,Z5108,Z1329,Z1329⟩,⟨(R u109 Z2122 109),Z6096,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7204,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨(R (R Z1460 u84 84) u96 96),Z5268,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R u124 Z2276 124),(R (R Z6294 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3462,Z7533,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z932 u84 84),Z4831,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,Z5566,Z1765,Z1765⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z295,Z4052,Z295,Z295⟩,⟨(R u24 Z1154 24),(R (R Z4983 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),(R Z5797 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2869 120),Z6848,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z478,(R Z4349 u112 112),Z478,Z478⟩,⟨Z1353,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1353,Z1353⟩,⟨Z2176,Z6144,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z575,(R Z4602 u112 112),Z575,Z575⟩,⟨(R u93 Z1495 93),Z5425,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3595,Z7734,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z617 u80 80),Z4739,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,(R Z5458 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2395 45),Z6392,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z188 u84 84),Z3850,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4906,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1826,(R (R Z5626 u39 39) u103 103),Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6606,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4159 u39 39) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u24 Z1204 24),(R (R Z5021 u39 39) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1965,Z5996,Z1965,Z1965⟩,⟨(R u62 Z2965 62),Z7016,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z506,Z4444,Z506,Z506⟩,⟨Z1391,Z5212,Z1391,Z1391⟩,⟨Z2211,Z6206,Z2211,Z2211⟩,⟨Z3333,(R (R Z7451 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z721 u80 80),Z4761,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z6434,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨Z1065,Z4927,Z1065,Z1065⟩,⟨Z1847,(R (R Z5681 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z383,Z4220,Z383,Z383⟩,⟨(R u93 Z1299 93),Z5089,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2068 120),Z6052,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3023 u60 60),Z7086,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z536,(R Z4519 u96 96),Z536,Z536⟩,⟨Z1416,(R Z5242 u112 112),Z1416,Z1416⟩,⟨Z2242,Z6258,Z2242,Z2242⟩,⟨Z3424,(R (R Z7477 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R u113 (R u65 Z872 65) 113),Z4813,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,(R (R Z5537 u96 96) u112 112),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z4004,Z283,Z283⟩,⟨Z1128,Z4966,Z1128,Z1128⟩,⟨Z1865,(R (R Z5738 u96 96) u112 112),Z1865,Z1865⟩,⟨(R u120 Z2776 120),Z6795,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4327 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1335,Z5120,Z1335,Z1335⟩,⟨Z2140,(R (R Z6110 u16 16) u80 80),Z2140,Z2140⟩,⟨(R u124 Z3088 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z558,Z4564,Z558,Z558⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5277 u39 39) u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2283,(R (R Z6306 u16 16) u80 80),Z2283,Z2283⟩,⟨Z3495,Z7582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z954,(R (R Z4841 u39 39) u103 103),Z954,Z954⟩,⟨Z1799,(R (R Z5590 u39 39) u103 103),Z1799,Z1799⟩,⟨Z2575,Z6560,Z2575,Z2575⟩⟩,⟨⟨Z299,(R Z4077 u96 96),Z299,Z299⟩,⟨Z1164,Z4992,Z1164,Z1164⟩,⟨Z1927,(R (R (R Z5823 u39 39) u103 103) u112 112),Z1927,Z1927⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6857,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z486,Z4386,Z486,Z486⟩,⟨Z1357,Z5148,Z1357,Z1357⟩,⟨Z2182,Z6154,Z2182,Z2182⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7417 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4623 u39 39) u103 103),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1499 93),Z5433,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3615,Z7748,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4743 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5466,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2440,Z6410,Z2440,Z2440⟩⟩,⟨⟨(R Z192 u84 84),Z3855,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4910 u96 96),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1830,(R Z5654 u96 96),Z1830,Z1830⟩,⟨Z2628,Z6630,Z2628,Z2628⟩⟩,⟨⟨(R Z352 u103 103),(R Z4172 u112 112),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5030 u39 39) u103 103),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1972,Z6010,Z1972,Z1972⟩,⟨Z2982,(R (R Z7068 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z512,(R Z4451 u112 112),Z512,Z512⟩,⟨Z1400,Z5216,Z1400,Z1400⟩,⟨Z2223,Z6216,Z2223,Z2223⟩,⟨Z3352,(R (R Z7459 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3726,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z748 u16 16),Z4772,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5521 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6444,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3885,Z261,Z261⟩,⟨(R u93 Z1082 93),Z4931,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1851,Z1851⟩,⟨Z2734,Z6741,Z2734,Z2734⟩⟩,⟨⟨(R Z401 u80 80),Z4227,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1311,Z5093,Z1311,Z1311⟩,⟨(R (R Z2078 u103 103) u112 112),Z6064,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u124 Z3034 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z543,(R (R (R Z4524 u39 39) u96 96) u103 103),Z543,Z543⟩,⟨(R u20 Z1424 20),Z5251,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨Z3434,Z7490,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z894 20),Z4817,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1753,Z5545,Z1753,Z1753⟩,⟨(R u49 Z2530 49),Z6534,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z287,(R (R Z4017 u39 39) u103 103),Z287,Z287⟩,⟨(R Z1142 u88 88),Z4970,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1869,(R (R Z5761 u39 39) u103 103),Z1869,Z1869⟩,⟨(R u63 Z2802 63),Z6812,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z460,Z4334,Z460,Z460⟩,⟨Z1343,Z5128,Z1343,Z1343⟩,⟨Z2151,Z6126,Z2151,Z2151⟩,⟨(R u124 Z3092 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z562,(R (R Z4590 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1487 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3531,Z7606,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3820,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z981,(R (R (R Z4851 u39 39) u96 96) u103 103),Z981,Z981⟩,⟨(R Z1813 u103 103),(R Z5601 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6574,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z4088,Z308,Z308⟩,⟨Z1190,Z4996,Z1190,Z1190⟩,⟨Z1936,Z5964,Z1936,Z1936⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6887,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z492,Z4393,Z492,Z492⟩,⟨Z1363,(R (R Z5157 u39 39) u103 103),Z1363,Z1363⟩,⟨Z2186,Z6170,Z2186,Z2186⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7435 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z595,(R (R (R Z4629 u39 39) u103 103) u112 112),Z595,Z595⟩,⟨(R u29 Z1503 29),Z5437,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3632,Z7797,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37121 ok37121)
