import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s25314 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871887822876) (lf 57349) (lf 57349)) (node (lf 3020201997) (lf 1130485979371716622) (lf 3020201997) (lf 3020201997)) (node (lf 134704738771155) (lf 1153052356020912142) (lf 134704738771155) (lf 134704738771155)) (lf 17249067233)) (node (node (lf 145140366778374) (lf 9298023791147809767454) (lf 145140366778374) (lf 145140366778374)) (node (lf 9002857885867424759972) (lf 1130533258909286422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305041) (lf 1098997068683182136) (lf 15101305041) (lf 15101305041)) (lf 3178821)) (node (node (lf 14026940553) (lf 123159664394326) (lf 14026940553) (lf 14026940553)) (node (lf 8389107757) (lf 140754334187576) (lf 8389107757) (lf 8389107757)) (lf 15638241481) (lf 107214061830190)) (node (node (lf 156134677913612) (lf 698136016694919176) (lf 156134677913612) (lf 156134677913612)) (node (lf 128107668906183) (lf 1130534363923857512) (lf 128107668906183) (lf 128107668906183)) (lf 8389566549) (lf 783713206245113886))) (node (node (node (lf 1204363) (lf 7527172387765978988572) (lf 1204363) (lf 1204363)) (node (lf 3154436111) (lf 1071941932995690510) (lf 3154436111) (lf 3154436111)) (node (lf 135804250415255) (lf 7674584207470803320854) (lf 135804250415255) (lf 135804250415255)) (lf 3227913)) (node (node (lf 13624270987) (lf 8265096195010743402526) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 1044925283906158628) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 972891882009526342) (lf 1876163) (lf 1876163)) (lf 3375445)) (node (node (lf 117110136283269) (lf 9298077842039919706156) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292335) (lf 138005219033156) (lf 12819292335) (lf 12819292335)) (lf 15906676941) (lf 11678277678)) (node (node (lf 1581201) (lf 936833943771676680) (lf 1581201) (lf 1581201)) (node (lf 1053954476615417994) (lf 1130537662861443182) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2023543) (lf 14228258900))) (node (node (node (lf 11074084997) (lf 7084324430306089467934) (lf 11074084997) (lf 11074084997)) (node (lf 167130062766124) (lf 936833944576983060) (lf 167130062766124) (lf 167130062766124)) (node (lf 15101272265) (lf 7674737337554715590692) (lf 15101272265) (lf 15101272265)) (lf 3440925)) (node (node (lf 7526974222789667537028) (lf 11677581358) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115288719541) (lf 1130512369261789222) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778560549) (lf 1099005866923688040) (lf 6778560549) (lf 6778560549)) (lf 3342697)) (node (node (lf 14429905047) (lf 9298167915131978907694) (lf 14429905047) (lf 14429905047)) (node (lf 97926681115943860034904130) (lf 1130538759688732742) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 17114718443) (lf 783720904101576748)) (node (node (lf 125906229502117) (lf 698136016963354636) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535523106831) (lf 1153035862943596552) (lf 44535523106831) (lf 44535523106831)) (lf 1144050111280234678) (lf 1144009972528431150))) (node (node (node (lf 9597689991) (lf 7822230222052832739358) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 738675561106538518) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353237) (lf 972886382303821862) (lf 16980353237) (lf 16980353237)) (lf 3211569)) (node (node (lf 96217938911367) (lf 117661166649416) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056383) (lf 101165472186424) (lf 2056383) (lf 2056383)) (lf 7986798663) (lf 3375485)) (node (node (lf 1515669) (lf 9371954901322555981888) (lf 1515669) (lf 1515669)) (node (lf 8486466154191170060422) (lf 140754334384208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248919761) (lf 918844288233209928)) (node (node (lf 127005875298439) (lf 1130517865075179532) (lf 127005875298439) (lf 127005875298439)) (node (lf 15101206733) (lf 1153049057351761932) (lf 15101206733) (lf 15101206733)) (lf 141304224719085) (lf 1135012668878323776)))) (node (node (node (node (lf 548871) (lf 711654508266242076) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 1130504671069667342) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269854716114) (lf 972868788909555732) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1157564759124213952)) (node (node (lf 13490004103) (lf 9298059819944828796958) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424645268) (lf 140754333909014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17248821465) (lf 118760543928388) (lf 17248821465) (lf 17248821465)) (lf 3342661)) (node (node (lf 7748434236364146507923) (lf 7527055302971760164908) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058221) (lf 138002668585028) (lf 12685058221) (lf 12685058221)) (lf 15906726091) (lf 13087408206)) (node (node (lf 1302559) (lf 698140414741495816) (lf 1302559) (lf 1302559)) (node (lf 119311039013001) (lf 1130538761970434152) (lf 119311039013001) (lf 119311039013001)) (lf 139104664576213) (lf 86871082909726))) (node (node (node (lf 872488965) (lf 94568603549726) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 1130538755930636302) (lf 61026049777679) (lf 61026049777679)) (node (lf 972895731106496662) (lf 972891878788300822) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244301)) (node (node (lf 24740957888523) (lf 9372080983420424912926) (lf 24740957888523) (lf 24740957888523)) (node (lf 135801968320663) (lf 1071946881670430756) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990891) (lf 1071975471858434118) (lf 1990891) (lf 1990891)) (lf 3318163)) (node (node (lf 47830836371475) (lf 9371954890327439704108) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325167) (lf 1130517868967493702) (lf 17114325167) (lf 17114325167)) (lf 15906480301) (lf 13422362659)) (node (node (lf 303139) (lf 1044920334828765192) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 140754334629998) (lf 59928820162573) (lf 59928820162573)) (lf 69826975260759) (lf 17046831230))) (node (node (node (lf 738671712145571973) (lf 8264916051025648255006) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3691421747) (lf 1044920335634071572) (lf 3691421747) (lf 3691421747)) (node (lf 2056413) (lf 8707800041680603316260) (lf 2056413) (lf 2056413)) (lf 3178789)) (node (node (lf 7527046286980976582788) (lf 109963242962996) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105565532897460) (lf 138003206160422) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443613413) (lf 1108015265201700972) (lf 16443613413) (lf 16443613413)) (lf 3162479)) (node (node (lf 118209782210711) (lf 8265060178308352278580) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630279) (lf 138003206504528) (lf 1630279) (lf 1630279)) (lf 17114718383) (lf 918841537910636588)) (node (node (lf 1026919682631049378) (lf 1130485979237498892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 61028197523471) (lf 9003074032256896827400) (lf 61028197523471) (lf 61028197523471)) (lf 7986913385) (lf 918833289694380084))) (node (node (node (lf 10134610055) (lf 9371756724247253647390) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025331) (lf 1130504671606538262) (lf 134702591025331) (lf 134702591025331)) (node (lf 794711) (lf 1071975469710950438) (lf 794711) (lf 794711)) (lf 3391797)) (node (node (lf 783713206245908618) (lf 13690847308) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1400987) (lf 1130517868027969592) (lf 1400987) (lf 1400987)) (lf 16577798375) (lf 3506557)) (node (node (lf 14564139157) (lf 9298113886230101524552) (lf 14564139157) (lf 14564139157)) (node (lf 57729259987013) (lf 138004548747372) (lf 57729259987013) (lf 57729259987013)) (lf 130857723298000) (lf 112163272900684)) (node (node (lf 1035927981061849222) (lf 1130531059214909452) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399313) (lf 972859992413749262) (lf 14027399313) (lf 14027399313)) (lf 9445872513899808129212) (lf 1008916277358231624)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 1062952877763674276) (lf 1130512367651176462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269653364884) (lf 972891878654083092) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3219847)) (node (node (lf 13490069641) (lf 9298077834343338311710) (lf 13490069641) (lf 13490069641)) (node (lf 65424767508503) (lf 90170355908644) (lf 65424767508503) (lf 65424767508503)) (node (lf 827427) (lf 127557845188676) (lf 827427) (lf 827427)) (lf 3260743)) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 9298023808193998979228) (lf 138004279394372) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 68726792478797) (lf 10940039198)) (node (node (lf 855771350710796430) (lf 747682759421771784) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 972891882211819656) (lf 1130534364192292972) (lf 972891882211819656) (lf 972891882211819656)) (lf 139104664330421) (lf 11543904300))) (node (node (node (lf 1409392645) (lf 105563719991326) (lf 1409392645) (lf 1409392645)) (node (lf 131403384938639) (lf 1130493676355878932) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709622509781) (lf 1108004265656238102) (lf 123709622509781) (lf 123709622509781)) (lf 3326223)) (node (node (lf 95117487743115) (lf 112161729380396) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076626847213796245654) (lf 1107975678689460260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7315726437) (lf 1044953874765250640) (lf 7315726437) (lf 7315726437)) (lf 3539297)) (node (node (lf 10256777044238822162438) (lf 8264961095818015064110) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17248559289) (lf 1130531063107223622) (lf 17248559289) (lf 17248559289)) (lf 1957999) (lf 13691805772)) (node (node (lf 1400995) (lf 1071941932593037320) (lf 1400995) (lf 1400995)) (node (lf 1062970472298815690) (lf 140754334695542) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140204310421687) (lf 94567664304172))) (node (node (node (lf 2617319431) (lf 7527055295275178770462) (lf 2617319431) (lf 2617319431)) (node (lf 12282388627) (lf 1071941933398343700) (lf 12282388627) (lf 12282388627)) (node (lf 1728667) (lf 1153035864822644772) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 9961448981879698046982) (lf 138550545711156) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564861) (lf 1130533259983028262) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 140753998905462) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 10134659209) (lf 8265006136212335362102) (lf 10134659209) (lf 10134659209)) (node (lf 98531217821732469624815622) (lf 1130533262801600592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960233) (lf 918829992434565166)) (node (node (lf 1368103) (lf 1130494775330652172) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 972867688861040652) (lf 53331750412361) (lf 53331750412361)) (lf 206716105818168) (lf 1144013271063314484))) (node (node (node (lf 13355901063) (lf 8264961087021922041886) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 1130512368188047382) (lf 103916265447589) (lf 103916265447589)) (node (lf 712783) (lf 118759604387896) (lf 712783) (lf 712783)) (lf 3359035)) (node (node (lf 9731956877) (lf 138552156323916) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 1130531062167699512) (lf 1548349) (lf 1548349)) (lf 16040911047) (lf 1597475)) (node (node (lf 14564139145) (lf 1008922871206674510) (lf 14564139145) (lf 14564139145)) (node (lf 57729259986953) (lf 138005085618292) (lf 57729259986953) (lf 57729259986953)) (lf 7986913395) (lf 900805697045331996)) (node (node (lf 15772000427) (lf 1130534357749841932) (lf 15772000427) (lf 15772000427)) (node (lf 16309199059) (lf 1153012773601722382) (lf 16309199059) (lf 16309199059)) (lf 1720444884563640382) (lf 954875280852942924)))) (node (node (node (node (lf 1138823) (lf 8264916049926136627228) (lf 1138823) (lf 1138823)) (node (lf 1062952877763625100) (lf 1044920335231418382) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839052823) (lf 1098997066267262996) (lf 5839052823) (lf 5839052823)) (lf 3514795)) (node (node (lf 9597722763) (lf 1008893184392675358) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091751) (lf 936838892849070116) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 135254426697796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178833)) (node (node (lf 14295474325) (lf 7527172396562072010796) (lf 14295474325) (lf 14295474325)) (node (lf 8523358271) (lf 138004682096708) (lf 8523358271) (lf 8523358271)) (lf 15906726093) (lf 783715955963707422)) (node (node (lf 1843359) (lf 85221278515208) (lf 1843359) (lf 1843359)) (node (lf 1044953874766045320) (lf 1130538762238869612) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1135041812513849524) (lf 12886081600))) (node (node (node (lf 4630683653) (lf 138549069316126) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260750) (lf 85222083821588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384969) (lf 8781397866791225835556) (lf 14564384969) (lf 14564384969)) (lf 3277079)) (node (node (lf 95118293082253) (lf 123156845821996) (lf 95118293082253) (lf 95118293082253)) (node (lf 35737953558581) (lf 1130504672680280102) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693637) (lf 140751985573968) (lf 7315693637) (lf 7315693637)) (lf 3178857)) (node (node (lf 12282224791) (lf 918829986730311726) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 1130534361642156102) (lf 1630403) (lf 1630403)) (lf 13503584176538450182190) (lf 15033983072)) (node (node (lf 10773348923200854310916) (lf 1107970729612066824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1062970472097464460) (lf 140746615717896) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 140204310192311) (lf 918829991159496750))) (node (node (node (lf 4764852231) (lf 7084360459103108497438) (lf 4764852231) (lf 4764852231)) (node (lf 31339638579221) (lf 1107970730417373204) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101305045) (lf 9076861023945032040484) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 96216999387275) (lf 123158187999296) (lf 96216999387275) (lf 96216999387275)) (node (lf 2056381) (lf 1130537658029604902) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 1153056760375722092) (lf 7047274535) (lf 7047274535)) (lf 3449251)) (node (node (lf 1777815) (lf 9371954895824997842998) (lf 1777815) (lf 1777815)) (node (lf 127008023044231) (lf 1130537660848177232) (lf 127008023044231) (lf 127008023044231)) (lf 16040927441) (lf 1135002774548742190)) (node (node (lf 10847144912192639614982) (lf 137998105083916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791060552) (lf 972891878117212172) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 2056435) (lf 1144014370574942262))) (node (node (node (lf 145136138895364) (lf 864777995108745246) (lf 145136138895364) (lf 145136138895364)) (node (lf 134702859460773) (lf 138003206029334) (lf 134702859460773) (lf 134702859460773)) (node (lf 647199) (lf 1153035866164822072) (lf 647199) (lf 647199)) (lf 3408193)) (node (node (lf 14026940559) (lf 17046683726) (lf 14026940559) (lf 14026940559)) (node (lf 4094074925) (lf 1130534360702631992) (lf 4094074925) (lf 4094074925)) (lf 15503777959) (lf 1179715)) (node (node (lf 1269907) (lf 9372081013107238862932) (lf 1269907) (lf 1269907)) (node (lf 57729796874249) (lf 17181925592) (lf 57729796874249) (lf 57729796874249)) (lf 9224480056519836713138) (lf 1134992877669023772)) (node (node (lf 8633859947400709554314) (lf 1130538755796418572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1744981) (lf 1044953870336065550) (lf 1744981) (lf 1744981)) (lf 1153061709118619838) (lf 138548129792078))))) (node (node (node (node (node (lf 90117) (lf 6346391615862070296604) (lf 90117) (lf 90117)) (node (lf 7315234853) (lf 738675560569667598) (lf 7315234853) (lf 7315234853)) (node (lf 134705007239381) (lf 972859992816402452) (lf 134705007239381) (lf 134705007239381)) (lf 17249067201)) (node (node (lf 145140366778372) (lf 7822320294045380313118) (lf 145140366778372) (lf 145140366778372)) (node (lf 9002857885867424759956) (lf 1071941933532561430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 17248821469) (lf 1108004267937939512) (lf 17248821469) (lf 17248821469)) (lf 3195205)) (node (node (lf 936828446616682632) (lf 138553498501216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107741) (lf 108862053597252) (lf 8389107741) (lf 8389107741)) (lf 128108541542600) (lf 112163273441356)) (node (node (lf 1279055281468375052) (lf 1130481580922486792) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 119310502125705) (lf 1099005862830047336) (lf 119310502125705) (lf 119310502125705)) (lf 8389566517) (lf 819742003264143390))) (node (node (node (lf 1335435) (lf 8265060165114212745244) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 1130534357884059662) (lf 7449468967) (lf 7449468967)) (node (lf 135804116164807) (lf 972878684648570902) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 13624500363) (lf 9371900839435329765406) (lf 13624500363) (lf 13624500363)) (node (lf 135801968418983) (lf 1130531060825522212) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990887) (lf 1153035867104346182) (lf 1990887) (lf 1990887)) (lf 3424597)) (node (node (lf 7822230220957683957892) (lf 9371864818334892130348) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292319) (lf 17181139012) (lf 12819292319) (lf 12819292319)) (lf 15906676909) (lf 12080930868)) (node (node (lf 1843345) (lf 1130517864806744072) (lf 1843345) (lf 1843345)) (node (lf 1679437) (lf 1108016360619688046) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 14362476630))) (node (node (node (lf 10000375941) (lf 7527046288075924013086) (lf 10000375941) (lf 10000375941)) (node (lf 20401471532) (lf 1130517865612050452) (lf 20401471532) (lf 20401471532)) (node (lf 1008925627905638600) (lf 972886382169604132) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3473693)) (node (node (lf 7527046280383705464964) (lf 117659421818926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 936839992360697894) (lf 12416639157) (lf 12416639157)) (node (lf 15906709733) (lf 1108013066178445416) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 118208171532435) (lf 8264961099116549947444) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926090784102505085681668) (lf 140750777180230) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943791) (lf 878297596391964716)) (node (node (lf 125905692565637) (lf 698139315498287116) (lf 125905692565637) (lf 125905692565637)) (node (lf 61028331806735) (lf 1044953869933412360) (lf 61028331806735) (lf 61028331806735)) (lf 1112522164304265398) (lf 819754097892048948))) (node (node (node (lf 10134560903) (lf 7896017198347805163550) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337380) (lf 1130493676490096662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832803997) (lf 972891879862042662) (lf 14832803997) (lf 14832803997)) (lf 3244337)) (node (node (lf 6420178585566483398790) (lf 123158724870216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466539) (lf 138001057873976) (lf 1466539) (lf 1466539)) (lf 7986798631) (lf 3391869)) (node (node (lf 1777813) (lf 918844280381472840) (lf 1777813) (lf 1777813)) (node (lf 1035945575395639430) (lf 127557845606504) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 17248886993) (lf 109962102161480)) (node (node (lf 819750800901554310) (lf 118757658820620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027432081) (lf 9003074034455920082956) (lf 14027432081) (lf 14027432081)) (lf 9445872513900345131228) (lf 918844284810657864)))) (node (node (node (node (lf 155659) (lf 8264852999531353325596) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 85221681168398) (lf 103915460010125) (lf 103915460010125)) (node (lf 990910679573217428) (lf 972878684514353172) (lf 990910679573217428) (lf 990910679573217428)) (lf 3162371)) (node (node (lf 9731907717) (lf 918821190637289502) (lf 9731907717) (lf 9731907717)) (node (lf 1499191) (lf 747687708499165220) (lf 1499191) (lf 1499191)) (node (lf 17248821457) (lf 140750776483908) (lf 17248821457) (lf 17248821457)) (lf 3162439)) (node (node (lf 1220629) (lf 783720898397323308) (lf 1220629) (lf 1220629)) (node (lf 16980091061) (lf 14496784452) (lf 16980091061) (lf 16980091061)) (lf 16040943819) (lf 10940022812)) (node (node (lf 34636696838159) (lf 1130485978969063432) (lf 34636696838159) (lf 34636696838159)) (node (lf 128107132035209) (lf 140753058881640) (lf 128107132035209) (lf 128107132035209)) (lf 139104664576181) (lf 954849992085504030))) (node (node (node (lf 1409359877) (lf 95668115193886) (lf 1409359877) (lf 1409359877)) (node (lf 96218744414351) (lf 140747891392526) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108004270019068054) (lf 1062968269382451222) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162383)) (node (node (lf 42333143932939) (lf 95669054717996) (lf 42333143932939) (lf 42333143932939)) (node (lf 7010591510958326464662) (lf 1130534359360454692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925315) (lf 1098997069622706246) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 47832446984211) (lf 8264952088618760306734) (lf 47832446984211) (lf 47832446984211)) (node (lf 17114325151) (lf 118760544624710) (lf 17114325151) (lf 17114325151)) (lf 139104127590573) (lf 13423108168)) (node (node (lf 319523) (lf 1130531058946473992) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 1130538762775740532) (lf 59928551661581) (lf 59928551661581)) (lf 65428660084791) (lf 783720902826508332))) (node (node (node (lf 1105927) (lf 9297933719155262193694) (lf 1105927) (lf 1105927)) (node (lf 12282405043) (lf 1130531059751780372) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 8781587017975575740452) (lf 1810587) (lf 1810587)) (lf 3195173)) (node (node (lf 1171471) (lf 112162266251316) (lf 1171471) (lf 1171471)) (node (lf 516147) (lf 1044926383417786406) (lf 516147) (lf 516147)) (node (lf 15906676901) (lf 140753327816812) (lf 15906676901) (lf 15906676901)) (lf 3244399)) (node (node (lf 118209782145159) (lf 8265096207105371308084) (lf 118209782145159) (lf 118209782145159)) (node (lf 47834058006599) (lf 1044949473161969744) (lf 47834058006599) (lf 47834058006599)) (lf 140203773485231) (lf 94568939372588)) (node (node (lf 1026915284114751620) (lf 738675560435449868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 9076861008551869251592) (lf 1712209) (lf 1712209)) (lf 7986913337) (lf 98965710815284))) (node (node (node (lf 11208351879) (lf 7379517371482252951582) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 85222218039318) (lf 99517816152213) (lf 99517816152213)) (node (lf 794703) (lf 140751985229862) (lf 794703) (lf 794703)) (lf 3424565)) (node (node (lf 783713206245908614) (lf 116561923440716) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 2056363) (lf 118759605100600) (lf 2056363) (lf 2056363)) (lf 15638257863) (lf 3539325)) (node (node (lf 1515657) (lf 8265096220299510841420) (lf 1515657) (lf 1515657)) (node (lf 40136939708425) (lf 130856380489838) (lf 40136939708425) (lf 40136939708425)) (lf 140753462198480) (lf 711654512695427100)) (node (node (lf 8486322024707295297670) (lf 1062934733606715404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101206673) (lf 6125057700878335901710) (lf 15101206673) (lf 15101206673)) (lf 9335178535360133824700) (lf 1135017066924834888)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 936833944174329870) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854716052) (lf 1044953870738718740) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3260675)) (node (node (lf 900799099506311300) (lf 9371864810638310735902) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424633159703) (lf 137999715696676) (lf 65424633159703) (lf 65424633159703)) (node (lf 876647) (lf 129756868476996) (lf 876647) (lf 876647)) (lf 3293511)) (node (node (lf 10182981059645083369476) (lf 7822230229749414133804) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592311) (lf 129752774836292) (lf 4362592311) (lf 4362592311)) (lf 68726792233005) (lf 774708756708950046)) (node (node (lf 1302685) (lf 1130494775062216712) (lf 1302685) (lf 1302685)) (node (lf 1044949476249747592) (lf 1099008061853302892) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 134705544077493) (lf 11678122030))) (node (node (node (lf 2483134469) (lf 112160789856286) (lf 2483134469) (lf 2483134469)) (node (lf 855780147877691534) (lf 747682760227078164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441764553) (lf 140751985098774) (lf 119311441764553) (lf 119311441764553)) (lf 3195157)) (node (node (lf 112709673787531) (lf 11543363628) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651826838) (lf 1130538757407031332) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 1062968273274765392) (lf 7852597349) (lf 7852597349)) (lf 3162467)) (node (node (lf 10671546515) (lf 9371765740242601426990) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231151800) (lf 1062958374113345606) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826438324303) (lf 1597518)) (node (node (lf 1466531) (lf 1130534357481406472) (lf 1466531) (lf 1466531)) (node (lf 990906280989769868) (lf 7674584199774221926408) (lf 990906280989769868) (lf 990906280989769868)) (lf 135805995245751) (lf 954857688666898476))) (node (node (node (lf 4764803079) (lf 783713201815928862) (lf 4764803079) (lf 4764803079)) (node (lf 16308953267) (lf 1130534358286712852) (lf 16308953267) (lf 16308953267)) (node (lf 2056395) (lf 1062968270321975332) (lf 2056395) (lf 2056395)) (lf 3162407)) (node (node (lf 9961593105863866925062) (lf 109963377180726) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548467) (lf 1071947981182058534) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 9076861061328427384936) (lf 7449944167) (lf 7449944167)) (lf 3359091)) (node (node (lf 14563860629) (lf 8265060179407863906358) (lf 14563860629) (lf 14563860629)) (node (lf 98531217821735768159698950) (lf 1071971070926241872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17248936173) (lf 918841538044854318)) (node (node (lf 10846928735012479320070) (lf 828747552983023628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750395977) (lf 9002749775282748817420) (lf 53331750395977) (lf 53331750395977)) (lf 206716105719864) (lf 900819990696493110))) (node (node (node (lf 13356032135) (lf 9297978755151535980574) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 936833944711200790) (lf 101716973625493) (lf 101716973625493)) (node (lf 1040471) (lf 140749836943416) (lf 1040471) (lf 1040471)) (lf 3391803)) (node (node (lf 114908697059469) (lf 139651667968076) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362575925) (lf 1062950677531951160) (lf 4362575925) (lf 4362575925)) (lf 16040911015) (lf 86871082819614)) (node (node (lf 972878684649324680) (lf 1144037459110920270) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 57729796874309) (lf 135254427000950) (lf 57729796874309) (lf 57729796874309)) (lf 1666396741098692658) (lf 918820095554846748)) (node (node (lf 11745452171) (lf 1098963530625744908) (lf 11745452171) (lf 11745452171)) (node (lf 14295916691) (lf 972878684111699982) (lf 14295916691) (lf 14295916691)) (lf 141304358953199) (lf 1135019265948090444)))) (node (node (node (node (lf 1204359) (lf 783712102304301084) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 1130531059349127182) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 140751985082388) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 11476770955) (lf 1134993975838097438) (lf 11476770955) (lf 11476770955)) (node (lf 101717107859607) (lf 1130517866685792292) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 17181638724) (lf 1892581) (lf 1892581)) (lf 3211601)) (node (node (lf 12147925125) (lf 918828887218683948) (lf 12147925125) (lf 12147925125)) (node (lf 4228309039) (lf 134150821412932) (lf 4228309039) (lf 4228309039)) (lf 15906726061) (lf 86866653634590)) (node (node (lf 1286289) (lf 137997836648456) (lf 1286289) (lf 1286289)) (node (lf 15772262603) (lf 140753327317100) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292) (lf 13422952520))) (node (node (node (lf 4630814725) (lf 139648580960286) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664227982) (lf 137998641954836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622493385) (lf 1153012775078117412) (lf 123709622493385) (lf 123709622493385)) (lf 3293463)) (node (node (lf 112711552868493) (lf 100067235512366) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655861) (lf 91269867536422) (lf 3825655861) (lf 3825655861)) (node (lf 7315693605) (lf 9076861048134287851600) (lf 7315693605) (lf 7315693605)) (lf 3211625)) (node (node (lf 14429708439) (lf 963865983540903982) (lf 14429708439) (lf 14429708439)) (node (lf 1663171) (lf 1098987171132375110) (lf 1663171) (lf 1663171)) (lf 13503516619794991923246) (lf 16912769148)) (node (node (lf 10773348927598900822020) (lf 1130538755527983112) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970472298815628) (lf 972886380290555912) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 135805189939383) (lf 95667175931950))) (node (node (node (lf 2617434119) (lf 7379508364282998194206) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 1130538756333289492) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305037) (lf 1153055656032239652) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 96216999387271) (lf 112163608428616) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564851) (lf 1107976778201088038) (lf 1564851) (lf 1564851)) (lf 7986864231) (lf 3539321)) (node (node (lf 14563860617) (lf 1008911876090347584) (lf 14563860617) (lf 14563860617)) (node (lf 1035945575462789314) (lf 1107999867945271376) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 17248936145) (lf 1135012670153392192)) (node (node (lf 88859811120685952352403462) (lf 891797947766325260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085556937) (lf 8707800028486463782924) (lf 123709085556937) (lf 123709085556937)) (lf 2056427) (lf 900825488254632000))) (node (node (node (lf 1188989884648439812) (lf 7822284265248361283614) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702859460757) (lf 1044920335768289302) (lf 134702859460757) (lf 134702859460757)) (node (lf 1040415) (lf 1044953873154637880) (lf 1040415) (lf 1040415)) (lf 3506497)) (node (node (lf 9731940489) (lf 123159530176596) (lf 9731940489) (lf 9731940489)) (node (lf 4094074909) (lf 1098979474550980664) (lf 4094074909) (lf 4094074909)) (lf 1908841) (lf 1597584)) (node (node (lf 1269899) (lf 9298167937122211463254) (lf 1269899) (lf 1269899)) (node (lf 119311039013063) (lf 1062977065811017832) (lf 119311039013063) (lf 119311039013063)) (lf 2007157) (lf 1144000076923781148)) (node (node (lf 1417261) (lf 140747891376140) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 1062968268845580302) (lf 64327135043605) (lf 64327135043605)) (lf 1153061709118554302) (lf 139647641436238))))) (node (node (node (node (node (lf 155653) (lf 7084261378811794538524) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 747682759824424974) (lf 7315234829) (lf 7315234829)) (node (lf 134704738771093) (lf 7674584206371291693076) (lf 134704738771093) (lf 134704738771093)) (lf 17249050849)) (node (node (lf 9731907719) (lf 7896107270340352737310) (lf 9731907719) (lf 9731907719)) (node (lf 9002839869819446395028) (lf 1130534358420930582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345441489) (lf 9076861034940148318264) (lf 141302345441489) (lf 141302345441489)) (lf 3227973)) (node (node (lf 1543675923) (lf 139653010145376) (lf 1543675923) (lf 1543675923)) (node (lf 12953559221) (lf 138001997414468) (lf 12953559221) (lf 12953559221)) (lf 7449976939) (lf 9664315427)) (node (node (lf 10537312397) (lf 698139315229851656) (lf 10537312397) (lf 10537312397)) (node (lf 128106595147913) (lf 1130537662458789992) (lf 128106595147913) (lf 128106595147913)) (lf 7852433461) (lf 864777999537930270))) (node (node (node (lf 7158066364012550996100) (lf 8265105201110486532124) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 1098963530759962638) (lf 7449468943) (lf 7449468943)) (node (lf 135804116066455) (lf 118757322686486) (lf 135804116066455) (lf 135804116066455)) (lf 3326217)) (node (node (lf 7453250302387237781643) (lf 8265105202209998159902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015642742935) (lf 1062939682415673380) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892547) (lf 1044953874094161990) (lf 1892547) (lf 1892547)) (lf 3490133)) (node (node (lf 1237015) (lf 1008900880974069804) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 17181925444) (lf 17114325175) (lf 17114325175)) (lf 16980484301) (lf 12214255651)) (node (node (lf 1843393) (lf 118757658787848) (lf 1843393) (lf 1843393)) (node (lf 59928820162629) (lf 1130538762373087342) (lf 59928820162629) (lf 59928820162629)) (lf 8523800631) (lf 15033565280))) (node (node (node (lf 11074117765) (lf 774706002561171486) (lf 11074117765) (lf 11074117765)) (node (lf 20401618990) (lf 118757658886164) (lf 20401618990) (lf 20401618990)) (node (lf 1810643) (lf 972891879727824932) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 7527046286980976582794) (lf 123156980039726) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953526455) (lf 1130517866820010022) (lf 12953526455) (lf 12953526455)) (node (lf 16443580645) (lf 140753059381352) (lf 16443580645) (lf 16443580645)) (lf 3244397)) (node (node (lf 118209782145171) (lf 8265006135112823734324) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 140754334302278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114718439) (lf 810742501865848876)) (node (node (lf 125906229436549) (lf 1130484879725854732) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 1098997065461956616) (lf 7449731143) (lf 7449731143)) (lf 1144050110474928310) (lf 864790094165835828))) (node (node (node (lf 11208302727) (lf 8264952079822667284510) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337364) (lf 747682760361295894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353229) (lf 1044953871946678310) (lf 16980353229) (lf 16980353229)) (lf 3309873)) (node (node (lf 711647915559436422) (lf 138551887888456) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1466523) (lf 1130512370469748792) (lf 1466523) (lf 1466523)) (lf 6912794663) (lf 3416479)) (node (node (lf 12416360585) (lf 7822338331533634011208) (lf 12416360585) (lf 12416360585)) (node (lf 1646665) (lf 138004280311912) (lf 1646665) (lf 1646665)) (lf 1153052362330144976) (lf 109964249645128)) (node (node (lf 1035927981531652258) (lf 138003205947404) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15101206729) (lf 9076861010750892507148) (lf 15101206729) (lf 15101206729)) (lf 9445872513900345131196) (lf 109960827093064)))) (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 137998239301646) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406036) (lf 118757188468756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 110510650499205) (lf 7822338308443889827870) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339772698647) (lf 1130494776941264932) (lf 31339772698647) (lf 31339772698647)) (node (lf 1153045214430691536) (lf 118761215098948) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3211591)) (node (node (lf 29139004465171) (lf 8264925065921484406828) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 16846094404) (lf 12684992669) (lf 12684992669)) (lf 9224444023324234301610) (lf 783715955829489692)) (node (node (lf 10671546511) (lf 738675560167014408) (lf 10671546511) (lf 10671546511)) (node (lf 128107668906121) (lf 140754334580840) (lf 128107668906121) (lf 128107668906121)) (lf 139104664461525) (lf 1134993977180651550))) (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (node (lf 131403384971431) (lf 140754333843470) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108004270018969750) (lf 1071975468637208598) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3211535)) (node (node (lf 42334217805837) (lf 98967589650476) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 1098968479434702884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 140751985492038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490145)) (node (node (lf 47832447049751) (lf 819750794927980590) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 138003206422598) (lf 1581121) (lf 1581121)) (lf 139104127393965) (lf 13423370312)) (node (node (lf 1351843) (lf 1062934733338279944) (lf 1351843) (lf 1351843)) (node (lf 1495254455284244492) (lf 140753864188020) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 69826975031351) (lf 810742500590780460))) (node (node (node (lf 1006706695) (lf 9371720695450234617886) (lf 1006706695) (lf 1006706695)) (node (lf 12148170899) (lf 1062934734143586324) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 9002947946860493013028) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 43432789794827) (lf 116560312827956) (lf 43432789794827) (lf 43432789794827)) (node (lf 417835) (lf 1130531060959739942) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 1108019663248212084) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 8265105214304626065460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98530627489893313900199942) (lf 1130531063778312272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773452463) (lf 107213927071788)) (node (node (lf 1026919682161262724) (lf 1130493675819008012) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523156041) (lf 972858892767887372) (lf 44535523156041) (lf 44535523156041)) (lf 7986815033) (lf 954862086713409588))) (node (node (node (lf 13355835527) (lf 7527091324072197799966) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 137998776172566) (lf 134702322573477) (lf 134702322573477)) (node (lf 1040481) (lf 9076861025044543668262) (lf 1040481) (lf 1040481)) (lf 3506485)) (node (node (lf 783713206178758790) (lf 117661435084876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 138003206307896) (lf 2056347) (lf 2056347)) (lf 15638257831) (lf 3359103)) (node (node (lf 1777801) (lf 8265105227498765598796) (lf 1777801) (lf 1777801)) (node (lf 57729796874311) (lf 138004682965102) (lf 57729796874311) (lf 57729796874311)) (lf 140753462165712) (lf 10470162460)) (node (node (lf 11745468587) (lf 1130533258238197772) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229187940496) (lf 7674584203072756809742) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2089087) (lf 1144024266179592264)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674252) (lf 118757658837006) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 1062968269248233492) (lf 1761367) (lf 1761367)) (lf 3350935)) (node (node (lf 1138699) (lf 954849988058923038) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 891802896575283236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843843) (lf 130856380121156) (lf 843843) (lf 843843)) (lf 3342663)) (node (node (lf 12147925139) (lf 8264952087519248678956) (lf 12147925139) (lf 12147925139)) (node (lf 4362592303) (lf 138004547862596) (lf 4362592303) (lf 4362592303)) (lf 13429720636300764741676) (lf 878296495940796446)) (node (node (lf 1302673) (lf 828747552714588168) (lf 1302673) (lf 1302673)) (node (lf 1044953874296258696) (lf 1130537662727225452) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1135041812513980628) (lf 12080775220))) (node (node (node (lf 4630618117) (lf 117658348077086) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260774) (lf 1130494775867523092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384981) (lf 9076861016248450646038) (lf 14564384981) (lf 14564384981)) (lf 3162391)) (node (node (lf 112711552835723) (lf 116559775957036) (lf 112711552835723) (lf 112711552835723)) (node (lf 9076653868811560468630) (lf 140748495478820) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 1071975472529522768) (lf 7047258181) (lf 7047258181)) (lf 3195235)) (node (node (lf 12282159251) (lf 7527172397661583638574) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1130533262130511942) (lf 565315) (lf 565315)) (lf 61030076637231) (lf 14228676692)) (node (node (lf 1351717) (lf 1098963530357309448) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697804) (lf 1153022668803866632) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 140204310323415) (lf 819750799357165614))) (node (node (node (lf 1543626759) (lf 8264925058224903012382) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 1098963531162615828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663131) (lf 140751985213476) (lf 1663131) (lf 1663131)) (lf 3211559)) (node (node (lf 9961593105864873598986) (lf 112162400469046) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1548459) (lf 1130534359494672422) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 9076870070726705397868) (lf 7986815079) (lf 7986815079)) (lf 3252619)) (node (node (lf 1237129) (lf 1008906378532208694) (lf 1237129) (lf 1237129)) (node (lf 127008023060679) (lf 1130534362313244752) (lf 127008023060679) (lf 127008023060679)) (lf 16040960209) (lf 107214061289518)) (node (node (lf 10847144912193109418018) (lf 1130504670935449612) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12396644407632502292552) (lf 118756651597836) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2072827) (lf 100065222443062))) (node (node (node (lf 7305658333200028598407) (lf 9371765731446508404766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134702591025317) (lf 1130517865746268182) (lf 134702591025317) (lf 134702591025317)) (node (lf 712735) (lf 972886383511781432) (lf 712735) (lf 712735)) (lf 3350935)) (node (node (lf 9731956873) (lf 14362001486) (lf 9731956873) (lf 9731956873)) (node (lf 4362575901) (lf 1130533261190987832) (lf 4362575901) (lf 4362575901)) (lf 16577781959) (lf 1179683)) (node (node (lf 1286299) (lf 9298167936022699835476) (lf 1286299) (lf 1286299)) (node (lf 44535120437257) (lf 138005219836022) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 85771571281948)) (node (node (lf 15772016811) (lf 1130537656284774412) (lf 15772016811) (lf 15772016811)) (node (lf 16309215443) (lf 972886380693209102) (lf 16309215443) (lf 16309215443)) (lf 1153061709118619886) (lf 1144026465202847820)))) (node (node (node (node (lf 1335431) (lf 8264925057125391384604) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 1062934733740933134) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 9076861015148939018260) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 13624254603) (lf 1144001175227056158) (lf 13624254603) (lf 13624254603)) (node (lf 135802102669479) (lf 118758262923300) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1099008059235991620) (lf 1925349) (lf 1925349)) (lf 3244369)) (node (node (lf 14295408773) (lf 7822338316140471222316) (lf 14295408773) (lf 14295408773)) (node (lf 12953575599) (lf 138005084799044) (lf 12953575599) (lf 12953575599)) (lf 130307900154029) (lf 11544059948)) (node (node (lf 1581213) (lf 891797947497889800) (lf 1581213) (lf 1581213)) (node (lf 13758980235) (lf 140754334613612) (lf 13758980235) (lf 13758980235)) (lf 9298262528114529304756) (lf 13691387980))) (node (node (node (lf 9463472261) (lf 6420241643651337650206) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 891797948303196180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272277) (lf 7674674287159932289060) (lf 15101272277) (lf 15101272277)) (lf 3375389)) (node (node (lf 112711552835717) (lf 109962840309806) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362543159) (lf 137999849914406) (lf 4362543159) (lf 4362543159)) (node (lf 7852564549) (lf 1062977069904658536) (lf 7852564549) (lf 7852564549)) (lf 3228009)) (node (node (lf 12282159239) (lf 8265096203806836424750) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 1130537660177088582) (lf 1728707) (lf 1728707)) (lf 13503584176538449985582) (lf 16913031292)) (node (node (lf 88255274414894044026257412) (lf 140747891343368) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5436465223) (lf 1153030365385375752) (lf 5436465223) (lf 5436465223)) (lf 1144050111280365782) (lf 954858788178526254))) (node (node (node (lf 4764917767) (lf 7527082316872943042590) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 140747891441684) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980386013) (lf 972878685722312742) (lf 16980386013) (lf 16980386013)) (lf 3326247)) (node (node (lf 96217938927759) (lf 13422411848) (lf 96217938927759) (lf 96217938927759)) (node (lf 1564843) (lf 1130538757541249062) (lf 1564843) (lf 1564843)) (lf 7449927751) (lf 3187075)) (node (node (lf 14564139159) (lf 8265096213702441074752) (lf 14564139159) (lf 14564139159)) (node (lf 963880284776317062) (lf 1130538760359821392) (lf 963880284776317062) (lf 963880284776317062)) (lf 17248919785) (lf 918844280247222307)) (node (node (lf 100617059360903) (lf 1130512367516958732) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027432137) (lf 1062968268711362572) (lf 14027432137) (lf 14027432137)) (lf 208915598835772) (lf 105562780581952))) (node (node (node (lf 1188989884648439812) (lf 7896071241543333707806) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702322458773) (lf 1130531059885998102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1843297) (lf 1062968271664152632) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 114908697043081) (lf 138552693194836) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389107765) (lf 1130537659237564472) (lf 8389107765) (lf 8389107765)) (lf 1621353597059760200) (lf 107213927612460)) (node (node (lf 1286173) (lf 698134917183275016) (lf 1286173) (lf 1286173)) (node (lf 128107132035271) (lf 1130533264412213352) (lf 128107132035271) (lf 128107132035271)) (lf 8389566579) (lf 10604380190)) (node (node (lf 3020251173) (lf 140754333827084) (lf 3020251173) (lf 3020251173)) (node (lf 186924762046532) (lf 1071975468100337678) (lf 186924762046532) (lf 186924762046532)) (lf 1148555360443678910) (lf 1135023663994601556))))) (node (node (node (node (node (lf 90119) (lf 7526983236581629083676) (lf 90119) (lf 90119)) (node (lf 59926403915789) (lf 1130494775464869902) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 972867689397911572) (lf 134705007206549) (lf 134705007206549)) (lf 17249050817)) (node (node (lf 110510650499207) (lf 8265042151815214858270) (lf 110510650499207) (lf 110510650499207)) (node (lf 9002857884217955877012) (lf 1107970730551590934) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272273) (lf 1153055657374416952) (lf 15101272273) (lf 15101272273)) (lf 3293509)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (node (lf 12953559213) (lf 114359611818052) (lf 12953559213) (lf 12953559213)) (lf 16040960235) (lf 9664315459)) (node (node (lf 8117414155484147122316) (lf 1130484879457419272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 128107668971721) (lf 1108013062084804712) (lf 128107668971721) (lf 128107668971721)) (lf 68727329169461) (lf 918821195066474526))) (node (node (node (lf 1089541) (lf 9371954881531346681884) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1107970730014720014) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108004270019068102) (lf 972886381230080022) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195149)) (node (node (lf 1155085) (lf 9371954882630858309662) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 1130533259848810532) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892515) (lf 1062968272603676742) (lf 1892515) (lf 1892515)) (lf 3539285)) (node (node (lf 30238650327059) (lf 8265096202707324796972) (lf 30238650327059) (lf 30238650327059)) (node (lf 12819226783) (lf 936857584546742342) (lf 12819226783) (lf 12819226783)) (lf 16980484269) (lf 12886237248)) (node (node (lf 1008911880251736208) (lf 138003205914632) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 44535388872717) (lf 140753461534830) (lf 44535388872717) (lf 44535388872717)) (lf 7986667575) (lf 16912613500))) (node (node (node (lf 11074183301) (lf 7822194193255813709854) (lf 11074183301) (lf 11074183301)) (node (lf 20401618988) (lf 138003206012948) (lf 20401618988) (lf 20401618988)) (node (lf 1810635) (lf 8560226089090658467876) (lf 1810635) (lf 1810635)) (lf 3522845)) (node (node (lf 7527046286980775231620) (lf 138550143057966) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526453) (lf 118758397141030) (lf 12953526453) (lf 12953526453)) (node (lf 15638241445) (lf 1071986468182671468) (lf 15638241445) (lf 15638241445)) (lf 3309933)) (node (node (lf 118208171532423) (lf 7527172400960118521908) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115941660810297348) (lf 118761215713360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040911023) (lf 918828892922937388)) (node (node (lf 810742502000967812) (lf 698140415009931276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302181903) (lf 140751984984072) (lf 5302181903) (lf 5302181903)) (lf 9372058511608756486326) (lf 900818891184865332))) (node (node (node (lf 13355786375) (lf 9297969747952281223198) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 1130494776001740822) (lf 101716973740197) (lf 101716973740197)) (node (lf 9298167940976408625308) (lf 1062968270456193062) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3375413)) (node (node (lf 783705509597364358) (lf 139651399532616) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056371) (lf 936849887965347896) (lf 2056371) (lf 2056371)) (lf 16040927463) (lf 3441021)) (node (node (lf 14563844233) (lf 1008916274136858696) (lf 14563844233) (lf 14563844233)) (node (lf 44535120453701) (lf 129756868862060) (lf 44535120453701) (lf 44535120453701)) (lf 140753462198504) (lf 112161125417036)) (node (node (lf 1035923583015338118) (lf 1044920335097200652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085524113) (lf 972858892902105102) (lf 123709085524113) (lf 123709085524113)) (lf 9445872513900345000124) (lf 954873081829687368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95667980976156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846771849111306380) (lf 891797947900542990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070630109332) (lf 972886381095862292) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195139)) (node (node (lf 13490004101) (lf 8265060166213724373022) (lf 13490004101) (lf 13490004101)) (node (lf 65424767508519) (lf 1130504672546062372) (lf 65424767508519) (lf 65424767508519)) (node (lf 843877) (lf 140751447654468) (lf 843877) (lf 843877)) (lf 3227975)) (node (node (lf 46731190509587) (lf 7379508371979579588652) (lf 46731190509587) (lf 46731190509587)) (node (lf 16980091053) (lf 127553751547972) (lf 16980091053) (lf 16980091053)) (lf 1941613) (lf 864780749122306076)) (node (node (lf 105014031999119) (lf 1130493675550572552) (lf 105014031999119) (lf 105014031999119)) (node (lf 1044953874766045382) (lf 1071986464089030764) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 139104664461493) (lf 1144001176435408926))) (node (node (node (lf 4630585349) (lf 100066161770526) (lf 4630585349) (lf 4630585349)) (node (lf 131404458746023) (lf 738675560972320788) (lf 131404458746023) (lf 131404458746023)) (node (lf 1108003719927611542) (lf 1098997066401480726) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244303)) (node (node (lf 9887797121270128132100) (lf 109962706092076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653869361651925142) (lf 1130537657895387172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 9076861042636729712710) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 10256632915856606773254) (lf 7896026214343152943150) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702584) (lf 1044943975603830854) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9298226494919463764140) (lf 13691543628)) (node (node (lf 1368227) (lf 1130533257969762312) (lf 1368227) (lf 1368227)) (node (lf 130306155323533) (lf 140754334679156) (lf 130306155323533) (lf 130306155323533)) (lf 140204310421719) (lf 918828891647868972))) (node (node (node (lf 1543577607) (lf 7379481342685233922078) (lf 1543577607) (lf 1543577607)) (node (lf 16308936883) (lf 1130533258775068692) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 9076734923155465437220) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 43433863667727) (lf 123157382692916) (lf 43433863667727) (lf 43433863667727)) (node (lf 1414164371881738282) (lf 1062940781927301158) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1099008067021611172) (lf 140753864687732) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3342703)) (node (node (lf 1237141) (lf 9298167918430513791028) (lf 1237141) (lf 1237141)) (node (lf 98531217785703672605851654) (lf 1062963871671484496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144045712696983726) (lf 1008913530458210348)) (node (node (lf 8412526040113556504708) (lf 747682759690207244) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 53331750412365) (lf 972859992279531532) (lf 53331750412365) (lf 53331750412365)) (lf 7852597305) (lf 1135006071808557108))) (node (node (node (lf 11208417415) (lf 819741998834958366) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 891797948437413910) (lf 134702322573461) (lf 134702322573461)) (node (lf 794655) (lf 1153052357631524902) (lf 794655) (lf 794655)) (lf 3359031)) (node (node (lf 79724190736521) (lf 123158993305676) (lf 79724190736521) (lf 79724190736521)) (node (lf 9224227824150015983770) (lf 1044936279022436408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577847527) (lf 3383707)) (node (node (lf 1777849) (lf 9371954907919625748556) (lf 1777849) (lf 1777849)) (node (lf 44535120453641) (lf 134154915373172) (lf 44535120453641) (lf 44535120453641)) (lf 140753327947984) (lf 810733704497758236)) (node (node (lf 11611234443) (lf 1071941932861472780) (lf 11611234443) (lf 11611234443)) (node (lf 14430150867) (lf 972868788506902542) (lf 14430150867) (lf 14430150867)) (lf 8523800687) (lf 112159850348620)))) (node (node (node (node (lf 1597573) (lf 7527046286976412385308) (lf 1597573) (lf 1597573)) (node (lf 8707709974640019669132) (lf 138003205963790) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7986667591) (lf 1071975468502990868) (lf 7986667591) (lf 7986667591)) (lf 3449251)) (node (node (lf 1006739467) (lf 963857187447881758) (lf 1006739467) (lf 1006739467)) (node (lf 101717107957927) (lf 1130512369127571492) (lf 101717107957927) (lf 101717107957927)) (node (lf 843811) (lf 134154915053636) (lf 843811) (lf 843811)) (lf 3457357)) (node (node (lf 14295408787) (lf 8265006130714777223212) (lf 14295408787) (lf 14295408787)) (node (lf 4362592287) (lf 130852286480452) (lf 4362592287) (lf 4362592287)) (lf 16980484331) (lf 783713199668355102)) (node (node (lf 1581215) (lf 1130504670667014152) (lf 1581215) (lf 1581215)) (node (lf 8560262142083443769480) (lf 1108015261108060268) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1135041812513980596) (lf 12214992950))) (node (node (node (lf 2483200005) (lf 123155906297886) (lf 2483200005) (lf 2483200005)) (node (lf 1071952929991475342) (lf 1130504671472320532) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101272279) (lf 7674593222366639472676) (lf 15101272279) (lf 15101272279)) (lf 3211543)) (node (node (lf 95117487743109) (lf 117659287601196) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515577) (lf 140754334023716) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1098997070293794896) (lf 7047258149) (lf 7047258149)) (lf 3342691)) (node (node (lf 14429642899) (lf 900815588220796974) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 1071965573368102982) (lf 581699) (lf 581699)) (lf 69826438094895) (lf 15033172035)) (node (node (lf 10773348927599370608674) (lf 1130537656016338952) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8707854109071898132620) (lf 118756383162376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140204310323383) (lf 900815592649981998))) (node (node (node (lf 2617368583) (lf 9297942726354516951070) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 1130537656821645332) (lf 1482805) (lf 1482805)) (node (lf 1126020867216195738) (lf 9003074047650059616292) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3227943)) (node (node (lf 9961593105864873598982) (lf 117659958689846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1548443) (lf 1098969578946330662) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 9076897092324469669996) (lf 7047274567) (lf 7047274567)) (lf 3424633)) (node (node (lf 1515671) (lf 9371909859828724056118) (lf 1515671) (lf 1515671)) (node (lf 118210990497927) (lf 1098992668690514000) (lf 118210990497927) (lf 118210990497927)) (lf 17248936169) (lf 1008901980485435427)) (node (node (lf 10847144907794593103878) (lf 85221546950668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513254010252525640) (lf 972886380558991372) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 2089211) (lf 954863186225037366))) (node (node (node (lf 1122313) (lf 7379562407478526738462) (lf 1122313) (lf 1122313)) (node (lf 134702591025301) (lf 118757658902550) (lf 134702591025301) (lf 134702591025301)) (node (lf 1040463) (lf 972891881070002232) (lf 1040463) (lf 1040463)) (lf 3375425)) (node (node (lf 114908697059465) (lf 15033172046) (lf 114908697059465) (lf 114908697059465)) (node (lf 8389140541) (lf 1071957876786708536) (lf 8389140541) (lf 8389140541)) (lf 16577781927) (lf 1335440)) (node (node (lf 1302683) (lf 9371954912317672259668) (lf 1302683) (lf 1302683)) (node (lf 57729259970569) (lf 17181638811) (lf 57729259970569) (lf 57729259970569)) (lf 16577880275) (lf 954848892573876252)) (node (node (lf 15771984011) (lf 1107970729880502284) (lf 15771984011) (lf 15771984011)) (node (lf 14430134419) (lf 972891878251429902) (lf 14430134419) (lf 14430134419)) (lf 9445881521099734106302) (lf 116557896908878)))) (node (node (node (node (lf 1597575) (lf 8265006121918684200988) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 1130533258372415502) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 1153055654958497812) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 11476787339) (lf 7896161313535881281566) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669463) (lf 138003206144036) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 1108015258624950340) (lf 1990885) (lf 1990885)) (lf 3342673)) (node (node (lf 14295670933) (lf 8265060173910305767468) (lf 14295670933) (lf 14295670933)) (node (lf 17114341567) (lf 135250333057092) (lf 17114341567) (lf 17114341567)) (lf 16980484325) (lf 13087637548)) (node (node (lf 1843357) (lf 1130512367248523272) (lf 1843357) (lf 1843357)) (node (lf 15772246155) (lf 1099009161364930670) (lf 15772246155) (lf 15772246155)) (lf 1135041811574325428) (lf 1179726))) (node (node (node (lf 10000343173) (lf 6641602572536254922782) (lf 10000343173) (lf 10000343173)) (node (lf 4362461229) (lf 1130512368053829652) (lf 4362461229) (lf 4362461229)) (node (lf 14564368585) (lf 936838887815807012) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 6346382602072256233604) (lf 112161863598126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362543157) (lf 891803996086911014) (lf 4362543157) (lf 4362543157)) (node (lf 7852564517) (lf 1071984269159415912) (lf 7852564517) (lf 7852564517)) (lf 3309929)) (node (node (lf 14429642887) (lf 8265105211006091182126) (lf 14429642887) (lf 14429642887)) (node (lf 46734412161093) (lf 1107994370387132486) (lf 46734412161093) (lf 46734412161093)) (lf 13503584176538181550126) (lf 17046986878)) (node (node (lf 99517413499013) (lf 140754333794312) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028331806791) (lf 972891877848776712) (lf 61028331806791) (lf 61028331806791)) (lf 1144050111280365750) (lf 1135002773273673774))) (node (node (node (lf 4765048839) (lf 810734799580200990) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 140754333892628) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832804045) (lf 118758396428326) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 96217938911371) (lf 116561655005256) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564827) (lf 140754334040102) (lf 1564827) (lf 1564827)) (lf 7449927719) (lf 3219847)) (node (node (lf 1220745) (lf 8265105220901695832128) (lf 1220745) (lf 1220745)) (node (lf 1035937878814244998) (lf 140751448268880) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15906709713) (lf 918844286085726280)) (node (node (lf 127005875364007) (lf 936833944040112140) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724066449) (lf 140751985016844) (lf 114912724066449) (lf 114912724066449)) (lf 208915598770236) (lf 954868683783176256))) (node (node (node (lf 1188989884648439812) (lf 8265006123018195828766) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 6936804533563976614036) (lf 1062934734277804054) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 23623114832) (lf 1071975470918910008) (lf 23623114832) (lf 23623114832)) (lf 3547567)) (node (node (lf 14026940557) (lf 139652204838996) (lf 14026940557) (lf 14026940557)) (node (lf 4094009373) (lf 1107986673805738040) (lf 4094009373) (lf 4094009373)) (lf 15638257865) (lf 95668451541038)) (node (node (lf 156134677913620) (lf 1130480481410842632) (lf 156134677913620) (lf 156134677913620)) (node (lf 114912455614601) (lf 1071984265065775208) (lf 114912455614601) (lf 114912455614601)) (lf 68727329415253) (lf 774706006990356510)) (node (node (lf 59926403964941) (lf 698140415144149006) (lf 59926403964941) (lf 59926403964941)) (node (lf 186924762046484) (lf 9076861011850404134926) (lf 186924762046484) (lf 186924762046484)) (lf 17249067261) (lf 1144030863249358932))))))
set_option maxRecDepth 524288 in
private def p25314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c3294e1985aa08ca70bc1310d0218d636e86349c2b0a340ec40838356020a709c5050a2938460b78c449c1f04140984dc389d60ce41c08dc29c1b06340724e0b894a129c0124ddf866e0a4c6e6860f0d27377c3494e0980a601fa703c42308ad381610d80e69a930ce427483811a91380e0c2804301811a2e34580808d6b1b7c35a849883d306bc0f44e018c3e01ea6ffcd7f00f536560d580510107138c6ca4081810200040414dfd853a07a26fac335005e0d1a0f5cc471bea07aa6fdc3fb1bf3058c6024df78aea17842ca4df58aba31420f5cc4703d618cc6224d7f9afe1a0a319c4eb0bdb0ce41c0835e83d731246238c41066e014c6228df300fa189431186750d521a5432d81eb0516183c61b85ed187a0a7414d8c4f1b9a30822f6cc470bda014c6238df300fa189433a8695066e05646108dcd0c461aa432d81eb0516183c61b86650c3e1b7c3198351082a313c62384ed035e079c10d8df51bee31426facc4d048a0afc0b18c05020a37d40894df7898a15d46e385bd087e17fc2ca4df587f630fa307c1ab09ca07620f5c0531be601f431186a90cb6189433a86cf0d2a187c36f860f066e05646108dcd189e07ac61b81ab09ca07641a881d70256086c110800f17da0254073819501d9353e2768d4e9bdb056461045ed89ba37c20f5c4ed035e07ac10d8c511bda0cdc1a884150b8217b42f98c4b0a73141429c4df3805e30fa6f4c1ab051a07646f486529be3312c2ab8c509bdf08840eb4ded89ba155c6254deb843603b26f4c6dd0c3a02026f3c6931bbe075a6f2c16d1889378e0b78c3c9bc3187403f4ddf8d52196a6eecd6b0d71376e11181d69bb3313c2e085f318a1375e0398d2a9bab10d46e9c3ef0855373e6e781309ba3010c0c28d9e9b7b0a4c6de4dcf9b661a426e6c4e108360d426e5c6bf00fe37263548622856713d4033836085630ac416d82b2818700f407780c29b8f13142814037835200da6dec1ab1b79371632b862f8daa18ba6e1c41f06c137060d581d71b7f361c03f4dbd89b2016c0ec4dbb86720d6a6dcc1ab020a0a340ec8db7826236d632c8db38d9a18e2144c06d06bd0a1614482d30509343e0398d0e88c704ec215440d8232118c2064db1883a0d6a2cfc449064a17e22ccc59f093e16626d7c099017d36b62ba85969b570c8415542078cea1b020dcc1a90066081c0dc40c38132030a6d4c5d70baa18222e2c5750b3517062e084a30b89369e27b81ea9b4b039c0f78099042d368e108821903de03026d0c5bf0b7a0aa42144d9f813203026cec17b02ea03021f8c3f10af1366e04c80e49b3306c40f780249b2f014c6bd4d95851e07626c9c01d09593646272834f866e0d3a666cccd0b9e320a6c7c33700be0d426c6c5cb18f5362e16b82e9041d36260d784f30959361e075861c8b4f0dbc2d34d8584421eea6c1cd830f9e16043e64d838b0616143fe4d8180fa192e3258d7f8dbe187a331c6d50cc535f627e81d71aef03ac35c465f8dba197a2d3c5a71aee01f26bdc337069e35e603e868b8d1635de36e861c9aeb0de41b6899e9ae72bf412d8a569ae304446b7c58114ad35b62c088cc8d471b6435146d7895a17642bb84568b4f0cdc0d586530d1607642d383508c2f0bd419745d18dce174430b86d6868b0cd41a24d6b8dba1a2a6b4c44b08aa0eca6b3c28f11a535960d481b89ac70cd425a8373068900de12d84b7006e06ea6b0c5910bcd357e09d819081930cac2fd40c5818a004c0644d5d8bae16e42fc4d5b8b1a162425643018602144c2ef45e988ca17a26acc5d50bce17a42ba84c90959355e0d68041099a09d40e64611801e18443074d558a160e826a9c0710672109427a83629aa30ca41ae4d4f835e0a6c0f44d4d896e06e2328c3390ca1352e19285f69a9310741b04d4784a60bba69bc24b055917f60ba8d3686bb175c2fe427986720d72136c26d04f20bba6a2c6df0c651b2636e86c89a87288c51084568d0f1aa43434d418dbe192a69fc5750b850d7620f837b06b934f61be8d3b89d634ca328c41f06f60d8230ac6150ca102960bd80a49a7302840724d3788ae0b640c34d3586720d72699c33906bd34c627c82349a570ce46954d2f8ac20cca696c5d703d613cc27b85fc9a5713e41af4d2989ee07a2693c1af03d5047608b811d004934960f682389a47117c2054d2186720d8a68fc33909f20d8a68ec1af09f207aa1edc45b07b60eca68dc3ef0821346634286298daa18a2362c6d50d89345e2ba85949a2b11741858d138baa17a2688c6df0d05343e27c81e88013002400084b90a2a0d1436286d50d09343634386a90c9d342e33586d90c8117de2eb85f69a131a0c36f86ba9a0f05dc0bd80e49a0b160c17e85dc9a0707b411a4d01893616fa67fc6190dd133f6053850f19ed33be17d8cee99f70ad4171823c99f306c40d982ee99ef07b410a4cf58ca61b743404cf38baa0c3c29685ea99e30184049801301c933be2c185dc99db1acc1974ceb8cf218fe372863e8cd31b94334433d86760cf422b4ce9821615ec2064ce780e20d7a672c24b19c707b418482ee8d671b8c33c467d8c9203ae36e865281d303a400c80ea8c37186c33e460d8c1a1acc24c4ce187de1032371c6e50dc5337e03080e48ddb1bbc3764cdd86120842322c4990d721b7435946198c32191266dc39b0761) (q (ReplayFast.packedGroup 6 0x33ee1908cfa9bb70e9c1a24dd9868a123c1a74dcd9a1236c26bbcd771b6137166d884b500721aec68883469b87135c1a74a9b80ae2a6a6dbc4d903ad36c625a84fc8d3f197434f4da789e20d826d0c6930c1d36461d38d628d2b1a546ae4d8d81a637140eb4d6180b235f427282210d2b1a5432e81d69a9b13cc0f34d2d8a0a37c2625c4f906c1169e275836089c7138c2d346ef89ee3682372c0611a650d4e02b83528dbf01446e046dd89b2312a36cc4b109f91b2e26e86ca8dab017c6db46d3835e34b2368c04d15351ade0288dee8d5f017c6ef46ad866e3732354c05f1c411a962e48d8c8d3b06a46a6467f8baa35820dbc1a9036d06f60d481bc837706a40dd4341866a0d021a1c3350685076e0d581da83a706ac0e94351866e0d420ebc1ab03ad07560d581d4869b0cdc1a646478cfe191a34bc6af0d5919d635786a48c4b19d4312463b8d5218ea339c6d10d2d19ae36c866a859f1b9416745738dde15ca337c6ef0cdd189e36a869c8c271b7c313460b8dba182a2b9c6d30ae5126635b8498859f19cc167400f8c26003a305c60b001d35f6272805f07820d3a6afc0591bf5183e02f860e85130ce414443f18bb20fc20dcc4bb0371357602f8d909aab05dc6af433b867635522f4c5d50bd109e603882788ca301c4328410982f204222bcc5d90af107e60d881f88beb175c2fa45f98bae17e22fdc5d70bf5079e0d781e683cb06bc0f243a186760e820c3c175030d073e0d681ce839b06b40e641c9835a07220e5c1ad0395078e0d781e28a1b176c28645e78baa179a2f2c5d50bc9178e2ea85e286c30ce41b04255836609520e3c1ad038d06460bb81908bd717542f54d4f86061772624c06f189134a627a8e2e9a3b01bc6a74d0f864a3572064c5d7019133ce0398d1c88cb11946794beb80b2017c5f54219804a12940f3421384260b5410c4ce580ce34ca628c4f11a650ace1c18339083a0aca627c32119c9313603284008cbb19d432e46c189de1b02625c1ab044635f2622cd7709f907ae0f58c44989306bc1548d28988f377427e4c418c221a320f5c16d03d530fe0d7829d09ee0792200c1af080130f627a8db0986f00bc03f4c2189ee0a7469f4c05835608a40eb4bed87f60d1e19a834683b306ac0ec4bb38356136470a4a9986160bba365c1ab1bf608a46f346c18be616f2341c06f035e0aa46d34623899237da201c1af17d90d8e015807e86b706ac6ed41eb976607ac1ad8377187d0d6e5d9835b153230141b18e1118790d8e62281eb0d9631146f681eb0d0600ac027807f067213d42018c3700e60d8a201c1eb09b2188c354865b0d82100a5f6c29b1a1d2a6e26c8dee9533058c62246cb883a1a0a360c06d1a411a2e25a863989a613f2201cdef17d90d6e622835b1881100627b8dfc86b72ecc02981eb06e2135c19b835b06a2105431c86250c4619d435486c10cb6100461b860f0516378c0d581d70446312c0418dd8880307ac26b833706a210542008c3d02ba308420d8c4f09ee0a7469f84fd09663132200c1eb09ae0cdc1a88415080210fc20186838b9a313a31cc05303d60dc403f802b1bf1100e0f584fd0b9e12bc2588c4d18923142200c1af03d613ec54d8a990e5a173c2e68c4d189e31442ba84f70b7a17cc2b486010992110c25684010806142422b42078c4a081c27e435f840e18921adc1eb06e21a2a0f5cc470d0613ac19c81eb06ca0d6c1af8bb286b7311c34184eb067207ac1b2835b0c7118c66c3807886b70d6c3188293189e1b2c6224ce780f20814367c62304861aa433246cd8cba126433a86b68d1f01c46e1465989d6194e19c86ce8c73339c610435b8c6206ac028835b189e138c0ec86530dba18746f9807886b707ac1b28c470d0613ac3188051035638bc610868f00da2fb411081d30ca6196436e86cd0c3a18e41ad4e2f867201c4212836086b707ac3188051188e1a0c275833906ca01e40028131082a0d6a365cc470d0613ac19c86cb03d518c6623868309d60ce40f583650c6230da6dcc05b1b710d7e033835e8d9f0d941af46cb86ca36c2347c68303d60d9469d8c468c6301cc1af4353844213940d58337079238bc36586cf0daa19d434786570c620d4c0ed812d01ad38be1e485050a751b0e36f86c28c571b743154e2d840a12e41d58e129c57197c1214e2981da389e10d82429b6f0a4c20d8db70c1d1a0e6228683188137c629d865d0cea1b3a097c205075602ba005c00b025d1a0e341816d176519c63778671059d1a0e0f5836b187d07ae62381eb0d0601b45f68067176601cc61b804b0102188c354865b1bde137c6f84e23835608840408d8703a51a0e623868303d537be0d58dee9bcb15d42de46839c223794341411384be0fec0894dfb89ba0f241a746838d0605646224683988237ec622804b187a2ecc6108e23186e13b419b8df3087210fc03d8c3f0c3e189436f86750d061a546e68c4f02c630147138c4d097a0fec1a34e27898a15d42cd85950b86092c185827e9bf72ecc61e8dfb1881389603f8d871c4137ee622804b1842388c61b84ed066e37cc6e3807b189a187c36f86830a0612bc61f8dfb068d388e2728de89c430a343074e1f80b6138c6dc4e1d867213ac1c2835e882706bc687440f881e111420941eb83d637945d94e1b869e18be069862f0d1d31266fb8c488cbf) (ReplayFast.packedGroup 6 0x37a25f6c06b1c85002e664816300151b3e30e80eb0da10cee3128080831701140e5400b983a062c0058cd285e3107c690400b801631b47308bcb00562ffc026863115350b3e2ac8cba8317062c06a4299808e14fa14bc1e7189e07a212ac4af099a2fb464f4245808e133413e81cc845f10e41cc422d8b9e335a105c4b7006507f604e833a80172ffc06a800b03f3334c0c5c55719b1002e7308bcb01aa13cc026800b03fa079c10d818b18b200b425b8209195e34cc1b2807d0c3e18846a0866303760afc122418b81aa39845e5818b008a2f9464f83770102187c66c8d110ab6364465d418b81aa13cc0f3822f043607a415b81f905a60abc7308bcb031632bc690841f199107f67308bcb009a03540398caf06e2135c040861d1ad60d3c1e08cbb0ab633620fcc0d517322e5c10d822f045a0bbc7308bcb01aa13cc0c58caf00e6104c699824b06ca071c367808083170dc426b80810c42372433186bf048613f40fd84af0395002e7308bcb01aa13cc0268b99172e321400581e5082607a4117822d195e006c008820918b23a3c177826704aa127c0e6400b990a39845e580d509e601345cc8b9705160a6c14c8297186a07e410d822d03ba0bbc005802703163164022804717ca327c60e8097066a0ddc25a810500fa187c6e486110d7e125c27e418b804e39845e584b7041232bc6908d33082a0d9403e861f0c3a350431a803317ca010c7078c1c80170bc46428e61179601347478caf1a4234cc20a83650416316401684b700fa187c30e86211a8218d43318d65048a07f400581310316041c1678679065d082e7308bcb041609c45f281c719aa1b3e0fd86ce9d37198c1214e8f9cc22f2c026820918b2082c7478be48413135c1b8820883f30a5c14c80d509e639845e5804d03ce00640088073195e0dc426b81f918b2082601684b71b5d07e65cc8b9703f23a3c5f2820b04113a3e26b8e6117960dc47478cd483f3071c0e58271093a07e41774e99895212742cd4e93896e134c729803299ab00a4026807c81ab33546e486bf01a93a36028835a99ab3a4c7308081179503567498cd501aa334c2698e8c9d2f00a42698dae9d2b01fc30f8d4100653a4e7308bcb01aa334c1bb8c9e9d230e8c1a24e8f9b921afc746cdb1193d082610482ee9cff13f473bc6bf1c9f37240404e0d896a36be6e584fc988f134c1df8c46878b01a40c240d59cc22f2c06a8caf1cde327c66a80d5195e13747308bcb005e0f146cb418581f2383206ace61179603540278c350d1e332206ac0d500da19640c244bf8402090a0c2ccd51cc22f2c0c28c1d005601e430e80eb06b631b430f8d4101aa39f465d806d17322e5c64f8e7717ca12fc62c80451c9d12fe7308bcb005613ac26081bb04c2332466b83811b8d061606a8e7d197639845e58e7f097e335406a8e7d197601b47308bcb00fa187c30e86211a2203ac331835b18da36bc0c28be49b5f36bc0238c591d06327a6d7cb99172e327c7418e4f18b1061666a835b18da035403684eb030a079a1adc4df06b5061602180d50436090c0fd818501e236ba06ac0d517fd39c609884151a4114fe263853d84e6073206ace611796035425fc02f193d03567308bcb19aa0134747861d1ad612fc06a8cae897f39c46af449384ba12fa06accd5044a39845e5804d1d1e18743648e8d0c56035423d853d092614fa746ccd507863a341be8cba9d1f398403c8bca9d1b39845e5804d19aa0f246578d3b00e601e4636861d09be03ac35b4e8b9b9201e2744c0711a753a1e1d18e8589820d1273ec4eb1cf912fe25f81ba9d0713046ed439b87361432740c24b055d39fe7308bcb06ea327a73bce61179635ec73b8cae9cfb0df41444e7b89d639e61c085029cef34ec73ac38119912fb65f68cd69ce713e40f34d7b89ba014c01483bf1af539c67308bcb1cdf0dac64f4d79809a35e2736c16f199135e66bc8d5e841709c41054e6b86da13f2623cc47069d39a61a28d0909f9381603080ef01323812019c03304023592733c03904b606ea732c05b051a0762731c4cd039939860b68cc89cbf092c19082ae9cbb126c6994e5b861233da72cc11f19c104de09b81089caf01040328e4e9cab131c0e54e539a821aec27e400b80aa18ac31a800b01a1394634486150375082e10581c69c9f13b42638e4d83d2079c0e68c4f0395392e16e82149c3b019c70e4e4980ce34ea723c067070a024a6bbc2b705620a3446b43bb89b235da1dac3b5088e0eea34ac4e500be088c1df86949c0b139402f80eb1c0a075a722c23109e6349a721c2311a9937366e68d909bb30c8c1574699806a0e9c1eb869b0d3234446b58dd88c5f01646af82250c5d3906125827e9c7f13dc0f34e3d84a60fc206bc1f50959035606b800701a938ee11287ba9c73378c6c84d198972025c01a8205015e34641a24e37874a358a71ac16d071d38ce22e85e29767016c5d94e3188b2102a6bbcd77153538be22d83b09c430e8c1a04d91806a364270ac4bd068d384668483409bfb12d436e4dfb85a20ad26fcc2211b1937de2748502927724ec096892c9be701940494de589d237926f8c7cb057e1f726f6c1af09e607a40128251021125961fd89649bcf123c1a24de38c4e1a12620cc41069d34d60338d348b4f019c2d346d5820a1b526efc39d0149377654a8a9708ad))) (q (ReplayFast.packedGroup 6 0xba410a817b02ee3b84455492385ae0ba410a82190dfa3afc7628923139612ec28280271aca193436285151db23b4c4e0822511553b4e0bd81771da5248e225845507720b5c17482150dfa3afc2828ec502f605dc49184bb0372193436286631c5a145476c8ee31da6282a771c2250485248e4918a909d7f3b1422a844b13de3a5e1dc8b1712470eac45846fd85ae0ba410a845508960ee437e8909962e27bc1d58743840a22c238fc4ed03cd1bf6225845507720864020802705ae0ba410a871f13ae25f425c86fd139e079c26884ed1d7e279a38fc17b02ee081438f83ab12121d0c0768ede8e87242416f81e709ee0d74491853712351c7e10289990e2a2aec0f384f909da2c0c587805306e212c474b4715844622aa32fc22309be0144121865f03ad1c4e20e82ae8dfb05ec0bb822309be01440eb865b1b9203b429f89c084330b5c17482151d821c4c16b82e9042a05e416f817b1dc63b143a48219047208d40d780250e2a3b6407c86fc8e2b27ac38f8aa484333b140bc817b0e861c545c78223159e06bc10c47158e8605ec0bb80ed02f205ec76f81af0e2a0092770c22501da2702762cee11d8a27aa771c45508960ee2770c201040a2a9276fcedf044a08845694edf88aa112c2288a050446350a76ec17b02ee03b2764cabb0442282a760c17902f63b22389cec105ae0ba410a817902f61c4c10182051d92272a6e0c17b02ee03b410d8dc09d93072c0d684a100491c4e16b82e9042a3b24760844b08aa0ee43898d070e9203e476c4edb862e0cba3a4c17902f61d1c3a480249db33b641d483a513ad3b664ef83ab160d1d2e07a8d068e270ba40bc82df02f605dc11987430e2a00943a587131db21d1a38ac1770e9a1d2438a8ed9819e282c1d589c09daf03dc6834ed581f2341a760c2d705d208540bc817b13d63b0401281ad154a080438e4ec185ae0ba410a8ec9159e27ac0bd817706722c4c599803509ca017c7608aa5040213046b2864901d637bc6f5c1d71bd62872769c0f701c53b260bc817b035e00942508ec913d61c7c0e58aa49d9f014c26b8e0c9d9715645bd471f84021c7a764c44b08aa0ee419c8ec9040612ec3a48ecb13ae276c01d8ecf13ce135c1b48ed19ca61a72767c44b08aa0ee410187491d96275c1d28ecd8ab2277a765c3ab07522c1c2ad8b229d93128476482050e920eac0e58a909d93072c4e54ec789ae36ba3a1c17902f61d0c3a080249d8b080c4e54ec382f605e426981af1d7e0094760c4a103953afe4eb804112fa0ddc73f467f88c20c2c33f4643815a0602290c5190a4212b21d6c3cf015a060432183ac9d7b13242044ebb8bb63ae628584569d6f06c40d78232828f0f741cc41438286051c012427d87de10cc205423b84fa08ea75ac1f304713ace28f851709593ac62c5858f09593abe251849b0b353ab61cc839109d63482755c4ff1d530d541c74ea7889a10aa752c06d085d08ee26681ce846f08ec16e82369d4715247504e758b7239d2750c3290bf525a62c1858512d13a7e1fb81089d3b11142154e8f9a52312c1564e4f9c9e1b9a73ac141055d39be26581ca9cdb17446a74e6180de078a727c6a307fd36ae0ee8daa9c8b16c42db8e438a46146c2564e158dd619ca17ec2fd0b0e1772664c30f199102c605b80b10049332622e8cc899b313cc0f24cd78a920ca411a8cd380d608e21f9c3f302111a9e32386a68db7186c36d4cc98c0a327a65dc3ef085132be0358024993f149c6894c8589ea36ea636c2e3042131660538212986b16042ee46738b02353a17cc2f9015a060e08881828c8719cc3214c1d89ea33925ffc4050b312f9602381c68393131c0e44bcb898200ca5ccc4c7153301040e545a7870a169a29fc04d00f110660108e6684db13940eb42558b3616541258a9883f301ac72240d5805a360410540219c9e193a005c2551cc22f2c06a800b17da31b4028802118b200b403e861f1a8207e45f280330982327a0fcc26d001607e4036809901e2039a167c4d9096e13f2136c2551cc22f2c06a800b17da31b4028802118b200b403e861d01d607e404f821b1b6e39d466941f9995e03540fc800b0042316406a8bed18da39845e580510411095600580d51cc22f2c1b2809f1cde32ba04fc06d18a1008606a8e6117961064010836518a232bc1b8836f059e334a010c419004232bc06a84f11a42314421c8cc8804339b47308bcb013e307401580d500162fb463684e5083232ec36f821b04aa0084136425581aa002c5f68c6d09ca39845e58051013e3074015807f0c3a35ac1a8841501d6183c1458cbb083206340a6422d87f6385204fc09f19a6011c29f8cbb02a6332204fc09f045a30740b48cc8845b03540058bed18da13947308bcb00a200ac03f861d1ad635742388350831f12cc27e409f81aa002c5f68c6d09ca10647308bcb00a22e645cb8c85197608b460e802b00fe1b7c30f861d043634440758d6b04aa183c1a8828b082a173c66b8bff0042027c0c7814c97ff002c136c18d01d9027e009809f04da0732116c245045910667308bcb001601b46578bff19a60dc406a8bed18da13940348c3500a2020430e8d6b08320d4265dc0d500162fb463684e5186a39845e580511bd232125ffc0d500162fb4636806d195e13940348c351cc22f2c02884e7098e39b4642850306ca) (q (ReplayFast.packedGroup 6 0x242b085551d86275c4f789db005e1a2c0298dca9d873b0c58b8b3709ae3b1a761c4d31d8e2c0c3178ec314153b1e0148db10d7e372466a807d00a63b0c5074e7993c62dac595802909a6014c03e8dc91cf22c2a0c2c0090aaa3a6c0bd8ec713c62dac01484d3161636c435f8dc919aa04bc50a818514ed3b1e004855506f605dc17482df02f634cc27c823501da3b7c45e4e9b80123a6c762c56113793a6e74d89b109a626644be8dcd13413b0e16b817505be05dc07c8487034e05bc1994ebf80be1b72317c097079218ba74dce8d00113a4e20e8d20984310746104e8d8aa626f273ec9f7156203547498051009a2e8c56d891b144d39e635f8db09c17014c1a84deb8a0e3622673c1bf041d2e4e0bc817b1c150ef61c48b6683730e9c3d74009801206e410cc9ad040f05b45b341b98012086458989eb004e06e45528047040e2dec1bb83bd17262ccc6738b8f0d1637ac35c84f901d63a345674ce79dba08c46738ace9bd7134c6e68b4f05122e5e1bd8b6697270ddc0bd817700a6135c03e8dc901da370435f8acf0d1608c45c743bd80120864589802713d606e45528047040e2dec1bb84b5143a335430f861d1b922d9c68880eb0d7e364454d8b4f159e0ef427e4a4586f631421dec4d509ae2e5c599841d06f6312a103cb13040e0d941b58d3b1665081e58981b9154a131c5268077040e187c30e8d1101d608b45c98a451a322ccc6f58acf09da0ef42818b9b0ac60e421decdc7070e2d3c1de86989bd705ec0bb84e50d6e37aa68cc4c709d639e45b34a4580a6013c5998a7f10871a3c5b34207825e01f45b38a7f00a61a3c59941b99796193c6e4820716f606e4599805306d601f2103cbcb0c9e37241bb8cd500fa3a4c50e8051171e3b741188ace83732f2c32786871b92196466a8e83143a39f45a7412f809e01e2004c21905ae0ba410a8009025e081c4218451089600fc2058455077201040dc820516160eac48e8a4502ea205c16b82e502222444491c16b04fd210e103812f1349145604b80ae840f0b5c17482150432002409781b908aa112c0b68207076e14544d047438aae26f228ac205075205dc28a8842840f04bc16b82e9042a086400481b9040a11542258177040e0eac1dc8843090e11bc48f4207825e05b44cc41b9804e25f4020803f13ae3b144e5820713ce139c0dc89e3071a371a0dcc9c31396275c16b844b05ca11444f98287082206e2103c4b90d3a193c6a086870d7638dc4ef89e3071231444ed836909ae13f2097c0090432081c09789db0e86279c013892309e234cc1bd89e29247275c1bb89df1c6e0cee19d86888e870024103855713f504be10380090432009c68c89e709ce04bc1b78ecc825f009c68c89e700a601f430f8d111a8204bc4e584bb0e8504be013804713ae270c25c8345045a3b644f1812f13e51d0e7628d6513951986029817b02ee03b411889cf09ca3702103c0090432009c16b82e9042a248c3a1866100a6081c68c8a191dba08c456584e51b823a2e1b58b0e9a33014c25883711d8d081e1038d19161d349e745864e9a330dac37e420789620dc426b820719a919860138d19040a2cbc693861f0cc2090c10d8edd0a7e283a693c4b11a222c0c1d583770689346622a844b09e234cc1b2837b0772346476a8d269d2f2c3c6738aba9a4f081450583ab07d21eba68cc6fd16151d0e76c845508960edc16b82e9042a1d0a673c05109b23702010c0210415248e102800905ae0ba410a845508960ee4458855707562c8a48dc17b02ee242611880ec8dfb0eac68c46c78d8e1a1c1a2451588f2246a0dcc3fb04c2244a004c2e90a2a086c10c82d7042a002401386fd037225f402089d71d8a272c25c89088d87350433041b9840a090c33086c31a8238b40dc899900822a4237ec455089627bc1028e9680130ba416f8515046a08e410d8219004e002476286fd097624266b2864d9d361932004c2e905be145411a823904320b5c10a845508960ee4023821b004e0024484892319ce349a332c2431d161992693c9d706d63afa491c07d0c3e18846888663048608144eb89c3097208b41a289e313e63b6476189e709da04be1c38dc68013001c49180810c3e188468886130cc600244f7812f162d002602780530012090c10289d713b612e427c834513c6194476c40098a0a271c535820507560022491c05306ca3afc6938923166d3afe1b2892313b5349e10282430cc21b0c7168b03124713e414446fd804e115422584511d8a3b9c12186651b92020403c836500a63ba228ac2d705d2085437e8ec51d7e248c28a898d1a4e197c5454d278dfa248c28a898d05ae0ba410a82191d7e3b14013817b02ee3b9c6938eeb0c42198c7718ee09dd702040138455089611441b2807900a6013c6ee8a610282312a774c2891bb93b9e26884f909da2a54550805309620dc46d74ee181da280a28ac4bb1dc2248c16b82e9042a1bf475f85051d8a05ec0bb81b90c9a1b1433185151dc60ea477389a11dca2602773cee105ae0ba410a86fd1d7e141476284bb0372193436285150752198c771864f0486091c1118ee71b9205ec0bb8ee901da284a774c17b02ee03b41968219004e05d40bb8ee9034e122c5154ee987d201e40298d2b141d3b9e0bd8177140a2b0c772c0f901c53b8616b82e9042a1bf475f8ec505ae) (ReplayFast.packedGroup 6 0x1c0c07a8339157e0ba416f8233141e08843a940af804205e40bd80ed164e0ce4057812f835a010401240af815e2b0c4ef802105d20b5c16f820f03d6080407a82331426088445540ed95860084057812f13be0024272805f02f605dc0768a13012e37e41e48b530923154c5af412f85d20b7c07a8232815f341c56189df00420ba40bc82d705be05ec1198a1304421c0437f80250082083c0f582010f5501ee12e88ac8043194c010812f00f602bc004855d16bd043e2728d96815f22c4763810f0042194c097807b001202bc1e6869b074e276c24886128d372c0c1df8551162d184e40989da815f22c409780af13b60dbc3298009004201ec6cb84dd1dc902be0108653025e01ec08783a711622c0c1b780090aa22082003c367006a0f5c34c869b000e184c057410f821e22c609780210ca63ba403d410f825e043c1b78375160519862a88b36821f04bc087866113b5204e1df89ee8cc3014c76389d700fa187c3108d110c4e0d14178848f13de365c248c3c10cc22702087c653021e124416b82e9036a083c6b488b08923194c010812f00f6002422a844b08a2204c6ee8d7b0921204e0878653025e115422583b316ee05ec0bc81ad02ea22c446d88130e620e440128047037e28f44658111087e23aa4a3cb17128e282a5bbc053021e00a403e86210cc61154329844b076605ec0bb879d1c52040a4a3cbed157520866bd8b168ebb014c6ff42f1877e0f5a087c0810c3e0804014865300120084097807b05e21d746bd810f09231544554410f9af60cdc68881fb005211540ba844b0766154458b8345092212f45cf8dcb021e29423aecd11040207ec22a817508962a541d98b03066a0d1424884bd1676372c51e810f902602a408742f18ca604bc22a844b00a6013c53783b311b605641c8407b88aa05e40ba844b02f6279c4d48b4b165e00a41b7833700a60bc403d8201154206b41d98393161e20843ae8761015200940238a491c02043e6888611021e0d0a03dc9e713522d2c59782f100a60dbc014845502f205d4225817b16ee2a840d683b307262c3c41089190ec2009402381bf1492251c088807b1afe0d0a5bbc2f100a60dbc014817b02ee35ec03e8e9516fe187c24786130a2a28646e080ed04622b2a178c3a7161d04be010865316ee2d2c4d489e702f605e419c812f035e009401384f9161e0dd45e58aa1008e29241788a7b1ce20a2c20942f189f20bc45b14e71809e041403d861d0c6a39c2686c16f15dd2f2e1ba8d0d17953bae2a98b8a968f2c2c1ba8b4696ef002469d83810aba2dda774cd2b00113b9e0a081729a5715744de412f9a5604bc0048ee1898639ec4d24d2b825e002469589cf00a23b84763807d0c3a03ac1ad8ee58aa227ba771c07d1b0e0d6a770cd2b0ca6277c1ba89d69a5704bc32c8d2a897f12fc5484ed595860dd455d4ec580a218c41ad4e8396a60dd458b4d2b825e00242a880290bda014403e861d01d60d6c3198b6a8bdb13ac2f68ac69a1b3434741412f8ca600844f389a916962b2c587805100520e9c1ba807d0c3e187468880eb068a123c35b81d7025e2862329c0211d1e3b644f38b7f135200a47628d2b1daa2b2c028835b0caa196c6a08dc900fa0d945ab8a190ca62e4c0238b0f17962a8276ac33902f205ec0d784f9004a011c5878aa11796193c6e486531daa2862329c65319a934ae0108ed913523b147478ee116ae279c50c8b7f14922c3c7718d2b15953b8e19a8097009a00a40d5835b0caa2d8c3088279020a29ea770c37b16c53b160108ed91d1e0ba416f8b2f1d8a008476c89a91d1e2dfc4f3817b02ee2c3c1b5862f1dca286276cc55f00113b3e4e78ad3157e18bc5024ecd846a3b72763c029005e275a762ced504713a6e5548a951d2f13746cb4e938cfa075a747c555001139f60168029139539e61b2836b18a22cba6e5c047047534c607586b7143106161b28c5116460ddc1b88184964726741b48998804300845918b5b96b626841b9899896b70ddc1bc8b06964700840048ec500120ddc2b08b2296af0ba416f817b02ee03b46988288956b1a2c6af8a0a948b2dac3458b0a830b2c2c5228b02825f086c76e40219d3600240c28dcb004204ba484cb0304122a42097c02909f605ec0bb812f16062c1c26b8d971af60f0458b8a0b12123a5a097c029025e3b3c59340219d3600240c28dcb00422d1c585812f86763642010c4fb030a002474d8dcb004215b40148ab5162e134c73b84fd09662c6c5ab8a6b009e04bc30e80eb06b62aec0048b5b163e17340b78ae096b71074311843f18952d5e0bc82df05ca05dc0ae841f029a2b8474785cd087e188c58f4ab59cee1a2c6d884d109aa3a4c5d1402180420ce401485070aa613c4040861f1b92344435f8ab5035a132c73c84ad164636446d8822d09aa2d5c2ba8b5a9cf305e40bd81ad004a011c5208d911471372e6e583391cf2272c25b802d0102187c6e48d111a821afc0dd82cf139e06bc4eb8257139600b425b82d708960d1c3458db107f216144f784d109aa27cc28385531cfa35642cc4e799b960ce40bc817b035a132c01289d7004e011c4e180810c3e372468886bf045a1a2c6d889f313de135426c850713ee273c2ba8d889b97276c26b805313ae00bc70641859d3600242aa81851b9639e2761c9cb13b6082602982089b97)))) (q (q (ReplayFast.packedGroup 6 0xc44c0806b01a612ac10a89ad040a1d0c4c882e905be26c411a8714895734ac069420b844638ac1ad40d3804200c44c0806d133a01ac4c884e512fa26a406989a106da37344cc40d3804200c44c0897d01a6086c25540d3930201ac4c8804b00da267427281d70cae198c06989ad0022082a255c17701f203a2018c97d00420044018899d00e6264411084ab13522a6c32b866301a626b4105c20b048512ae018899d1dc212aa25fc2ab051a22ea255c02100622674039899104420b7c06582e9046625f416b8215135a081445540d3840a090a018c0d312fa0ba416b81770062083c4c68201092320a406788b2806312ac0698225136200840378989134a0cdc4be80970196012c24889a909ae058c4c28105006212fc4d0810307820db43828c40897f034c11289b1069212fc4be44918042004417482d71caa154410a40d392fa124417480cb05be08e40698349097f26642aa8559135a26a459186fc841707ec10540d3804212ac24881dd00de26244d2833712fa025c065804b02ee268408183c10f121c143ea80d3024e18b4308816300622612248c0cb097e26840818490897f0084255806f1312269419b897d012e012c2438163130a041401884bf0c2218b406983c91362156c4de44bf82ee1d5c2378716895726941a480cb0042056403a449187821eea105c2011cde26320dcc02b02c2270a046cb0b16c60da459540218372023401082e905ae082c0d6820f0e3a1a6424882011dae06bc4e782df1d6e27041108720892305d438584a7035a272c056872f0dee0f7c69984910e55082e16b82e90042082c020820f011a12ac01f816d020212fc4e182010f2112fe228844b007e102c02084bf0402278a25fc2d702ea0b9445a880d0222248c45644ab808205b454e420b82f205ec105802489230da454a420b811a008408086fa837306e4747808c837306e4046802104163b5c0dc8b7f05d20b7c11c8a19044a06e45bf89e7011a008417482d71da639cc0f38a19165e2e4c1e48041041e2a84100890a84172dfc17482df159608d411181010f2506e676c808d811a06e42488008815f135c6d8408d8956184c046836d06e62c0a046c613095602bc0dc84f303ce086c046853103a2082c581894709ae016404b83c11c35082e0bd8179015e06bc1058025011a1154225802107660e9c38180910ec1082e30984ab015e11542258021076606e45f6808d05d20b5c020820f097e0e9c6c886850d12189c30a83d70416280c1e08a948c2702bc01081af037213cc0bc817b067200940478d32897f01040ba8699102622ba255c009004206e42a8816d16c502360dc8009011a15444f3408d815e06e45f689c1004206bc4eb817902f60dcc0468041004a0ce44ed83c10eca0244384408d835e275c1b989c102f205ec04680250672276c178c3c10e650236046817113c5023601f89c313960b5c17289d304fe096c464808d0f2906e63a88021015e06bc0bc817b05e206e44ef8b4b09560ce47398025043601040f5864d041512ae3a881b916962d4c0108b0713be05ec0bb8b2706d218bc3868a128373008405782e905be05ec0bb81b900822e4c3a041b9804202bc3a882f108aa112c0d783b300120ba416b820f0956009c01f861309f239cc10d86ff097e06e40468d32897f2c3c54884bf0d86082a37fc9e713ae0dcc3a9461388aa112c1d988b30c261bfc1d381b9011a24641b38373165d1bfe58183bf162d12ae0bc817b004a1d2425084ab0a5e1d342b683cf0c0a1d3a178c1fb10420bc437f482180823b02178c69905e20dcc3b3c9e704022a82178c1af0d3205e40bd82f101da0ce40128027007e1d4c1008aa11552134c6e6475382ea272c4f389ef138613042698dc50d161aec4f18d41070606ec088881085e31a640bc817b06920bc44e589e713de184c260873311ba311c0128059011a341c4e042f184020e9c5508aa91c720bc23a8c021015e0ba416f817b02ee13b43a0c1e704721c3607a80e48dff277c10081ea8d331d4c4eb4007877e0e9c00340af815e341c05780f5004103b622a844b08a2276c1008ddc815f1bfc05780090ece03b476f85510ca61a64105864f0d0e364476446999432088456546539516088450140ed8ece0b7c174823305ae1bfc107817501da1d0438680ad1ad21d42076c0af05be0ba41198653004211540bc844b02f60ecc076869900491d9e16f82e90466194c057802113b6273c4e08221067205e40bd86990e42009234cc45508960ecc3c9808d118222f41e688be8ca702bc17482df0ca608cc34c89cf13820f0411088c08d330b7c17486530466115434c82d70dfe083c0578021089622c41d98821074e1d9c5af8201123202340dc4b5f95162fac50184e50782025c1108e1a8ecf05e40bd80250e921d9c10083c1140522c61b388219522282c55d8201078208844854813811a1eae3b6879d015a1e423aac2e905be3b3234cc6530d311d4e1008a908d330ba4004845508960ecc05782df0d311d2e26b836d1b991bfe057802100121154174817905be112c0bd81ad00820ecc01280ed0ca61a6611986ff0e963b7c2a887531596281455d836d0782016434c475389ca088450583671b9a28623a5c7530eaa0e9c380c3c114151bfe4e789c10d370f0411087548ca71d2c01040ed867200844ed8b03074e) (q (ReplayFast.packedGroup 6 0x1f434d822911561a641bb87668e872b2c569868b15751a6e50c8377141510965098a7313be2b0c34d8029012e10923a0c4b30aea289234dc07d19aa06e2069c0210022002426581cb03f60b7c03682e900e608cc03b869b1dbe1e4c06981028d370084036853f8012155408180a8877b01141de440185d20b7c61f8cd308010ef6265820d039501d60ba817b004201d46ce42f181f602140104219802200f40104207875e3672093c229079224ec42940758a5202fa004c00900ea2d3c0938b7b070e2d9a093c075169e002409383bd1359049e0048075169e049c5cb8b32824f002402984d7162600bc1b2803380fa365c30e8d6b08e2382a004cb130012049c03289ad005e01ac50e8073166600cc0258075169e01f430e8d6b1abe2e3c10384d71d95081e004812700e62ccc0358a1d006601944d6802f009601f430e8d6b1abe2e3c6e486bf00ea2d3c2ac8db116f5049e019800900962b3c10389ad005e049c59984e504322b3c4d68b3316ce012c0b78e2515e5049e5678207135a00bc0198009009601d45a782e905be01b40388a1d046629fc110807d0f6e187407f8127012e27aa10cca7f00d228746df86b68067081c4d6837706d600bc5bd8b3316ce0bc455284c10012007c00880ab159e2a940388a7f00da287402582e905ae0844110821913d6025c01981270c910866004801100ea2d3c0ba817b01fe02fa0e9c221051a14fc6c381d2825f1eb405687c88013002403a8b4f01fe1a6c5bd8b13096a08645998c51171e04bc013803d135a0ddc3a0834507461d0a3a0cb131a221aec345412f8d362dec10c8b3318a22e3c2698339162612d40bc817502f62e4c05f80ab004a0a240fd8acf035a28745528057045200ec09742198d362dec58983690e862c4c1d1869b16f6086425a802f0e820d123a1c2e905ae05d40bd80c1018a01141084741805e1d7234dc00900ea2d3c34d8d3d166603fc6838a1d079215645c7472f86d60d3a34dc075169e1a6c4d68d3d16660084589836b01fe1f9234dc009025703f401e8092815705e40bd81af00e6009203ac075154a2c4c26083cb089611541d8812b143a02ac4f5817502f61a6c4d68375009a19940fd80c70086293420c8af302de2d9a34dc2e905ae05d40bd803d0422031a332c4c1007612566c08d64825f3a4c6b2412b80ea02ac4f583cb05d20b5c10880f108aa05d422583b1018901d605589eb079611540bc844b02f606b4022812b159e04bc03a802516260ec419c8d9d1666017c272849501de26b40178dc0892b02ac4f5817b008a05e403a81ad004a0ce4599812b159e0ba416f8a1d04661a6a03ac0750cca29fa03ac495166604bc0958acf05d20b7c092872f143a0f0411980751b091cbe03089ad02562b3c24a8b3309ca012c09780ab13d605dc040861d01d6075c10d871781e203a2332c495166604bc0958acf00d2358450e407585d20b7c06583c1044201d41198087126d12560388a7f00da287403389ad009604bc0958acf05d20b7c0bb8233044220ac45e8357118604b4711412f825e26b41b78379166634645bd42f1898e39ea097c12f00ce0bc20a6c171050504be05589eb008a06b40bc817b092a0092095c12b029a26b4032812f092b0ce4178cb1306ce2cca0a6c495025704ac035806500e628740a68a1d135a2ccc589802f1af22e3c2ab8b9a829b2ccc5bd84d7135a0f041e588dd1b2e0e5c0158163149904ae095817b02f206b405589eb008a009419c8b3305e22872095c0ab13d601141e5844b08aa0ec40788d9c8157029c0a68a1d0e2e1cbc33289ad029a28741e580a7001200a4028807d0c3a35ac075861f0356115422580a7076e05d40bb806d00d22ccc53f833709ca183c1a8812d025620cc40080ab0c211cbe567806b00411c5e332849513591c560148bca8ccb053450e80a700c20022097c17902f604ba0a6c0a7029a26b433283c11666019c00446658cca2b3c06583cb08aa112c05383b705d20b5c0ba82df042a08cc110881b127202b44854665829a26b405380650011053606583cb08aa112c05383b705d20b5c0ba8077029a008410a810300e61994599414d829a12561ba8b12829b025c0268acf029a29fc0148cd5084b18741108126829b2b3c014804d084a335430f861d1a22125407581d90516053224ac48f1bb62c4a212c36f06f22ccc4218b7a829b18746b5804d02f205dc6be8b3300e20534212800b01061252386c22909be0f0c6c6449582ae2bca093c1ab0c5603ac0eb81d301a21254093860a8ccb0f04332470980da3b72382cb5b1c1a2c1a381cb5306b62b0a37fc3030bbd1be61bb8b0a8deb19341e183c1166d1b0e0398e728ccb1dd43d880ad0fdd193622a844b08a2284c6a183bf141d18b608180ce8c2b05d40bb81a6848f00840428102815318542a9802100960b5c0ba82df02ee069c1968333058e05840b58795006227ec0ba876d0df21bd401480790c3e188433182470f3a14a43c880a90c22043452e4247815a091a30ac553089612340b68614819f05dc3be845505d20b7c225845104721e7c3c980cf1426350c76f83bf00e6283a30ac44b0aa612342a884410f362d6c5c540d385ae0ba410a802100e601b4025855501a63b7c01486648c273b0c4f344ab86de35ea069c0210096273c10589ee8063008417482d712fa) (ReplayFast.packedGroup 6 0x1a2c1168b9f18422912271ca91096e2c5c2698e7e87cf0114021833900120f9c5488a39141612dc026807d0c3e37246a086bf037613f413084d509a62c6c58f853f162d0f9e0228043002a0cec1f38e771a8212d41a383f9001236c426a8491145e29640dd82570b0a295426485c4892336c426a868b1a8212d41a383f909f20ce4004822d0c1606ec12b84e300120b5c2258b6f148a12445b9460b95522ac4556853f8a0e15d42648d8889c735041fc84b509f20ce400482d7089606ec20c825702de2bdc57d8aff0923141c2cc86231ab10f7e07881771b350b3e040801d01c601140218015039e00ac6e486bf07be0b3c6e486bf0c3e344419c800915761d0c519850709e208b46d88ad709aa132456d857509590b3e6e486bf059d0f7e5488a8b047712d426c84fc81c7073c015833902f205ec05580e3074608ec1ef807d0c3e187468880eb1ac62a4455d81ad0da200940368a0a87bf05e40bd804b00a200940d68a8a847700740e780e300560ce405583df00fa013411d807c87bf0e8c30f8dc91a221afc6b182cf157508ee0bc817b009601440128a0501e21bda071c02b067202ac0e7801d02ea05ec0638d9d03f6038c34e864f1b9201f4028804d01e22812071c00902f605d4063820d067202ac545805109b201f430e8dc901d61afc3688db71b62038a0e7c01d03730024019c02f005a00ca071ca0b04361c22019c3bd152100ae00e8009037200cc013802f0056242451c84cb041a073c11d82731636173c570403380660f7c00480e300a601f430f8d1109220e8c06a83ac8923014c03e861f1a8200240ba817b018e07ec106869d0aaa07aa071c00902ea05ec59383af040e03cc0638a0f03f608340268a9500fa192c34e403387be00cc30f807d0096014c02680e301e2283a019c00908aa05d4225845102f634446a084911ac60e8c06381fb041a1a740198ddc892300240ba817b12122c0c10684d7017e365c078870081c705ec0bb805300a2013455f8a0f0462038a1efc04500860f7c1f3c61f01010f7e4848d411a22002425a834707f200cc51e8a95045a06ec59d8257099202042cd8dc90aea1afc59f84d51b6106e600e81b900662cdc58183c79cee1a2a019c05309ae00ca1d6c3af160d06e6004817502f60004013802f00562c5c58189091472083411d80c716360ebc2598c47160d063e0798d0681a7083406340d180a200440138dc0812f1b3c03e401d8042012c069809700d600741f380d1139e00a403e8dc90d7e1d0a068c021012e01ac00e80d307ce03447638021009601f430e80eb1b6e088c010804b09b201a45418b6b1bd204b60b78af681a3008402589e715962dfc0148ee2803b00242838021012e01a403580d3009615542a981b9003a2d0c068821b01b60eb4010804b01a6025c035806916860f1c4f389cf025a135c6db857501d627cc35c818e878f0084069804b00ee11540ba844b005201f4310866307660e4c3f18771015a090a00ec02101a6007400f8077001205d429084ad0996148c1c983e70c26204445780ad11b506e6004855509de06e459789db157e29bc5938b3f00520de46df8dbc837304b401481b9075a2b2c53d86af170d06e6268837100fa18746e48d6b0d7e36c40dc8a6514e6138c54341b98d5a2c7a096c9e7138e273c4fb83710d5d034600485530042025c034806b01a6012c5a180d10052279c4e389cf06e2135c6f481b913a50346010804b01a6025c03580690012154c5a180d1075a2b2c53d84e51bd204a66868b6281a3128c00485530a0e008402582df06e2135c03e8dc90d7e153c27e85f9096615d45d6409781a6025c59780d10012154c5a140d193b6283c59b83df19aa372435f868b1605025e04b80d30042012c068837109ae04a4096802900fa365c30e8dc91ad61afc24883c7156a28821e3c04b00de27fc3568a2709ae0024265801f0a62141c1e38d890e8239aa248c3c107920f1e0578b070012155458b412d89ae0dc44e080810c3a35ac1e3834e82530dc4010804b001204a401489c1139e1b2c6b089ef0aaa277a094c02106e2012c00484550896114403e861d01d604a4502835b1a86154c515412986e20084025807d0c3a03ac26b83711b2e0f040048a9b1d9e155456140ed8746035625a834481a3002450c89e7075a18bc7758b7e812f034c010804b05d20b7c0bb8d8b1cfa0f9c03e861f0c3a35046b580ed066e035410d823303ba01bc0688aa113ce286453d81a91d2a080404b8611091e20a4094835081a30cdc010804b1cfa01f430e862b1ad6135c1a882091406272c530809701a204a409687250c1503b659780ed0d3a2a521f3c3ad165e0f7e1bb8b0281ab362c069817701aa0eb40768a0f092222aa1d6c3711d1503560698e7d0a7e115403b86991b16008402581750896114403e861d1ad61d341d680d50e9e37721d6c793101e22ac45e83e707be0bfc46283ad117d03566c58021009605dc30980d50402124450c474f9406357c554474d9cfa22cc74d82010c251d261e48d968a7f01dc29f469b8aaa002234cc0210d320022069c02100ee002403680d30d33040c054c0a9019d034e010807301a60b7c03682e90466012c00485550d322b2c54589cf0d362aea34cc02100961a645bf8aa913de2c5c34dc37701a91a6673e8d8b0042012c1ad865b1b92))) (q (q (ReplayFast.packedGroup 6 0xce19c802b01563b7c16f82e9046600a41b282e500663b545a38e83187a0ad404b8375141629ac58f83c3018f0a4c4964097942629cc0e9816f15cd00ce004802b01a100a6004801d0abe025c015800902ee00a406383bd152a2c0c019804b009a0eb450740c78052033c1ef8339005602ac0638051009a2812063c339005602ac0bd8179019e00940d68029003a00242a880c6819f00a400e8009067200ac055804b00da15441de80c7818e033c5838703005e36fa063c17502f62aa458b802d0cca01f40fd861f018e344474340cf82ea05ec06781fb018e0e8c087835b0cae196c3138dc907ae01f41e1802f1415043e5458abb005a37fc74240cf84162a2c3328aba8053033c01580970042043c0258009003a01dc4ed802900fa1874075812900d62afc1ad866082530ba416f8a0f0206154459b86f5047238ea067c021003a01dc0368103004200242a880ce821f012c00f8b2713be02ac038806d00522b0c53984251426074c5734097803a043c04b8029001215744fd410f8372025a069c02d005e05d40bd8ec715220ebc069409780a600ac004817502f6043c0948097075e081c07980c703f6083403e861d1ad61d3c3328a0b1abe2c5a04bc129021e014c1a4802b0012025c1de83e700fa18746b5874f059e193437a8d5f16a50b3e029807d0c3e34440ba817b1b2e0b3c26e81fb018e0e8c7428b1687cf05dc03583ac812f0ba416f8177046a1c5c20083491b2e193437a8097158504b600f8d92821f002400e855107ce002400e810f025a13742ae8ba6825b115422584511b2e04b46a183c116a60e1c5b5412d877e0f2450983871429043e029807d0c3a03ac010806b021e04b41df835b15860e1c563412d80a601f430e802100d6100403480eb15a62dac0968a82880313742728ad287cf014c03e861d01d6008400e8077001215440e783e700d601a4381818501d62b4c5b58a8309ca04b6732812c87cf040c3cd41cf8012157c00e410f821e365c26e8ad28057004400e82e905be00ac2768129039e04320c7cd81031d0eb60788d9a859f187c30e8d411ad60d3c24784dd1aca2aa20e7c01107be00820c2c3bf1d2d04a600e8551001100ae094802b001200742a8801115762afc1b5802715a61d5426e8749140904a60158009003a01e42af855103a2009c0088755012e283c50986951441025e02881d100fa18740758d6b06b61c0c6be8b3680f3157c03c836b06ea2c9a03ccb0306de2c1a015c01100420074004802b0abe18cc0288043004e00245a3807900fa1874075835b0aa2294203ccb4700a200241b1861d01d60d6c2a88b6a805700740088021008a00ac03c8097025206145858a9d15d6130420c418f8982399a0c2c451002206140044129803a00ac03c84eb0251061668e8551080210ac68f4129802200840228043145e28e42608027003a00240ba80810c3e34446a08e851aca0e8c0fd8551018a004401082e905be03c4086c23903cd038e0088d3a812f00443194079803a00442f6402b8022196400ec07700120ba40ba82df003a00ac1b2809706e20de41bb8b5b0df20eb458180e30022009c0218045030a28e45488b1716ae08e425b8a0b009a089440780791d8a187c30e8abb1a8218d427c8c4b19e606ec3288415051604340988a6a81c70ce4004817502f602ac10380c7157603cc0fd820d09b2282c54886b7005a19f434e4097805600740048b0f06ea2d2c04b80d181fe081a04bcb6306ea2d2c1b58b2f005e0d9417482df0022010c73c8a4916fe2d5c50c8239009a01e4762861d159618d427c8c4b19e6194420a828b1c1e29ea015c02b161e00bc0718acb02522cbc04b84e500a201f40688d310c39025e01580e31596014400e8009012e0ef455041298056038c5658051003a2c3c017800902ea05ec094801100da025c50c807d1542187c30e820d1a2203ac0638def0746379a094c339005600740bc817b02522a840d68045004904a600e80e300562b2c0288b0f098204a404b40e38056007458780e3067202ac0228aa1098204a60218a49083204a2071cb0f005e00240ba817b165e014c0718aa1041a011406380bf07460ebc03e8b4b0c3e34441a280f1091e28641e08d9681c7014c5878097008629242608053005e002403e84190c3e18745778d111a8235ac1a3822d03760fe45c18b6304ae13242cd8575170e1ab40ae8a7a812f2c3c019c4c1005e05d40bd807d0cca187c0fd8d111d22031a015c01d001200cc0718097005600242aa8b068057007401580970672063c055804509c5063e00e802b01c6025c0c78abb059e014403e8edf07cd063e025807300da01f455d86cf1415025e071802b003a00240ba817b039e063c008804b00da025c1d78555018e07ec106807d0cca194c1f34097812e2b0a0c7c1cf01c600240c785551586014426c869b1b82025e04b8a12831f073c25a80e3003a0b3c76f818f009a01f41f3c61d1b9203ac35f8db70e85063e502818f0677014436e42cf80ee032c683818f01e6134c56180510e09073e00e802b067202ac02180e3001239dc0e78a410d16155452841cf80560ce4055801d008a39dc0d780810c3e3444248418f88aa112c2288d43031e2d4a071c02b003a073c07180110086011416783e71236138c25a8e770d1636c45548a5109aa10645d18af70676) (ReplayFast.packedGroup 6 0x1bb433782270ce11d8e3598d4e8ec305240c8475d89ea16fa199c4f70b7d0c7e18f8332873715041cd4757889e112420542cf8a4e0b3a3a4c4e70e911d56675832e8ea704f46d547518612163c29585e48e9f0c0c0bf46af86061aba3a6c24b0555123e031848e8d6f0c0c35b40298052083a3a4c4e906b91d0e27b806b03cd1d0627485be8e5f0c0c0bf86471c290c7618e83328e4b070404b471780ca38fa301c06503d10cce30183328c430ca4310470d864e338a178c52305e11c0619385490e02182a384c3a90bbd07e619581f88e0b0bdc2ee45f18b720d7228cc4771131089e11385f0873714641cd438186120e0413f46218a9a152c310422b88f225ca055c32102ee04e405582ef045601d2381c33d1ab11c06194854d046a196627b845083f319640fc84508bd314942f446f98bfe209a37ac13f06ae10b2369c11f049a04ca368c15500ea069a367c1b30c591b2e2a480c88d6f177c67f81ce8d5f1b8c31f81cf0bbe029c2878e5a881b176c0f882ee859b0184049413382660fca14ac43507de1032113c2cd044e0a52356c179049a338a34cc3030d3205fa326c0e10c991a6e0df811b05091a6667f8d4e8d1f06fc6cf468380de079a33ec595050519961fd8dc48cc30c5418b88548cb31a0c369806b00e907e60fc86d300de064232bc2bd10e1194e17182d505d2035a327c2e305aa0a02326c0df0049192e08a80248c87093c2bc463385020a0c02381ca8c5b0934012462b9c6a0e4a310c30919c633e412784ac8c27028404c83b2883316dc20c460b846a170c11c40d799f2035c17745ed862e0c4c4384577862a15da2f0c06d0729170e03581e88aef0c4c498455582ae01d22a3c24f05dd14fe24f849b0b85138e1778cf903e212b2248c5770959123e030807488a30cac1ae44258a9a12b210bc267042d10662d884ac880307c41cd43e7862633b21efc57b081d0f5e2a5839a87770c8c17743af83e214321d6c44d07610e06171821684d709ac10b434f84963762178c30903820b3e0f6821084db150c2a384ac803b0db400e424789b21b62116c36d188d086626b8e6a841b0dcc6e6420780a61cba0ebc3251ce9074e17f8642839f0c0c0c0403180ce00c20dcc03b1d0905d602f826c825300e4116410f898e0732086c05d0d59038e66685c90b9a3202069c073189503461978ceb0c85033e22d83e10919031e19585f8815704e419182aa815308d411c8099195d025e1848c6d0501023617b8c34810f14b42f440758656064201bc0f11ba100ce0288db680630dfc0954021883a170200ec05f188d002662281d68007000c00e89a505e2002410c80750112007401880210066019c046879a806700c400485510042018416f806505d208cc76f879280630864054402b82aa10aa00ec16d0012000c0158365003a26641c089a9096a0ce401980ab004e00c40218985008a263404b89b506f600dc4d884d30d16371435d83f91a8206ec12b85990bc215b201bc0031d1a0022019c999070226a41b2899109b20eec6d889810d7201b4075803309e21c24690821b083e075c02d8988806701b43aa402b800600cc01880f10006002400e8033005626a406789a10d1e262419c82e905be0b944c08551136208e41e182251a7630f403989b9056a031c4c8402b800600cc018802b01fe2d6a019c02b000600c4004801d006626a40438b5a806700c407180328057000c018801d001200dc4d4802b01c62604018808713420ce417482df0156264411982210aa226c41e18936806f000c0188999003a0ce401b80ab01a2264407883bb130100de25a8011006e1aec34584fd136213546d3841d137103460018031015300cc004408785ae05d416f8177010d0076001800905ae05d416f817702da00c400e8087890e03fc0b78d2f034d00760b68003010e00740188b23133212d44ce84d7134239ac35d86b91ad602a401bcd41008601144c2898d006e05bc4ca40a9800600c400480d100960d3c1e080a881a303441e083df130103460bc817b0ec61d94012401d803a000c0b689a8819f03fc0184097845a0984728408786ca00740018009012e021c4ce89a91322017c0678555133237f44d840cf810e00741c940a9806603c44c040878712033c0048021010e018405440cf819e002204bc009012e019401080cf807a03ec019409786ca0074001800902ea00c44ce89a909ae0e4c1f483af0066266406280451b6207ec4c686bb1a8201e200ec003001200741c68d2a80f300ec2608d64803b007427680090aa2157c0018078803b00242a8855d0abe000c00e802100f2025c019803d137901e60b68078812f26f401082e905be03bc086401d801215442af800305d20b7c008801d0066025c032806b133a26844d88999130208e437a8367044a24da04bc0fb00f326744d089b1133226441b38694806705d40bd80bf005314a4060401d8012154416f84550abe000c174844b00620184032823307663b7c014801d0f6d00a60308246803b1ee401987bb079a2d4a001c009003a00a40018078806705dc07487bb0dea19341e48b268007007403b8009000600840368551039e18b2001c02906ca0074001804b1a75000e001802b80da0f7a001c009003a154419c802b015600a41b2801d00063a2401940038012000c01780d315762c1c505870d162d)) (q (ReplayFast.packedGroup 6 0x2dae0d684c712752d7e1ba836505d60b845a68b6516562e2413c8a7d16be104c566829316062d9e5c088bb846a088c45d4b5f96560b841738dd705692b4e2ec85d709ea2b4a389c4130e26034a5adc55b168928fe0a78a3e96af013c56d4b5395e22b8c57e8665146d2d3e0178e369457176c2ec833914552d2e5488af4968f156c4df4b3788422cda5a1c5db0bae13cc2a7823114360f045a68b3f8ab62e3259dcd09163d2cde2ec85d709ee0aa42e34b338bb2175c27b85bc965f2b2458b8ad91656172456e4b2b8bb2175c591475d8bb2175c3ae4b2786d204a2591c4f5083a16f258fc4b506ee37d258bc5d90baa2c5a58dc06d01cd0d7e27e835f14a12c5e13a894e878b02641e24b13866236a2587cacd0bb60bac17085d70466286c2a78d61160f13c45984b038bb60bac17085d709e2027c119854e95ff2b340288ee317012bce2ec85d70b7a16fc20a828b15e52bee1ba8b2915ef158c5a24af39b422932577c563137d24ee2ed85d9067224ea573c5db08a60bb42248b21160a0ce436b4ae19bfe37d256dc377186d2b5e19c85db0bb2175c0d684ad099a2b5c57085c7083a2b6a570c5cf17552b6e2ec85d7089e16fc2154ad78bb2175c5c485c7083a2d92569c41d0b8d2b3e1b8837716092b2e592836b137d1d062ec85d70e812b1e586837316912b0e21485c0957f10142ca4abb960217345d8436d95760db41b98b0495772ca41b48b0895072a0c5764ab5965a0da45864ab1899a1652556c16d16c92aa62ed85d709e2153a552c5cd15d92a86277854e952b086c2a7423b952a2ae411d8ae2952b0ce42ed84530bb20bb422481ad152a1b5c25684f1154217345904aa18d162a762e68ba495372e443458b14952b132c2668a9509b2173c56c4a958db22a462e78b949517135c26c8ac0950f154c5924a838b9a2dd2511ca831422281c75f8a22950735ac0758a9b15aa357c5604a7f96622c441b589aa94f712d42598b1c94e7080c5e849d380ca274a004c4d9001118862eb862094df0af445a4a6b805e12e41a34a65871204aa24ac2030929298622183ed07f23882172c2e505be0aaa52ec28b0c1d295652a8cac94b3096c12e8c1e94ab326c1b38cb894a3014403f4a4d89ca363a363c3ab006a1b1c7164a49840601e2522ccf503b5290622c843119c1085e18482e3042d17462e88704947b1a5c33d497d85e625f23aac2fd0b0e393a099c11702650f5e0fa83d685d30ba4001850f05ae0852054c7b1015104960928d768e4b0bd43aa441f898a1c921b0c41f06c1283e18c8315062624ca4efca0f13be28e65db8373178526c64d88bef04462ff241dc46d08de20ea519c24b02c6056414182d1055d1d563aa8180826f045409b478f88da11bc3c7430199fe0c0230bc3170c2d28be10981c10a050d860388360945713e425641f783ee1432509ca0f176e284c5e14a2789360d82512c30b0bd5288616d82d1050128560d68a148d1f0c24108868f042928162368a04943b0ddc64643bb82ee0eea068c2ff01a1286617a8180941f283c648836b194928560d8821094270da45dd4a0f86e20ddc6444a0b899614ba502c7f507a61fb209bc3f7026d280e10181ea93ff05043a649fb840608045ed49f7898a131c14049f39846320c1498c5c93df0c2c75885ea93d711b43d449e784960c94155424d89962a6209bc24d026d0fc616d83f089c70c2427149e387ea16bc21549df994232c41b88bbe8c970b6c1688286807f00fc325482f90620af441749db805e3b124ebc06713a7010404949cf80820b324e5c18d02e51e163c08784938f0b8c16a8286812f0c240e084c50422025c1718161050d270e09d843908512706034806b0e9926f60b7840a9373048c3cc462d99f218b417749b1844a088463449a18946126c2ca499980d201840b9408d811a0bdc67647818efe08fc3c04829905608fc4144793850615d433ec66f0cf91a5e34b847e82471e4c11f87908037006c00881228bbf0c0c31f86e3039e177c053899892eb16144d0494f899a165a49cc93912ea253a49cc5831361063e017818e8923004c49c433d867a124422b45c58b8a17e20c1c2fb030526d66da81da936316044a549ad84922682132c2f304c91b5e27a86d6810f0c3c04349a9861e0bba4d0c2fb104205fa296c4650a5a17cc2da84011ab5267605083a092eb16144ba49998a1e084a09ec13d055d26562dc8dd4932302f410749439322251415e894293230afc15d895084c70924131498185e62602113c249044d26360bf8cff05f920860888820931300f4060498584a20aba113c5a5044d260618c897d857e0cba0ffc1ff0ce125ce2ba85be8be30c942f8494782221614132493b89d612b249cc01101cd1d861918760926f11e4492492383ba08ca48dc25105dd242e0af83989213131c109417f85f604440bf48b586260cba44cc3030c7e1b8c44c48b18936165a44cc1cf19fa177a421c4c50b2d208668582649037085410880451cc5010e022804304fd204e2ff86ca884b152c2124811896e06ea407c1211a4506e61b281b8901b0d541cb47c9898e131414247b1836206bc11a47ad80c2366a3b3c76700de08ca2a3c5d90a8d1d9e11c823309e607a23b2c57d0c191bb62ba8d010b29062e337818b04fd19be13f84cd05050eee12583ba863705243a642278636) (ReplayFast.packedGroup 6 0x1a1433186811ad60b641738b8d090a36a42ad832d17021b1c6af89e91436062c0fd82410436088c3a18acc840f15845c640fd81fa12d4258853281fb007c1c386bb0d721afc6888d6b1b920f1407e8b1d040e05b44db420789ae382c238820681fb35ac0ae801f035a133412280fd164228ec20b83891336014c1b144179ad603ac2ed85d90bae1cb447384ad09ee13bc55e8b191aba14dc0ba40fd848a133426b801f0bb217542ca83f9068e2c7c0008039006a0d444c389c5082a0e2407e843d14c10f165b88293899a0a4a1c3c4d7082d0a6e0298ada85330574031801f162e0a645c28bab09ae29ec14d86b909f90a6e20d8ad900be135c2eb80eb1ad60d4420a8a5d0b810a6614d815d05320f145d8429985362c5c031801f05320e1c0b48a4a870f2c4425e841b159a017c27281ab066e11242ea85d7089e042c1fd812908221a040758d6b070e29346ae84ef082a2e042e0828b03b614dc29a876512f10a6620d801f09ae0a6455e81690cca28d220dc5d90bae13dc14e85be85330a641e2c48516250a6658b801f0bae05a414c8a4d082a170414583c50c1d0a6614c868c878b195414ccd1105310e1e2ec85d70b7a16fc20a829d149a2b3214dc06306922d9426b8b1716e22c345b2801f05361994523801f08921754227824504e610245b8835991ca237c2c388c885372c345b2801f072a355c5b881650cca291a0aec06306920f1414d815d16ca0e1c1ca415d85360f140318b17071205741ac89aa82bb0f140b483c511fe2c5c031801f08362e1452581290d0235ac086815d14f9106e02984e1096a105c35f8dc915b50a6e1e2816f0535105e00f84fc853716841a4801f089e109c14d8a790836238214dcb0d00c62d941e2801f06921684227842709c2175c6d888e711c21ae42d680eb0c1e234c14d8ac8878b018c1e28aa516c90f160318417167e105c03188ff003e2e045c6856116fa12e436389e90bde0f1246bcaf10b420d2417082e7089e29f421782af0793106c14888d6878b175c49788f907920f1450d492f95e216841a482e10bae0b9c2278a7d085e0abc20d829112ad105e47f84e1003e36c435c8d6b021a1734534815b132e105c70548ff80c61b3632e8b108a7b0ab46b343879aae17245b84299975e2c945938a5e8417011c29e415382a629f2031c20b07d2082c1c38063098e007c224844f0d9a0a4c2048b0d16e223fc52382990b962bb247fc4e100a6175c1fd81290d0235ac1a885a311fd1b3626385db0bb206b436684e90df612b2366c56317610a4e2ec85d5048a1d5c2ca420b8416131c2ac801f0bb60bac2ec82e1035a158c39684ad09da08d40928ade841715642b18ba8824b088c45e40638abe2bbc26383490bb60bac2ec82e1089e01041c58b990ab2049c4e7809300c6274c11e812d09d20492093c2eb05b2049a00fc01f0526082c25f8563159512fe25f836f06d62c2225fc9a306ce266a105c01f04160a4c4cf8afb16090ece229844907660ef41d844a5808e047c08744a1965a269c1b78b4885270a4c00f820b14fd0a4e00f820b029b2b3c4cf8369133504ae6ba89a306e22ca2093c0fd0429007e170812b00c2018c032801f0416176c17585d905ce06b4042812714222b04538814d1662131c256823309d2088415a8b4105261ed20a6c12b00c6082c53880651582021417082e709422b940b8814c89430adc14682ab0f2d049e095808505c2018c03282e7024e0da425082b705562af4536828d0f2d12860a6817115c505361058ab4824f04ac170806100c6019410582eb089e08cc0a684a109d2139c092c42f02d60b8417382b5032204945338a85140208841e488c0824b049c5038a09024a28a2093c12715722b7456a841b052208944974127824e2be45d2812588360492250c2e105d608cc50d8acd044205ac53e8acd05c20b9c25f8af0829b04ac00f85db0bb206b425684c7155904ae020820b025612840e6836501261294080836505b20b9c45d836d029a371c5988b1106ce2d32095c04106ca082c22982eb01261b34095816d117504ae09580f701491b36020836501260b9c22781ad004a1b34080820b11772c34596836716911b360ad81670211082e1058b6b1622082c2ec85d7161a19745918b208cbb17342e48ae3162e2c722d4c5c9174114ce58a856116490d662e489b684170ce42ed82eb08a6176417682e10892175c17381ad066a2d7c25a83770cba28ac36b84ad09a213c4105804b00e201b4033835913160ad411e8983132626ec4d98293045206ac497892d1266076c29985a90d99082e5af8377035a1974515836506e6082c4c985d90bb60ce425684f10892114c17686d71376268c4d382e105ce09e44c582b5052626cc4c982eb05c222ea105c1ad0bb2176c19c84ad09e2134451582eb08a60b9c227804113ae072c0fd820b02b6059c0b88109004a02c405280f71a6a2b1453a8a4315d210546dc420b96922db407b8a171592015c105414d82ce053232ecb5f06ee0d9424cc4cd0996126c25a833505123974025807100e6019c4c58993134e26bc4db898309b22c0c4d985050452126459589ba893306ac2b88293093219740ed4b6f86720bac22982d9035a00c40528215004a04dc0e34b5f96d62d7c55689aa807f0bac22982e7089e03dc07e80a5004a00fc084815b16c9))))) (q (q (q (ReplayFast.packedGroup 6 0x183c52685ab0b5a1834483851111e50076003810d162212c40318b090bb617640d6818b095a13dc2778abd003a2c620c5c34900c604341c78007162212c426b801f09fa1ae428783b3066e17642ea873d0de21cc4288860d0ade15a436084330afa165458e410d800e018c00f81ad098e02bc58485db0bb21cb425684e701fb2c641df88dc815f2c242ed85d909fe2c94256855716320efc399400780c60ecc00f85db0bb206b400380af098e0e1c05784c7000e12e407e80390216018c00f81ad0316081c1fc8757068e1a043448d6b0c4a38244d1838d02b637dc53a810d16b9081e2ec85d50b29062e08585db0bb21124227841116b20e241fd8735069902be00380fd0072042c03183b3003e1124227818b099a104410384d7015e19945ac40af9c6e34240574207969a2e141d283fb11d5062e00384b901fa00e4031801f0bb217540c584d709fa371435d83f907f6344471b82068317001c25c850f01fa00e403183b30692007c2ed82eb0bb20b645a683a511b61cc41a283930d021a1402086c5039607ec7098b811b1208545878e051599001e07e8063003e17642ea800716a2132c0c58b4d09ae37141fc83fb040f16545ac4007800e0a4c07e810b000e1d5c0318349003e081c27d838f11be0fec5b8420781fa042c003875700c60ecc1a4801f040e11cc1fd88df0e6a0e441c782190535001e07e80630766007c00381530416081c23984bd07f6237c39a821916fa0a6c12042198bb617640d683bd09960d344f44207874e23ac1fd8b95040e15445c2420b89ae083407e800702a6135c00f866508e5054e2ec85d51561001e07e810b00c60ecc00f8449089e10440a98007086610c446d88e3079e2372003c01f0bae001c105821911c210ec48083cf11e908662eb85a311ce10ec48283cf11f1082e47985a311d9001e266801f0bb6175410583bd0a5e07ec10c8b8913f215440038ba4843317642eb8de5166616f456684ef0d2a2e02105c5d716fa3794005415387f2135c6e240fd80c60ecc00f84490bae113c07e824502a60fe42048471041600d41d388db0e6223cc1a184330d0223b407585a3045a1d2c10c422d8bb617640d684c7069908662eb8b891666170452e8acc841711c407e8245089e11240a9840900c60ecc00f820b074a10fc46d420b848a129421e83f9003e176c2eb8299041609cc24d84cb17ca2df40fd82190d761af46888663068e00041168b911c4e153a14cc24508e612941fc816705322bd42e78b7c8533007c1de897f053227a2239cb95077a27d221ec4b5097a2e12120c01f04820ef421e89ae870f0e941c3447181fa0914227844902a610241fc8063003e2d6425e8167134610f6029802f15c10e1e46d8731069b13fc2564299967602ba0a9c0fd048a018c1d98349003e17540a98b5905320d344f0843d07260e1a21ec24516b217540c58b51075623c42c088ea869b09140318b59097a0ecc00f85db05d6176417085d5035a0ef45a8834d098e0e2421e873d095a13b42738ac5046a2d5411188c6887b176c2ec84ff095a160439a43898baa0e1e46f83638b0223921a6c349066e17545a6839309ae237c39488e511b613f42bf85110c890a660a980fd00c6059c5a4418b8aba2d820a9c0fd02a60e941d3818b05320a6c1de855d13f90a6e263801f0bb617640d6829b095a13b42738ad10d2a2e4214dc72d071a2da214cc4c7048a007c2ed85d90baa06b412083bd172a26bc25e8053005e01f430f8d11068e06145c884e7095a160439e4241803e25fc4f6802f0aa206144f8418b874e0e94122818b048227544fa85cf13d1090612283bd15ea2a445be418b848a018c1a4801f0baa082c13984cb172a0d640b4838e82a703f403183b311d6054c0b4806307661754478858101fa054c03183b3003e236c12283490316059c1c9420797420efc474418b95fa1cc42ed85d905c20b9c0d684c7095a13b427482ad15b22eac14788d482a7018c1d985d711e61cc400f88db0692176c2ec844f035a0e3c26384ad09d2109c23988ec81fb018c1d98a43040e054c07e88eb0baa23c458b8d6e82a7018c52182070766007c224844f07f210443ab818b02a6292a103c3a5074e293c1de89c48317175c46d88f3086623b46f285a314b5054e26b8153041a27120a9c4b5003e0ef452783a51c221b6207ec0630766290c07e85d90baa16540318a430692007c2ed85d905b2175417381ad14ae0a0c1ac81cd002e010402284ad130e0e4c4e284ab09ce294a07ec2d908921754173844f099613343378a4f14ae10441d288eb11e2161c4654063853203f403181530b9e2bb20a9c153071203f40318299003e12cc26b84fd0d7e37242e78ae30536265a0a9c5d7003e054c24288e702bb11b4471415380c603f414c85cf1601018e0ae806317122d9458882990bb20b842eb82e702a6126c2de85bf082a108453e82ab031605b44d5418b80ba007c017807f0c3a35ac1a8834d09ba2d0c5c0415382ba018c5c4829916ca2c4407e801f0bb617640d6818b02a613dc59984ad08721cb20a9caf1003e2b340a981671355054e02f802f1bc203ac354815283172bc4588857b05b21124173844f05061044525825f07f6233207ec0fd00c60a645b28b850baa13342ec815d171216541038b7d129e0914588801f07f2292c01c84b9068e) (q (ReplayFast.packedGroup 6 0x42638b6b160a267c5cc8009166a08541d280d51672007401b803281ab155c5a24009800e2dac2ae8b448003001c0008009133d00ce1e18a108013001c00f8027160a2cc40198b35001227741d283cb076603ec3ce4009896a1b1c37e800916722fb45084033800e2c1401383cb0766007c1de80af13ba07ec01a83a71b221a1468886290d761454508800917da1a2c59c400995160832000c0270002002401989af13360ef4040897f09a60832040c339004e176c2ec81ad077a132c25684d109e208344f840638672176c2ec81ad162a2c6426584f1095900ce0b682930672176c22982ed089206b45b48b710996172436b8b748013000419c802707960ecc00f85db05d6176417081ad16fa2c444d583bd099627a451584ad074e2b342788b81046a088c49a80910f7100060198aad000205b4586400185c20b9c000841300120acc0ad8171055d00260d68001145613345b881ad000228ac266844f0892102401383a507960ecc47583fb02be291a000c027074a143c19c83cb0766007c2ed85d9035a15a427884ad099a00045648ad90892113c1c18167146a10444b2400189b213c425885db0bae13f435d8d111c6e000454a8008806700cc19c85db0bb206b44d589b309e212b426689b70b9226ec59589a68067143c018c531004e0f2c2b44027800e018c013850f0066020406a8b31006226aa06acb6b133e0e2c5cc8559024e035459c40818066018c0038081021a2cc20a9c4d109ce13a42768b3916822b04282857103561832086c00715ed03ce57282e105ce13a42768b410a7a2b02040cb6b00660204588802f00c6007c57f84f900e603cc699410184461b7a079c37b16c902060198b6b167e018a019c0630066020458c855b1649020601980630102001c0798031168e26ca040c03300c6020400380f396b62ce2040c03300c6009c258801f01022c5c0798ba10baa040456a82470d762db4688837b06c629aa080c413053a17245d240f38bb6175c278854f043603cc00f8b2f01ef014400440818066018c07b837b01020dec27d801f05c20b9c57c81010ca21c4c1558a8511a60a4456b410189ea2a7207bcaed0b9e0f1206ac0410a62007c17582e113a60b345608a11047a08a43db403380c6009c287810100660104033837f13ae03dc0938b6f144e072a019c0630202134c01384b1003e03544cd84fd0d7203ac0198abd09f201cc699837b161900ce111803281e7113c27c841300e6100c14e8d331a420dec21540d580c6009c00f84b10d8e040434586bf1b9203544bf8b57139209e44f240d5803e1a2c35c86c900c6040426980270a0a0bac17080d501e614e429d815306f6269a079c21b04461b0c4c940d5803e1a2c35f8dc90d7a198c35d8d1100c6040401385310baa175c01780d501e604320c5c8dd02a714c429b8dd7046a22f2086c7a70f52144c3cf8537048503ce17582e101e6294403e8239009a1b0c5034101804e14c42588007003e2c1436389dd0d161aec35c86bf1a223724080899f14d60fe400f8b5714e2054c59e8129147d040600380270962007c0808a651659040603080651445009e0038027166a15845a2403f9afe2942013c01f0bb617640d6833916d6009c5888b7d077a132c4f48a2b095a00d456684d109e22e0411186df13560104033837f13ae00fc0e640278672176c2ec81ad004e13c425684cb0ab62e72040cdd7160500c61bf810113ad009e0868031003e009c5c880af07ba0f8c3cd4027803e1a2c35d86bf1a22372401380810396126c5b4837b0ca21264076cb571501020600f8041010226ba013c01f1cde02bc01380ec821b001c0d68b15099603f632e8ae680630ce400f85db08a60bb422481ad00622a6c34584cb14561b5c11d8ba5162e16a2018c6b901d60ce42ed845305da11240d680311722132c51586d715aa2e946de8a8504f22db2018c6bb1a2212d419c801f0bb60bac22985d905da0b6422485d5035a03f427a86d71c8613340e08215172a00c44d78df516d20fe41bd835881fb1ae407580fd06720bac2ec82d905c2113c0d686c309f2104c0398a2b1c86070c6eb8d21042a02a41bd8145085503f617582d905c208d407e8561042a2b440188223006626ba07ec01f15be088c01988bd06fe26fa031c00716522dac5a68063000e2ca45b58b4d0672176c22982ed089206b426686d7162e2d742e68ae8815f176c2ea8a0a80c72d6402cc5c916ba2cac5a4403780c201040778d9f0326366a00ec9630ed20d32003c0630766007c0038b09003a28ec122810d1622135c53d80af13b213f435c8d6b00b200dc506405980b20f046e140af814e0434003801d1476011c031801f015e07ec1028e6f162902be17582d9164a02bc07e88af0aa60852057c3490c550076031800716120d2400f81ad003a2c541de84cb13b2062c0578393150e2c641df862f0f3e03d4506418b950e03f607e8b08803b042c03180070766007c2ed85d90baa175c0d6850f021a2c4426b84b109fa1ae400e872d11ca236c28988af0ad2081c20b8d891642062c55e4207803e11242ea844f099a0704208835916390076003810d1622135c00f806306920e4c00e849b099a081c590820b15e62af2105cb1d1622042c62685cf16a5081e003810d0d99007608680071622007432e8b20831735ac07583370356) (ReplayFast.packedGroup 6 0x80c092c2051399034e00082e705b20a1c2ea8817123a24846b8891080df01a400f82eb0aae0b8411c871f00ca158c6eb800716da22ec0008b49165a2a7c4d38b0d00760612034c01f00d2155c2b180070aba392417582e1046a000416c821100de2db40698b4906ea269a069c8af03b2080c0928ad080df000455e8b1513362a4c58c82030cbd01a600f8007003e01a40378073889e109c00082eb05b20b842ab855d046a0844564807301a6088c45e88c10696230a069c0011556080c5c84073916622bc1a588b680df000417582d905c22a5c56085570aba08d459c8211166a088c10188aa80d3113c3a08069053e001c21440698bb2175c27485bc809708d4092401f96f205bc00f8b0100961d045d885cb175e07345bc404b960200042ec82d90baa175c1738b8d0b9e2aec5bc8baf0b7e1bb424d8240803f059c4df804b171a01a40d7801f168a28ac0008ab7160200b42e78baf164a0ddc2648b9d01a60504544804f004d012e034801f168a13e402582e105ce2de46a48361055d007e0318069035e059c5808001156e176c17585d905b20b9c00f8b8d09da12b426284c313ee2ebc5658b9d04220974101890e803f0d240348b0100022adc0b389bf005a176417085d705ce113c1b884b700de2a24157801f0c3e3504377823d037501be03482a9157501a61458b0100022adc0b389bf005a0b842eb82e715be0ab41558d29168a183c32a8d4109262ebc5bc823d084206ec6f284b71719012e5808001156e059c4df802d05c2175c173804b051601a40378adf0556052c0388b450c1e19546a08493175e2de46f2823d10222e32037c04b00022adc0b389bf005a176c2ec85d700e607845a2812d00de2e341b884d711ce11dc6cb406f9602000455b816705b20b9c26289f7175e2b2c12e88c880d30b84173813c80972c04227804b00e601bc5a28a8900d22ec421783c880d317642eb83328097012c5d880690eba2d12034c04b17622b7c58085db0bae139411d865b02ea399410d8a8900d228b41148aa1175108ee56f84e500962ec45808001156e059c4df802d0bb2175c3438b7904762ebc249864901d605d47328a8900d2108451685c7045213bc5d4423b8baa175c376874107f22c9458f8b8c80972c040008ab702ce26fc0168adf009618c4041416796022de411d824300020b6422485d505ce113c0e68baf0502059c46884111ad9073600085d905b2175417381cc8487000455b85d90baa095c12e8843175d073626281cd108508ee5808b79047a08ea120cdad080a09fa11ec001156e175412b825d04b62ebc5ff8a5e84772e345bc823b05662d1426b8001156e12dc592803b06d2394c0dd423b95762e32117c2e105ce168429e422d87de10c4204404380c60c840f6824b189e1ab40bd82e9008600944e0892284330b8c16a827e841b018c2658dea81db03b41068bd9074a2f52106c3a907563232076ccb317ba0e9c649406381da018c39c420b8586397a103c2f514dd013617a804c817302e410741d980022a7a0e9c0011405073655f827e839711f41f641c9896a00ec7344103814e040a0e1c14d14fd060617f8205030105a600082eb05b2084207ec32901f9056e18282c7063d05660ac807482a7000472641298b0a0ffa093c30f0a4e1792086c30f193d04060bf86a707fd03f62a4823881ef1acc76d40ed83461bea06ac45d091902be1008bdc81031a5c374407f8602074a03bc2c313fd018e2358732809b0c64197403f860618fc3718709039d00de1d383a50d6d00ce2bd810b0d31009e25d8494803f013c016807e803b00ec1a34009860633b437f400789122c4a000c009000e01cc27c8b6b000201dc01383cb1bae08bc6904007800e00245b58001004e007c00e84b100662af402880f70dba086c5548b188067009c003801f000200245b5801d169e344435d8247165e08ea00ecb11159a00bc25c83a5007e0d12003c00916d6000400f8007162a2df401784b5003a2b44018c4d906bd007600381ad0bb2176c0048339003a2e4427884ad099a2e540008b15005e2dac5be801f17da287c026807d0c3e34440948b69149e05a45a5401d800e00245b58030800f00740048b6b0672000401383cb0766007c2ec81ad077a132c0578e43145613c400383a713d227c44e884b50675001e0d6800909962dac00380fd16210076004802707960ecc17582e1035a007458a8063099614c45158235157a088c45f401d80122dac19c8001004e0f2c1d9801f0bb206b4017801d16fa132c0578e43145613442788acd02022e0200ec001005e01dc0048b6b004e0f2c00e83990766007c2eb84b51ac61a043448d1101d6189435d88f3006618e40404033801200040198ad109b201440ec828b0b4a2b4c0054033801200040d68a2b099a2e542e4800b166e03b200ec02707960ecc00f88da8013000403b802707960ecc003801f160a00241c9801d166a0ef44ee83a711b500760038b050012009c1e5800100ee0e4c1d9801f002f0e9446d40098002001c582802f004e007c0048b3509720e941a286850d8a005c0fd8e1301aa2ce200bc007160a009c0048b35074a0004017801f09720d1434080eb098e0cd42ed85d9035a072472a8017095a13a4276815316822b0459e8d9504ea2b92000c02707960ecc003801f0bb60bac2ec82d9035a))) (q (q (ReplayFast.packedGroup 6 0x5d62628d1682e316d42d7801e82cf07b4692823319ee083410741658c7e1b8c3a78ce90bb9057618585e682030444080414d811e022400e406380c6138a0a5c06313dd050e03186ce827b018c316412b80c614b2092c06308490476031864c81e7018c31040d780c6035a069c0630ca5030e03184188163018c72240a980c602a2041c0631bd501f60318e4280f7018c136407980c6050a039c063023901be0318eb280d3018c290405980c63ac2029c063016101460318dec8097018c6cc403b80c63622012c0631ab500860318d58803f018c256401d80c60092005c00b17fa0f04654400b877e0f0c5fa400785ce175c1708007003a00ec0258021003e002c0b6814c804334a4155802080970074003800b003e01442e6804a80a3002c00e816d003e26ec1bb8b2080972b8c1bb816d132d00ee0058dd709f600ec0e1801f803e00742eb88e70912057201dc16d003900c671f82af03c5007600e800b000e00c42ec85d7089e1bbc54140319bae0076005801d0062269c1bb8b0c8063002c00e8001134e2a7c56484b700b1009e15c88b4803b001c005815505c20b9c1558a83002f175c227875d1585002e0138007003e000417584530bb20b6422485d5001600ec42185630aba0844018801d0762005c0f58ae904ba2d6200bc01700960dd4571825d1639012e2ea88e5115e160c1018b94802f00045498aa706ea005a00ec00105d60b6410888c9115a00741ba8b1504062a4a018c001132e263c018807b136d00ee03180010bb6176416c82e7050227dc0e6803b127612b427684e90ac6128403980f28077129c281400b804e001c17082e7089e05540b6815f001600f407d8df305561d0421585a7148e2cb453c8ac90daa2dd2005c00105ce001c16c827f003e0bac224844f041e1574005803b08160144262804b121e244c19f8b0c809700040254051889e112420585d500020b9c16c827f0bb216742b180510097012c5478aaf04be28c2028c90f0e8a24ec45d404b9ae609741308a368077112422784530bfa0bac16c8001041e0b9c003827f003e1754005803b1242244440b840b131a247201dc563076d009e003801f155a00045518af105b20b9c4d5802d004e0a045c2825d0926232432480eb0076375c0e1403b93562bc4566805101060d6c5c48b8100d2156c01d402793562bc40138079169a01bc6eb8acd00d208bc5c4402780022a8c4d58af11662070c029872b00962c440c78a4b004e2e240a788d6804f018c0008aa3005a176c2ec84f7095a13240138b7c80972bc417582e1159a08bc5c48af309de012c5c0407985c20b9c03c8dd700d20ab203ccaf1082601a45668b89051e0bac17081d10ab62d9a037c375162101a62ec82e10bae0b9c69484f5055616fa003c007003e0cc42458da8807704ac5a689ab06de2cc2018c001131e080c4d7401d83a62d42005c00100160494553400b840608044f6400780d2001c09e801e800f001c00f80010bb6175400581eb161200ec260855316aa134c018806f0d16072435d83a31a223504297801d037613241fc896916b101be0698b08806300040f58b09007607ec34e8d410d76034c345400b82d6007c003800b06e600c40378553136501be000898f007612d42ed85d509a61a2c0e486bb074634446a0801d00f206ec0fd852f099216144db4031803e001c005803106e600042298449089e00bc037855315561a2c0c286bf1bba372427c807d03b2013c1b08a6280df007c018820906e6154c1e38dd7167100c61b9800105d60b842eb8031151a264c47382090aa62b040c58ad480630dcc25a800105d60b842a98235117a088c55589b3007600c202cc02d0061002e0008a93096e05ac4cd8379005a00c4104814b1579001e034801f00020bac16c821100162a4c58a8203115e2c440038ac68017112422983b100d2000400580c3099e05940b3817103d62d64037805906d905c603181670002176c2ec83a506e601bc3af8569155e12b427785c91565059e031800105d60b6410885db0bb22a8c5a68203074a24643a383670ad22c1c256416580c6112422983b100020bac16c82110bb6176426884ad02ca2a8c5a68203074a1d1a0b2c1af09aa13640b38ac5074a1d7a061c0690016112422983b100020bac16c821102ca030c26a84d902ce05c41d2891904062acc20d8a8c82e32d7420d8ac482cf0dcc1b68ac716562d720b2c01f00d204f60038b648187030c1b980d3958e0ddc0b889a2818712e4000806f03d60e9400085d509fa39a435d80391a2228c41a0827707f21662037c4b90076080c768400b800217545a88aa716fa00ec260837300de002c6d886bb1a22350400e81bb07f2095c2cc400b89aa1364005841b15a101be0318b7d0002176c2ec84cf172a01bc26884d9095a06bc568406f80022a9c260803b1b621aec6888d41003a16140dd4069803e000417582d900d213b42ae8dc70aae158c108806f0186034c0038b6881a700040698007153d034e10188ae8187112422983b1027a2c2458a81650186034c1d489d882cb12fc0a5cdd7160904f6031844908a60ec42ec85db035e12b4257841b027a2d445ac8b5d0ae22d5400081eb03520cd428284db0c1a1924524413d86ce0dd409e89af0dca2cd209ec3a501a6001c4d340d380020b64224844f02ca030c208818701a6) (ReplayFast.packedGroup 6 0x1fea166c2f30b06089410684630faa0c642dc87fa85530d8c23587750fee1f2c0bf863f0cf237c4186897c850f0af43924081810219ca03ec2cd00f902f605e812588d61f7205ec361017a0a1c1b18125004e0aa41e883370fa617c44be8549062a1eda154c3430faa25f43fd83150be215243dd412585520a1c1e586790c7e1b8c50c817f014e04941e783d10fc60cc629483b4824b1f943fb8d0507a604ec21a8dd308da1fe43f781250ff50aa63b883d10ee90a1e3e383d10f9502f61b0828706c60bf419880bd06c611fc35586b10c7e186c0bf8381055226043ff433188d61fe40408cee850f0d8c17e87cb08fe1aac358861b040e1f0c14382a908ee1f42143c28708da08b43e842fd88d61dd2120c87b10b205fc40240bd82ee149c230830f021a17ac2ff843502760cc4022c30f064e02f4120831b008a355214ec13b08c60a74214409f883a027a022c0451b3d0a1e31f86e305fa0a1c3bc87fd02fe1f3a1c0c7df0eee081c3eb437b85a2392a1b6ce0302e50c7e18f80b500390d8e0c9836188de11ac3c4435f80f6007c0e0838086bb318c1468c76848f175c0f6824686b710b404fc451013e01d21acc50b13390d36643816f199d0cee237888a83232fb419d4073842a084c0f781c1037e007c039804b03220fd4752434b8656146c2918171035e154c22843498a8214321a1c9810f950d063fe87f30fd60cfe19f83d319190bf63ef87e105fa1f1219ec50d003d09ae171826a8677092c15a431f863e007219ccd83199d0cde3ed87c713021fb2096c5bb0b6604b219ac67d0f260fd42174209864e0822198c5d507de374c65d858908ae13d42df80230ec20e7c58d431f8096377a105c1410415009e17980268637149c67b430d859625d20eec1dd19f502f62328241061e149467b8045017a398a007c105026236cc007430788de11ac44b425f8382007a007c25f001d0c0612f86b48183097c30840bd864e05dc294830903da0bc472d854702d202f403c86ad01810bde2438bc68503122c2438c9a806700cc14041818c7a1b840c086fe85df17fc08642cf89ea0b3a156c0a70e49097e12f846b055a065438342ad85de0ab412f42ef88de097a176c3ef08c217542f18d130b1a0b4416b81af1d7217ea175c4610046178a167cd211aa601b403a425f84be1cda166c5091a250aee12482bb12e907362a081cc832301cc0c842b38992166a157c075197601b405080dd01cd0ab6235871a838715140e142a98bfe343a152c5b9031d0a861958d54853f01bc205425f8332068c12f86f2853b13d4144429b8a8a17d214cc49d074104062c2810083af092c16181d685270af4046425f88f21c1a12dc5b90859082606e8190808f011c08741678652340a00ac01502cd073e00a825a835f00540d741c9802a07220a6c015029905c600a817080870054021414b802a052a095c0150679049600a812a823b005409240dd802a0472061c015018502c600a80b080fb00540e7407b802a01f203cc01500f501ce00a807880df00540394069802a01ba02cc01500d1014e00a8058804b00540294023802a0092010c0150041007e00a801e803b007400ac01500460a4c06e4015802a008c39340158e22097c00a823f04121c82149c1fb0029037638e8727047e1bdc06e872085230c2c2cd42879b061c1213cc3ef086210aa13bc047081d09ce2b685070add050e0df814282a7019402084cd02a509b615282a105dd09961288e9e84c3131426185e284b705e402982e880770c842ec8d250bb607b4119803b0a4605a20b3c32103da08cc0ee85d5061e059c02981791235059e18785d5064207b41748d4702cd062e21a818a82530444094425982ee1c32116c1411329080e22c8202839b17fc0e6418f8652063a110c4590459087e2628dac81a70b74069421d8002395a0f1c51d0801073e2ea8702825704ac04340ab8bae02aa0d9c16f1465025e26180968363130c20f40d385d6034a0d7c1710bf106b61298578817317fc2f440158e3a005405c419d83c630041108c6e8173098438e81b1035a02e450a821319ba0c3c18680a70e4606740e7875a833b1c8c053819d062a1c2c15f8724833b1c2c0ce87588173098438e80b90e4d03de2ea89a88173143c0d881ad0a4e1bdc05c870b035e1d6435b80a7041e0c24391819501ee1c620d7c527035a06c405c873b062a1c2c17a850f035e06b437f80090dc21ba415b861903661d3c391825904b619c410e821f1876154c61c41cf8e1e06760e786470dd6341200ac1a1033a0052130c6f701ba0824388825f88f61cfa123c32905dd0916078820e81730c3405c4243857209241324209835e06c41044241861e0b3a11ec16113790826194820884770c8c18d422f9d3a12320d9c309036606b4140803304fd089615c82f707ce1772111c5810ba103de17b82bf01ee3412106c763065d08262a48234840710c424640dd835e06c419380dc84030cbc36d85d283c708941118bf083b308141018bd281bb0374119402986e639a2011c1a10ded00561838015036206b401180291429074e23d822a83a30b4415541cd8a2e17ec16882dd1a26111c28641c98186352a0e1c5b50be906ee15c89ac831f15241ae418b8b223962041c239010608ca060c2390f620472008c019002203020c3c24b1b55061612582c30505)) (q (ReplayFast.packedGroup 6 0x2074498814b015a11d449f8073067e24f2176c23f126e06544244073839a17fc03942698bfe0c2c0e685e500a6084619985f480e70bb403981af02e216241f841c9839a17fc09e80c90046066c0e4823f125624f417c881c8393206448a81c38202249a011c1cd0bfe0bac011851f066a01a20e0c5ff038609a20a5c19510a904f60e685ff0392167c2db813c81e70c3c0f6821119ee0ca42eb86ad038202a42a6854b01e6112c0a542fb85f6251a0c1c2fb03061614410434183061a9c094433f8486342c0c142438222090a08ac11502360072121c58504850bb621a83ef05d900ce0e080330cdd0cee48b80ad103d0cde76d832f062a215219ac0c31c790be609486a705f10cce274856682cb0c0c0b2432380d2344a157c5ff018d09966eb823684b3160c15f820c839317fc0e682650193126c064413d8b62030c0348258819315140e440c7819215142a080c70a4e049c09e82eb0aea0abc2cd431f8b3e030c157c4cd098a0aba09ec5ff024e073406380c909de014a012c5d706521ab40f6830901fa335c06c81cf004a339c09e428385c60b54141431b88d60cea176c4611d7a0bb218bc76b015a1dfa186c0d901b60072078c5ff1d45005600a80f105350bc6235846d11390abe10980ff0add03e607c89b0822700e408940738bfe01ca154c31706190a6e187831a850f00b43d14029896a00a2106c2f50419010e184804284df0c3c29385ea84d70c5418b885084d317fc0e6830b04ca014c22285e50a3e01a40b8864284cb0c2c02985e684bf11ac429425b88d611bc43c42598616163c2f241f7873e07da11dc7a908f61df210bc4770ee9083e0718cc0805b00b40cb836084131e7c23b87a883cb079466c84ed0acd08060aa815f1d3e0c7a0d6c1ad0859077e68985e508c23aba0dbc1df036d07e60a0825a83e3130c48441e386aa13a4216410985c6042402541cb893e34020dbc5bb056106b61fa85be831713d44b940bd87ea02f20b1c175085905166eb8c1d0561050e2228e9d183a10a2092c14504c902f62d981ac816b3a24213409f8ada09cc2a74079842a132c1074073839a05c414d801e809f04ec104402d805a0492017c461031500b61b1847d034e00b405e81ed061204ec09b8209037e26440174045888a0eb2016c9eb08fa0d8c05e802f066e069c09d83090542075c0fc834b055201cc016843902de058c04f833505c6093c02285a102e20704142857b0eda1e9c3cb82bd1cd9011618484510a8a097c108402d80e60d2c022802d009e05c2039c1f10735013e1ee8309038214046d2848f073100b6022834b02760c2412b81fb009e03246358c330a82016c0b884af0382369462a848f178e06dc0168d26809f0a742268445008a0aa41a581e303820ec41e5847f0d561db42ef87a6808b0d2c09d835b1d3a3a9c37a83dd076e02d4073402f88fa0d8c0d3813b017a04dc01783ef023e10d46ea842909ea011419382091aaa004c144814d02e6103c3ab826904b1011623e8363034e04ec017843507de10a46ea80bd023e01143618343058608ea022c36308fa069c15780bc805f11f41b181a7027602f409b8615061200bc0f682f1064e08240228d550a8e046c34780790b2a0d2c681869b030a104c199816f085900be23687a9005e01cc1b1847d087202f4003804f034d01ce1b1847d005e10e405e816f034e04ec039834f140a11fc358861b08da0802039c0bd06c611f409b81a7054211442488d9f0a8a01ca017c36308fa069c05e81430396085c017846d0f52069c2eb804f869609aa017c3650276118c21683f506fe0df41aa807b19a22f1c6198c9b198a332c02784b9005e13546d7421786c611f405e81cb0286069c09d8da90ac2156c10b89eb04d718540d3830905420cac2d785b509221a3c6d182e30382018a10bc4511d3a3a9c2168609144a0d541d780528397072c0a142018ef6081c3ec414382860cfc4f5847d0c2a0d8c0d380bd0bae0a8415480c9018e119c2a0835902e2381c280838e828711f41b181a70276185405e8da9067e050c3048527042e0804135828708da1fd41e787fa84d704ec2c5826b011238fc755823b0b7d09ae2c5830902e609ac13785bf00a60c8c206428782760c24512844508521b0c1aa823b0b7e12a4127854f0506057c1c342018b420adc0b582c3141e11b41cc877b09f60bd4100426b89ea13a41cb42178a4e0c2474e842d144a0d5402981f10776283c10a80a708da1dec14387d88287069c09b861505420cac1a584911b3e3aac03985af042e050c24e850112160d7a0a1c5af0be60c240b8806303e209ac107850d133202840a1421782d6085c1cc809700c501ce1a5832b061211442a08072867f11f41b181a7068211b43f687ff067e1fd21a0c0bd06c60a841a582a90922367c07683410fde1f8c3b987f107a202021c3cbbf196a32344ed8c62870705c42fa41e38be6078a1c0c3ef084e01c46e9434389ea25cc20742af886a0fbc231813b197613d409b830905420d2c2d7849100da369402582af03820d2400f433787de047c21a8d228633075c436430d86320c4c43a42cd86260c5449642a9865617fc2fc80c90ea215040b841e383c605c205ec12508d60d8c23e81a71be20d8c3ba87cb017a0aa421983ef02ee0b343fc85d5061e118422b89c308c613d403e85ff08da) (ReplayFast.packedGroup 6 0x7411c850b0149035e06b819b0081035e23780d7007e03c417840d7807e035c237884b10061dfc08d811d88da213208dc03f03422104181811b108d035e01f846f04a211bc01f82f101ae0474237803f026a098c17f811a826b068412d40d7807e11f40d380d70f1d0476237803f1071046e61a86eb08d20c1c235861b03ae081c43740d7860a0b1c18e40bb88ea1df2027c41303d213b41cb404186c200fe0ca819313d600fc0cb847d0da227ac01f848f02d6037c08a81bb0292013c0208210807f064c4f5881313d6046c2aa811b13d6063c09a8159064e037c070811501ae1b4c06e811d028e00fc05d4147859e051c3a48d3f081d051e1ca8176823b09d413b40d781c2037c08a811b13d6063c09a81590bae047402785af0b6a035c0a381750429051e4f585d702360474027818f0b5e16d406b80e101be045409a81471a6605de509879a828f051c05d40d7864e05dc1388267038a035a08ec9eb0d9603840c7813502b214fc08e8df70ac63ab210ac9c70e0104760cb89eb031e04d408d82cf056e168450983950fb61fac11187e6823727ac09a821500ea053c08d818f02b214fc1938c490ece0a0c2ba811d046d085606f80e1022a272a0acc24b02720b0c3a980751396037c08a4135826a27ac0c785b9037504d64f5815901c2037c08a816f026a084610c8700826b06ec4f581590422063c193804f0b5e16d40e2811d0269046e09d811b009d02ee0628048809f04dc027403f8da610d401f804e816710e40478172810711ac3cf40798bae0ca43568309017601e4174824680f30c240f680bb0166020410a80790106007202cc54908be35442d785b500b20f5c0b885931a3509be235824304d30a9443740b383e603641ce80b30149020e06d8082848711a418342318826180c27b842c845727dc3194211846219642e141ad835a10a2040c1ed0612339a01fc3ef101d00de2a28502805b11bc016812302b60bc2016c02d02460c1a016c46f024602041158211005a09442358037040e20ec0eb886e806f19e433d803f0d2d00b6016812303fe020401b811f086a08441158315100e11b444981d710da0af41ef820c806f084411583150486094401b826388d62252128c46b1011090e446846d011a224c15e8318845708ac0c0422788da22a20c0c46b11350206091825a806f19cc37386a30b02020401b83fc805b11bc09181ff106a096c01683e3030211ac11342118422096a115c1c105e1089e11f88448423066c016c02d0f01046e08d817283ff048c237882a83a7128c45841d1832e1f12091c195032e048c3cc41c98bfe19fa090c1211c81070e1ae8c28824706540914191947a081a0a4c32b0ec217c42dc8149032106ee23487a28247048c2348286836b0f8c0c0c0bb0661052e2db85b100b20ed209ac0d3046900260c0800903fe1c92094c45f053d043609a898481930b4c6fd40c794722efa056c939190d021e01882aa809b0654026851908f601360ca80ad010e01340d08960809b0134293819b061e17fc093810d08c2068443f847512be070405c80a7103e25444ae89430252251205cc213042a133416e85c4815b01340cd80870342258440f8023039a04f429385ff12ba2514093810d066a167a043c195009a0c3c04380b90456229a043c0870bda0cb402680ad018e229c4b7895902960af4156829a818f0cb402685ff024e04342bd84611d46031c0a5895312d611d40dd896d03822522063c04d0bfe049c0e68527018e2194029854504d1021e0ca804d061e0324043817d036a070c196814b0665070e00a804c836b25bc011813d03922522043c0ad009a021c0cd86f8815b0cb40cd8823104e202c078814a809b0654026851908f60136026830b015a032605c8904815b06840ca81b510fe02b402681c108ea257a056c47b12c101360d08195009a02b40cd881907c6245442482ed03a2070a056c917015a247a026c1a1032a236402680c907c607440e9883683a314942ff81cd01720bac16885450bee13a42b240c9815a223c23d8475019201cc4b6418385a6074208bc251022e0fca026c1a1009904a61248182809b233c094819b0422236448282bf102a013433c863f02fe23ea108c0f1103a040449e41298436066c094852507c60ed4053823f12ba0d0440f4129839204a44ae881f06760d020e4c823020225aa0dac0ad11dd03264b080ad12dd008e2ff81cd0192008a0c4c2bf119d052e056812903a6149c2ff81cd024e233c0298545042104a605682f90312043423081c9036a031c131814a818f043423080c710e22284121866d0cea04a20dac10d08c206d423c8970836b0aec23c89548313095c17c8943015a066c0c48257128606d40ca82f310e221541138677066d098e12b8943032a0bcc43888551142089c3338242836b17fc0a541898bfe15dc179852703120c7c3928337014e19e4109863f0cd206d40bf847b12b225dc13184610af609ba18fc47b104d0be605682f9032a0c7c41b433581860d042668c58863f074c086846104ae049c74c8527063d0be617c8333832a20da17cc47b0bfe08aa127c2db01070b8c127808285db11ec49440ad815a0bb40ca847b106d0bb607889048393066c40a40ad918a02b411f892908ee24920a5c195114d02b60e482ed121a02b449581c1127e11d40a540ad8336)))) (q (q (ReplayFast.packedGroup 6 0x1d63008d0e80df17642ed801e809f000c23c895a8093000c02781a3009a2534412897b057e0122027c1a3032a013a02cc0030bda0962027c04f00a60164001804d1205016600182bf19de1bac30d8617106d014e0018814809f000c23a8864809333bc375861b0c2e06544524043841e15ec35280e31985010600187e8807f031c01f8cb106ea324201fc379143900ee00185991272333a017c0030b3202b2016c28904c9009e001818911b1008e01188fd0b062332011c5810b0a234200ac19f00131e94001c08308de068400181951061000e0118009005a06540408003004e01641848079002a00ec103867911320124017403b88d621ba013c0030102008c004802d032a009c01f8015861207b416180430002091401d4003804600240168195002a000c02c4015810200240168195002a0aa414d882f055900fe01f820708da21d201fc67908da0382011c1950046035a01bcea10a9606ba011c02d0012014c01b80810202095c0ca81ed004602442a483e901fa059c020804f087e10e4234803e809f07b402780fc80830fa4152804108d2227a029c0370102040412b819500a601bc040802d032a008c048817d07d20344020810280df0aa412c822680a711b4451404181b60364048843f00de3ab42078399028209f410f8e9c806f0024011804104ae00240168081032a05f414d80a701a100b62378037032a11a4016805880830fa4057403788de068401b403f814a227a01bc00901be008c1f480af0102065412f80d7062a09640c0402788da21a2011c0230012009c0ca80df03420094078846f10ee216c44480b708d20c4c44282a510d5009e23781a10046009c0ca803f10b5009e0138023032a21dc42780dd1111009e01180df0102002423e82af05de213c23088830202009c42d402388de008a017c881032221ca011c0df0012008c0ca802500b2037c0d08023032a00bc235858310f211a41128269112d00be06f802301e206540c040238342008a013c13d004d008e01f8022804f149c0e685ff024e0104029803703ca151407c402388de037c0ca80270046035c040805908d6226c1668258804f0024040830f0a4e17fc17781270bd2118405c80a708de05f4059847f0d5618fc50c8240804700fc06f81950012020423e802308de06d4017802708d208b443e402f805e0f4c135885d016e2242017c2f508fe1aac3718075005e2184116846910c501d6358861b0d561b8c677807512f9008e18785270bfe049c01181df1a1e02e42218dbb01fe2952070c8a90d5e21a206fc195107502060cd808081bb0c5405bc97d0d663412057c30f0a4e07342ff85e50ad615bc262854500a6007c40d857505ba17e2040c46f010100de18785270bfe17942b7856b098a00da040c1951001000e2eb832901021ab4079830d0a1e14ac127800319c5020605b808080fb111c03e401d93f607aa004c009003902ae055820514e502ae0578c5280d7317c6488bb3184900260d08008809f01ac02740a582220aec3aa8872811713242cb4075862a215a024c891079e226a004c009003900be61a8866803b00741b040098336002400e825a804f216443d898d1101002600e847d034e11bc03a801d0012009c045802f107a0c54024810104b2211c42580730485012600e811c805f007403a8009004e08fc12f4027803a03d400e80a501e220cc03f8838801302ac03a801d014a03d41f1854901ba007402480270cf2037c18980090301009e00e802f004d037e31f86e31432029c06f814b031d037e682887280eb11bc03a40dd8a4a17fc2b540d788d621e2068c251143218fc33c805908d6260444e40b387a60f44445402788d609bc013885e81570074414408b805e022c41f40a5803a0bc2004c2f504920022045c23f03fd01d600e825080930074024405988d6217a024c02f105900760cb812303260344045805900ea037c070806f009204ec11683ef053a02ac059801d014a04ca055c02f0591029617187008093022c2a4818f00ea038402c80df00de035c017831101a20cac024816b01ce14fc05582e3054608d2024c195014a022c0c7807501c2016406f806f01ae00bc06280d1031a03ec08b85b101ba103c4a7804881f700bc07d407581ae00bc068808b00b20a8403a8139029e063c07dc53f01cf36b420740d79026022a068c059032a10d40dd40a580b2065404580a50542034421a83ef027610a422f829d00da039c1ee861281a310d41f7813b08520c9c6aa806d01be04a2004c2b9001101660c9819500b2034406b8059032a1ecc11f87bc81af065402c80d100b2022c0ca80a5005e1f3440982a50ffa360c11287d6814b06540dd4059832a035c02c81010149016606b819505ea01640bf86410c7e19ac33c82bf065e0b2c17d40d7832a0bf2068c1970fbd029601781d0811706544f54059805e1e52020c1c90382110a017c02f007f11a4016402f88de00fc020819b04a2035c020802f011600fc121402f807e090c06b83ef086a03ec01780a508de047c01f80590626081c15e846d01a219e408d816508be0c6a02cc11f10e601fc236886d00b221d208dc8a900b2224207dc46f007e03d62358844805f00fc06b802f0485029601f81350081022e09b8435023e092c16183210ea6050410581b7081e05cc2d9859301f6022c07a80d3003e) (q (ReplayFast.packedGroup 6 0x15742f8806d03ba17ac1d88609034600440f889b88063108c2dc803100e2068c1044071802a04e4010c609009a069a003c141000e008421b848b00e209e40638cbb0b66307401f8605108501c600380210c0a001c010848b033e01c421b81410b32268403e815f19ca0344214842d0612188c022808b818a0216076879c80fb166416180070042122c0cf8437028205cc01f80d702c501c60d18021800e002402680710b32075c0104071809a08b4010c1a10c11001e0038009004205ac16180071a1e01342cc813303a610d4046856d00fa027c13980ef18a2127c12983211bae01c2010c021000e0024026859913420504046808b04160ac40428dd70093012405c408b832e05d4264856e804300846eb8141086a32ea010c141086a008465d407d9086022c2b7402182820ac42dd82e5030610d4003814502e6042c08c84070042175403e8e06804315ec07a4007828210dc061802108b2080c6ea8cbb0b6616ec6eb8d33003203640b9811f030602bc2cb849d05ca001c70383e1074103661f78459047900860618437028203641618eaf1b8e020c2cc845d1d5e3a646eb8021085603241fa82b31a250086699801908ba175401082d701ba381a06cc0c3086e05040b9819f01b2020c01f8dd709020ac42dd8d330032006c13d874d05be0b84703807d1a2e127406ec0cf0741036606c80d70abe066a06bcdd71a7613ac158801b0b66035c0ba40d981b2375c69d82b1003634540ba40d9898a10b421485b302ea11140ae40c3886e05040a1848d02d605142168cbb0b66030c06c82610abe057206cc437019e030c0a0843702d605140cf81a3028612340cc8cc9018a0374056813a8187050421b816b028a10b42d98cbb0346050c246815f0332345c0ba85990992092c33e80c307c20c2406c40dd835e2f8206cc79d0f22144c056878c81af0c2c05740778586068c0af8185050a0b444e9807681a30b0c12580c7086e05040948e410346122c4e982b101aa1e4a063c4370586050408f8cbb028a04a2057c605015d02ce1898292815f117419140ad811a11e43cf40a5834a0024046c3eb0122065402cc479018d00be013802e80a7326c0568bc6809f16646554003826e002408d80af00a605f400181c9009e039c02c811702020832027c04f02fa000c080829308f20292029c15b00a501662c080f280a704e402980150005014e0e4801500a6023402c80b2811b040c07080e302020232061cc93197a048c65340b9839a323a05bc28d186502c617b8281015b0594656407f9b3634e41dc4063991a2efc0b28ca080972ed4639817f18f1012602480f102ce2ee2024cbbd02fe322a019cc9b197205fc5e34031853a1d82012c24b004a140c18282c113ed009630480038012065405c8025009a035c02980ad0006037c01880fb00fe03fa018c23f01b9000e004804d016e00240ca80b9004a000c026805300620124013822d02220832018c32504960b0c01980311a6e16dc025403185860c9403185b703c204340184063864a1a0c0258e8080670c24019404b816216c412583250186018c2a0815880630c24161824b0bae00c40f381cf024e128c0f7804b022a048433e40258012013415280b90092009406880d78012065406c81b5032a02e406f80d701bb11e406e40d7817208fc06b41c9832a00220b6c0ef09162f1c0e4816d198907365e08165194507266518487195907161688e188383141418041bf87d20f9400441bb811e022410041b78b32010a0d7cbd502462f5a02bc3c309be015c1148d2c8337051c2144197826a345a07ecde3014d036e3d781a301b503ce3c581a301e5037e06f823f01f900c6192824b0061064e2bd8a41004505e60bd8179029906466558cb701e2325a07cc36501f1063e1b28346831b0d941a2418986ca0d42053c365014d01061bb804083030f34020417f86ea01020bbc373008105b61b8804082cf0dbc020416586d60102091c369008103c61b3804080fb115403e405780ae03c208ec2d9023901be091813480c701bc031412b80de04aa05acdd307de02d20aecd130522178a0acc455075d00560cd8014825f04bc3b7414b83c63aa201fc03f07320102077c39713be0102041ca1300831e6c0d180410106065423c80ee8293333c66285c919a1051e222848c827b182c4dc413b862e1e1a09cc1a10011035630280d4805705b40154137816e04d60268008806300c44f3413383a6371a068c0b701a2014c03f80ac81eb02dc34c805281e3137c602403b8c1200ea059c0e1016603d415d80f0805f1824017412d93120db2038c071056a04b46424121861206fc090412985863b9a093c26d1cc1048e22e815c823b0b9c000827e81b30a9406c8475018d021604281e68237066c029400380061982026c0030099045e00186568223000c49c41038006250a080c0030bd903fe001890c81fb000c42a40fb8006250207cc00307b103d6001895081e7000c45040f180062572077c003110d039e001887e81c7000c4a540e18006251206fc00310910376001892481b7000c48f40d98006240206bc0031189034600188b8818f000c41b40b98006236205bc003120502ce001881e815f000c47d40ad800623ba053c00307a9029600189548123000c47b40838006259a030c0610bc10206220848b073101e604c80ef1311) (ReplayFast.packedGroup 6 0x1eac14b80f71b06013a002c28b0066303c26e81890d1a1a446888d411b6604c40068005020e019c60384c10372063c1d1806b18320ffc12a86a1099215cc0e08c1480d7301c2bd825d050a06f40fd80c5025e2f32033c21d071e018460d40338072041409886371b66351406086910226125c0d481891886054c655400982aa05ac0af8087082a31c46128c0d020a02440358231000600cc644800900ba325409884dd1b661a440c4400980d62fb40044033810e055403582310006019c1c2837f17da00ca035c08702aa05ac638809102be30346128105082a317c02d81310c76196c0358e1d184a1aa46444091984a0a2c146823118bd019e0438b0d02be30340aa8c2502d631c4585841500ce01341bf80030056104c7038c5f1c3e3262033c00902aa021c0b58c7102be00540408023191a025c64a8067181a309420a803d011a391c64884d30b9a32642118109012236e462f40918d86104c1538125015100260438b0d02d631c458580150102027c01e8091004602340048e471922024c02885cd1931024e02c8c9a80a3055401e806702be108c0848081012613c404380691c0e3aec2f9809d03fa153c02881bb05b608ca004c023007a055400a8081010e10b421480b109de111422680450022262404980090c55027e0438081012e02446464097810e0f2c0118062811b02fc062809d015501de0098019012500ae226802a8067008c2b4401d803a13ac019850280c70ed40424033806605ac0af87c88067131c262801d09d6000c04380330396018c040816102ae271c325809f0aae025c09e40638006104c26284c71442193c3e480870102053c04f8557036208d44dc4033810e01dc019401d810e0074061806309361f240ab808d0161018e061807b0046021c050806300ee01a405280b1088e109c0ab817502e20a0c1a44063803a031c6fb80870102008c216842702aa0114031879d03021e7a063c08709fe06b40aa839081870074043814f017302c4057c42d09d2023603b81ac803b01ec043814105860074058407b810e028403d8087011602340a7811f043e374a03dc0870116057c01f4037810e055470e8428805730740154023810e01ec0aa80230aba38740584023804601dc03880810475008e03d808702aa01c4040809f04e6008c0b8823a8047021c050807b02be022c01b8155013e02bc26582850102008c3ca8c8114b2316a057c4c91a2d022e1f780ae80f70204043803f0aba022c2a884c300e2005403d851b070608ea03dc0c50f562f7a01bc07100da0204043816b02ae030c05c80c70aba130c064807b047600dc4dc40c993c608ea063c08702d600fa061c16b010e00fc043816b0aba00ca05eccb7178a05fc64b40b983c6203204dc0c50136337201dc03b1942048c658403b81e205dc6524031806200ea010c02100750096012803a803b007401d407580ea00ea058c19b007502be718803a815738bc01d40a5828e00ea050c0d50075027e117803a81230a0401d408d844200ea045c0cf0075021e21b803a8107116401d4081834600ea03ec441007501de300803a80e3066401d406f87c200ea034c48d00750186245803a80b3120c01d404d890200ea025c45b0075009e01d848b004d00b6275802c809301846cd4047872a020a01bc329006d00ee0e48059012100c6050809907b500be1fb8428804306fc31584230906115c0008020804b18140018439028210b415886c3041606da00ec0030872050428081e30aba155c00e842d1d4e0ac421586c307ea034c19e401d8aae157400181410872078c280819f0c0a16cc0ba801f03ee0074214844d07ee14341d7814d05c60b7416a81f502e608ac00d8086803b15742ab81f7037e10e40d1819f0c0a0d5c70e81730906045466d8047025a084c3c88d83003a076462b8c9d17c61c545e44021890606fc302862b0102133c703815f023a1662004c5010aba155c0fb812a800f02ac07680da8007001c0128009005e000c1168295014a0082001c0a5000500be004848b00490026012808d005e00240038220805f001c05e8141001210dc018816b00ee051421685bb005e0ce2018c031086e00941e58007007605b469985bb029100ee69e80b08063009421b8199002a001c0a080310216058400d8187004e03a40378d0f0162375c2ac819d0f821ef43df872f042d00c621b8025000e05040948173056e00c42af8e3303260d32018c437004d00be0348e32804f2f1c1408041198900960a08025004e10dc117819b183a00ca013c06d039200946878007002a069c0268031004e05ac0af802f02d606141428309173209342b7402780620094687806d000e00ec019802703661074024403b839200540d3804d058605bc01d4031804a10d4018816b006500c621a81410062051465d4031886a00940194027804e012a012c025086e10d401880038012013400186088063009421b8138804b00940a08031197501b60d28138804b00540a08031085a01b407785bb000e064403881a50c0e00940884071828210b42ae85bb0a0600540fc8021085218140d180451b06025c045402183920082036c06d027201b401881f9026a1822036c1410062001c65d81a300ee06443028d8280630504018816b028900c601f80150282375c01882b1058a3a9c0648e9d000e155c69d84eb0a06))) (q (q (ReplayFast.packedGroup 5 0x1a0407480eb04360752003c087010200540af8009000a008c009800b0042001c02d84df03560e8c07683a500f2262460a8bfb012a00e40828229018219540ed4007882a021c0408071002a057c00480050046004c047800b0042016c26f8089006600c4025804500fe00dc003403389be08a41e181db0d3e029a018c05b006201e45f38bfb09720092018c031095e130425c84b517f6314c65e80e9021e396c54c403180b600945e68be7006a03a40c6821b1489009601c81051c2e0632005c01300460014004815f010e002c010cc0918ce00e425c83a5031a1a1431380f8801700040aa816b010e002c63f828d1859002e043816b02aa001400f828b002605e40448001004600240af808b00e2020401283c3001634e407281f70042387405c4021810e052c011856500b20084095400b80163874003402580520a34605802518f900a66018c2b004b00e425c83a501fa063200fc9f3051a0a3c61840138002008c0028009010e057c0aa816b00e2020420a8003028633c4034800d02ee03c4009801f004a00a4057803a8053387402b8cbc804b319470e8c60803f32fc70e8ca880272fe470e8bf4801b318c65a8c111852070c5fb805b09be041411489b502610006000808700460014004815f02aa01c4040801319be003400340139c3a155c058400d8046055400a8081010e032c031803d1312023402580ab008a05a422a8ea700a210a2003cbef17ce2fdc5fd8bf900720e9426c80288003021c0aa808100ee052c0bd80130142008c002815f011605ac00a8071003e01642ab838f0002003405580070092023404d816900a206da006c09d073a001a000c17b0142022c000809d0019000600080a108ae381c1fa8ab10085007e05883850add003600c8013088e34e4753850b014601a42f9854f0466071416d837b0f26071a002c08702be022c0aa816b010201941188003024a05e40a680051a9a13cc006802300620e142a1856f004a16cc00f8021013a0e7404240078426001a018c003010e02c42ab862a801b021c0aa8231037e000a002c15f010e055411881250006053404a8179051600240b58415000a305c63f8c2d00720414006837f085a32a427b805d006500360438415004632d466384b9074a06343408635026201740068ca8800b021c0aa8231000a000c1bf8023001b0e142b44005810e0554118815f024a000c0a6817905160194004808b02d600540408415085a10a42d0871709ee0a9c15185b3089e3ad4006800518ea302c02e84dd020a373c0c4400d83e602640188bcf0f560a5c07b8d830b3230ba002c1f3012a0194002805500ba2fd404c803117ae) (ReplayFast.packedGroup 4 0x6fc05087a10f2e1e6405987a6800f020403a8208800b26945b18041161500060aa816b00e20204043800900020184003800d001e00140918c33051a31ec2af855919e231f463f835317e50016007808702d605540028007001a007c0008013051a29e453b800b184d004e007808702d605540028007001a007c0008aed15d6002c63a400f801a001c0008061001205540b5815f010e10541bf802f029a02540078c27051a31d2007c1ab00be13940c4868d016e302c6118039020a0302006c00100c200140438c6a80170134005400780020184002808718d6021c000806102aa001c619400b8056381a003c1ab000201840028009010e057c0b580710102105402d800b0006306c0828007026218ec32d800d0faa33c400780cd0f05003e5f98bb317f100362ac8cf1046e26c43da400b80b606ac000800902aa05ac0af8087082a0dfc1c5802f029a02540038c0b181e304c27281890d262eca003c039001d0006002800902aa05ac0af80710102021c20a80230002004c0038cb318c6304461481c3001a12e402d87ad01da0092003c0130002008c002800902aa057c0438415001600840038c17185a331c02d84b9074a0092003c087010201c40af81550012001401180130016008426f8007180630ac014803909720e941e1818d17d2)) (q (ReplayFast.packedGroup 3 0x21c0018001004e0022001c0010012021c003856300a6001c0408009002a01bc69e801109d6157c0368071000628bc0408559005a02b43c24003801201b40438007002a34f474480050006006c164817280130014003808701020284004800100da00742cc8d83017900260438001007d0016043808b023e020c1f78409000e000c00280b5043e15d427480730b7d0016041808707de102404580070006002c00480010baa01cc0028457029e062c753400b811632ec0a880468013021c045811f01060fbc20481d3000e000c6728d33000a00fc00c813f070201bc00b8dad0532381a003c1bf00da01ec040807d000e) (ReplayFast.packedGroup 0 0x3000202043d14003810201c405d4001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25314 : (runProg 6 (evenMask 217) (s25314,get4 s25314 0) p25314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h46 h47 h60 h64 h76 h80 h84 h98 h103 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have good : Claims4 f s25314 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5057 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),Z6108,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2165,(R Z7169 u64 64),Z2165,Z2165⟩,(R u120 Z3298 120)⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5266,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1355,Z6276,Z1355,Z1355⟩,⟨(R u80 Z2476 80),(R Z7715 u44 44),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3632⟩,⟨⟨(R u80 Z397 80),(R (R Z5403 u20 20) u84 84),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1509 29),(R Z6532 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u120 Z2666 120),(R Z3996 u8 8)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z5958,(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1852,Z6660,Z1852,Z1852⟩,(R u60 Z2958 60),(R Z4770 u8 8)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1154 24),Z6154,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2225,Z7312,Z2225,Z2225⟩,Z3353⟩,⟨⟨(R u65 Z233 65),Z5293,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,Z6378,Z1400,Z1400⟩,⟨(R u113 Z2509 113),(R Z7769 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩,⟨⟨Z505,Z5479,Z505,Z505⟩,⟨(R u93 Z1590 93),(R Z6564 u98 98),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u120 Z2772 120),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5998,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1920 u103 103),Z6692,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2999,(R (R (R Z4792 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z6202,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u76 Z2286 76),Z7531,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3454⟩,⟨⟨Z295,(R (R (R Z5332 u20 20) u84 84) u103 103),Z295,Z295⟩,⟨Z1440,Z6416,Z1440,Z1440⟩,⟨(R u49 Z2532 49),(R Z7820 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3800⟩,⟨⟨(R u76 Z548 76),Z5579,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1733,Z6596,Z1733,Z1733⟩,(R u120 Z2815 120),Z4314⟩,⟨⟨Z927,Z6030,Z927,Z927⟩,⟨Z1984,(R Z6862 u64 64),Z1984,Z1984⟩,(R Z3048 u124 124),(R Z4825 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1327,Z6238,Z1327,Z1327⟩,⟨(R u109 Z2361 109),(R Z7598 u44 44),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3546⟩,⟨⟨Z343,(R (R Z5376 u20 20) u84 84),Z343,Z343⟩,⟨(R u93 Z1492 93),(R Z6494 u98 98),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2589 49),Z3873⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z5746,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1815,(R Z6628 u64 64),Z1815,Z1815⟩,(R u120 Z2880 120),Z4556⟩,⟨⟨Z982,Z6072,Z982,Z982⟩,⟨(R u120 Z2070 120),(R Z7026 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3195,(R Z4857 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5065 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1127,Z6128,Z1127,Z1127⟩,⟨(R Z2183 u98 98),(R Z7220 u44 44),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u76 Z176 76),Z5275,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1359,(R Z6292 u64 64),Z1359,Z1359⟩,⟨(R u80 Z2480 80),(R (R Z7734 u44 44) u98 98),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3641⟩,⟨⟨Z455,Z5422,Z455,Z455⟩,⟨(R u93 Z1531 93),(R Z6540 u98 98),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2713 113),(R (R Z4020 u8 8) u103 103)⟩,⟨⟨Z724,Z5966,Z724,Z724⟩,⟨Z1862,Z6668,Z1862,Z1862⟩,Z2978,(R (R Z4776 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5193 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,Z6164,Z1167,Z1167⟩,⟨(R Z2237 u111 111),(R Z7370 u44 44),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3375⟩,⟨⟨Z255,Z5312,Z255,Z255⟩,⟨Z1406,Z6386,Z1406,Z1406⟩,⟨(R u113 Z2515 113),(R Z7778 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3756⟩,⟨⟨Z525,Z5502,Z525,Z525⟩,⟨(R u93 Z1594 93),Z6572,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u120 Z2776 120),(R (R Z4273 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1940,(R Z6700 u64 64),Z1940,Z1940⟩,Z3011,(R (R (R Z4798 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z87 u98 98),Z5217,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u29 Z1255 29),Z6210,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2316 109),Z7541,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩,⟨⟨Z299,(R (R Z5342 u20 20) u84 84),Z299,Z299⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6424 u44 44),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u113 Z2553 113),(R Z7825 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3818⟩,⟨⟨Z557,Z5620,Z557,Z557⟩,⟨Z1765,(R Z6604 u44 44),Z1765,Z1765⟩,(R u120 Z2822 120),Z4336⟩,⟨⟨(R Z931 u84 84),Z6040,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1996,Z6875,Z1996,Z1996⟩,(R u60 Z3054 60),(R Z4829 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5246,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1337,Z6252,Z1337,Z1337⟩,⟨(R u47 (R u45 Z2383 45) 47),(R Z7614 u44 44),(R u47 (R u45 Z2383 45) 47),(R u47 (R u45 Z2383 45) 47)⟩,Z3564⟩,⟨⟨(R Z350 u103 103),(R (R (R Z5382 u20 20) u84 84) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1496 93),Z6504,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2603 113),Z3878⟩,⟨⟨(R u76 Z607 76),Z5772,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1821,(R Z6636 u44 44),Z1821,Z1821⟩,(R u120 (R Z2889 u88 88) 120),(R Z4592 u103 103)⟩,⟨⟨(R Z986 u84 84),Z6080,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u120 Z2075 120),(R Z7061 u44 44),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3208,(R Z4863 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5078 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u88 88),Z6136,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2187 u98 98),(R Z7265 u44 44),(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3320⟩,⟨⟨(R u76 Z185 76),Z5283,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1370,(R Z6362 u98 98),Z1370,Z1370⟩,⟨(R u49 Z2494 49),(R (R Z7748 u44 44) u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3647⟩,⟨⟨Z478,Z5434,Z478,Z478⟩,⟨Z1552,(R Z6548 u98 98),Z1552,Z1552⟩,Z2742,(R (R Z4190 u20 20) u84 84)⟩,⟨⟨(R Z776 u111 111),Z5978,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1866 u98 98),Z6676,(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2991,(R (R (R Z4784 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5197 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1193,Z6180,Z1193,Z1193⟩,⟨Z2269,(R Z7381 u44 44),Z2269,Z2269⟩,Z3390⟩,⟨⟨Z276,(R (R Z5318 u20 20) u84 84),Z276,Z276⟩,⟨Z1410,Z6394,Z1410,Z1410⟩,⟨(R u49 Z2523 49),(R Z7797 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3764⟩,⟨⟨(R Z536 u12 12),Z5527,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u80 Z1651 80),Z6580,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2787,(R (R Z4280 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6014,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1971 u98 98),(R Z6712 u64 64),(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z3038,(R (R Z4805 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5226,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1292 93),Z6218,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2324 109),(R Z7545 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨(R Z321 u8 8),(R (R Z5350 u20 20) u84 84),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1484 93),Z6432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,(R (R Z7832 u44 44) u64 64),Z2575,Z2575⟩,Z3830⟩,⟨⟨(R u76 Z593 76),Z5658,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1789,Z6612,Z1789,Z1789⟩,(R u120 Z2867 120),Z4386⟩,⟨⟨Z936,Z6052,Z936,Z936⟩,⟨Z2035,(R Z6952 u44 44),Z2035,Z2035⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z4837 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5253,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z6260,Z1344,Z1344⟩,⟨(R u47 (R u45 Z2393 45) 47),(R (R Z7690 u44 44) u98 98),(R u47 (R u45 Z2393 45) 47),(R u47 (R u45 Z2393 45) 47)⟩,Z3589⟩,⟨⟨(R u80 Z381 80),(R (R Z5388 u20 20) u84 84),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1500,Z6512,Z1500,Z1500⟩,(R u113 Z2613 113),(R (R Z3910 u20 20) u84 84)⟩,⟨⟨(R u76 Z611 76),(R Z5818 u103 103),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1828,(R Z6644 u44 44),Z1828,Z1828⟩,(R u49 Z2895 49),(R Z4758 u8 8)⟩,⟨⟨(R u93 Z1077 93),Z6088,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2115 109),(R Z7106 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z3233 u61 61) u64 64),(R Z4869 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5097,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1147 u88 88),Z6146,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u47 Z2207 47),(R Z7275 u44 44),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3337⟩,⟨⟨(R u65 Z221 65),(R Z5287 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1391,Z6370,Z1391,Z1391⟩,⟨(R u49 Z2505 49),(R (R Z7752 u44 44) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3689⟩,⟨⟨(R u76 Z498 76),Z5464,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1557 29),(R Z6556 u98 98),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u120 Z2763 120),Z4198⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5990 u98 98),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1870 u98 98),Z6684,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R Z2995 u124 124),(R (R (R Z4788 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5206 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1198 u88 88),(R Z6194 u98 98),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u76 Z2277 76),Z7497,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3427⟩,⟨⟨Z287,(R (R Z5322 u20 20) u84 84),Z287,Z287⟩,⟨Z1414,Z6408,Z1414,Z1414⟩,⟨(R u49 Z2528 49),(R (R Z7802 u44 44) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3793⟩,⟨⟨(R u76 Z544 76),(R Z5551 u103 103),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2809 u56 56),(R (R Z4296 u20 20) u84 84)⟩,⟨⟨(R Z906 u20 20),Z6022,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1975 u98 98),(R (R Z6847 u64 64) u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3044,(R Z4817 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5236,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1310,Z6226,Z1310,Z1310⟩,⟨(R u109 Z2356 109),Z7559,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3503⟩,⟨⟨Z329,(R (R Z5368 u20 20) u84 84),Z329,Z329⟩,⟨(R u93 Z1488 93),Z6440,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),(R Z7848 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3861⟩,⟨⟨(R u80 (R u76 Z598 76) 80),Z5701,(R u80 (R u76 Z598 76) 80),(R u80 (R u76 Z598 76) 80)⟩,⟨Z1811,Z6620,Z1811,Z1811⟩,(R u120 Z2872 120),Z4414⟩,⟨⟨(R Z960 u20 20),(R Z6064 u98 98),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z7009 u44 44),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4848 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z5260 u103 103),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1351,(R Z6268 u44 44),Z1351,Z1351⟩,⟨(R u47 (R u45 Z2397 45) 47),(R Z7711 u64 64),(R u47 (R u45 Z2397 45) 47),(R u47 (R u45 Z2397 45) 47)⟩,Z3615⟩,⟨⟨(R u80 Z388 80),(R (R (R Z5396 u20 20) u84 84) u103 103),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1505 29),Z6520,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2617 113),(R (R (R Z3987 u8 8) u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5852,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1837,(R (R Z6652 u44 44) u64 64),Z1837,Z1837⟩,Z2942,(R Z4766 u8 8)⟩,⟨⟨Z1091,Z6096,Z1091,Z1091⟩,⟨Z2136,(R Z7152 u44 44),Z2136,Z2136⟩,(R Z3260 u111 111),(R (R Z4881 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5058,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1108 24),Z6114,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2174,(R Z7181 u44 44),Z2174,Z2174⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5270,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1356,Z6278,Z1356,Z1356⟩,⟨(R u80 Z2477 80),(R Z7716 u44 44),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3633⟩,⟨⟨(R Z402 u88 88),(R (R Z5410 u20 20) u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1510 29),(R Z6534 u98 98),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2678 u84 84) u124 124),(R Z4016 u8 8)⟩,⟨⟨(R (R Z696 u13 13) u46 46),Z5960,(R (R Z696 u13 13) u46 46),(R (R Z696 u13 13) u46 46)⟩,⟨Z1853,Z6662,Z1853,Z1853⟩,(R u60 Z2959 60),(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5160,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1155 24),Z6156,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2229,(R Z7346 u44 44),Z2229,Z2229⟩,Z3357⟩,⟨⟨(R u65 Z239 65),Z5297,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,Z6380,Z1401,Z1401⟩,⟨(R u113 Z2512 113),(R Z7775 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩,⟨⟨Z510,Z5480,Z510,Z510⟩,⟨(R u93 Z1591 93),(R (R Z6566 u64 64) u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u120 Z2773 120),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z6000,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,(R u60 Z3005 60),(R (R (R Z4793 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5213,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z6204,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R Z2289 u124 124),(R Z7532 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3455⟩,⟨⟨Z296,(R (R Z5334 u20 20) u84 84),Z296,Z296⟩,⟨(R u76 Z1442 76),Z6418,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u113 Z2549 113),(R Z7821 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨Z551,Z5593,Z551,Z551⟩,⟨Z1734,(R Z6598 u64 64),Z1734,Z1734⟩,(R u120 Z2817 120),Z4316⟩,⟨⟨Z928,Z6034,Z928,Z928⟩,⟨Z1987,(R Z6863 u44 44),Z1987,Z1987⟩,(R Z3049 u124 124),(R Z4826 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5241,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1329,Z6240,Z1329,Z1329⟩,⟨(R u109 Z2362 109),(R Z7605 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3547⟩,⟨⟨Z347,(R (R Z5377 u20 20) u84 84),Z347,Z347⟩,⟨(R u93 Z1493 93),(R Z6496 u98 98),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2590 49),Z3874⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5753 u103 103),(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨(R Z1817 u103 103),(R Z6630 u44 44),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2883 120),(R Z4558 u103 103)⟩,⟨⟨(R Z983 u84 84),(R Z6074 u44 44),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u120 Z2072 120),Z7028,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3205,(R Z4859 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5068,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1138,(R Z6130 u98 98),Z1138,Z1138⟩,⟨(R Z2184 u98 98),(R Z7241 u44 44),(R Z2184 u98 98),(R Z2184 u98 98)⟩,Z3317⟩,⟨⟨(R u76 Z178 76),(R Z5277 u103 103),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,⟨(R u80 Z2481 80),(R (R Z7740 u64 64) u98 98),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3642⟩,⟨⟨Z459,(R Z5423 u103 103),Z459,Z459⟩,⟨(R u93 Z1533 93),(R (R Z6542 u44 44) u98 98),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2719 113),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z741,Z5968,Z741,Z741⟩,⟨Z1863,(R Z6670 u64 64),Z1863,Z1863⟩,Z2979,(R Z4777 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5194 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1186,(R Z6166 u64 64),Z1186,Z1186⟩,⟨(R Z2238 u111 111),(R Z7378 u44 44),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3382⟩,⟨⟨Z256,(R (R Z5313 u20 20) u84 84),Z256,Z256⟩,⟨Z1407,Z6388,Z1407,Z1407⟩,⟨(R u113 Z2516 113),(R Z7779 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨Z528,Z5516,Z528,Z528⟩,⟨(R u93 Z1595 93),(R Z6574 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2778,(R (R Z4274 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6008,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,Z6704,Z1943,Z1943⟩,Z3015,(R Z4799 u8 8)⟩⟩,⟨⟨⟨Z88,Z5220,Z88,Z88⟩,⟨(R u93 Z1281 93),Z6212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),Z7542,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩,⟨⟨Z300,(R (R Z5343 u20 20) u84 84),Z300,Z300⟩,⟨(R u29 Z1473 29),Z6426,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2555 113),(R (R Z7826 u44 44) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3821⟩,⟨⟨Z558,Z5633,Z558,Z558⟩,⟨Z1770,Z6606,Z1770,Z1770⟩,Z2828,(R Z4338 u103 103)⟩,⟨⟨(R Z932 u84 84),Z6046,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2030,Z6876,Z2030,Z2030⟩,(R u60 Z3056 60),(R (R Z4830 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R Z6254 u98 98),Z1341,Z1341⟩,⟨(R u47 (R u45 Z2384 45) 47),(R (R Z7617 u44 44) u64 64),(R u47 (R u45 Z2384 45) 47),(R u47 (R u45 Z2384 45) 47)⟩,Z3566⟩,⟨⟨(R Z351 u103 103),(R (R Z5383 u20 20) u84 84),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1497 93),(R Z6506 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2604 113),Z3879⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5797,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1822,(R Z6638 u44 44),Z1822,Z1822⟩,(R u120 (R Z2890 u88 88) 120),(R Z4751 u8 8)⟩,⟨⟨Z988,Z6082,Z988,Z988⟩,⟨(R u120 Z2076 120),Z7082,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3209,(R Z4866 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5079 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1144 u88 88),Z6138,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u98 98),(R Z7272 u44 44),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3323⟩,⟨⟨(R Z190 u84 84),Z5284,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1380,(R Z6364 u98 98),Z1380,Z1380⟩,⟨(R u49 Z2495 49),(R (R Z7749 u44 44) u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3649⟩,⟨⟨(R Z483 u12 12),Z5436,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1554 29),(R Z6550 u98 98),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2754,Z4194⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5980,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1867 u98 98),Z6678,(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2992,(R (R (R Z4785 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5199 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1195 u88 88),Z6182,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2270,(R (R Z7382 u44 44) u64 64),Z2270,Z2270⟩,Z3413⟩,⟨⟨Z277,(R (R (R Z5319 u20 20) u84 84) u103 103),Z277,Z277⟩,⟨Z1411,Z6396,Z1411,Z1411⟩,⟨(R u49 Z2524 49),(R Z7798 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3765⟩,⟨⟨(R u76 Z539 76),Z5531,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1654 u88 88),Z6582,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2801,(R (R (R Z4284 u20 20) u84 84) u103 103)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6016,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1972 u98 98),Z6798,(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3041,(R Z4806 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5227 u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1293 93),Z6220,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2325 109),(R Z7547 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3498⟩,⟨⟨(R Z323 u8 8),(R (R Z5353 u20 20) u84 84),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1485 93),Z6434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),Z7835,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3833⟩,⟨⟨(R u76 Z595 76),Z5675,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1791,Z6614,Z1791,Z1791⟩,(R u120 Z2868 120),Z4388⟩,⟨⟨(R Z957 u20 20),Z6058,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2041,Z6956,Z2041,Z2041⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z4839 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5256,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,Z6262,Z1347,Z1347⟩,⟨(R u47 (R u45 Z2394 45) 47),(R (R Z7696 u64 64) u98 98),(R u47 (R u45 Z2394 45) 47),(R u47 (R u45 Z2394 45) 47)⟩,Z3591⟩,⟨⟨Z383,(R (R Z5389 u20 20) u84 84),Z383,Z383⟩,⟨(R u29 Z1501 29),Z6514,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2614 113),(R Z3983 u8 8)⟩,⟨⟨(R u76 Z615 76),(R Z5831 u103 103),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1830,(R Z6646 u44 44),Z1830,Z1830⟩,(R (R Z2916 u41 41) u61 61),(R Z4759 u8 8)⟩,⟨⟨(R u93 Z1082 93),Z6090,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2116 109),(R Z7121 u44 44),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3242,(R Z4874 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5107 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z6148,Z1148,Z1148⟩,⟨Z2209,(R (R Z7277 u44 44) u64 64),Z2209,Z2209⟩,Z3339⟩,⟨⟨(R u65 Z226 65),(R Z5290 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1394,Z6372,Z1394,Z1394⟩,⟨(R u113 Z2506 113),(R (R (R Z7753 u44 44) u64 64) u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩,⟨⟨(R u76 Z499 76),(R Z5473 u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1564 29),(R Z6558 u98 98),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2764 120),(R Z4223 u103 103)⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z5992 u98 98),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u109 Z1905 109),(R Z6686 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2996 u124 124),(R (R (R Z4789 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5207 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1199 u88 88),(R Z6196 u98 98),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2279,(R Z7500 u64 64),Z2279,Z2279⟩,Z3428⟩,⟨⟨Z289,(R (R Z5328 u20 20) u84 84),Z289,Z289⟩,⟨(R u60 Z1417 60),(R Z6410 u98 98),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2529 49),Z7810,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3794⟩,⟨⟨(R u76 Z545 76),(R Z5560 u103 103),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6590,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2810 u56 56),(R (R Z4306 u20 20) u84 84)⟩,⟨⟨(R Z907 u20 20),Z6024,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1976 u98 98),(R Z6849 u44 44),(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z3045,(R (R Z4818 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5237,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,Z6228,Z1321,Z1321⟩,⟨(R u109 Z2357 109),(R Z7565 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3505⟩,⟨⟨Z332,(R (R Z5373 u20 20) u84 84),Z332,Z332⟩,⟨(R u93 Z1489 93),Z6442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2586 49),Z3864⟩,⟨⟨(R u76 Z600 76),(R Z5727 u103 103),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R Z1812 u103 103),Z6622,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u120 Z2874 120),Z4546⟩,⟨⟨Z962,Z6066,Z962,Z962⟩,⟨Z2067,Z7011,Z2067,Z2067⟩,(R u109 (R u93 Z3151 93) 109),(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5261,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1352,Z6270,Z1352,Z1352⟩,⟨(R u47 (R u45 Z2398 45) 47),(R Z7712 u44 44),(R u47 (R u45 Z2398 45) 47),(R u47 (R u45 Z2398 45) 47)⟩,Z3618⟩,⟨⟨(R u80 Z390 80),(R (R Z5398 u20 20) u84 84),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1506 29),Z6522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2628,(R (R (R Z3988 u8 8) u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5855,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1849,Z6654,Z1849,Z1849⟩,Z2946,(R Z4767 u8 8)⟩,⟨⟨Z1095,(R Z6098 u64 64),Z1095,Z1095⟩,⟨Z2156,(R Z7153 u44 44),Z2156,Z2156⟩,(R Z3261 u111 111),(R (R Z4882 u8 8) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5062,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1111 24),Z6118,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2178,Z7207,Z2178,Z2178⟩,(R u120 Z3304 120)⟩,⟨⟨(R u76 Z172 76),Z5271,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1357,Z6280,Z1357,Z1357⟩,⟨Z2478,Z7725,Z2478,Z2478⟩,Z3635⟩,⟨⟨(R u1 Z408 1),(R (R Z5411 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1527 93),(R Z6536 u98 98),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2682 49),(R (R Z4017 u8 8) u103 103)⟩,⟨⟨(R u80 Z708 80),Z5962,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1854,Z6664,Z1854,Z1854⟩,(R u60 Z2962 60),(R Z4773 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5178,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1158 24),Z6158,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2235,(R (R Z7355 u44 44) u98 98),Z2235,Z2235⟩,Z3359⟩,⟨⟨Z244,Z5298,Z244,Z244⟩,⟨Z1403,Z6382,Z1403,Z1403⟩,⟨(R u113 Z2513 113),(R Z7776 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3713⟩,⟨⟨Z512,(R Z5483 u103 103),Z512,Z512⟩,⟨(R u93 Z1592 93),(R (R Z6568 u64 64) u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u120 Z2774 120),(R (R Z4265 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z6002 u44 44),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1936,Z6696,Z1936,Z1936⟩,(R u60 Z3006 60),(R (R (R Z4794 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5214 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z6206 u44 44),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2314 109),(R Z7539 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3456⟩,⟨⟨Z297,(R (R Z5335 u20 20) u84 84),Z297,Z297⟩,⟨(R u76 Z1445 76),Z6420,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2550 113),(R (R Z7822 u44 44) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩,⟨⟨Z554,Z5603,Z554,Z554⟩,⟨Z1735,(R Z6600 u64 64),Z1735,Z1735⟩,(R u120 Z2818 120),Z4318⟩,⟨⟨Z929,Z6036,Z929,Z929⟩,⟨(R u47 Z1994 47),(R Z6866 u44 44),(R u47 Z1994 47),(R u47 Z1994 47)⟩,(R Z3050 u124 124),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5242,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1330,Z6242,Z1330,Z1330⟩,⟨(R u109 Z2363 109),(R Z7612 u44 44),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3550⟩,⟨⟨(R Z348 u103 103),(R (R Z5380 u20 20) u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1494 93),Z6500,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2591 49),Z3875⟩,⟨⟨(R u76 Z605 76),Z5754,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1818,(R Z6632 u44 44),Z1818,Z1818⟩,(R u120 Z2887 120),(R Z4560 u103 103)⟩,⟨⟨(R Z984 u84 84),(R Z6076 u44 44),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u120 Z2073 120),Z7029,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3206,(R (R Z4860 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5073 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1140,(R Z6132 u98 98),Z1140,Z1140⟩,⟨Z2185,(R (R Z7250 u44 44) u98 98),Z2185,Z2185⟩,Z3318⟩,⟨⟨Z180,Z5278,Z180,Z180⟩,⟨Z1368,Z6352,Z1368,Z1368⟩,⟨(R Z2482 u111 111),(R (R Z7741 u44 44) u98 98),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3644⟩,⟨⟨Z465,Z5426,Z465,Z465⟩,⟨(R u93 Z1534 93),(R (R Z6544 u44 44) u98 98),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2731,Z4134⟩,⟨⟨(R u80 Z755 80),Z5974,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1864,(R Z6672 u64 64),Z1864,Z1864⟩,Z2989,(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5195 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1187,(R Z6168 u64 64),Z1187,Z1187⟩,⟨(R Z2240 u111 111),(R Z7379 u44 44),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3384⟩,⟨⟨Z267,(R (R Z5314 u20 20) u84 84),Z267,Z267⟩,⟨Z1408,Z6390,Z1408,Z1408⟩,⟨(R u113 Z2521 113),(R (R Z7781 u44 44) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3762⟩,⟨⟨Z531,(R Z5524 u103 103),Z531,Z531⟩,⟨Z1606,(R Z6576 u44 44),Z1606,Z1606⟩,Z2780,(R (R Z4276 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6010,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1948 u37 37) u46 46),(R Z6706 u64 64),(R (R Z1948 u37 37) u46 46),(R (R Z1948 u37 37) u46 46)⟩,Z3018,(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5221,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1286 93),Z6214,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),Z7543,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨Z315,(R (R Z5345 u20 20) u84 84),Z315,Z315⟩,⟨(R u29 Z1477 29),Z6428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),(R Z7830 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3823⟩,⟨⟨Z564,Z5638,Z564,Z564⟩,⟨Z1787,Z6608,Z1787,Z1787⟩,Z2831,(R Z4340 u103 103)⟩,⟨⟨(R Z933 u84 84),Z6048,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2031,(R Z6910 u44 44),Z2031,Z2031⟩,(R u60 Z3061 60),(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5249,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R Z6256 u98 98),Z1342,Z1342⟩,⟨(R u47 (R u45 Z2385 45) 47),Z7625,(R u47 (R u45 Z2385 45) 47),(R u47 (R u45 Z2385 45) 47)⟩,Z3569⟩,⟨⟨(R Z352 u103 103),(R (R Z5384 u20 20) u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1498 93),(R Z6508 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2605 113),Z3880⟩,⟨⟨(R u80 (R u76 Z609 76) 80),Z5802,(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1824,(R Z6640 u44 44),Z1824,Z1824⟩,(R u120 (R Z2891 u88 88) 120),(R (R (R Z4752 u8 8) u20 20) u84 84)⟩,⟨⟨(R u93 Z1070 93),Z6084,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2078 u103 103),Z7087,(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3211,(R Z4867 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5083 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1145 u88 88),(R Z6142 u44 44),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,(R Z7273 u44 44),Z2189,Z2189⟩,Z3328⟩,⟨⟨Z194,(R Z5285 u103 103),Z194,Z194⟩,⟨Z1382,Z6366,Z1382,Z1382⟩,⟨(R u49 Z2497 49),(R (R Z7750 u44 44) u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3651⟩,⟨⟨(R u76 Z488 76),Z5438,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1555 29),(R Z6552 u98 98),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2757 u56 56),Z4196⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5986,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1868 u98 98),Z6680,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R Z2993 u124 124),(R (R (R Z4786 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5202 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1196 u88 88),Z6184,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u76 Z2272 76),Z7390,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3422⟩,⟨⟨Z283,(R (R Z5320 u20 20) u84 84),Z283,Z283⟩,⟨Z1412,(R Z6398 u64 64),Z1412,Z1412⟩,⟨(R u49 Z2525 49),(R Z7799 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3767⟩,⟨⟨(R u76 Z541 76),Z5542,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2803,(R (R Z4288 u20 20) u84 84)⟩,⟨⟨Z883,Z6018,Z883,Z883⟩,⟨(R Z1973 u98 98),(R Z6838 u64 64),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z3042,(R Z4814 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5230,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z6222,Z1304,Z1304⟩,⟨(R u109 Z2326 109),(R (R Z7551 u44 44) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3500⟩,⟨⟨(R Z324 u8 8),(R (R Z5354 u20 20) u84 84),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1486 93),Z6436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),Z7844,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5682 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1799,Z6616,Z1799,Z1799⟩,(R u120 Z2869 120),(R Z4392 u103 103)⟩,⟨⟨(R Z958 u20 20),Z6060,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z2051 u56 56),(R (R Z6994 u44 44) u98 98),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u109 (R u93 Z3141 93) 109),(R (R Z4841 u8 8) u103 103)⟩⟩,⟨⟨⟨Z139,Z5257,Z139,Z139⟩,⟨Z1348,Z6264,Z1348,Z1348⟩,⟨(R u47 (R u45 Z2395 45) 47),(R Z7698 u44 44),(R u47 (R u45 Z2395 45) 47),(R u47 (R u45 Z2395 45) 47)⟩,Z3613⟩,⟨⟨(R u80 Z384 80),(R (R (R Z5391 u20 20) u84 84) u103 103),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1503 29),Z6516,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2615 113),(R (R (R Z3985 u8 8) u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5845,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1831,(R Z6648 u44 44),Z1831,Z1831⟩,(R u113 Z2921 113),(R (R Z4760 u8 8) u103 103)⟩,⟨⟨(R u93 Z1083 93),Z6092,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2121 109),(R Z7138 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3258 u111 111),(R Z4875 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5110,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1149 24),Z6150,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2223,Z7285,Z2223,Z2223⟩,Z3351⟩,⟨⟨(R u65 Z227 65),(R Z5291 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1395,(R Z6374 u44 44),Z1395,Z1395⟩,⟨(R u113 Z2507 113),(R Z7760 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩,⟨⟨(R u76 Z500 76),Z5474,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1581 93),(R Z6560 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2770,(R (R Z4254 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5994,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u109 Z1906 109),(R Z6688 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2997,(R (R (R Z4790 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5208,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,Z6198,Z1200,Z1200⟩,⟨(R u76 Z2281 76),Z7514,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3451⟩,⟨⟨Z292,(R (R Z5330 u20 20) u84 84),Z292,Z292⟩,⟨(R u60 Z1420 60),(R Z6412 u98 98),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2530 49),(R Z7818 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3795⟩,⟨⟨(R u76 Z546 76),Z5567,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6592,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2811 u56 56),(R (R Z4308 u20 20) u84 84)⟩,⟨⟨Z908,(R Z6026 u64 64),Z908,Z908⟩,⟨(R u47 Z1982 47),(R Z6855 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R Z3046 u124 124),(R Z4819 u8 8)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5238,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,(R Z6230 u64 64),Z1322,Z1322⟩,⟨(R u109 Z2358 109),(R Z7581 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3506⟩,⟨⟨Z334,(R (R (R Z5374 u20 20) u84 84) u103 103),Z334,Z334⟩,⟨(R u93 Z1490 93),Z6444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2587 49),Z3866⟩,⟨⟨(R u76 Z601 76),Z5733,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1813 u103 103),Z6624,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u120 Z2877 120),Z4553⟩,⟨⟨Z979,Z6068,Z979,Z979⟩,⟨(R u120 Z2068 120),(R Z7017 u44 44),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z4851 u8 8) u103 103)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z5262,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1353,Z6272,Z1353,Z1353⟩,⟨Z2435,(R Z7713 u44 44),Z2435,Z2435⟩,Z3619⟩,⟨⟨Z392,(R (R Z5401 u20 20) u84 84),Z392,Z392⟩,⟨(R u29 Z1507 29),Z6524,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2651 u20 20) u56 56),(R Z3992 u8 8)⟩,⟨⟨Z671,Z5954,Z671,Z671⟩,⟨Z1850,Z6656,Z1850,Z1850⟩,(R u60 Z2947 60),(R (R (R Z4768 u8 8) u20 20) u84 84)⟩,⟨⟨(R u24 Z1096 24),(R Z6100 u64 64),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R (R Z2157 u41 41) u44 44) u46 46),(R Z7154 u44 44),(R (R (R Z2157 u41 41) u44 44) u46 46),(R (R (R Z2157 u41 41) u44 44) u46 46)⟩,(R Z3263 u111 111),(R Z4887 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5064,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1114,Z6120,Z1114,Z1114⟩,⟨Z2181,(R Z7208 u44 44),Z2181,Z2181⟩,(R u120 Z3305 120)⟩,⟨⟨Z174,Z5272,Z174,Z174⟩,⟨Z1358,Z6286,Z1358,Z1358⟩,⟨(R u80 Z2479 80),(R Z7731 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3639⟩,⟨⟨(R u1 Z420 1),(R (R Z5417 u20 20) u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1528 93),(R Z6538 u98 98),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2708 113),(R (R Z4019 u8 8) u103 103)⟩,⟨⟨Z722,Z5964,Z722,Z722⟩,⟨Z1861,Z6666,Z1861,Z1861⟩,Z2965,(R Z4775 u8 8)⟩⟩,⟨⟨⟨Z35,Z5186,Z35,Z35⟩,⟨Z1161,Z6162,Z1161,Z1161⟩,⟨(R Z2236 u111 111),(R Z7363 u44 44),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3373⟩,⟨⟨Z247,Z5306,Z247,Z247⟩,⟨Z1404,Z6384,Z1404,Z1404⟩,⟨(R u113 Z2514 113),(R Z7777 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩,⟨⟨Z524,Z5489,Z524,Z524⟩,⟨(R u93 Z1593 93),Z6570,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u120 Z2775 120),(R (R Z4270 u20 20) u84 84)⟩,⟨⟨(R u80 Z827 80),(R Z6004 u44 44),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1937,(R Z6698 u64 64),Z1937,Z1937⟩,(R u60 Z3009 60),(R (R (R Z4797 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5215,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R Z6208 u44 44),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R u109 Z2315 109),Z7540,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3458⟩,⟨⟨Z298,(R (R Z5338 u20 20) u84 84),Z298,Z298⟩,⟨(R u76 Z1451 76),(R Z6422 u44 44),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2552 113),(R Z7823 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3816⟩,⟨⟨Z556,Z5608,Z556,Z556⟩,⟨Z1736,(R Z6602 u44 44),Z1736,Z1736⟩,(R u120 Z2820 120),Z4334⟩,⟨⟨(R Z930 u84 84),Z6038,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u47 Z1995 47),(R (R Z6868 u44 44) u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,Z3051,(R Z4828 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5245,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,Z6244,Z1335,Z1335⟩,⟨Z2381,(R Z7613 u44 44),Z2381,Z2381⟩,Z3563⟩,⟨⟨(R Z349 u103 103),(R (R Z5381 u20 20) u84 84),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1495 93),Z6502,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2602 113),Z3876⟩,⟨⟨(R u76 Z606 76),(R Z5763 u103 103),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1819,(R Z6634 u44 44),Z1819,Z1819⟩,(R u120 (R Z2888 u88 88) 120),(R Z4590 u103 103)⟩,⟨⟨(R Z985 u84 84),Z6078,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2074,(R Z7046 u44 44),Z2074,Z2074⟩,Z3207,(R Z4861 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5074 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1142 u88 88),Z6134,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u98 98),(R Z7258 u44 44),(R Z2186 u98 98),(R Z2186 u98 98)⟩,Z3319⟩,⟨⟨(R u76 Z182 76),Z5280,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1369,Z6360,Z1369,Z1369⟩,⟨(R u49 Z2490 49),(R (R Z7747 u64 64) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3645⟩,⟨⟨Z466,Z5433,Z466,Z466⟩,⟨(R u93 Z1535 93),(R Z6546 u98 98),(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2734,Z4146⟩,⟨⟨Z767,Z5976,Z767,Z767⟩,⟨(R Z1865 u98 98),Z6674,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2990,(R Z4783 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5196 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1192,Z6178,Z1192,Z1192⟩,⟨(R Z2241 u111 111),(R Z7380 u44 44),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3385⟩,⟨⟨(R Z270 u8 8),(R (R Z5317 u20 20) u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1409,Z6392,Z1409,Z1409⟩,⟨Z2522,Z7789,Z2522,Z2522⟩,Z3763⟩,⟨⟨(R Z533 u12 12),Z5526,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6578,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2785,(R (R Z4278 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1966,(R Z6708 u64 64),Z1966,Z1966⟩,Z3037,(R Z4804 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5225,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1287 93),Z6216,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),Z7544,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨Z320,(R (R Z5347 u20 20) u84 84),Z320,Z320⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6430,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R Z2574 u98 98),(R (R Z7831 u44 44) u64 64),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3825⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5645,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1788,Z6610,Z1788,Z1788⟩,(R Z2839 u103 103),Z4352⟩,⟨⟨Z934,Z6050,Z934,Z934⟩,⟨Z2032,(R Z6925 u44 44),Z2032,Z2032⟩,(R u60 Z3067 60),(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5250 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z6258,Z1343,Z1343⟩,⟨(R u47 (R u45 Z2386 45) 47),(R Z7629 u64 64),(R u47 (R u45 Z2386 45) 47),(R u47 (R u45 Z2386 45) 47)⟩,Z3572⟩,⟨⟨Z380,(R (R Z5385 u20 20) u84 84),Z380,Z380⟩,⟨(R u93 Z1499 93),Z6510,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2612 113),Z3881⟩,⟨⟨(R u80 (R u76 Z610 76) 80),Z5810,(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1825,(R Z6642 u44 44),Z1825,Z1825⟩,(R u120 (R Z2892 u88 88) 120),(R Z4755 u8 8)⟩,⟨⟨(R u93 Z1076 93),Z6086,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2110 109),(R Z7100 u44 44),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u47 Z3228 47),(R (R Z4868 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5093,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1146,(R Z6144 u44 44),Z1146,Z1146⟩,⟨(R u47 Z2206 47),(R Z7274 u44 44),(R u47 Z2206 47),(R u47 Z2206 47)⟩,Z3333⟩,⟨⟨(R u1 Z195 1),(R Z5286 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1388,Z6368,Z1388,Z1388⟩,⟨(R u49 Z2498 49),(R (R Z7751 u44 44) u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3675⟩,⟨⟨(R u76 Z489 76),Z5459,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1556 29),(R Z6554 u98 98),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u120 Z2762 120),Z4197⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5988,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1869,Z6682,Z1869,Z1869⟩,(R Z2994 u124 124),(R (R (R Z4787 u8 8) u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5203 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1197 u88 88),Z6192,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u76 Z2275 76),Z7493,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3424⟩,⟨⟨Z285,(R (R Z5321 u20 20) u84 84),Z285,Z285⟩,⟨Z1413,(R Z6400 u64 64),Z1413,Z1413⟩,⟨(R u49 Z2526 49),(R Z7800 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩,⟨⟨(R u76 Z542 76),(R Z5543 u103 103),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6586,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2807,(R (R Z4295 u20 20) u84 84)⟩,⟨⟨(R Z905 u20 20),Z6020,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1974,(R (R Z6841 u44 44) u98 98),Z1974,Z1974⟩,Z3043,(R Z4816 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5233,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z6224,Z1307,Z1307⟩,⟨(R (R u109 Z2328 109) u111 111),Z7558,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3501⟩,⟨⟨(R Z325 u8 8),(R (R Z5357 u20 20) u84 84),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1487 93),Z6438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),Z7846,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3860⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z5697,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1800,Z6618,Z1800,Z1800⟩,(R u120 Z2871 120),Z4401⟩,⟨⟨(R Z959 u20 20),(R Z6062 u98 98),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z7002 u44 44),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4842 u8 8)⟩⟩,⟨⟨⟨Z141,Z5258,Z141,Z141⟩,⟨Z1349,(R Z6266 u44 44),Z1349,Z1349⟩,⟨(R u47 (R u45 Z2396 45) 47),(R Z7705 u44 44),(R u47 (R u45 Z2396 45) 47),(R u47 (R u45 Z2396 45) 47)⟩,Z3614⟩,⟨⟨Z386,(R (R (R Z5392 u20 20) u84 84) u103 103),Z386,Z386⟩,⟨(R u29 Z1504 29),Z6518,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2616 113),(R (R (R Z3986 u8 8) u20 20) u84 84)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5846,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1834,(R (R Z6650 u44 44) u64 64),Z1834,Z1834⟩,(R u113 Z2933 113),(R Z4761 u8 8)⟩,⟨⟨(R u93 Z1088 93),Z6094,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2122 109),(R Z7145 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3259,(R (R Z4876 u8 8) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5143,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1152 24),Z6152,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2224,(R Z7291 u64 64),Z2224,Z2224⟩,Z3352⟩,⟨⟨(R u65 Z232 65),Z5292,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1396,(R Z6376 u44 44),Z1396,Z1396⟩,⟨(R u113 Z2508 113),(R Z7761 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3696⟩,⟨⟨(R u76 Z501 76),Z5476,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1583 93),(R Z6562 u98 98),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u120 Z2771 120),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5996,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u109 Z1917 109),Z6690,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2998 u124 124),(R (R (R (R Z4791 u8 8) u20 20) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5209,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1203 24),Z6200,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u76 Z2283 76),(R Z7523 u98 98),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3452⟩,⟨⟨Z294,(R (R Z5331 u20 20) u84 84),Z294,Z294⟩,⟨(R u60 Z1426 60),Z6414,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2531 49),(R Z7819 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3799⟩,⟨⟨(R u76 Z547 76),Z5572,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1723,Z6594,Z1723,Z1723⟩,(R Z2812 u56 56),(R (R Z4310 u20 20) u84 84)⟩,⟨⟨Z926,(R Z6028 u64 64),Z926,Z926⟩,⟨Z1983,(R Z6856 u44 44),Z1983,Z1983⟩,(R Z3047 u124 124),(R Z4824 u8 8)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5239 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,(R Z6232 u64 64),Z1323,Z1323⟩,⟨(R u109 Z2360 109),(R (R Z7590 u44 44) u98 98),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3545⟩,⟨⟨Z340,(R (R Z5375 u20 20) u84 84),Z340,Z340⟩,⟨(R u93 Z1491 93),(R Z6448 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2588 49),Z3868⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5738,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1814 u103 103),(R Z6626 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u120 Z2878 120),Z4554⟩,⟨⟨Z980,Z6070,Z980,Z980⟩,⟨Z2069,(R (R Z7021 u44 44) u64 64),Z2069,Z2069⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5263,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1354,Z6274,Z1354,Z1354⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z7714 u44 44),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3620⟩,⟨⟨(R u80 Z394 80),(R (R Z5402 u20 20) u84 84),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1508 29),Z6526,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2660 120),(R Z3994 u8 8)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z5956,(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨Z1851,Z6658,Z1851,Z1851⟩,Z2952,(R Z4769 u8 8)⟩,⟨⟨Z1105,Z6106,Z1105,Z1105⟩,⟨(R (R (R Z2159 u41 41) u44 44) u46 46),Z7165,(R (R (R Z2159 u41 41) u44 44) u46 46),(R (R (R Z2159 u41 41) u44 44) u46 46)⟩,(R u120 Z3292 120),(R Z4888 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25314 ok25314)
