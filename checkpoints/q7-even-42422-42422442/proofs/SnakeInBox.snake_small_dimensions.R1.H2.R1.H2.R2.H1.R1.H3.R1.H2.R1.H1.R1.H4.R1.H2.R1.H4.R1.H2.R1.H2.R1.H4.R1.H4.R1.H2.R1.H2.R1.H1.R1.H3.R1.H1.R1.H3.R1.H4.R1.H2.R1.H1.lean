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
private def s28109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6715299469142098378768) (lf 57349) (lf 57349)) (node (lf 972878684850651272) (lf 10403020812) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 21475344440) (lf 7969741112153366380552) (lf 21475344440) (lf 21475344440)) (lf 7986798663)) (node (node (lf 110511187435657) (lf 7379517368183718068248) (lf 110511187435657) (lf 110511187435657)) (node (lf 7046733833) (lf 1130522263658627092) (lf 7046733833) (lf 7046733833)) (node (lf 114912455614601) (lf 101166076067876) (lf 114912455614601) (lf 114912455614601)) (lf 1071986469257216176)) (node (node (lf 783713206178758790) (lf 1294366) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 1071946881670430756) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 8560172045895129923620) (lf 14430134419) (lf 14430134419)) (lf 3326211)) (node (node (lf 117110136348821) (lf 117659824472116) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508503) (lf 1098986071620747332) (lf 65424767508503) (lf 65424767508503)) (lf 1810635) (lf 3260743))) (node (node (node (lf 4630585349) (lf 6420241635954756255760) (lf 4630585349) (lf 4630585349)) (node (lf 8117414155484147122316) (lf 1062934733606715404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 96766418878476) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865)) (node (node (lf 24740957888523) (lf 86871887822876) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055131661) (lf 1130504671606538262) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 135251071254566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443547861)) (node (node (lf 97316511015049) (lf 7822239236948668891180) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702673) (lf 1071947981182058534) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406084) (lf 7969822198936891752496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195157)) (node (node (lf 87421443301523) (lf 1638472) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653868811560468630) (lf 972891879123910736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 121510263619740) (lf 3539291))) (node (node (node (lf 13221798021) (lf 7896107262643771342864) (lf 13221798021) (lf 13221798021)) (node (lf 98967590576260) (lf 1130504671069667342) (lf 98967590576260) (lf 98967590576260)) (node (lf 126458200129735) (lf 127552879132686) (lf 126458200129735) (lf 126458200129735)) (lf 15906726093)) (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 11006148635) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 134153572876356) (lf 114912724082829) (lf 114912724082829)) (lf 2023657)) (node (node (lf 12013723795) (lf 117659287601196) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 1130531061630828592) (lf 64324987412517) (lf 64324987412517)) (lf 135804116066455) (lf 3309861)) (node (node (lf 6715326495144419672198) (lf 698139315229851656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564861) (lf 1130537662458789992) (lf 1564861) (lf 1564861)) (lf 1892581) (lf 3309929))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652230) (lf 1130538755930636302) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 118757188632596) (lf 48933703852101) (lf 48933703852101)) (lf 1958121)) (node (node (lf 25840603766799) (lf 94568603549726) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 15570526312) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448785) (lf 130857453863016) (lf 5436448785) (lf 5436448785)) (lf 1108019664322756792)) (node (node (lf 83418980840614172431630340) (lf 1425454) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1130531062167699512) (lf 101716973625493) (lf 101716973625493)) (lf 119311441764553) (lf 3375425)) (node (node (lf 48932092846089) (lf 936833943771676680) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685058221) (lf 107761266884616) (lf 12685058221) (lf 12685058221)) (lf 16443580645) (lf 3252619)))) (node (node (node (node (lf 1161938600137375748) (lf 7822104113566684741648) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1302683) (lf 792718755963994124) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 8560081958509419560968) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863)) (node (node (lf 900803498022609030) (lf 7822320290746845429784) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7046897673) (lf 1130534358286712852) (lf 7046897673) (lf 7046897673)) (node (lf 128107132035269) (lf 118758262374436) (lf 128107132035269) (lf 128107132035269)) (lf 16443662547)) (node (node (lf 44531361898509) (lf 95669054717996) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 828753601303609382) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 8560262117887677497380) (lf 48933972254741) (lf 48933972254741)) (lf 3358983)) (node (node (lf 7822230220957885309074) (lf 7822338321638029361206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 105015777091751) (lf 936857584546742342) (lf 105015777091751) (lf 105015777091751)) (lf 1827019) (lf 3457357))) (node (node (node (lf 2483200005) (lf 7527055287578597376016) (lf 2483200005) (lf 2483200005)) (node (lf 105014031999119) (lf 1107970729880502284) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404100) (lf 114358605185036) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638241481)) (node (node (lf 42333143965709) (lf 94568469331996) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416805) (lf 1130512368188047382) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772262603) (lf 127555160834096) (lf 15772262603) (lf 15772262603)) (lf 1103514964915290292)) (node (node (lf 114910844559501) (lf 109962706092076) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 1130538757541249062) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 8560262124484747264048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277079)) (node (node (lf 100615985504407) (lf 116561923440716) (lf 100615985504407) (lf 100615985504407)) (node (lf 466999) (lf 1130534362313244752) (lf 466999) (lf 466999)) (lf 6376054815) (lf 3440993))) (node (node (node (lf 1543577607) (lf 116557896908816) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631049348) (lf 1130512367651176462) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 7305649321597894688782) (lf 126458200121478) (lf 126458200121478)) (lf 15906676909)) (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 16845684774) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 127556637229126) (lf 114912724033677) (lf 114912724033677)) (lf 16577798329)) (node (node (lf 15944596496403) (lf 100067235512366) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 1130537658700693552) (lf 64325255864341) (lf 64325255864341)) (lf 9076770979996205891734) (lf 3391789)) (node (node (lf 7896026205551489900678) (lf 10402988040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056381) (lf 1130537662727225452) (lf 2056381) (lf 2056381)) (lf 1990887) (lf 3260781))) (node (node (node (lf 11208417415) (lf 7822194189957278826520) (lf 11208417415) (lf 11208417415)) (node (lf 7046750245) (lf 738675560972320788) (lf 7046750245) (lf 7046750245)) (node (lf 48933166948361) (lf 90170020102166) (lf 48933166948361) (lf 48933166948361)) (lf 1958065)) (node (node (lf 87420906365067) (lf 7527082316872943042590) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015240155303) (lf 15973179502) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724066449) (lf 135255903092846) (lf 114912724066449) (lf 114912724066449)) (lf 25502318700)) (node (node (lf 117108257235091) (lf 100067638165556) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460773) (lf 1130537659237564472) (lf 134702859460773) (lf 134702859460773)) (lf 119311441666201) (lf 3506497)) (node (node (lf 119307280507029) (lf 1044920334828765192) (lf 119307280507029) (lf 119307280507029)) (node (lf 516151) (lf 127552476479496) (lf 516151) (lf 516151)) (lf 15906676901) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 7379400270195359711248) (lf 1138823) (lf 1138823)) (node (lf 1279038238836817932) (lf 882790748511567884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940565910847266820) (lf 7969885227341442498568) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040911015)) (node (node (lf 5033287691) (lf 7896125281440327368728) (lf 5033287691) (lf 5033287691)) (node (lf 7181033515) (lf 10403102742) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 134151425392676) (lf 128106595131529) (lf 128106595131529)) (lf 7852679253)) (node (node (lf 26939175837705) (lf 7527082324569524437036) (lf 26939175837705) (lf 26939175837705)) (node (lf 401455) (lf 891803996086911014) (lf 401455) (lf 401455)) (node (lf 12544308436063486623764) (lf 7969786164642314584102) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326217)) (node (node (lf 1237015) (lf 1490998) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1044943975603830854) (lf 100617327796375) (lf 100617327796375)) (lf 2056403) (lf 3342673))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459918) (lf 1130485979371716622) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1468229559387750471) (lf 135249326424076) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16040960235)) (node (node (lf 81000834017446539126980612) (lf 7822203199355556839452) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 1044920335768289302) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1679437) (lf 114361557975096) (lf 1679437) (lf 1679437)) (lf 16577880247)) (node (node (lf 7674638247921714299016) (lf 112161729380396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308936883) (lf 1130511270421233712) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 7969885260326791331908) (lf 65426915254343) (lf 65426915254343)) (lf 3440925)) (node (node (lf 118209782161559) (lf 117661435084876) (lf 118209782161559) (lf 118209782161559)) (node (lf 466969) (lf 1130533263338471512) (lf 466969) (lf 466969)) (lf 23623090264) (lf 3539297))) (node (node (node (lf 2617368583) (lf 6346382606463792283672) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109417990) (lf 1130522263255973902) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 7969930266636251168782) (lf 57729259987013) (lf 57729259987013)) (lf 1957999)) (node (node (lf 112711552966797) (lf 117658213859356) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 16845832248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 135253218738246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007225)) (node (node (lf 29139004497941) (lf 109962840309806) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 1130511270958104632) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 5973401685) (lf 3195187)) (node (node (lf 31337759301653) (lf 1130494775062216712) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056383) (lf 78074452492296) (lf 2056383) (lf 2056383)) (lf 7047258181) (lf 3285391))) (node (node (node (lf 4899151881) (lf 6715398552731947221016) (lf 4899151881) (lf 4899151881)) (node (lf 3825524745) (lf 1130500273425743892) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874249) (lf 127553416003606) (lf 57729796874249) (lf 57729796874249)) (lf 15906709681)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218744414351) (lf 747687708499165220) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 7969741127546529169444) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 86321931657349) (lf 7896107282434980642868) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 936856485035114564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564368537) (lf 3195205)) (node (node (lf 101715094446217) (lf 1098963530357309448) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309023) (lf 135249057988616) (lf 4228309023) (lf 4228309023)) (lf 9003074085041038983332) (lf 3441021)))) (node (node (node (node (lf 1089541) (lf 6420178585559972954128) (lf 1089541) (lf 1089541)) (node (lf 846763051944411276) (lf 972862741059141644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 112713432342661) (lf 78074720927756) (lf 112713432342661) (lf 112713432342661)) (lf 9076870068535266164902)) (node (node (lf 13624270987) (lf 1245208) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 1130494776001740822) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 108862791794726) (lf 128107668906121) (lf 128107668906121)) (lf 13724904574675183108148)) (node (node (lf 10035244958226898321416) (lf 98967589650476) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288702993) (lf 1130522264866586662) (lf 3288702993) (lf 3288702993)) (node (lf 119311307415701) (lf 8560226090190170095654) (lf 119311307415701) (lf 119311307415701)) (lf 3293453)) (node (node (lf 30238650327059) (lf 7822338331533634011208) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 1130534361642156102) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956932425629850) (lf 3277145))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927599370608644) (lf 1130494775464869902) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1468229559387742214) (lf 90169483231246) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7315742797)) (node (node (lf 95118293049483) (lf 98966515908636) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 1098963531296833558) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 108864805060676) (lf 59928820162573) (lf 59928820162573)) (lf 1112522164304265398)) (node (node (lf 1204243) (lf 116559775957036) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1130517867491098672) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 9076843038133824847960) (lf 135804250415303) (lf 135804250415303)) (lf 3359007)) (node (node (lf 100615985488007) (lf 698134917183275016) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 1130538760896692312) (lf 12416622745) (lf 12416622745)) (lf 876647) (lf 3342691))) (node (node (node (lf 79187223900077411688054791) (lf 85772107743256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 100067236438150) (lf 1071941932995690510) (lf 100067236438150) (lf 100067236438150)) (node (lf 44535120453641) (lf 101165002326036) (lf 44535120453641) (lf 44535120453641)) (lf 131407344877742)) (node (node (lf 7527046286980976582794) (lf 117658213859356) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189349391) (lf 16845946950) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 135253889826896) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1908953)) (node (node (lf 46731190509573) (lf 7896125293534955274286) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 1130517868027969592) (lf 134702322573477) (lf 134702322573477)) (lf 5973385289) (lf 3391803)) (node (node (lf 48932092846103) (lf 1130504670667014152) (lf 48932092846103) (lf 48932092846103)) (node (lf 1400987) (lf 90169080578056) (lf 1400987) (lf 1400987)) (lf 7852564549) (lf 3195253))) (node (node (node (lf 110511187370119) (lf 95667712540696) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288637449) (lf 891797948303196180) (lf 3288637449) (lf 3288637449)) (node (lf 128106595147973) (lf 9076536757075279380502) (lf 128106595147973) (lf 128106595147973)) (lf 1908945)) (node (node (lf 711647915559436422) (lf 7822338308443889827870) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131404458746023) (lf 891802896575283236) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 8560081973902582349860) (lf 14430150867) (lf 14430150867)) (lf 3227907)) (node (node (lf 117108257235077) (lf 116560312827956) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 1044942876092203076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 778315) (lf 3342661)) (node (node (lf 972861642219094152) (lf 698136016963354636) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 7969732104954111623176) (lf 12819226783) (lf 12819226783)) (lf 7047274567) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 7379382255796850196496) (lf 90117) (lf 90117)) (node (lf 237595) (lf 738675560435449868) (lf 237595) (lf 237595)) (node (lf 21475344432) (lf 8560036922513145774088) (lf 21475344432) (lf 21475344432)) (lf 6912794663)) (node (node (lf 684626317392527492) (lf 100065759117336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3825606665) (lf 1044920335634071572) (lf 3825606665) (lf 3825606665)) (node (lf 119310502125705) (lf 107763145932836) (lf 119310502125705) (lf 119310502125705)) (lf 1990771)) (node (node (lf 1187857) (lf 7896161313535881281566) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 1107975678689460260) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309182611) (lf 7969885242734605287460) (lf 16309182611) (lf 16309182611)) (lf 3416479)) (node (node (lf 117110136283269) (lf 109963377180726) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424633159703) (lf 1130537660042870852) (lf 65424633159703) (lf 65424633159703)) (lf 2056413) (lf 3293511))) (node (node (node (lf 1409392645) (lf 7527046280379342618640) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 1130533258238197772) (lf 1302559) (lf 1302559)) (node (lf 1026937276964864197) (lf 101164465455116) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257865)) (node (node (lf 42333143932939) (lf 86871887822876) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926672416811) (lf 882790749182656534) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 107763951239216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443547829)) (node (node (lf 114908697059465) (lf 7896026213243641315372) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686289) (lf 1130534359494672422) (lf 11879686289) (lf 11879686289)) (node (lf 8117540287063797563540) (lf 8560118009296671146032) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3277077)) (node (node (lf 100615582834835) (lf 7896161336625625464904) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515577) (lf 1130522267685158992) (lf 1515577) (lf 1515577)) (lf 1826911) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 109960827043856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125356406571173) (lf 882790748645785614) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661167575174) (lf 135249460641806) (lf 117661167575174) (lf 117661167575174)) (lf 15906726061)) (node (node (lf 112709673787525) (lf 7527172387765978988572) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 11007123492) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 135253084520516) (lf 130305886871749) (lf 130305886871749)) (lf 2023641)) (node (node (lf 14161207443) (lf 6715425586424339398702) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 1130533260654116912) (lf 64324987412501) (lf 64324987412501)) (lf 9076798002144061571270) (lf 3227943)) (node (node (lf 7895918115861830975622) (lf 1130484879457419272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548467) (lf 1108013062084804712) (lf 1548467) (lf 1548467)) (lf 1925349) (lf 3178861))) (node (node (node (lf 10134610055) (lf 86871619387416) (lf 10134610055) (lf 10134610055)) (node (lf 3288653861) (lf 698140415546802196) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 127553281785876) (lf 57729796874309) (lf 57729796874309)) (lf 16040927441)) (node (node (lf 25840603750407) (lf 95668115193886) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169894) (lf 16846225512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416017) (lf 134155988795496) (lf 5436416017) (lf 5436416017)) (lf 2056435)) (node (node (lf 83418980840616371656237060) (lf 116559910174766) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702591025317) (lf 1130533261190987832) (lf 134702591025317) (lf 134702591025317)) (lf 14564384981) (lf 3408193)) (node (node (lf 10330573028832560988180) (lf 1130517864806744072) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12685058205) (lf 108860778528776) (lf 12685058205) (lf 12685058205)) (lf 15638241477) (lf 3277175)))) (node (node (node (node (lf 1106053) (lf 7895891089861657165840) (lf 1106053) (lf 1106053)) (node (lf 1269907) (lf 1130500272888872972) (lf 1269907) (lf 1269907)) (node (lf 11953940565911115726917) (lf 7969822176946659196936) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 15638257831)) (node (node (lf 900803498022609028) (lf 109961363914776) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10920724719606016802824) (lf 1098963531162615828) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 114912455598217) (lf 127554355527716) (lf 114912455598217) (lf 114912455598217)) (lf 16577880275)) (node (node (lf 26939175854089) (lf 95669054717996) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719405) (lf 1130504672680280102) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610133) (lf 9076770951952484466724) (lf 64327403610133) (lf 64327403610133)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 112162400469046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 1130517868967493702) (lf 101717107859607) (lf 101717107859607)) (lf 2056415) (lf 3178833))) (node (node (node (lf 4630683653) (lf 95667175669776) (lf 4630683653) (lf 4630683653)) (node (lf 855771350710796430) (lf 1130538755796418572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276964839556) (lf 118756651761676) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908937)) (node (node (lf 42334217707533) (lf 94568469331996) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926672416781) (lf 1130517865746268182) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 134152230699056) (lf 13758980235) (lf 13758980235)) (lf 2023543)) (node (node (lf 114910844559497) (lf 7822320301741961707564) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920813158069854226) (lf 828759098861748272) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 9003002018649834291348) (lf 7674728341350577111096) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424537)) (node (node (lf 118208171548823) (lf 117661435084876) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 1130537660848177232) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 3473761))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 936833944174329870) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8560027918612425900046) (lf 1646665) (lf 1646665)) (lf 15906480301)) (node (node (lf 95118293049477) (lf 112160655638556) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936768500368374268044) (lf 11812429872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 129755660517446) (lf 121510062301325) (lf 121510062301325)) (lf 16577667257)) (node (node (lf 29139004465171) (lf 7896026214343152943150) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 1107982275759226928) (lf 64324987297813) (lf 64324987297813)) (lf 9076798002144061472918) (lf 3457325)) (node (node (lf 7896026205551422750854) (lf 16845438984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1130537662861443182) (lf 1564851) (lf 1564851)) (lf 133056612319460) (lf 3309933))) (node (node (node (lf 13355901063) (lf 7895981166252251250712) (lf 13355901063) (lf 13355901063)) (node (lf 3825606695) (lf 747682760227078164) (lf 3825606695) (lf 3825606695)) (node (lf 57729259970569) (lf 101165136543766) (lf 57729259970569) (lf 57729259970569)) (lf 16040730801)) (node (node (lf 96216999387275) (lf 98966650126366) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 16846274670) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 135256305746036) (lf 14027432081) (lf 14027432081)) (lf 3113076)) (node (node (lf 99516339626131) (lf 7527172400960118521908) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460757) (lf 1130538758749208632) (lf 134702859460757) (lf 134702859460757)) (lf 14564384921) (lf 3522881)) (node (node (lf 101715094462601) (lf 1130531058946473992) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 129751499767816) (lf 516143) (lf 516143)) (lf 16443547845) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 156132597514260) (lf 1130511268005314572) (lf 156132597514260) (lf 156132597514260)) (node (lf 11953940565911115702276) (lf 7969930263337716285448) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16577781959)) (node (node (lf 9597722763) (lf 112160387203096) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 16845553686) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 135250937036836) (lf 128107668971721) (lf 128107668971721)) (lf 7852679221)) (node (node (lf 44531361882121) (lf 98967589650476) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288719377) (lf 1130512369261789222) (lf 3288719377) (lf 3288719377)) (node (lf 134704470319301) (lf 8560081975002093977638) (lf 134704470319301) (lf 134704470319301)) (lf 3178765)) (node (node (lf 30238650343447) (lf 116560447045686) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 1130531063107223622) (lf 105015642742935) (lf 105015642742935)) (lf 1728667) (lf 3424597))) (node (node (node (lf 11074084997) (lf 7379517363785671557136) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 10403037198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1468220762355195910) (lf 7969786150348663422988) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16040943819)) (node (node (lf 86321394720907) (lf 95667980976156) (lf 86321394720907) (lf 86321394720907)) (node (lf 11068532859376786292748) (lf 1130531059885998102) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928551710733) (lf 118759604551736) (lf 59928551710733) (lf 59928551710733)) (lf 16577781975)) (node (node (lf 936845489248256140) (lf 7822338316140471222316) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388627) (lf 891809493645049904) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 7969930296323065118788) (lf 48934106488855) (lf 48934106488855)) (lf 3473693)) (node (node (lf 100615985488019) (lf 1736788) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107974297) (lf 1130534362850115672) (lf 101717107974297) (lf 101717107974297)) (lf 23623090256) (lf 3162467))) (node (node (node (lf 4764852231) (lf 6715317487938654404632) (lf 4764852231) (lf 4764852231)) (node (lf 100617059360903) (lf 1044920335231418382) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 82473304375316) (lf 40136939708425) (lf 40136939708425)) (lf 1648378493627318318)) (node (node (lf 6346382602072256233604) (lf 1277980) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 13154607172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 118761215164496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443580633)) (node (node (lf 46731190542357) (lf 109962840309806) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740197) (lf 891813891691561016) (lf 101716973740197) (lf 101716973740197)) (lf 48934106603545) (lf 3424565)) (node (node (lf 48929945346069) (lf 792718755695558664) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466539) (lf 7969633025762309292040) (lf 1466539) (lf 1466539)) (lf 7047258149) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 7527055291976643887128) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046897703) (lf 1130504671472320532) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745161) (lf 135249997512726) (lf 57730333745161) (lf 57730333745161)) (lf 1941713)) (node (node (lf 96217938911371) (lf 109961766567966) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 792723704772952100) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 8560036937906308562980) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 1130517868833275972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14564270233) (lf 3227973)) (node (node (lf 119307280490633) (lf 1130537656016338952) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228243487) (lf 6125057697579801018376) (lf 4228243487) (lf 4228243487)) (lf 1892455) (lf 3473789)))) (node (node (node (node (lf 872488965) (lf 7526983229984559317008) (lf 872488965) (lf 872488965)) (node (lf 990878240020267148) (lf 1130522263121756172) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377215173) (lf 6051171644292049518604) (lf 125908377215173) (lf 125908377215173)) (lf 1908841)) (node (node (lf 7453250302387237781643) (lf 7896161310237346398232) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 792718756635082774) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 114360350015526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16443662549)) (node (node (lf 10035389090457605734408) (lf 7379517379178834346028) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 401425) (lf 1044926383417786406) (lf 401425) (lf 401425)) (node (lf 134705007206597) (lf 8560262118987189125158) (lf 134705007206597) (lf 134705007206597)) (lf 3162383)) (node (node (lf 47830836371475) (lf 112163608428616) (lf 47830836371475) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 1130537660177088582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3359067))) (node (node (node (lf 13221601413) (lf 7527172381168909221904) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 792718756098211854) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 96766553096206) (lf 127008023060679) (lf 127008023060679)) (lf 7315693645)) (node (node (lf 112710479093899) (lf 7379517370382741323804) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 1130537656955863062) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 114362363281476) (lf 59928551661581) (lf 59928551661581)) (lf 2023669)) (node (node (lf 1543675923) (lf 1409068) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579221) (lf 972874286937866288) (lf 31339638579221) (lf 31339638579221)) (lf 119311441649815) (lf 3408159)) (node (node (lf 118208171532423) (lf 1130480481410842632) (lf 118208171532423) (lf 118208171532423)) (node (lf 516147) (lf 1130533264412213352) (lf 516147) (lf 516147)) (lf 942183) (lf 3178857))) (node (node (node (lf 9597689991) (lf 7822122132363240767512) (lf 9597689991) (lf 9597689991)) (node (lf 126456052433063) (lf 1130534357884059662) (lf 126456052433063) (lf 126456052433063)) (node (lf 57730333745223) (lf 107762072190996) (lf 57730333745223) (lf 57730333745223)) (lf 16040960233)) (node (node (lf 7527046286980775231620) (lf 6420241643651337650206) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189316623) (lf 16846028880) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 127557845188696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1908921)) (node (node (lf 46732801187861) (lf 112161863598126) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 972878684984377400) (lf 134702322573461) (lf 134702322573461)) (lf 5973385241) (lf 3506491)) (node (node (lf 31337759285257) (lf 882790748243132424) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056363) (lf 91268592222216) (lf 2056363) (lf 2056363)) (lf 7852564517) (lf 3277173))) (node (node (node (lf 84122371432581) (lf 7379508360984463310872) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832165) (lf 1130512368053829652) (lf 7046832165) (lf 7046832165)) (node (lf 110514274869385) (lf 8560262110191096102934) (lf 110514274869385) (lf 110514274869385)) (lf 1908913)) (node (node (lf 783705509597364358) (lf 112160789856286) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 972867689868099620) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 8560118002699601379364) (lf 16309199059) (lf 16309199059)) (lf 3260675)) (node (node (lf 117110136316053) (lf 117659824472116) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1130531062973005892) (lf 1499191) (lf 1499191)) (lf 1558297153620230170) (lf 3162439)) (node (node (lf 972878684850667668) (lf 1130481581190922252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105015575691422) (lf 8560027915313891016712) (lf 105015575691422) (lf 105015575691422)) (lf 7047274535) (lf 5756068777307456864272))))) (node (node (node (node (node (lf 155653) (lf 7526956208386795044880) (lf 155653) (lf 155653)) (node (lf 253979) (lf 747682759690207244) (lf 253979) (lf 253979)) (node (lf 21475295280) (lf 6789194527430081380360) (lf 21475295280) (lf 21475295280)) (lf 16040927463)) (node (node (lf 900799099506311300) (lf 100065759117336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897713) (lf 1130531059751780372) (lf 7046897713) (lf 7046897713)) (node (lf 128106595147913) (lf 108862657576996) (lf 128106595147913) (lf 128106595147913)) (lf 7986913395)) (node (node (lf 9346855575561) (lf 116558836432926) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 792724804284579878) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 8560181053094384680996) (lf 1744981) (lf 1744981)) (lf 3514795)) (node (node (lf 6641530511650192507012) (lf 109963377180726) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 1107993270875504708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1810587) (lf 3342663))) (node (node (node (lf 2483134469) (lf 94567664025616) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399830) (lf 1098963530625744908) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 954875284611965060) (lf 107761535320076) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908965)) (node (node (lf 15944059559941) (lf 6420241642551826022428) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 1130511268676403222) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 108863462883376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443416757)) (node (node (lf 97316510998665) (lf 100067101294636) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318457409680) (lf 1130537658029604902) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834406036) (lf 7969930285327948841008) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3162391)) (node (node (lf 118207768879251) (lf 116561655005256) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 1044949473161969744) (lf 3825655861) (lf 3825655861)) (lf 778327) (lf 3375457))) (node (node (node (lf 1105927) (lf 112159850332176) (lf 1105927) (lf 1105927)) (node (lf 125355869642884) (lf 1130511268139532302) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597382) (lf 6789140487533087719438) (lf 126457260597382) (lf 126457260597382)) (lf 130307900154029)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 16845668388) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 114362497499206) (lf 112713566560397) (lf 112713566560397)) (lf 2023609)) (node (node (lf 7748434236364146507923) (lf 98967723868206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 1071953478740197424) (lf 31339638464533) (lf 31339638464533)) (lf 8191327264458147414166) (lf 3326247)) (node (node (lf 7896026205551489900690) (lf 698140414741495816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548459) (lf 1130538761970434152) (lf 1548459) (lf 1548459)) (lf 1990885) (lf 3195245))) (node (node (node (lf 11208351879) (lf 7527046284777389129752) (lf 11208351879) (lf 11208351879)) (node (lf 3825524773) (lf 1130485979774369812) (lf 3825524773) (lf 3825524773)) (node (lf 44535120437257) (lf 134150351650836) (lf 44535120437257) (lf 44535120437257)) (lf 16040927409)) (node (node (lf 9961376916589078724614) (lf 7895990176750040891422) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524510375) (lf 15838961772) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513254010118275088) (lf 135255500439656) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 2056427)) (node (node (lf 86321931657363) (lf 117659421818926) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 1071957876786708536) (lf 134702591025301) (lf 134702591025301)) (lf 119311441764505) (lf 3440961)) (node (node (lf 10330573028832560971784) (lf 972862740790706184) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12684992669) (lf 114358336749576) (lf 12684992669) (lf 12684992669)) (lf 15638241445) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 83572547584016) (lf 1138821) (lf 1138821)) (node (lf 1269899) (lf 828747552983023628) (lf 1269899) (lf 1269899)) (node (lf 11953868503918762827780) (lf 8560117987306438590472) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16577847527)) (node (node (lf 1138699) (lf 112160387203096) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1130537656821645332) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 129753378816036) (lf 128107668906181) (lf 128107668906181)) (lf 9224480056519836713138)) (node (node (lf 44531361898505) (lf 6715425585324827770924) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288719405) (lf 882796796832153638) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 6789194543922755797030) (lf 64327135043605) (lf 64327135043605)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 116560447045686) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 972886381565771846) (lf 135802102669479) (lf 135802102669479)) (lf 1826971) (lf 3211601))) (node (node (node (lf 4630814725) (lf 95667175669776) (lf 4630814725) (lf 4630814725)) (node (lf 999886538786652302) (lf 698139315632504846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 127552744914956) (lf 1630279) (lf 1630279)) (lf 7449976939)) (node (node (lf 42334217805837) (lf 6715398554930970476572) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 972862741730230294) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772246155) (lf 135251742343216) (lf 15772246155) (lf 15772246155)) (lf 13798700558169410289718)) (node (node (lf 792713258540826760) (lf 7896107278036934131756) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 1130504673351368752) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 8560226100085774745656) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 100615582834823) (lf 1671244) (lf 100615582834823) (lf 100615582834823)) (node (lf 466997) (lf 1044953871208480856) (lf 466997) (lf 466997)) (lf 6376071249) (lf 3490145))) (node (node (node (lf 4764803079) (lf 1179664) (lf 4764803079) (lf 4764803079)) (node (lf 3691372583) (lf 1130517865209397262) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 9002749776382260445198) (lf 44535120453701) (lf 44535120453701)) (lf 130307497500845)) (node (node (lf 112710479093893) (lf 112160655638556) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 16845766704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 130855172161606) (lf 130306155323533) (lf 130306155323533)) (lf 2007273)) (node (node (lf 46731190509587) (lf 100067235512366) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363446580124630417428) (lf 1130538758212337712) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 9076798001593970114710) (lf 3359023)) (node (node (lf 1253401) (lf 738675560167014408) (lf 1253401) (lf 1253401)) (node (lf 1564843) (lf 76974940848136) (lf 1564843) (lf 1564843)) (lf 7315726437) (lf 3162479))) (node (node (node (lf 13356032135) (lf 94568200896536) (lf 13356032135) (lf 13356032135)) (node (lf 3288653833) (lf 1130494775867523092) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 108861718052886) (lf 57730333810761) (lf 57730333810761)) (lf 1941737)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 16510050422) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399313) (lf 6494001601647080685604) (lf 14027399313) (lf 14027399313)) (lf 3113068)) (node (node (lf 117108525670547) (lf 109963242962996) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 891820488761327684) (lf 134702322458773) (lf 134702322458773)) (lf 14564368585) (lf 3547567)) (node (node (lf 119307280507017) (lf 1130533257969762312) (lf 119307280507017) (lf 119307280507017)) (node (lf 516127) (lf 130851011411976) (lf 516127) (lf 516127)) (lf 16443547813) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (node (lf 156132597514252) (lf 1130512367516958732) (lf 156132597514252) (lf 156132597514252)) (node (lf 117111747322053) (lf 8560262102494514708488) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927)) (node (node (lf 13624254603) (lf 116558433779736) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 738675561106538518) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 96768163708966) (lf 119311039013001) (lf 119311039013001)) (lf 7852564533)) (node (node (lf 44533509398541) (lf 7822230229749414133804) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719377) (lf 1130517866820010022) (lf 3288719377) (lf 3288719377)) (node (lf 117112149942421) (lf 7969822193439333613606) (lf 117112149942421) (lf 117112149942421)) (lf 3195149)) (node (node (lf 47830836387863) (lf 117659958689846) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968320663) (lf 1130533262130511942) (lf 135801968320663) (lf 135801968320663)) (lf 2056395) (lf 3178841))) (node (node (node (lf 13221568645) (lf 100065222246416) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 738675560569667598) (lf 1351717) (lf 1351717)) (node (lf 1468229558448218118) (lf 6051198666989325418510) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 9224444023324234301610)) (node (node (lf 95117487743115) (lf 7379508363183486566428) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068532857727317475340) (lf 1071941933532561430) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928820162629) (lf 127555697705016) (lf 59928820162629) (lf 59928820162629)) (lf 16577781943)) (node (node (lf 936845489248256136) (lf 7896125292435443646508) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16308953267) (lf 1130512369932877872) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 8560262135479863541828) (lf 65426915254295) (lf 65426915254295)) (lf 3490077)) (node (node (lf 118208171532435) (lf 1753174) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 1098997066737025112) (lf 12416639157) (lf 12416639157)) (lf 23623041104) (lf 3195235))) (node (node (node (lf 4764917767) (lf 7379400274593406222360) (lf 4764917767) (lf 4764917767)) (node (lf 127005875364007) (lf 1130531059349127182) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 90169885884436) (lf 48933703852103) (lf 48933703852103)) (lf 16040943791)) (node (node (lf 7526974222789667537028) (lf 7896161312436369653788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 16845930564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 127557308317776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443580601)) (node (node (lf 46732801155093) (lf 112161863598126) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 1130512370469748792) (lf 101716973740181) (lf 101716973740181)) (lf 5973401673) (lf 3424567)) (node (node (lf 31337759301641) (lf 1130500272620437512) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 81372987424776) (lf 1466523) (lf 1466523)) (lf 7852630117) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 95667712540696) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046750217) (lf 882790749048438804) (lf 7046750217) (lf 7046750217)) (node (lf 114912455614661) (lf 7305649325995941199894) (lf 114912455614661) (lf 114912455614661)) (lf 1941681)) (node (node (lf 96217938911367) (lf 109961766567966) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 828752501791981604) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718232147) (lf 6789194542823244169252) (lf 7718232147) (lf 7718232147)) (lf 3195139)) (node (node (lf 117108525703317) (lf 112162266251316) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 972885282054144068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 977398781112287384) (lf 3260741)) (node (node (lf 119309428007049) (lf 1107970729612066824) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819292335) (lf 6493992579054663139336) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3506557)))) (node (node (node (node (lf 1409359877) (lf 86871082516496) (lf 1409359877) (lf 1409359877)) (node (lf 990895282651873428) (lf 1044920335097200652) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853765) (lf 7969633027961332547596) (lf 117111478853765) (lf 117111478853765)) (lf 1621353597059760200)) (node (node (lf 1155085) (lf 116558433779736) (lf 1155085) (lf 1155085)) (node (lf 1053937981860438154) (lf 1130500273559961622) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7969930299079227113608) (lf 118758396592166) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662517)) (node (node (lf 79724190736521) (lf 7527091331768779194412) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 1130531060959739942) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330671253) (lf 7231952435987167510576) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 47832447049751) (lf 116561655005256) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1107994370387132486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3391835))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 1130500273023090702) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 108861181181966) (lf 118210990497927) (lf 118210990497927)) (lf 7315497005)) (node (node (lf 112711552835723) (lf 100066027552796) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 1107970730551590934) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124497688531386380) (lf 127556503011396) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577896681)) (node (node (lf 3422740499) (lf 7896161321232462676012) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864371) (lf 1130522265537675312) (lf 64325255864371) (lf 64325255864371)) (lf 135804116164807) (lf 3473695)) (node (node (lf 118209782210711) (lf 698136016694919176) (lf 118209782210711) (lf 118209782210711)) (node (lf 516139) (lf 1071984265065775208) (lf 516139) (lf 516139)) (lf 942187) (lf 3211625))) (node (node (node (lf 10134560903) (lf 7895909108658213191704) (lf 10134560903) (lf 10134560903)) (node (lf 126455515504774) (lf 1098963530759962638) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166964745) (lf 108861583835156) (lf 48933166964745) (lf 48933166964745)) (lf 1958125)) (node (node (lf 7527046286980976582788) (lf 94568603549726) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060967) (lf 14496784472) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 135254426697816) (lf 1712209) (lf 1712209)) (lf 1777849)) (node (node (lf 83418980732527781374738436) (lf 116559910174766) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447589) (lf 1130522266074546232) (lf 103916265447589) (lf 103916265447589)) (lf 5973286937) (lf 3522875)) (node (node (lf 48929945329673) (lf 1130511267736879112) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 96766150443016) (lf 2056347) (lf 2056347)) (lf 6778560549) (lf 3309941))) (node (node (node (lf 110510650499205) (lf 98966247473176) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825508361) (lf 936833944576983060) (lf 3825508361) (lf 3825508361)) (node (lf 119311039013063) (lf 91270471270436) (lf 119311039013063) (lf 119311039013063)) (lf 15638077617)) (node (node (lf 783713206245908618) (lf 116558836432926) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 1044925283906158628) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14295916691) (lf 7305793448880598712356) (lf 14295916691) (lf 14295916691)) (lf 3285391)) (node (node (lf 99516339626117) (lf 1474612) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796951) (lf 1130533261996294212) (lf 31339772796951) (lf 31339772796951)) (lf 1827037) (lf 3211591)) (node (node (lf 7969822186296669536392) (lf 698139315498287116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 175926021652528) (lf 6494001586253917896712) (lf 175926021652528) (lf 175926021652528)) (lf 7449927751) (lf 5829855753602429288464))))) (node (node (node (node (node (lf 90119) (lf 83572547584016) (lf 90119) (lf 90119)) (node (lf 1286299) (lf 1130494775330652172) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 7969786148149640167432) (lf 1613893) (lf 1613893)) (lf 16577798375)) (node (node (lf 900803497552822404) (lf 109961363914776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046832137) (lf 1130533258775068692) (lf 7046832137) (lf 7046832137)) (node (lf 119311039013061) (lf 114360215797796) (lf 119311039013061) (lf 119311039013061)) (lf 7852679219)) (node (node (lf 26939175854093) (lf 117658348077086) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 1130500274633703462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 9076689887159191650340) (lf 64327403610181) (lf 64327403610181)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 112162400469046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107957927) (lf 1130538759554515012) (lf 101717107957927) (lf 101717107957927)) (lf 1827027) (lf 3162443))) (node (node (node (lf 4630618117) (lf 94567664025616) (lf 4630618117) (lf 4630618117)) (node (lf 10551960982613777399822) (lf 1130537656284774412) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878649892996) (lf 108861046964236) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241481)) (node (node (lf 24740957921293) (lf 7527046286976412385308) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055082509) (lf 891797948437413910) (lf 26941055082509) (lf 26941055082509)) (node (lf 1486246156249423882) (lf 118759067680816) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 134705544077493)) (node (node (lf 114908697043081) (lf 7527172396562072010796) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1107976778201088038) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 8560226095687728234544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211543)) (node (node (lf 87421443301511) (lf 117661166649416) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 1130531063778312272) (lf 31339772813337) (lf 31339772813337)) (lf 778271) (lf 3408225))) (node (node (node (lf 1006706695) (lf 112159850332176) (lf 1006706695) (lf 1006706695)) (node (lf 125356406513796) (lf 891797947900542990) (lf 125356406513796) (lf 125356406513796)) (node (lf 1035945575462789254) (lf 7231862345302922264590) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 15906676941)) (node (node (lf 112710479126669) (lf 7822320292945868685340) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812884133) (lf 11141341222) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 118760544075846) (lf 130306155323589) (lf 130306155323589)) (lf 16577798361)) (node (node (lf 1220629) (lf 98967723868206) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 1130534360165761072) (lf 64325255864357) (lf 64325255864357)) (lf 9076798002144061571222) (lf 3457321)) (node (node (lf 7896026202252887867526) (lf 1130485978969063432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548443) (lf 1130534364192292972) (lf 1548443) (lf 1548443)) (lf 1925351) (lf 3244397))) (node (node (node (lf 13355835527) (lf 94568200896536) (lf 13355835527) (lf 13355835527)) (node (lf 2617548809) (lf 10403086356) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745221) (lf 135249863294996) (lf 57730333745221) (lf 57730333745221)) (lf 1958097)) (node (node (lf 9961448974183116652550) (lf 95668115193886) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510351) (lf 16846258284) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 135255768875116) (lf 14027432137) (lf 14027432137)) (lf 25502318700)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996881045) (lf 1130534360702631992) (lf 103915996881045) (lf 103915996881045)) (lf 14564384969) (lf 3473729)) (node (node (lf 84122774184073) (lf 1130522262853320712) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 118756383326216) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 6715317483540607893520) (lf 1204357) (lf 1204357)) (node (lf 1286173) (lf 1130504670935449612) (lf 1286173) (lf 1286173)) (node (lf 11953940561512800755716) (lf 7969876220142187741192) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040911047)) (node (node (lf 1006739467) (lf 7822338305145354944536) (lf 1006739467) (lf 1006739467)) (node (lf 3154485291) (lf 1107970730417373204) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 130852890460196) (lf 119310502109321) (lf 119310502109321)) (lf 2007157)) (node (node (lf 44533509398543) (lf 7379508371979579588652) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 1130511269750145062) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544182333624451366932) (lf 7674638259462424887334) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260681)) (node (node (lf 7822230220957885309060) (lf 117659958689846) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 135802102669463) (lf 1130522267014070342) (lf 135802102669463) (lf 135802102669463)) (lf 1728715) (lf 3244369))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (node (lf 999903581552459926) (lf 698140415144149006) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687883271) (lf 129751768203276) (lf 56630687883271) (lf 56630687883271)) (lf 7315742795)) (node (node (lf 81000833945388945089052676) (lf 95667980976156) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 1130522263792844822) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128656552321162) (lf 108863999754296) (lf 128656552321162) (lf 128656552321162)) (lf 16577880279)) (node (node (lf 936828446616682632) (lf 109962706092076) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12148170899) (lf 882802294390292528) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 8560262128882793775160) (lf 48934106587159) (lf 48934106587159)) (lf 3391773)) (node (node (lf 118207768879239) (lf 116561923440716) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 1130531064315183192) (lf 3825639449) (lf 3825639449)) (lf 193520355442768) (lf 3514795))) (node (node (node (lf 1543626759) (lf 116557896908816) (lf 1543626759) (lf 1543626759)) (node (lf 56628003266567) (lf 972862741193359374) (lf 56628003266567) (lf 56628003266567)) (node (lf 48933166964805) (lf 7969786151448175050766) (lf 48933166964805) (lf 48933166964805)) (lf 1067481769849749676)) (node (node (lf 112711552835717) (lf 116558702215196) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 12349300792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 134153707094086) (lf 130305886822541) (lf 130305886822541)) (lf 2007257)) (node (node (lf 15944596496389) (lf 7527172397661583638574) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363716797751741530132) (lf 882806692436803640) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1777753) (lf 3162419)) (node (node (lf 13745439023113) (lf 747682759421771784) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564827) (lf 7969624018563054534664) (lf 1564827) (lf 1564827)) (lf 7852597349) (lf 3244399))) (node (node (node (lf 1122313) (lf 6641611576436974796824) (lf 1122313) (lf 1122313)) (node (lf 7046832167) (lf 792718756500865044) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 118757322850326) (lf 48933703852041) (lf 48933703852041)) (lf 15906709713)) (node (node (lf 96216999387271) (lf 100066161770526) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 16846340214) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 6789149506826970382372) (lf 114912656949392) (lf 114912656949392)) (lf 25502318700)) (node (node (lf 117110136283283) (lf 7822320306140008218676) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 1130512371275055172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119311307448473) (lf 3178821)) (node (node (lf 119309428007063) (lf 1130534357481406472) (lf 119309428007063) (lf 119309428007063)) (node (lf 4228309039) (lf 134149546344456) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3416479)))) (node (node (node (node (lf 80273610948740) (lf 6346391609265000529936) (lf 80273610948740) (lf 80273610948740)) (node (lf 103914386137229) (lf 936833944040112140) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840344261) (lf 9076770936559321677832) (lf 125907840344261) (lf 125907840344261)) (lf 15503777959)) (node (node (lf 11476787339) (lf 117657945423896) (lf 11476787339) (lf 11476787339)) (node (lf 15772000427) (lf 747682760361295894) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 101166210285606) (lf 128107132035209) (lf 128107132035209)) (lf 7852433461)) (node (node (lf 44533509398537) (lf 7896017206044386557996) (lf 44533509398537) (lf 44533509398537)) (node (lf 401453) (lf 972868789379727398) (lf 401453) (lf 401453)) (node (lf 134704738771141) (lf 8560118003799113007142) (lf 134704738771141) (lf 134704738771141)) (lf 3244301)) (node (node (lf 47832447000599) (lf 112163608428616) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 1071965573368102982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1663131) (lf 3211609))) (node (node (node (lf 10000375941) (lf 7822239221555506102288) (lf 10000375941) (lf 10000375941)) (node (lf 3557138469) (lf 747682759824424974) (lf 3557138469) (lf 3557138469)) (node (lf 12027736550504451858438) (lf 6051207674188580175886) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1941613)) (node (node (lf 112709673787531) (lf 98966515908636) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292645) (lf 1130534358420930582) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 135252279214136) (lf 44535388872717) (lf 44535388872717)) (lf 16577650871)) (node (node (lf 936845489248239752) (lf 112161729380396) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308920467) (lf 936845489918836784) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 8560262136579375169606) (lf 65426780905495) (lf 65426780905495)) (lf 3522845)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639129) (lf 1130537661385048152) (lf 12416639129) (lf 12416639129)) (lf 843877) (lf 3228003))) (node (node (node (lf 4765048839) (lf 7526974227183351070744) (lf 4765048839) (lf 4765048839)) (node (lf 127005338427527) (lf 1130533258372415502) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874311) (lf 96766955749396) (lf 57729796874311) (lf 57729796874311)) (lf 16040911023)) (node (node (lf 7527046280383705464964) (lf 116558702215196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 13288824902) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 129756331606096) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443449529)) (node (node (lf 29139004465157) (lf 7822338317239982850094) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 936849887965347896) (lf 99517816152213) (lf 99517816152213)) (lf 5973401625) (lf 3359035)) (node (node (lf 48929945346057) (lf 828747552714588168) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056371) (lf 7969669054559328321544) (lf 2056371) (lf 2056371)) (lf 7315693637) (lf 3178869))) (node (node (node (lf 110510650499207) (lf 7822203197156533583896) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825606693) (lf 1130511268542185492) (lf 3825606693) (lf 3825606693)) (node (lf 119310502125765) (lf 7969732112650693017622) (lf 119310502125765) (lf 119310502125765)) (lf 15906513073)) (node (node (lf 6420178585566483398790) (lf 112160789856286) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 882795697320525860) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 7969786163542802956324) (lf 5839151123) (lf 5839151123)) (lf 3219847)) (node (node (lf 99516071190661) (lf 112162266251316) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1130522266879852612) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 778323) (lf 3293509)) (node (node (lf 828746454143238280) (lf 1130538755527983112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292319) (lf 6789140484234552836104) (lf 12819292319) (lf 12819292319)) (lf 7986815079) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 86871082516496) (lf 2483101701) (lf 2483101701)) (node (lf 990895282651873420) (lf 1130531059214909452) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377247941) (lf 90169349013516) (lf 125908377247941) (lf 125908377247941)) (lf 1908967)) (node (node (lf 15944059559947) (lf 117657945423896) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 828747553654112278) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 127554489745446) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 134706483601589)) (node (node (lf 97316511015053) (lf 100067101294636) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702701) (lf 1130533259983028262) (lf 11879702701) (lf 11879702701)) (node (lf 134704470204565) (lf 7674674293757002055728) (lf 134704470204565) (lf 134704470204565)) (lf 3457297)) (node (node (lf 84023517546404981246148614) (lf 117661166649416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 1130538759688732742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3490139))) (node (node (node (lf 13221666949) (lf 7822320286348798918672) (lf 13221666949) (lf 13221666949)) (node (lf 125906229436549) (lf 828747553117241358) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 114358739402766) (lf 127008023044231) (lf 127008023044231)) (lf 13429720636300764741676)) (node (node (lf 86321394720901) (lf 7822239228152575868956) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 1130538756467507222) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 129755526299716) (lf 114912724082885) (lf 114912724082885)) (lf 16577896665)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 1044931880975925296) (lf 29140480991253) (lf 29140480991253)) (lf 135804653068487) (lf 3522847)) (node (node (lf 118209782145159) (lf 1130481580922486792) (lf 118209782145159) (lf 118209782145159)) (node (lf 1414164371210584090) (lf 1130534363923857512) (lf 1414164371210584090) (lf 1414164371210584090)) (lf 1594336947366314084) (lf 3228009))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375686) (lf 1107970730014720014) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259986953) (lf 114359142055956) (lf 57729259986953) (lf 57729259986953)) (lf 16040960177)) (node (node (lf 1171471) (lf 7822194193255813709854) (lf 1171471) (lf 1171471)) (node (lf 61026184060943) (lf 16846094424) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448841) (lf 129757942218856) (lf 5436448841) (lf 5436448841)) (lf 15638143161)) (node (node (lf 83418980840616371656237074) (lf 117659421818926) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103916265447573) (lf 1044936279022436408) (lf 103916265447573) (lf 103916265447573)) (lf 12691760790363645214744) (lf 3350935)) (node (node (lf 48932092846101) (lf 1130512367248523272) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150015983770) (lf 101164197019656) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906709733) (lf 3162487))) (node (node (node (lf 110511187370117) (lf 98966247473176) (lf 110511187370117) (lf 110511187370117)) (node (lf 7046897701) (lf 972862741596012564) (lf 7046897701) (lf 7046897701)) (node (lf 128107132035271) (lf 96768029491236) (lf 128107132035271) (lf 128107132035271)) (lf 1712305)) (node (node (lf 783713206245908614) (lf 117658348077086) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 1062939682415673380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16309215443) (lf 7969876235535350530084) (lf 16309215443) (lf 16309215443)) (lf 3318163)) (node (node (lf 117108525670533) (lf 116560312827956) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 1130534361507938372) (lf 31339772698647) (lf 31339772698647)) (lf 1810643) (lf 3227975)) (node (node (lf 972878684850667656) (lf 1130484879725854732) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 175926021652528) (lf 6789149491433807593480) (lf 175926021652528) (lf 175926021652528)) (lf 7449927719) (lf 6346364587667236257808))))))
set_option maxRecDepth 524288 in
private def p28109 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x358a179c05f1bda184417982f91d313a7602f8e428e8b1d7c3a24e9b83e600c474a4e9984be0e1e1c383de9d2f00d42478e209d2b017c0434da1872a3682749c6f50ef93a461db8d889d1f0e34746c61504b53a2e12f825d070e0b9270ac6131c293a262e88e2687fb35a41fe451d80da365228ac51d0a293a1e2fc84349d0b14cc21b4e83871a3622740c38b1b1139fe04a85989c8718547214e618276074c0cf453f83e2398229ec53f0a7939f62cd85249cf7182473cc06108891f163f487c49cef00d42f18de70ae2021a73ac5d90a1a1a6238dc7e70e351f3e3f087ce9ce70aac2eb84bb1ca539c60f98e609c77178c28c8e3a8eaf1fe43ab83be9cdf04ec0e9850900560582736c1dd0a16157a735ce5b1c9939a603987110ebe1e142194e678c12121422247438e86039a732c6b7073914ae0f380868a4f149c2bf852a9cc71bfc34c4e618062021a72fc6b70a91397621a8e5b81ce1c743bf4e598b3a086a72bc58f0b12150a72ac3d305f91c960158509027610440cf876f0fce1c92727c03b1c9d0d7e1af835507bd394e316863e9ca30bac6dc4e4f899e109a29ec53d0b3139362fe84348f6b013471c47778fd21ed42df46ff8dfe1dda3efc7e70fbd392e3b880729c931e0c32987a30fa5391e049811f01f5391616e86529c870e3412f4e41804210426f5c29b07bd1dc66f587709c7f00846f24e3b807e38ea71ec60b1b7538ee24684289c73180429884369c6f0bb46dc4e3583ea0222719c6850d5938c66c5877c9c5b1e0c716861c9c5f16242684e2d8f461f026f2c5d90a0e10422a5c47b1bc915262a485870a95368e0368da29c571594714c4f90a8d389e28484109c4b17ac28b8de69c47180429b84369c4307b402e8086873f184c0308446873b0e741e5839e9c3f00bc08e8e008e871d0c38ec7e10e393876007800b03811ca63e887289c371264044437980ce11121bac37907860dd26c4c06d1b1138660d585ab0a8d385e0ba859d0a49385629c8440839300bc041801101ad07160e480130389384e7098e15191609f465a4e1585020a246404e1397d22f7c13f8bd898df00e41204c6b87da169c6e54c5398a6318465981d118dd314e6358c5903b2314a635c1df03a631aa708c13f0309383e0558dd10c7a0acc706c7f30e971f543a542498bde092228ac5150b31382e04980d29c130fd41cb4e07827e070a702c13f0315380e04980f69c03024c06b4dff8b160f7a3aec3bf0eda1d723aac7e50ea937f616682d5052a035210fc207043d37ee04980d49bf313ec34647d98fd21f626fbc09301f137d614a80169be7180c21a4df180ae10da3edc7d10fb537be30885ca9bdb184402f825c9bd71fa4386477b8ef61f9c3854de988e2115c4ef47938fca1e4a6f3c48f1bcb00d4214468b8b961b8c34585988fdb0fac1ff47038fda1c0c3d385b09bc71f9c3bd4de19bc2378c64f82631915378e13d826f18f9378663f8ca904d232523fec80b100206743fe46898dc61a226efc5d108c6103a344c6890b313776149809701ed376e6ed8115020e30fa6edcc19021e30a26ecc13f030d03760d585ab0465036606c800d01b9355e1fb8d569b97372c2d84dd78b3610542694dd5840a0fc40c982249ba70fac2014dd18c7a1bb26e7c5a51b9b16cc6e5c403045f1eb43d7876884270824117418f840616c4285821283130624007818e9b9300cc6e3c5ed01170d8c12340898116002c0444dc580ba022237bc03f08491bd600486f70de9370e31984ae9b7f01ac6df472b8fca1caa6e0c0011afd36fe2a0861308911c3e39f870e9b7b185c12e4dbb8716097a28dc5130a3616626dcc60b04b936de19a83de9b6b166c26b4db38d4a1b823ccc32d07311bf637e87990abd36c602080169b5f13e42cc436986b20da41ef47dd88f2369a390c7e90e411f363f387cc8dff1bfc3ee4a5994b629642cc4dad8bde01042134dab8f461dda6d4c52d0abd369e30484449b4b14244444d81802e026e106809a85cb0ba417283de9aff157c6bf84108e7f1f443cc47399b021ce2383c73f0b661c1c3d84d9b9b361ce26d1c6170889368630a825e9b3f04fc0e04d9d87ca08726cdc7f90f4936660bf816d002d05e60b48179002d08762ce821c9b2f166c2914d958c2e1122130c61704c1364e27c85289b231dcc38bc7e10e2d363e0b08d8d8eea1c8e3e887228f8f1f843e34d8b8fd21dc26c4c61704bd361e3e387e10ee5361639787a68e931fbc3a44d839a9a1e9a6c0c7f90fd535fe3b887e90f2d35162cf8d449afb1dc43f487bc9af7082410680f89af31d4c3f287f09aef0a4c17f4d758e0a1fd26b9c09d0c6e35ba6b8c183084214aa6b7c29305a135b61348c929ad7357c2004d698ec61cbe3f7872e9acf357c1ff423181ea08c26b2c1470d1e14926b1c32d1ac30a4c1f083de9abf35343b14d5d87c605cc6a14d5b843e086c1f1818a9ab305ec1004d57841206a411747b38bd610a207ec0fd002203fa3b5c7070ed51bce37987b30b7d1d363fc874c9aab04fc00b4d53819e0b426a8c2090461353e27c85249a9b1fbc3f64d4b8ec235263fc87389a8f02741684d45840e03441f2821e8e6b0fac101830d0806029c3b482150e0b1c1439a421d840e05d410e4d43840e08726a0c203042534fe10285a707da089269ec4a909a134ee31a83d90b31) (q (ReplayFast.packedGroup 6 0x3962428c8481230394048819b0f66126c63e86dd1a151ece2478c8881cb30e463e80910f72039468541c38b9a38b2072cc870336112c68280e50a9e066c2258c850f6631a46f987810f1e070a111c72f1a81070e36286d119261f5464840e580ba1e7c6808c851be61df43bf871d00a2307c04780e50446070c70381391ae231526adc3c5043d34160cd81eb03e2341269dc5cf0c393416028854f0896321462a87b318d237cc3c087291cc20e0c3628c929583173430e409198fa30e40cd84831a1632240cd80610896321c69d80910f3e34046458c1f0fde12dc1b2c7730f0e13920aec3650a4102460cd81eb03e2322c02881cd0896321c682809d18d22b0462a802b0eda142409d876f0eea1bc4391873f01220572682c44b190e31a460f8d0518a934ee0cd847b1905342e6858c8a9a0b00ac04784b71a0905760ae855f042a16b429787590e59342e1398c809a0b04ec28486f10ede1032626c60f0891306e3b78de31be5260e0b781448fdf009c75147d5870638ca0cdc19b0faa1fbc4c18c68933f17642084983910e267c0cb81951306313447946f98df2039a3f7cd5b18361b7c3f74cff806a178c21347ef9902356c75e8c1b03361f546348c871bda389471d8c9106ea31540e887ee986f043c63f47b98bf6180c682419b8f7207d40f98c37033633fc3698ec299ff07d40178d0b188a04946408cff1915342e0fa8c81191609cc63e4c798a6e342a63bcc770a6231e267fc28518fd31361fb822a98970cbc0a24c37990e30dc75f4c49875a23aa623c95f033a2522622c05f010930de0cd802f1d6130d6199814498373af469d47e98fd233ec677826f19e9066e3ea8c871d661ee40f981f51d7e3af40cd8c1b188e30dc61a8c45189233fc62586d3189a0dd41a4850d0ae225ba67fc05519fd066e60f8c870faa3acc3dc81f31d7e340475e8c8318d2023c01384b7009e267c41e807b00ea3604479819b190a1bc4380876f0f0a16da760c50d13313afe75e8ded990a113464146f98e3a1be2683c5230b1e134a67fc0271d4617e46f64c8f80be1f9a3dccebd190e3acc3dc8ebe8fc714cc29a8d068f731f8c03087b9191e33fc2318d089d673acc76081f303ea3894761c37512da3b0c6404d81845a161c6c04ec398aa0d246484ec19d7a3acc75fc7d5133e1ece6428c890a6631a228fc51f0f653af603084429d7701843dc4eb3806a3ac66ad85e3085215c475880611a753606115822d07960f342c481451b013ac66ad87ad1ab61ee469dcd3b190d356e6438eb100c2356a758cc870886356a744c4ab013533f625b840e8b6f103c2db84348fab3a2402e87d5001e071c0e183f719fa00bc01a8eb29d1333f43ea802f1d12321a67ec05d19fa1ee43ea8031006a003c64387e303da070c0e383f71aa2161c2be85750da614a267eceb100ba1f5400781c703860fdc6438035005e33f4759cc871aa215f42c484d3132e320c25b8c1e9d63321c3ea8035005e33f4744c07b107a340661c8109183d33f602e84431d1234142318cfc991f11b42308d008fab01743ea808703d632023eace21190e1f5402e8443191230e469d8c8500a6267c2988c93010a36840818c7d1be609ac3bf8c7f0e3a049460f808f01ce0b843328c8e8fab01742218e210faa32246428c8b133e14c41398c931b4231f2751c4b71bbd3a2622b844d1a0139de1b585209ae3008c37a4d5b9916115c6424d3b9912115464247f98166005a3f7c34910f91f563ea8d0308ae34223f4c7e919f209ac67947e984e60a1467647e785da1f96308825c8fc71f8c681844d19fd1f8e230845519f91d0e170874304a11f8639180088fab11b422a8d048fa3185c22347b98c12111a392c1d30e49071603481c481ff018c07f47b7840e356a3d7c5fd0ca51eb62468e768f471b9469d47a180ca3aca3cfc02f1d611e7602d8ea28f37166c6b84227840a089a10ac203042908461018210844b0814112423187f208c23b6c4671d111cde3b687368ea31ebc3a8475f8f5e1eb2380c75f0e011c463af87108f071e8c3c147198f461c623c4c7d50f111d1e3ea87468e3f1f5438f47538fca1d4a3a7c7ef0e9d1c263f787088eb31fe43ac40598ff201623c7c7d10fc51e1e3f0878e86571fa419547158fd21c52253c7e7094d1bee3f386fa8de31f9c37845bf8f7216fa3adc7b70b7d15ee3d0857a8eb31e6c2bd47518f3e15ea3a7c79d0af5129e3c384a6877f1d6c1df47098eb20efa195c75106551bee3a7832a80b31c2402c40098df6002237cc6f900111bc637880088e031c040044e59840e3962726c0531c99386e0fa8e1a8f6b11743da4df98dc637e26f9c0571be5037610480dc9b7701a46dd414584160512346c6e30d19086610382188437081c10d4221840e088231ac6e50c6908b6104822c84670824119422b841208aa6d0c0691b4138f60348e3c9ca30194728426180da098275cc4c9084d3ade1e983cd073107160e280f104b103fe07f81a904b13ad60d080169d6704840424eb1824a020a757c0e9002d37160f58dc49d5b1ef4390816085ab017c175825c859f0b3c1e282d49d571adc3704ea9828e07ea753c48308893a9623d84449d4704840414ea180c2112274fc1211c693a260158e889d330184727c60f08890e7e2418539073d37b671884349ac7179c72742f987ea) (ReplayFast.packedGroup 6 0x3f144e68fb9050e09743058afc9f8b3f045028fb904f209ec12e860b13d13f0650085850b2e3ed401a84d9078e0f641688a05055200d47e08fc315ed3f0601a827b04c624c425d8b791b722c32502c5850b2e08341058db109b23ed401983c707b20b447e089b904da281412e860b050e28727e0c2ab1f823f0e25d89309f83276c1368b0d04ba182c57fc28716f1288629c839a85532bfc1548a2095ff0a9c1558afe94b3296416f82db164129662cb858d0b0a164c51b82dd14b13efe106820902013ef61f684009f773eec25c84b514213eee50b84bb16e13ee67dc826304f2273a7dccaf104da27327dbcfb704f609bc5784fb795fa098c58d4d7b824635ea7dac20b041a005a154c2a914053ece2768d7a8dfb14c437e8e389e3b185c0368f1c9f630d8c1214faf815a08527d6c6570889190632086470b953eae6b586ec9f5316ac35b81bd0a8d1d563aa87648c671b9431985988133167404c80930b320f2410f4ed583063b5220cc4e7083212927d3c1b50376005a7d2c4f90ac2148a7d1c29906053e861fb85ab037a084a7cfc4a5093a18242244f9d87ee06a41154f9b8b5606ac1164f998b5606ac1094f9787ee06e41154f959f0e36142d84f939f0e36142d94f918c4210ec24d4f8f819a08827c6c58f0b12151a7c5c2271f13366c2d84f7d8aca3df27c3c0a704293e1604e80df02653dfe0b98374860b0c347bf4301860a0f341804f8382ea39627bac3e31ee93e062d78dd09eff0a3c1594f7d82ea148a7bdc1af03fd3de6063821a9eef019412c45118a221fc27bac17304313dce2f482449e8f051c7a34f718bd2090a7b7c147043114463c985109c13094c70446438c92190c2e54f6d8d1e1baa7b5c6970dd53d3e1f280c5043205940b88f2f0b0201d400b8df51e9e048404d4ea983223aa27b4c0c1016a005a7b3c32d06e53d962c484d69ec7357c3754f618956135c2698f5f8bce10a27aecd5f0dd93d6e2c784d69eb305ec292434f869e1baa7abc06506053d5627e81449ea7099c6894f5181de0bf27a7c0c504320b4416581710bd2091a7a6c6370dd93d2e0b983729e9313e42a24f478d1e0dca7a2c0c504313d0e0bd83729e83019400b4f3f80b604022d7c7f50ebe16ba79ec3611e7700f41234f31826604dc165805b1e613ce632580c905a13cde70682b09af305446a0434f9af20d3a79ac37707a60b321a0c1811a850ad61a082b49e6703c41814f318066021a3c4c6131cf112f63f9878909793cbe062821e9e5b00f41204f2b80d6110a39ec71f0e79381e0f38e069aff077c284802b1afd3ca62f28f2780660912792cebb090a06c40434ebb890a3aea6aac0631aa93c8e0338e4e933f14344cf47e580ca1f92790c01d08d2389a78fc03904893c562f78f149e1f00f47874f1d8bde01047664e11807a0d9c12083e51c213c6e01e85ed06da091a78cc5ef008210aa6e1c0951b853c5e09f836103153c5602084289afb35f42074e4785d6391a789c5e309123ae2788c0411d9d147e01f851e9d7300ec75c4ef78bc63bda787c5e51e1b0d841234f0b80da1f72784c06b1b4d3c1e2ee840e9dff182477f4cfd8bba33f2782c4a90c693c0e196839a9e0301b47454eff88fe0de277ec0691d9d3bee77c8e8b0b82091c1228353056e0b941ef838904b13be615e835d04813bde23c84269deb0adc1ef4ef3803604147774ef18bfa013400d81131dda10d2777c0471c9a3bb63bd8072858b0d741624e8583ea3a12775c49900663882774c5ed048d31a663480849dcf0cb41fa839a9dcb15f42a34ee38b821112770c5c104893b7e1f08d6e9dbb06940a24edb80ba07ac0434ed98066017c7674ed78bca091276ac6a50a4d3b4e0f38082858b0b141204ed18a66115421b4ecf8c161794766c25f04ba091c17c82449d9717bc1234ec98bde0912763c2bf04893b160e98ec39a0214cc37ec6fd0f013a4e09d808f00463a4a75fc05d03d6020a749ce931a013af601982409d6700d40424eb1805604ec3f08e6e9d471c043c284388e8717fc3a14e858906021a730c05f010538ce0308485010938c60308e6681ff0bac07f4ded806a12440424d91874607ea6c0c05b0105136e0b983e30b3e350a26ac4d50b02136a6b8c64b0d0131e609f8eaf1c0d1f9617d87e498ef31dc2998c789a170fdc1cd4d058ba2307c3f74d0180aa3a1261cc6851bca1ab43c787748123024461c4c91804e12dc2db474f8b621d3c3d345b789ca1e343c58d8b1bc616da646c0531c9a0b7c72d4c858c2a0972641c29b0b9531563de861c833738c4726409198aa0244029819b0896322424c848f1916320c2fc8c758ba238b421a4c698ae6020a62ac091085a066c2a78c55080e18ac24d4c5598aa066c64184911915315604880530336112c2fc84351bc61eec62a819b089617e430e85cf0da2324262acc55050a320262ac5f900a610d46f187bb1582323433a8c7e8fc71f8c63a40918122321261bc76d183f35f430e40918122017c6ca4091812230e2072c6a50a41024663e8c87012230dc072819b0896307c24c849118fe320c64480531be60b6c3bf871d01ce000c3be8d8b1bca09ac64086d51921307e60f826f1915307e0488c7e8fab175c0478027055602c46c8840e81cb066c07280911bc11ee61378d088f6712d46ef436586ca377a048c67b0121))) (q (q (ReplayFast.packedGroup 6 0x2be257bcaf704d22de2534ca8304d229a2586c2c11ee529ae2c985850a4616340c88545162e2c445868a6b113714cc28481d3113538760f58e1d1d7d3f6636f83729faf0f641e38207041a035406c803905993f5622984349fa7049c01780849fa3082c106806d002d3f3e2b684a29f8f0bac7e34fcd896e11344228077132d022e04582471f970d842924fc7841a082403281009f8319d47e0865d1f8d2c865a2826d16413f266a584009f8f0f641e782a900ca0bfc02d82091f8e04dc07e4fc78552019402d89c90cde3eb27e2cb3f08be2cca7e0c6731f813f0e235847316e936f60368dbc9f8319d47e04b019c86151a525cb0105022ef250bc813104a02b442249f993f2285c082810913c1285e4dc810d142d27e64de89f90226292a7e0c65d07b20f3c1548a0106063f0402f806900da3a3c0988fc3062220aa7e1c58d0b26153454d8b33169614dc4254fc187b219741e7830314023f040988fc29f830f6432e83cf060628041548fc100ea3f0e5658a5910553f0609982a9011218ac7dfc05f1f672b2c570826f158d3eb67d68b05050e2c6a7d6c26d04ea2cfa5c4c28316112db63028fbe94671f840b04a0185522b2c5008107022228cc02d89c88f472db43d1845108ce2e325b6cb6d16f2116c5ba47a39f5a2e4237ac5e7006a122c3d142a98dea3ed401982a917122b2a7d6c44f17590aa61548ae0971309ec5614b4f876e06c435b839a800f12dc003496b958609dc56748c38416083401a80168ee300cc7da4007889a009c2728c910f1a001c38a80b08deb2b2c5c48fad1f821bd4154c66d05511bd62cb820b040e16141068209143a27a45d28b9100362d3c22c804d1f861dc41538afd1b62134c24f8b791186028400b803d15061034386807304da0a0c0e681cf16363ecc5af440d9b161bd40a6840c8ee328744f48ba517222d3c7e1804d08b2006c2cb820b040e1614106827915fa36c4269849f16f2230c4938017007a08ec541896b02a2056c039877108193f0e105820d096e2de46d88ba09f832e24570862b1b4d3efe2ef83d50b2618c42e586d50d921a327d6cb891f5a2b827ddc28316bd3ece70e8ab09f5b19bc1544f0d8a121bf272ec99f1c7e29fa727c27905062bd26edc3b506e535ee13b86db13ad2dc66f1852d086d276e4ed846b08e22dc24edc9e108c6276a5c4cacb050e27225a7c1170222285a57fc08f020e323253ec0531cb910de026843694f318c46f74a0384d22bca4aac38b03963a042a1415d8416081c2c28593030e05740c248a784760b2a411c04d009601245998b051d022a6a3eac28905022cac7868af28f47131c21345e385c22c1217dc2e112a90aa65658ae51f6a0f1c1ec82d10b2e16142c985e305f60aa415587a30faa00d401884d90a46229c03e8a031f7229e45b88fbb022a208a53cc49704f62de2501c2ab097624cc4118aff020e04545168d7b14f9229e2c98585006a00c4291859709b20aa41558a03097624cc57f8a7f114e393c53c4aff8a122b72501c03515a5245604781070161229e2cb8585080e113c26c89268fab0bec4e447a3878e0f641688fb50bc60bec4e482a9006a2b4c2c28597006a13640188033055612ec3ea8a690f4629f408a882300fa249c131844d14d629e43088fad04b91e8e25d85850b2e13641e383d5092a393c4938a7908a22a0c36983770f451f563ea84951c9e249c48a8ad708a22b823eac915006a00cc01887d5040e229c7db87e5140621940a8815312221a944994a0380f6376c4114915806a00cc01886d30fab081c45383c70b0a0f542c983770a5224440ad8932855326e401a803300620aa4501827b143a1b344fe8a0314220f1c2c283d50b2628941bb852912290bee50085e31f6a0f1c1ec82d10faa2d3c57f8b89050e294c7df82fb04da2c6a5c4c28717122de40208ba184f22bf25c4c11108a61a0a57fcaff050e2e4257fc1110b2e16143078445089611d426c8aff1f660aac52184bb09da208a57fc1110d062bfa5a7c7d5169e12e41438ba4969f165c2c284d702220aac03783c707b20b4409b8822940b28145c4846f1719281622c845d17411e8e2c2859709b2081c2c985290f46244445389330d2e056c54547d58cc2178a3d1c6631f751a0e25d87d48bc70f1c1ec82d10b2e16341e7858507aa164c3d18a0505fe3f0413c828705062d3c2f18b01177a1a0c5b24b4f87aa164c5018a1d141a1a0e2f2860b1c863f0a2f1c5850b2e3ed42c685930f460f641e78a0505fe3f0413c82870506178c26c830300320f1c168868315c22d3c25d8fbb1dfe2db25a7c2ab12611a0e3418b790bae39cc25d845316071f2c6d5840e8d0717f4155862d0c162c0c57a8b4f0bca175c73985cb0f861a0c3794b038c160f542c98e3d1c862c0c2f28fc38b963ec43464b038b1a10b42c9854d15ee2a5458184bb0a6e24d22f1c3d50b26010457e85e315e93f061ec83cf140a0bfc2c2858d0b2e164c3d18fb507aa3f047e184071f7209ec13b89e913ae178e30585e31c86172c36a868c9f873f044dc82ab078e0f6416885970b0a13647e189da9f830f1c1ec82d11f6a0f3c50283030b2e161401a803309b20aa47e081231f7624c27e0c20d04120f641e78a0501f20c0a48ac50d069624527dccfb9008200d44e64fb993b600cc57b4e1d87163872502ca051f82) (ReplayFast.packedGroup 6 0x662364cb3305062d4a2efc66f0d8e28120ccc5fd02ba0d9416489c90bc6177c00d82a9008a280421a87850e22066403945df94120a0c506419986ca0b24154815d1392178c1c7806500da13342ef86c703320a0c0ea8a9a8bc71b24266c4cd0bbf05741b282c913920aa40348063071e2db459085df147609b451b45df8552018c1e7806907b20bf450085df14b2178a2efc12d10551336266815d1392182c36d838e899b1b6c2ef836505920aa4005824702ba27241ec83cf07aa164c1cd838f00ca096c18186310b961a74346438f871e2e24582438f84da09c459542c980720b221b2c15d06ca274c4e6815d1af50d961b28af30db6393a1b2c27d04f21b6c59542c387b20f3c7478f571c85006657286710031066654f8a3f16a62d6c50681d71de503de0208b0c80332b944e7815d041608241b280f7046a17a458682c1007a3ec4005801904860ce40cc82c31f7227a44f289c113e217442338e270a121dd4391873f0fb639bc73a89c50d0a27d41c781c1039607346d442c395c209d4563419995ca03dc2f482c104860ce41b28fb1139e2c34020803d0032002c01c823502ba16342c988c31f8e390c2a382c30e1e06645298a4f145a29745218fc3099a38fa387cab11546298c5568abd1572174479085090d0a398a32fc7db0d3106660238199175a2dd450c8a7f176a3f0c08281cf1c9639720ccc1990a6a2f0c5c28a8f0ba23c84266cd8d1cdd06660cc8a8f099a28a20ccc0470a4e082432f8a83151629d44fe8fc30bee38fc2838c39011e1de448181990e01197e2668a1d144a28447e18e3f0d0a1bfa266c1d7008e04140478eb116f22e047e18e6d0e1e01ca161c0191f7227944e089b9138a26f4737813b011e013c3f040f782ba27240ae8a03113603dc0058065146a0b0c08181050ee22872161c9cf06ca057450188c314d6226c5d680f700da2e4422e8065146a2bf400f81d71dde197c52540f7939e0d940ae8a03118629ac44d8afd003e2eb40eb80490b1a164c7218bc30a8e03dc161870b00e6112c22e87d117210b0e6f187b51b2a2e4207bc15d1406226c103810301ee28d4082810d143a2e9416184cd01b1230e105858d0b2608240348da112a9226e1408ac286cb05741b288c31136299a461c9d7118627a21b2c15d046a2c34160803d0072010433b896b00323f1c1b249cf82ba0f1c1ea86dd14be17a458682c1007a090c1b986d312d63f1c4ed496b92d627a44e7827313ad276e33b8a5f161a010401c8019007a0b0411a86dd02ba19c41b2c36513b62d5c1448ba493b7276c5298289147d276e4fc85970b0a134c103804713b62d7c50e8b791506023c25b846503b6232c039840d0e19276e4fc85970b0a134c1038289141a04bc50b436593f200644f08fb9137212dc4f489db06c9297e36e815d14be275c46186d913d1297e36e8a5f0db2299a52fc15d0db2226a3b8c207041a1dc2501ca5f140627a2548c037025d1bfe37f8e74946b294c1408a3494d72ac41408a94948f05744e4496b92d6291a533cb5f05022bd244dc2891135297e52f8b1b04ce2bf252fc27505022bc2523cb5f04ea2c22501c9cf04d227324b5c28904e22c6a461c27f0512273244dc9e904fa2bf23d1c1b103f503de106820905d603da3b8c2c301a50b262f482c90489057644d86710f462b1c02f815d15961dc44b547a382ba2b3c13582650f45226e0ae8acf15c209fc14287a3958629a4565415d8b1a164c0ae81cd03e207d40f58a031136390c4618547148e297c3e887a315222b5c56e8a6715a62bb402a8f0c94bf082c106807f002d291e30583b704bd226e36d889a940705740f581f500b6017c0308a0311373ecc44d8a691585280e2c685930a8a0f641e783d516da1b2418383a114062b1c52f8a47173a2e5c5c682e1070614d44a54a5f95d208244718a4f14be28be2998383131d238e1708c4711c5280e2c683d9079e0c1c2c98545155a28bc54b8aa7156a2af429882e112bd05761ec83cf0b0a164c0ae8a0314d6002c02d805f00ba0bf454b8a9b145e09bc13182db15622a547878dc915ee298c55c8529154614344ae4a6b94060aa40178fb4940729a40ae820b04122a4402e81c10716280a534c033161905760ae802f1f8105760ae8a690f3e3f02534c15d00be29a4501c6711586226e563826915c10576534889b16223ed402d805f00c2280c57d86df032216342c9854502ba29ac131809095f72db4030805f00b61b2457d4b1194d2226c461819107b216341e7859300b6017c03082fd14062db4364854d01222bec1318a5916222be45934afb8b1a06442c9854d079e0f6417e8a3b16662c145a28b4b05c22be629b895e94073edc59f8a03160929a644d85e91b92091c586824506c20b24154805f14d23ecc57bc5850b2612447af86df0a4929a616482a900b60f3c1ec805f05fa280457b8af916da29a452c807710552be67df82a895ef165c2c284d3055201845008b3714122cbc7e68b3294d30f641e38f310111226e44d812702560aa402f86db1f65226e37a81910b1a16142c980890106112c24a84970902011402d805f0a8a05742918a6b14d217a4586824505922bdc5bc8a831722226c5d64af78bf609bc51d8a0916762ccc7498a6e94d3164c2c285230b1a06442a28a6915ee2be444d8afb04d22eb257ccb9104d2)) (q (ReplayFast.packedGroup 6 0x1bbe39b86ee973b2e741cd4bf397fe2fcc13f8c029ebf0df43ab4f538b22160c2914d7d897635f2750cea117be325c13a8cb499f306440f14ced9ad210025facbf519f23d4c6044bf597ea09d41408cec8f7f1f1c3df4f5984d2325a7abc05b00be0bf27a7c1ad1c113d2e1e9835905993c061f083531e012fd65fa826917f93d1e2158f1900760b2a707c3e10476383a731c3e10476398a7a0c5890172026a79cc283050e09b468b4f3189fe1abc34e8af49e5f36ec569822a9e1b15ac2a44f07865a0e5a736c09d1cd91bbe3fb86ee9e030aec1ef4ef587c205f406582189de3020c764803104313b462c382129d9300bc0414ec79d6a276414289ea9d6b275459682891681380e5968b0704e227526eecddd1c060b425cec61517393ac6758827d04e231f2758cbdb04ca2f62750cea104e609c45f44ea1993e0a245ed4e8f86ae0f7a73ac56b1b5139be0a381fc9cdb1c1410a4e6b80ba071a731c02f0595397612a82fe9c9f0c0c17e86111c97017c12f4c339866301c0828c4e9c8f00c41ba4e3f8a161baa713c54f0dc1388e1fc8d60946f192451b4e0f81960b2a703c6b7037a0e6a547c59d151d376e25c86ec9b533a34130825900d215226c3c32d171a0be43718d869b4b0fa41d584009b2b1d8c6e94d8d865e04fc1b7428b849a0a2a6c3c32d05f20fd437283989af727941ba4d6b8d4a05ec1ba4d0b8c1a1ae267fc62b094533f632582ce99232c6c3b84c478076148a0b1c05b00c607e20afc1af087a1522002c163000a057a61ccf15178715fc2c784d8977b15cc0fe4bb58e5e0c645d6c76308052e966ba8214974315f47b24b9d80ca09725cbcf6308052e46372829707bd2e361f0823d0d460dc2574c62b15d12e260d38eb4970b0c6c2014b8183fa2de602d808496eb2c6c6a04b6d83423d525b2c56509f2385a5afc3f3044d2d6e6a686ec96af082c1978d6096a72cfc6a046298c521a8c3704af981ea2be25a5c23b02ee0dd25a2c17d1f1d16a607083f30b512cfe6ba86ea9677139c6b84b37847637ea599c6850dfd2cbe169867505952cae1f08649047a0b4a593cd870c7d2c860b5817d002d2c6e6b48402962f352c2014b11882a1352584cd4b044d2c1604e821495fb01a412e4aa3882e2a8a57dc3d3078a0dc257cc0f3002d2bde0b3801695eb0cc434646ff8dfe267a579c37106e62bc601e824495d315cc3704ae5865e005a529c59b082a294c2904ae19f0e35d43764add85fe2b4c1814ad780723b5a569c06504bd2b3e6b4840494cf0c645334acb86620f7a20dc41b0d4e17c2563c3df15870a5c2e54abd847a0b3a55ccfc91ba92ad61098d5100c603ea558c7bb1bc63932556c3e106a63bd2553c015038d2a8e2528ea109352a7e02f8258953710542684a9784760b3a54ac35307bd2a3e0c0822081a30f842cf80d104420d841674a8b862a374a4e9c59d13a50ace31e82b295070a5c7824a4b8ada292a53fc3e91ad529d63b5840094df1a3c29345a98b52089a535c3e501a20b42533cdd11c1e1fdc1de876b0805298e1fb83de860b1d2c1824a5f832207ea52ec0391d8d0d061f1834094b306742d4822494a7163c2684a4f82f6149a525c4150a4d291e1d884048733172c35882550731290e34887768d631ac435a85ca856702ac1594a3f865a342a51dc3e31a8528de1f0831f047a0a4c1664a358caa195c2e54a2d93823d3a514c44d19211c3e239870e8bbf125c2ef436588d20d9204cc2070131289630b8f00943b014c73549cd8d4a273250dc5f5158128660268fd4942f13e47be4683820e1a0a508c3e31e9528361918f38941311647784a0580aa3b42012c02519f9280e0158e269403019472346c980c21b22016c02d1e0d27f62348e3e933f00ac4cf49f980ba381a4fac3e51e5d0d062ce8340858b00e416249f180aa388a4f4c5fd05be18b43294231841208c24f2c0411d9127862488cfe8fa301b43e84249808209224edc4011ad23eba4ebcdad1ac60b2a4e9cd43043e024c6cc49cf82fe08824e6c32d0302376a4e4c72f1a9a35047a386ea938b054c6a049c1818a3dd24dec0c71f0526e62d285b092d7286c50c859892ab0ea42024903811e008c51948c38b520654112489b8aae16d2411c6a51eb11f8611785b28fb706a41fb83968fab0bfc18180931e811eb62cf821e8ee302a410a470f8ba2307c71f46c989023f4a32dc5e9058e0912318c4911cf5178e02f87ac8bbf13ac622459380ba04fc0f381c6899b082c10682c287ab0b841c7c38312910d960ee8da4858700e400b41998ba2103a0aec4750037131c6d6401995ca00640ae8a471f5a0e3c16482a900da0574523838f05920aa40cc8fad00ca01a41ec858d079e164c1b2828717222ac4529801b05860c0c5de854d17860b7c57c436582ba291c7d6838f05920aa40348364871f0e3c59f828115e50e3e1438ba0803718c40ae83d50b263eb430881991b760d9414382791722294c5588afd009a042c2f482c905522874005801b011e37bc123836106c62a0c346813b1d1e0b5c37c436582ba06647e28a9b16662cfc41182810bf22bcc21a85e905921e141548a0114121c44005801b00e61f540e78a6e833306641448287165506667dd8b3e82bb196c0ae89c90bc606645a2828316c906660ae8365059227242f182a9071e01b436484cd0bbe) (ReplayFast.packedGroup 6 0xdca6bac5a7103d351e6ba8dd091870fb44614d258e5e085404e83e105a20f4c4e44cef8622374a628c9c9042a0f4c6a34b5f81c22d7a61dc3fb07bd30ce67785b29833185c2e54bd18b4e1cb43978d490f4e089c08785b2979b30ec5e68bd10222306260ec03b084d2f4e6288d24979f30cc5e78bd302223072698cedd20a134866d085429827304c628811717a52ac65588a1a9817302c6948c07051234822f8c6a3047a17c2628cc1318a1303e6988c0f20fe3052223c5c1088d2f3e083810b179d423e2c785810a49423618a83191215422e18b831b104d42260b98200a10f12ec6144b3787c20b3459b82d0a10b15bc25150838ae6128a5facbf5152a2d044ea8ec784ea2c1a75acec71d6942067df8dfa812f025c1ef4ca987a60cb456e4c7f801e0cbc0b78fda951f0f8c5474bdd97ba32a41408c7e930713f44c14c9597ba32a413a8c94a0d30cc48344a638412298a828d05110053b1e7638283050e2d825ffcb211a852ff65ff8bfc9a6b0f8411d8b4b181a0dba698cd311a6a114c69b507f88a23042698c45f08d634c2835c31b20d53dde2f4864e9e973c5426a4edd8aba15644044d2f908e137c4214c859f7e380240bc5011db91bde7bb8c851e0517ae6e88816884736b421186f70bd60dd2605cc0b05060a1460a4c0b98160a1c69745e18bc217941b84f398ab6258a606c3e11e95300e67b8d1104ce301a5ffcf39180609bc1428bfe98073ce4601826b181941f63688376a0f70f8c5728b2106e5300683d8c0104c62fe283dc27904da33c283cc19117f541de1f48dcaa0eb030c00b4983865e260a839c5e91e4d3b761978edca0e30f4c1e28fe8a0df27942944f899b5a3e22832c36120c941b680080d4a0d70c5c40b50698d3e37e27accf591901419e4f28f898a460db42904f3582de005a563c3e1158d2bde01b8af69b370f8479a4d1380622bdc0434d0980620dda5e6c10b020e2f3261fccfb1bc12f9661f8d09185204145f24d09821204345e64cfb80c233ce019808499df366c1124c3f987e30640898bd097f7169c7c4822497ef00cc5bc4a9586ba2a525f9cbfb19de2fdc134828117e533be5fd828904e62fca5fbcbf704ea33ba5fdcbfb19e6099413e8bf299e7345c1338c0c97f733ec679827117f530266048d0904d20a046004d0997f209d46784c099a1230541338d1a980b0f4c1e2837697fb30146868d1305122ff2602d067181209cc602506784ea09c46914f0780c6019478350659b5a0d8c293506387c6081c830cae507bd417e3af85b29827042c0878c12a0bb0c6c410505b80c6016c0fe481986360c4440c47ad818e1eb282cc5a707da415e2d98d9b044d41567e48226a0a715fc0a248db86220c5c46d4f8b8b4e0fb47c5482186220c5c41050518ab620fa553c011154d413e2ce89f4a007004c005818c8d371a6c801504d96363eba171c30b051e0b8a825c9e51ee231bc26a502b8e5e353410a86ed013a40aa824c1ad04a60e72823c1750441285e2ce8a16a08b032c0b88218987730845ee810518753ee60068fb8a087401473550418066020a81fc259153e01a40fb50338b3e05c4819503d874a3dac81dcd5f0fd940e63528f42a06f06bc02d81fe939f16741f280cb139d40d62d58e28a067033410d5031835207ea535c6af0d66190a345c6130d151c2614787088eab192c535438586520fa48048755070940368068d40a05f005400980faa05b1084021502b8c6e0b3a814cd730ec5140e281868ca04f1b0c367868ca04b1a5c0aa834e973b350437581471739408e8058d751ed540861d78ced1af1407e8078a74854b0a943ab501d8c12172a0dec3f703790cfe19f82ae973b1a3c6a747018296055c38047db9f3a06a45ce87daa037094c17e50198bca091a80bc69b1bf140560198246a0271adc0d88e651b7a3c32588c4e716214046704858f1bad403e3978d4d1a820d24375500d86961baa805c15b1a8140261f484009ae71cbc6a68d7294b30fc452c4d73842a35cc3764ecb80823b2a1a6c7310ea60d32803c05b01f5401600780130105400e35085ca8ddf1bbc10a4ee980723ba27accf591969400601c803706dd3ffe2c48d509ffb095c2e54ffb8016061a7fccdd91fb53fde1b9803d06e1035e008800b01ad3fd60178c449b2f10840c18d969de30fe47784ff38b3613642c785289fe33edc0418fef806a13527f6c57309493bc677880f500ba08aa7f5ce0104021b3c7df4fe99fb600cc1b74fe78b0e08ca7f2c29901763a227f1c9e509a93f862b084f91c1310546cb41b9837238227efc17d047f08fc1ba4e0d84a6382403183008dd338343744fdd87c62a3c0c08f1e9fb70dbc7d8824499ff15cc67f4fd5865a1a8c34e83989bd71b946f54fcd89f215842cd84150a413f1e26e86809f8b06e40d980169f873eec03482fc9f83166c6a74acb8dc62b2a7dfc03700720dd27ddc30305fa184412f4daf8b3636ba5eccbe917b609a45ec4fb9801603ea7dbcec9005e00440694b458b3e0f8c5a24fb58a021662703c3f71c0d3e3e352859d1f1d3c7e7d88f1f06dd3ec61b785ed06e53eb603581c694c70cb4531428d86e20f7c11a828d05613e3e0c08d4e8e7b0dc42f48af282331cf408c4f7d851e0aba6a7c5631a9d3dce2d582329ecb166c26841bd8b5606f41194b3f967e3e1a7b1c27f1a25)))) (q (q (q (ReplayFast.packedGroup 6 0x174119805f02ba0f6c1eb859105fa1bdc57186070c0a0e842a683b914f62d1c51e8b0711c62a7253dc3d107ae0e842c5823312962a641358aa09297252c51c826b1481252e53d8b0b16522c8c29b838105be252a53dc8e304d62d9a50acb1d04d62d8237bc3d107b6014402d805f05fa01d437286e30b96179411e905d1681197e5c983d596f611345d34051889600cc042808707b616541e483d700a20f5437b8ee30cbe3b2a37bc59507b6112c019808500a20f5400a808702ba0f241eb8a211ce207d437b8f691e3e090237bc0330896021c0ae859507b6021402883d5144207d471083d10136048407587450dee285456a844d15b1285659c8b5904d62c521eacfd30246026a028c0330896021c0e6808502ba0f6c1e483d107ae164400b813907aa2e3c7718fd302461d1419c8d13028a07ac0d18fe91f760b4481f86f500a22cf45ae826b163101468718b13142a29245b78a7b00a2142448150e3889e2c3c598826b16a13b8e2258033010e05742c1859114423b2c5d1c8231e292e3e0ae844b0b2a160c534812b024a135c6d68a2194423b8c5c7844d17453b8e230844f171528865b78b7308aa2dda3a2c3db0792090412385e905a10f567108e71028905761ea8ad5089605743a28cfb07b60f244f28a0d1b59197e7128a2082bb0f5480e844b0cbe2dec2f78ecb1b5a306458e90e101ee431c5dd815d0baa3b8c5e050e1a03a17bc86ecc1921a32c741368b40a18f16542c180f71be2135a0aec65f203a0f545bd85ef18322c742258f151b5a3b2c0ae8ee3218e2f02771c3631dc5431e2c8868f1cfa0d84771c27116c1057632f901d07aa2dec2f7844b215e183c5df815d177618b42c585830dca16541ee868b178a3c5428285f31d960ce428b8bc10d0a1d6e34c86f30fad197e1ea844b08e211cc3ad828904ea197c6d18b0e8cbf10b4372859507ba162c2c1804113ca17bc76590af1b5a3c5414f8c190d160ce430784b10a0a431c5858b291646371c7298b250f921a1432f4b9b8cee2cc23adc3d5085a112c3ad8b770d9e42aa3adcecb1e2a1a945cd474587aa407422589eb13ba3b2c78a87450b9e1a944f9474587aa27742f78c1913a242bc30789ef0b16160c372859507ba1a2c4fb85f30896010480e89eb1dc6278c0ae874513da1f1c316875b0d0a27cc6e390c584e62762771c44b1e2a141485785f31d960ce423689e70a2e27cc34286990fae1bcc31689ed04de03dc4ea4745a15e183c4f78dad0962279414f815d1ca627b21eac6e507b6165437183dd0b160f442c183d721ba11ac3a28c190d16172c3078ee300d6019c03089c707420c1c4df89d113ee0f544f74ee3a1ba11ac3a28c190896119c2318ee313c619fc860c9d104de2752771cc1907b616541eb8591006633ec1228ee31c4239c40a280171ed2026c0908123167209bc58a4ee3974604ac59e826f1631288673881f506e51d1686e846308ce11ac203844b07a20f5c2df89e3218200cc03080871c4207d45108b5904e62c522dfc5ed0bd217042e883d107ae0de4771804500d601b403089c713a2279c4f689f3137e17ec86889ef0c5a0b842df89f70d960e5c86245bf8d0a0e0c2df82518e8a094286fc3db0b2a0f2467d86c9010e04ac04d82d1002e205c12050dda03a2b8a86dc339010e07341ed859507ae1644091812714aa287c04d8051002e344c09c8145150a240c7108509175d40762f2901ca1a319ac86850c58dc6184c8624a219b1228843e850d9894a111286bc0210f65306637286e318311dde31c87769dbb3c5428c8edc9e2f00f478b50d588a2267a869c5d108d639025cdc5cd0b9e2f245d5815d173542ce37290b2a1a31b941ed83d10c1e3c8c17e8658a03b1b94371901c9c0300e415f811f823e3802867c5d10b9a19d45be50cd84e62c7a865cedd1e29432625d840ea18f2c545878b1302ba2c7a862c5390d7142fe1c18537217d43068608b7708c62e8a861cb5d08b62d52860c46708da2dca85fc2dd129542f629d8f2aa17742ec22b846316dd42ee5c5845116e542e685c845108b62dda85ccb8f08ce2dba85bc5670a8542d65aa8057161542ce30786589c0b079c70250b18c1a1962857c6e50dc617bc2e550ad8baa141c25a840aa15717442e78b82a153014c7434cf380be33ca853c5310c021ab2852c44d096a175c21a8001081d428e31682ad0c7d31f65ec828104ea31f2548c031152142861f685a71b99176e3b187690e5e35343af818f831e1baa11ccd85213d00a601485db04713ba61b18ee89d633b0c29985bb0abe1a643ec87968a570174018852a9be30afc4f24c9783ae14cc2af4ad7857e2b5a640c6031be12c0e25d8027160639ca5efceb11902325c1338bde934f261435b89a6a13f15444dc509d8e0a350284dc12b010942660a38526a12f163c2c085209ff7166c2904ff580263fea0c9c19307e22fea7a1c32d07663d0a749c22f0b6914467b586970a212db60328db8939b1dac2024503824a3fd21ecc16916d90f1e1f189cc866f0cdc281401987b2006431b83c705a134660298e928b6f11342db4c7980c631e21bbc3e316422b941bb4c0384f6098c68c4c019802300a79ac6a5083a3cd4292509587d60fa44a64d6b877235aa849c0110016036a848cced0429205e0b38816a0ff169c2d28906a0a314647b24edd8a2e) (ReplayFast.packedGroup 6 0x38e23c0c58b085a153c2c885430f021e3a4f1cabf16523afc137812b16991e3e0198051134629442af478180ba2a64137867f15391b0e0f790ab0bf201447168d00870307bc85585f90a9e16442c1852100a2017c36189e31a021e043c78a4d0a0e142c5c38a770d0a429c1bd83811c962d442e08f3c949b14cc2c5842d0a9e16442a1803300a23b0c52889a293c7162c21681ef0a9e16442c1852121561b0c2a1805f006601441ed83d113c6286455f8aa50a62141c4d18a4d14a307342768082949b14c46e086fc9433017c75f838b024604ac7dd8a9e93c707bc2a790ab0d8619e4370496ba15600cc02883c907ae286c726862d0f7a1f144b581e706e6091c12085c1053e0afc16a863f13f612ec522496b87a20f5c1cd8a3105d62a7a361c5f903de014474e86151b421b0c6808aa1050a2a7464782d5156e393451846c38bf20144716462396a22df41428b9a886f076476141ef80a207bc21b896b0c462d745dc828904e60a144f38b19167a185433b8c8f05aa2ec45d98ab114a1188e4b5843703de1b0c5b5828904e60a144fb8b29092a33cc0958acc886f07bc57786cb086d180685585f91c5910de0f786c51771062e019836103e240140c541ef8cf210b454081ef086e2ebc52684a0886f1b7454041ef9502188c56a86d70c0219e40288a9313c607bc21b85d1155e141478b8b1513e62e2c3dd8de314312e2e028861c9433180450c4b158ba21804286861d0f76378c50c89c2955f10dc2e88679152607bc4f186d70c0201442c18591155e3cf42948b1516e327cc4e18c1f133d2c56720857516e21dba557c0510b8217a46dd877713e609d459247778ba21a1430e87bd1b16434c205877713d910de33c8a9303de278c36b860100a2160c2c88bc113d617643428aaf0ede378c21b852d0aea14a479e85e917761bcc3168667177d2abe2ec8051133e390454285051e2d2a4e57180510c02174430e87bb1bc627c454946238c0219e40288baf16ee17443118aaf1c5a27c2311cb770cf22ebc5408a4d13ce00842e88051050e188c59e840f0cee19ac6c58bb117662b7e3de8a1a8c4716542c585830b2209d41438b19167a36ec33b85c1176229743114a8195022b7a555cb03143d2a064b58a810cf2174430080510c3a1eec6f189f1155619fc75a4aab93c62a4a540cb510cf22dec33f828516611bde37b8b0e949b00cc5bb85d10c0201442c185911b9214845db861d0f7a1eec6c58de321aa27c45408aaf06c23812510ca5716fa014c63a4a1593da19dc4ea49e38066125471049cb96c60a244f6496b8cf22b8a4a5c67715cd238e09580888c4712ec4b543d587b60f24471415d8c46172a028c3d512963b2c2258f1500a205743a28e3b15b2272c22e8ade929701440ae8ad91396114c56a44d18b2a160c26982c909a11d161e4858307ae16443528fd90a490f56571815d00a22b6422f89ca871f37a44f1845f171501460ae844b07b60f240198051071e40641208ecb048e17a41ea8b93217642e43a2808911c7049c09582d08e8b017c58981f504e62d521eac38f1d9600cc80c805100be057422583d511c61d14093808915aa11442278b41175e07d450a48e382ba0e3c765803320320f54028805f0256238c2288ae291c7112c5bd8b0f217238d437bc27316a10e3e1e8805100b6162c02e823300be057422583db07ae164437b838f12962aa451083d50d8e19941d0854d060e2e3c2268a4d162a2aac4718ba8971f0f6c1e883070b1608cc5878a45154a238c5bf4aa9a18e36b21ead0bb07a9252e37b815d129617942f790bb1725252e0ae838f14d21bdc019844b0b2a160c12282bf09ae36b451090bb0db22e4a1c7c05100b6057437b805d00be0f6c1e883d705fa252c51090bb171e29245898aa9166a2e4c16d86c7071d2e3e0ae86f7129642ec37286e307aa2d662f28a5b8c3e172a4a5c6f708960f241eb89e51b5a3c5452d808902f62d644a58b3908aa2cf40fa8b8e9297014402f86f7080e112c4f290af1b5a296c0448b591dc63c5402d805d173e252a771cb1508aa2c640fa8fca9297112c04483d107b60bf42c5823307ae28c4526845508ae294457181f50d8e1594302839712952e7e225805113ca36b452d83d107b6016c02f82fd05b60c6c4154b598896057402886f713ca36b452d83d107b6016c02f82fd171629245898b3505b629ee087882a94b70f6c1e48a0c8def057422583db07921bdc044812702562b6452d845115aa279437a82d094b70574028805b00be017437b844b0112049c0958ad907a20f6c17e86e50dc60f242c5859114b62acc54e8f290bca0b442e586f50c0e1814552854d089e29ec36f8aae94b72b2456c83d107b60bf437286e30b160f5c2c88b5914aa28f42f285cb0c0e18141d0854d14c242fc52d4b5987a20f6c17e83d10b1608cc37286e307ae164457185e50b96181c30283a10a9a238c57546f787a2014402d805d00be057437283db0dc60f5c37b8a4916262aa45ac8b930bca19f42e582fd166a181c16d838f87420e3c5cf4b5980a2057402f8b1304e62d540fa8b588def014402f86f708b6114477183a304e63f2e1e483d716322c3c0f98b8e9dc70f241eb8b5903ea07cc5a88b8f9c4a0dca5acc15d0896160c2c890b921863c546e48fca8def1bdc33e8ae28def01441e8805b0b16)) (q (ReplayFast.packedGroup 6 0x2eec5a08a1f0b6e29543f28b1d04da09ac4f58b6100b60474820873f17ed16de2eb8053021e13942db878d0f16000c3e28d8b1bc61c6c85280e70b720c2c31f41c3823e19a436180f900a217e42e887750fa617e40288a570f0228f43088287050a26fc5208e9d1b76298451881c313e11dd6000842d0fca271c01c89e3160e0a1c14289d10eea2c2a4f1c039000210b413a826f04e62754596877580b604743ba9040938f282c1378a0692d717442fc87d39c5a42a2361c11f01f21f4c02886690d862d023e9c7d301f2047c00084d100a202741ed83c906120b443c7842d0d862eec52a82ab0fca249c58e849b04d61b745b047d38cba047a3c7c053021228a23c0ca55147a09bc51c46c38bf2341208fc11f15d50b5608e8ec8823f000426887810dca1b8c08f85e90c9e190c07c82c9000213443ca86e50bd2193c14f878f00a20b5425b8a0b050a0a1c1378a0f1376281c79e8dc9006618540f78a27048e28ac19c8b3285ab03e4164800109a21e5437285e90c9e0a7c3c785d1085a01444cb849b093e1b0c2078d8b05a91e3e50f8b41022a001a361c7950bd20b24015802713fe1b0c5058f3d050a283a16ac0330bfa01443be878d086a1394022810318d1047e00080f90f0217f40288681023e170452e82d51776341451142d581f2000426882d4823f03e400084d1023e0b5625a89ac823f03e400084d1085a01445dd811f144612dc3f789970ede127c6f190a91be6295c16a8b1e823f17f400084d100a200e415f811f14411e0637286e316b103e63c08b7b01f219b45be40f9938e2dfc2fe80010f1e1e045bd85e516e6134402886e50dc605744b584b90fa6284c3c180931be610d45878045009a01543058ad313ba2a9408e9041035203e24e3c78116f6179437286e3133318142e5496b8f022dec2f2800116e6134402886e50dc6057425c8a1314ba2cc44b585f30c0a182c5bf8b0f0c5a39124b5c6e50dc6172a0aec15d132d1e3e3c08b7b0bca00045b98051148a26643bf87870f1e25ac5988a5d1425266637286e31be639345878def16fd1e3e3e789e90cc22dfa3c0c00109a201442fc8781148a42a43c187c10f1e2cc43ca8ac116f925ae25c810909c91e5637285e90582193a3c7c051050a0a1c5a889dd1b9242ac30e47818bf201443c08b31050a0a1c1378b5113ba2c3c019805b1b92390c8558b870c3a1eec6f1843113e214b42988aa516ee07b475f81c5871607123c0c58b0f022d44144827313ba2c3c02d812105d6410454f8d5701f91e062fc861b000210b4028878113ba013474387830f82433c30e47818066016c090879d0eeb021439fc1f509351b0e37286e3059217a40ae8a1e83930afc09281c883170f242c1836103e2062c0c48125043d0e5e0008ada8703009c86443658f7a1eec6c58de3214907be25a84b7150e0b244ff400183de153c33c842d00a21b8c00084a107022dec4f5804d072e17b478d8f53150a1aa41b281dd0a120d8c0fe86fd16c22f141388da116390e5e33c838116f600044f581ef00a22f0428389fd0ede1dd46f1873f0f6a325c5e28ab31b422c7413886c516c10e062fc800103de01441c089dd04ea0a1c5878b310cd619dc5bf8b7d14361eec6f187b51a022e1c6d08aa487030e042fc867903de153c216800109421b8c1cb86c30bda3c6c37bc3631ea61aa2361c67903de00042a7842d094217e41c083970ba2014436185e90cee3cf45b882870e1e2d22361c1ef0a9e19e4000842d094217e41c0839700a219fc36189f3050e2d22361c5070e1e1b143bb89f68c4727b41438b42872f3ad44ec867713960e5c3878b68872f153c02885950b0617b478d8a5d1ea629cc26c8397141d0e062fc867903de153c2168001094201442ca858307460a2413982851d6a27744e88a150cee0e042f68f1b14ba3d4c4e184d913760e5e28484bb13310e064ee83a30a9e27cc2838437138e03fe6d086e0800319e40288033000217b478d8dc9048a2b8c07f85d1070229cc139828514da29c433b8c8f057e2a1c54489ff1436009c6be40ff80a219e40f78033000217b46e48ae30bf209145a8862304e60a1431b8b0f16620f546478e6116fe286c3dd8de31a02393455280ff14890e06028867903de2b8c2e885f9186d000633c8ae303de153c2c885830a4200cc02883db07a217e4855800117060e046808abb072e286475f8b25025609bc5a44397800207bc02885f90a9e16442c1852121562e0c1c08d01157600cc5b48273050a2c945a48da10cee04ac6478bc91cc225ac5e5438180a21df43c18d8b0f82280c546838116d209cc1428b25169219dc6478bc914362f2a1c0cf3d06c2062c2f483d51e5900061c080010d861b140f780510bf234043c187c10b2210b42c5854f0322151437183d107ae0e5c35c860d0dee09cc1378b67165a286c33b8b628def2c2c5878507086d1b0e1c081ef2156153c2c885830a421b0c564827315a11b0e2fc803303de014436186f7153209bc54e812b031630dc53246f7806601740f58ebf09da021a361caa5161e3afc137812b166100061c081ef0a9e16442c185210d860004283850b154a29dc37b81eb1e2d00061c086c30b1610b40f7854f0b22150c2c18521006619e40288e2713c614c44d18001154a13b475f40018a6201443c087970f2a362c6f18de50002) (ReplayFast.packedGroup 6 0xe3426e84d100a2062c5bd8b1d0042175c25a840f0ede09c45b08397178219a45df81c90bfe070a0e4ca55163a0f6c1e881c9177d070e5bd85d709ba019c0e18bbf0c5a1bcc3428bc50c261b2c86c41c385de42ca0c5c001031609d4587418b871a03e4000805121ae362c3de8275158217d43348b2281f3180480e800103862eec07c8275163d03e60e1860103162f1c03687e701f1062e0e18601203a0e3426e86510d02070c5be838d0c0240745dd85f500020bec58f8c190bda2f243878bb100da362430b8dbd031612dc511803900a20afc1208449067214ec29c8ee706c207ba17dc1c30c0240745dd82750001070e0c58601203a0e3426e84d1059217a43ca8c19038612dc4e38a1e838718042f48c19071a13742688795203a0e7c5bd418b871a1374268818b16fa1e5407c418b8c024074000838d09ba13440c58bbb0bd21e5486e418b800200840378601203a0e3426e818b094a17446ef8d8b0f7a00041c684dd09a2014407c82890f2a2d8c3658ce70bee18720c5c601203a00041c684dd09a203e43ca8bbb04ea368c58f40f981f2180480e800116822d0c13a85e918322c1a07cc601203a00041c684dd09a21b8c143826d17762c740e186170c8500061c684dd09a2000402886e50dc603e42f2901d16de19b45ca84b502b903e630080f903160bec23e8ae683df047c0f7447d871a137426886e50dc617a43ca8c190b96183c5a3826f16450bee1c684dd09a20bec5be85e90f2a30641cfcb3104de2c3a17dc0510bea0e342e8861d0f7a362c3f784dd09a22b9c16485e90f2a30644e3418b81f20e3426e84d100a21b941ed86e307a2160c2c88bbb16f627ac16485e90f2a287c60c85cb168212dc58e860f022a2efc17f82dd129e20a4241843b010209ac5d7895910e62d842a983970a42255a07cc0f903162b8c56a803307a20f5c17d8d8908fa0184241839f010e38840fa839a88fb0bec0308c190bda362430b84491d56162c2c88e8116010bee1c684b50b9a00cc31b84dd09a2014437286e305f61a0430785cb0bda11f45838b250a8e2c64856840b0ee616e43e383170c7d151e59280610b0616442418e7114da14a4760447d80c217ec137827316922cb42058e851679111e0fa808688171b5c85642fb8cd22baa0c5c0f9071a014437286e313d627bc4ee85cd0c1e12d42e585ed13e6062c4dd82fb15821ef43dd8d8b0fbe42b44cf840b13ce270c52185bd088e274413789d5057e31bc1b090c4888f183c6c4806d06f6112429685390d5a27da17dc9eb0bf617dc4e889f700da1f9c7218eb4831712d42e687ef0ee6362c3e387bd0c3a16e42fd863f13a20aac03687e713a903e61c6805101f227ac4ee85f50316275417d89bb0dae1fba17dc38d13ba12d432884dd09a201441ed83d114ba38042e085ed137e27cc2df899713ce159c224806d13a2072618382fa83170e343288637088d03e62a385c11cf22b54028838d0a8e17b432e80f90bea120c23e8051071a1b242df85910b06148425a85cd0066137426883d70f8a362c72987ef0eda0a7c5138a8d04820724092818b142203622dfc5bf21591b261c684b50bea17340288bb70d92102c36bcd8b08f91b262fa85cd0c5a014450d8a430f79197632886371f8d151e07c8033071a194431b84dd048a151c15f86808a8f00cc122829f0b9a0e340288547142612e42dbca1b0f7e394a2a3c033048a0a7c2fa85cd071a014425a8e530f8a11f63de8ac081f300cc1c6862d0c6e01445bd85d7096a11f45a08547048a297414f80f9143d151e03085c10bda3a9c5e0838d16f612d426e84d10b0616445d785210a0e26ba23ec651071a111e26e83090d010e36000805115b616dc31b838d088e151c5c98b7b13d6175c23e86c9155619722a3d01d13be125c794866307aa151c5cc4447871a2b6c000844717261b6c0008b550cfa0a0c59a466b96aa182c1388b12888f4074571838d888e2b6c1c6866a8d870174769466b80022b6432e866713dd19762408e9915d50e362238adb071a00043338b98871b111c56d865d15d619ac1c682871d8d19762238adb0cba19ac1448b668cbb01bc311444795b6111c33f8acc872f1b8c2f68f1b072d16fe6c58ade8a8f00cc328805107b60f446798b791626292418382e112a111f62dd8acc888f2b6c2db86370c0211f40198061090233ec09183d521be111c122447d8b7e0a1c4ee438d8b16164430b8d8900da3a041c68445089211f42a345bf95b618042fa85b70b9a18dc0288b030cba0a1c4dd8ee913e6307c2fa8051133e270c79e85bf0a0e1ddc4fb826f1d0627422dfc9e708fa16fa32ec3090c47186c75a460180022b622dbc0010b6e19cc5ca45b7a03a16dc5bd8bbb0bd219dc60c8b41163a09b44f5803300c2120467d90db048d16de4a585b68b7712040958cfa8b6f16dc60c85e91b46120431145b7959a09bc56443978dae1bda0e1c6e51eed047e2e8899f0dfe362c2dd8c5481f32c9c1c04001872e1b94371811f000217944cc400181f2070c25a84b700022eec1648a1e8003047c32e811f000203e40e184b70eea17e425a80511441000607c81c3096a12dc00084d100a21e545dd8a2314ba38042f68a570c0242a20e1c11f01f2000426880510d86070c1648795143e25ac3ba89fa83871b0c08f80f9000210b402886690386))) (q (q (ReplayFast.packedGroup 6 0x1bd41ea8ba3011103e600080f91e2a122457140f980023b2c352801a81ef03dc0008ecb00360d8c78d90af00a229cc0ae89d901f207745b0901d0c0e182c244866b16d642d478a85050df9057607b80011d96006c1b190af0be62794020805109161bd41ea808919f6021478a81cd16aa01742828ec3154103e60008ecb00360d8c07c8b5508ea1a9478a40f980363c6c0008ecb06c629cc4ec80f703ba17bc02886e50dc6013407c8b6b0f6a1bf43c185050f823c6413a84c71616272c6f78a1b16cd03e600d80011d960d8c857861504ea2c2a07bc0011d96006c35280b500023b2c00d836316ba3c54245848913ce0a245d7401b800202d400d85ef1e7a160c2c885251e2a139c78c401b8cfe000400d848909163ad200dc00113ca006c1ed83c90bde3ae433f82d0816b000476583c907ae1b7405a84871db902d607b808b016a2e9a07bc6dd00023b2c1e483d7091a38ec86540b581161b3c5d5861b0dba000476585ef07920f5c34783730a323c646f390c71d69022e0008ecb13ca01041e483d709ba022c0ae80b5091e389428c8dad15520dcc0fa80870112016c0648132816b03e405a8001215e072416d861503de03dc0c542db8392057407c861b071a00020f7cb1f04e62d8a0e4c15d011600042f785830b22372417d41c3876a36ca0aec0f90c36137400089e50bde1b943718f151e32431c0ae8def1675057626e80011e32431c78a80f90c36279459d80011e3217bc0458de7016a27940ae864b1761057600085ef0116152c857860d09ba3c6486380f9016a17cc4f2805102ba37240c5c18b165a09cc583418b84de0a14585415d82ba192c5e4415d8b9e187432587bb172a2c7c6738de300ae38e207cc08b000203e42488ae281f3022c0008ecb13ca36b478a815d07b60f240c5817b01f1062e1e483d70d4a0dca0aec0011e2a36b404585ef13ca0f6c1e485911b923cf473e81f501f32834044408b816a000407c818b0116057480e90e101ee2eea0aec001215e2e545c980f70c162cd41368b128117062c00080f9016a022c5ca80f7050e2cd2045c15d09ba00040e18aa9218e11dc0458f1883870004765818b0bde306430d81c28317000407c80b50bde27b44ef80f70391057607c80010bde05740c589df0393407460c90c113d5062e0ae80f90002062c8708b3505062d520c5c62302bb03e405a80010bde03dc5ca8b63203a30648668bba81f302d400090af01f203dc4f6815d16c6272c1388bbb0c162c7a0aec00109ba431c78c8aa90ada022a07cc42d09ba000485785ef0dca1b8c07c860b1bde0574251800113ca13746b88dac82bb000485780f90c161b7475a40f9816a0004857805101f2062c0ae81c916862d0458382c90c0a282c5a38a091c0637cc787877f14e21e1c0ee84e5167a12c40f741c980a2000485780f9031610b405a84dd13ca0b6c3028bbb0c9607246d642db82ba013405a8001215e17cc028826d163a2c7c59182c90506281c21a8b0b14121dfc787878714da13940ee84b1163207be2468dac83170f6c1e889d513a227ac30282ff13de0b74310895082bb02d408b811316860b2450540f98c36000476581c3218102d6000863702ba17bc07c818b016a27544f584dd0dca1b8c13789d11bde1a0205ac18b0002279431b83db0792057416890af09a2148430880b517262cd41378b12816b000485785210c1a18444f2863707b60f240ae82d109a2062c765804100a2160c2c8847d03de032405a8dad1e32123c03b8f3483df0b6c75f81ee85b70f441ed82fd0b160f5c2c882330a9a0e844d0848f0a720c4c1c18a7b021e0b6c40e884b033a2a621c1ca3914620e0c530431392920c4c41a453987a20f5c1d08b3d160e2d345178a9c8a4318dc0ae818b1f8d11f60008ecb00820f5c2c8847c89a300044f2847b19f603246d6447d80b604740498df7010636c45c4839f95ee05120c5c00113ca18dc1ed83c902ba0b4407c90af0be63b2c028901d0c0a182c0c5849113c23c54064808902f61d120c5c9df13aa27bc4e8862d05ba39246f9415d81f2137400085ef00a21b943718aa91be2431c0c58491137612e40ae418b800213748638f191be22aa476583db0b2a160c2c8818b073e15b4251812100ee026c79a439f8316000476584dd218e3c64554804107920f5c2b6808b094640e473081ee871b36cc765418b800213748638f1915523b2c2f786e50b2a0f742c585830d1611dc1c640f98c6e137400090af1d9617bc372859507ba162c2c1806f01f2062c55490c70c423c64251808b0d1636ca0c5c4dd000242bc0c58001215e187c00089e507b60f24168806f09ba42bc765805109461a046d686110c1a03240e1858b0b22150c03784dd09462ebc5a08b93178a045c2988840872f3cf473e438d9b66022e00085ef0082160c2c8808a85f73cf429241c380de0f6c1ee83d11d6a0a1c5fa40f9800242bc0e1861101f2123436e81ef95a22b241398ae28387000407c8477091a01bc26e81c3218e07267e78f188387000407c84dd091a18dc340418ba03a183c34040f9800218dc26e8aa9215e03e40c5860b0d01062e564826d159903e600090af0c2218140c58ae280030e3426e800100de180480e80f90c2e01b46d184490ace129207cc0010c02407407c90d1031709d456440f981f2180480e800100de) (ReplayFast.packedGroup 6 0xee40fd45f38e5e35345ce4223828e088a2e4cd491a7d165e3978d4d1a823594375438b87162a7a163c2bb058e0f7a28dc07f00f2005a28bc6b703623c32208c5f90ba2114430e4027804e1042049c2ab016100de04980371aa913166a884c38782087a25fc5c7076a0cb42e485c1073112be18c8acf1f0d110e033844286fb1a2428d86a886573364621810d17e104f609e837d06561c9c0cf44719a82240c10a4397834606b441442ed8c220bb41c3825a86c711142e384ae82730c841804045808a163c6d68f151d9604e41cb8d5902f60d8c73e43978bde11c43048cc702722f8c2618dad098a309c25f8cc5022611bc4018397026e04bc7288c98898707740f08c5d1e7a32ba238c1391b5a12fc2628597008217bc2388f3d0d8e165c0008f1d1d4111c678a8dad0b1e3b2c3528e7c827336b425484ab097e130c262858f1e2a14147658339008217bc2388517010e005c68981cd0272260c40b8e7d1e561a7c6138ccb01ee332462e85cb004617cc7568ac08a2f017c4df8061193209cc66444718b2e00043188ed9072e3262022cdad095612fc26284b11e2a279414f8ecb0a3211c474b89831b620114030805b198a309c62e8c6d187a008c09d808f021202c4378871288e33c5428c85171b5a12a425584bf098613142cb858f096214144f2829f1d960ce402085ef000218143638e151e3a42f457a89830b9636c42f9860f008a019c0978be508e22fa45f58bef17e22fb42e686850e8511c6238827519c6338466f8c4118c630b463885d51ca6023c011813b0de21f0a238cc9f193611c441e46c7800233146138be319920a1c144811304ea11c46528caf19323bec032812f1079181678a85171b5a12a4261858f0a0a3b2c19c85ef0c121b1c6658ccf19a22bd42ea86850b9617cc3028ccd0e8718b43ad4397849636b425f84c50b1e010478a8ecb0bde270c3a183970c122f8c1388caf1e1e371c73e46099b5a12a476585ef0c12172c79884408e87166c4e3804500ba26fc030805b04d633146138c6d199230f4652810906fe023c33287431999271e41180869387092c255858f0c3609cc1cb89bf010e005c4c1881703d63cac65743979d42371c1cb49bf80c232bc4ddcdc9072d048e0918b78933301847524799876a1e624a7c03d1d9d252e03482290726367a1c7c94f071e252c13f8ad092d71dac4acc3a52011255e18e8084929f2b8c37286e30c4a296a2f3c8c912e6408c4d2438f8bce253c1c749518cce0c0a1c7cacd0cfe179c1c78001159209a4562465f824237122f3c6db15c516560928e34884f1c243b1438f8db625444d0838f1b4642ec32f438f8bce255c6d18959071e140c01a8c450642109a1c7c38f174e27ac22c8b92884f16542c184d7025e109c02f85c104b925662ca858b07a2160c50082eb00ca135c12e82590b820e2c2138213001a04024abcda312ad179e2f38c190cea255e5a08b3908ae2cd24a8c6db15c6253e13d894b80022b124a4c3ed042a1cbc5e88bac8d930ebc36442f987ea0a4c19682f916ae083400c9001002e3c1c80d487387a60f141b74841811e2872414c0b720e91fe605f87f8830b2a4400b80b303091fbe2f48a78899b133415447e9927e156c43647df992a1f7c5f4826d193d1f7e143826f17b51f661d687d3862e10123e3c3b31dcd1efe18d84048f6b0c6420147af87ee06a41d98f028f2b0a4c3bb479381e23e723c6cda509c23a4a3c5c2230f4d1e1e149831d06051e061d784008eef0fe479947758b561482170cca119d20b846214745818a0b2a37fc7e90dfe09dc13d82631a2d1bfe37f82651ec51cfe2eb8b028deb0f6c37a473189e60554288471b960a04ca387c00105951bfe68682691a4506f607881bc8a4303c429046fd896e12d461746f79976421c66b46f580020b3236bc2ab04291b264618d4b1f7906562ab819517f508be11784008d5b13b4040868b864204d205ac57d0a51022e05a808a8cd707042a4465d80023b32311c3f703523c0a310c6a50ae2293a303c237062e33d2300c4d90cee134a2ffc59f018e08822fbc59f1ef117b62298be88b7f359c7b545bd810208022dccd850b6916de3d38d4d1ed5152e13d82631a35151e1fc8f988a7f15f46a1453b9b061baa1f8c5a707e230ca29ccb5b0f4d14d660f81ee8a671aec2a1452187f23542287cd471f5d143618f8ede88fb0fb423e44d18e621e4c287447d8762100223bc4b9197d11d63978d4d1bb608521ebc4b7096a0f5a21ac68f028e2d4a209c09d07af2e9437643d58b1e3d921d0c50d08250e263f78463183d0e1e1c48386824f049c764438d8f7a1f143ec863f0b7a1a621c1c3211b710e0602f853e862714344cf83491b1d0bee0f58e6a85bb30545fc827b180d0b6e6448ca704f22f9a0f7c5d7070103de07b8cdb19a6115c66341c9839231b429a8cd0839314cc2988c728317062c62d850718c9062e28585091981057666d8ca7050a32ca05ac27b016903e66d680c913c903de07b8cd508b6331207bc46d08aa332205ac08b04fe347a045cd2d04ee349a028c62d0f5d006e02080011fa23c72000c08b15b601440008ecb0036131c3528f1880a302d407c80f700023b2c00d836313ca0a7c2f780510dca1b8c3528f190962272c14482730b9a27446f785b713dd02d60008ecb016a27942c185910916)) (q (ReplayFast.packedGroup 6 0xc6728aed00962fc416f805f00361974668861100a633a407c844b1d0e2bfc3bf8c310f9e0b244f48ce681f336b467980f905df13ac09942df80063394049c26f1941012e001828719c9000e1778cad000633443188bf11e162a1a001c2ef195a012c6218c670006336478984891862008c04989e11b5a2fc413c8c9281273c4c618808f020e12c42638ce701261c4c3e6866313d233a2001c66105de32b40258c43021e319c67482df089612442468c8d17e2337400181dd1ddd0b7e02582ef09ba32b4621810f05be116401a89e10bc631140998c4500be182c7258087076e0e5c0fd4459988632b408784dd17e204d422c883c85bf310c6568ce905be328418082631056324c09a8133092203e2177c6d905dd0e0e7778ce885df012c6218c6719ba0bbc5f88631006a12443328cd119d2014c2fe80511e2604ac61880850046023c02e8c73039204ec7514051988618c466884910cca33a466c84551c9a1dfc3e7805118620424420883d05c2017c1c1405199d2358c2818ce705c20142177ccdd0096319c00e81dd05de19f4621806f19b20cac2378a7508f3011c039870b1bc637cc7778ca11c6e33a2177cc6719ba077400e804b1886011c03782ef18e601ac0348cd11942117423c832b1dda37ca23ccf130cc630c47798ce885df319c66e81dd003a012c037819103f233740228c9300c609b61338ca080c7310c023806f00da19f466881c9065611747344045801601bc66e8c4315ae30c408280450a920724405867d025d011656b8b0d085a11e477b867d1e2a01146da404b98ce0bbc031805b00ce01946398bf119a232840e7801d14ee324c1368cad0db23374536845d00961dec64042ef85de282636c8cdc8fbb111c65b42ef95de2bb45408c930fba33445228ca10082319c5418bf1003a077422e8a89195a2c3456b8ed72032339c618829f057a0adc025870d0e161c546f18c81039219f466c8113141212e467480b105de0234080822920c1012e56b8c31009601cc0898a7895132a046498a8317e22bb45228a8784da3282541caed148a3284020849114e6021c2f28cad077209ae1358cb6950329dc6508e51195a2a0466c848904f22fc401a8122950329dc6508a811ca232b454182791d662fc2541ce51150632b2542c7e519d12a067288cad15022a0e2488a7a950339445408cdd195a08d413c8bf10c6204744f08cd11862283c22a82a712512a0665685e314f709e45f846718ce2339a53cc67d19b129c65388cb694ef098c6568a7304ce2fc253ac7dd19a129ce02d81211bd929c636f8cdc94931b4c6754a1b8cde339a329c28917e118b66478ce90bea32dc13f8c9314d2339c316848f090612546618cd119b20d961b284108c5b09fc6498a6919ce112c6478ce90a12122c6f889e514363364618829f0f7a12e43e28a488a13337430d844b198618b4668849b0bf204ac0e98ca1191e33a42848cb704fe324c5348ce714361ef43dd8d8b1bc61db46808c670d8631ca284cc8f19d217e4284803118ce1db43b78de31a0239346398c4305d60e2a284ce611d7e07340f88c731d86142463341d38bf209a41398c93196e00cc5348dc91d7e339c6758c730a0e3404761877d03a6362c63381ef06c230c415f8ebc8c5b112c2408cd90c5a32842fd826904e6324c65b8a691b92339c2058cea8c5b01842e88c8f1b7a33a416b85f50712187461887bd0f761e7c6c587cd0eda194c633862d03e2339c65b82c904fe324a536c06300ce0722532c31f1add130e116822b0afa130a530c00f0016071a52dc0331d2900661058f6900311b2e3658d7894af3b2c26a408b8116321a304c3f507860ccc19a8f690c1129560a3909d0fe929463b087631a921cbc69f81d31a8128ae1da8a2a93cf166c4f342c780020b1a527c0011e39253e000894e949b082471143a180560e82524c5cd1ca529160008f109487000477e4a4180023b3a507c323141d27761db89dc8d8700c43614013801e004a51ec4991d35115e22b90a880530d2c0144a3980023b622f2c5e520291bd61e486f4946319145414a2f89023a621ccc3f507311036015840c870b0e941c24a2b87ea3f52514c1771a69289e1f18bfe94470f2c6544a2180023c0250fc001155928761da8d869433000477d48238ae2208a50ac0011529284e19a868c94230fb43da475585261d52310cd6b13ca1882117c22f0b61283e0648cfc94170e8c53a474587ca1d12503cd6d194128061f685a72142100c0848b0893ff0edc80949fd8aa22fea4fdc3a908011b2e39787a70d3d19de2aa89b88447100c1118b9685a70b4c33b82ca8d7f1b2c35f837484471a3c3b1822306e927de194902493e733b44e249f18b4e100484887610ed202746a4875f044e16cc06f89ef89ba04c24f6c55b0b6127ae2d38b5e93cf139c54d47b98f7233c24f1cc7d17b2327c1338c8a93bf3dac6af87808fc731dc3f18d0293bb06c473249d9860629e417e49d595f20c0a4e8c011001603524e5cfc90449271e3108dad1ad5270e19683b306e526fe054909092070fac186904c8fdf0fb418a8b1716bd1fb627185b48f0f1384850475b87f203c4115474387da1c9e31e86888d8f0c343f646a989c216d2009c015002641ea34fc55713711a267ae84028d0b029c5da82148c130a4c3c3831d05fa35bc3f782ca8c0b) (ReplayFast.packedGroup 6 0x38f401f8afc80a700742968a3d092e3aec66e852b0391012e36a8cea803b1b6c3058cb7003a2fc40258c4300a63364195801f0006330c2328047004236f457e8cd118e607547344053803a2fc465b828300a319f4656404b803a2fc465b801f16d901163668cea807f32dc00fcaed15de09f41418c93195a00f476b901905d20d5c6b0401d80be00c46dc82d7003a14ac09f86c30896121400b810301d633440468c4300a6396c219401d80be36e416b860b1c960fd45768a39192600c465b8c731dce0e6c1998017011a00742258497090a33646688055003e310c728802d84ee32b200fc003198610cc3be877f1b161c7401684e101cd0076018805f0c16392c19980171b722bb451c8c93147a33740018cc3188a03ac30482df085a113c2a48971046e24b2001caed000600fc00f8bf1008a334400e8ce51c7612444f08cdd0a3e33ac0258ca10c1628e42ef838100be09747258c9319b232dc043852b0f8e145c1a38455039225c2025c003003a339471d8cdd003e2fc4248804519a2092c02b86030a5631cc0e4804b195a29cc332805105c2238c0f88439196e1e141bf82508097000c00e8ce504c6324c787826a803b00740228cd10096324c04987830f82174c22585f90c39024e0258c93003e2fc400e848b19b2123c66e844b008a33442fc80031a02115c6398c430d86048413d8cac8097000c0258f1b19d5012e00e844b008a33442fc801f17e2123c66e804b18e634043c187c11a75012e2f7801f17e20074225804519a217e4001803f15da2bbc09f805d03ce36c4046804b1942020c12282471c22040c6fa835707be0e4c4a58a9f18860b5c53e404b800609cc0258cb6808b007c5f8863108f60074672401f8006024c672801f19263c3c65b8aed007e01146398a4300c50116001809319ca38ec66e801f19263c3c65b81e100de2bb40c881ff04e232844a78065008a025e1418cac80c709c4650401f8126339400f8cd11e1609b200fc01f0006024c6728e3b19ba01bc22e827904ce09f46568ca1196e394471e8c430cfa31cc19581d700c611e2049c0930006048c00e8359090e337413a8ca1012e33442fc844b0bde0af479e8f1900d232dc282843718e50d6609182751942025c00e861b00de000c25182810a323c646494123803a000c20b828119263cf409142bd857a0a1c65642bd800600fc5768289050232dc50c8c92812f2bb452780938502324a00ec003003a32dc0258c93050209a45f883811941012e2f78f3c803b000c01f828904fe09cc5f88c931942296c2f78f1502f6091a001c00319ca012c6568093003a32dc04b828904fe09cc5f88c93194200d47128a5b0bde3c54122824700be0af44ab8f43153d025e00e8cb70126000c672848f0ca501062fc835919a10076049804b195a000c6728c6715da2bbc04b8ca108622fc422c801d192601042f78ef9149e286452e824519a201940348c31056e117c6218c7305da04140e7838288b3025c650809308622fc4001828119c910c601a848f03ea3a5204bc00319ca35b4020804b195a17bc12280930006339413a8bf1091e0c8c71a409380063394576809317e2025c66884311926293c13a8ca08863000c6728093071b0a045f843598bf617d46508ce900da1f9a04bc09317e2000c672809702470a2465b4097800633942fc8c6719ba024c5f88473009632b45768281192601046e38ceb0a163b1413a8c73194201a450c409399ba024c649812319a2000c67285f9012e174c13f8cb71c5a000c67285f9006a012c6568d0118e63b6c75f848b024208a666c84571885048e0498c930006339423d826901f3368c6504097806a012c656800319ca112c22d846d19a23364030909a812733740258cad00063394049845b08da33442dd8cd8812733740258cad012633442dd847b01f1024e0258cad14d2339c2f78a5d1862024c01a82470672091414f800319ca173463385f9012e33640918cb71b9233ac285838d1a75048e2fc85cd0c3a1ef43dd87c51bc6394c22b8ce918861f941398ca081f3012c6568a69006a17bc1238a5d1e2a36b42cd84d70d4a423a04bc00319ca17e42f7804b195a2974618803518ce122c0958123010a310c02e8d1918e5024e25884b91b5a122c66c404b8006339422c8c93009611bc66885f9012614b407c8cdd08b6025c21840f9812603e4621804b00b6116464985ef0082123c6f38565010d024e0018ce508b2324c020804b01f2310c02d8093091e071614287dc812711bc0258459192617bc02080f91886000c244848b19b2071478c8ce519a2337422d85f9012631cc50280978f061f0469d8ceb1b921232049c247048a339402d8aed15de024c75f83e106121b8434e83591676192c51a8ddd01f608a404b4093812612361428cb68127020404941c5800633940258489091633642378cd119ba116c2fc80f91886116464985ef008212346e48ceb0b9e18743dd8de3140a31cc75f81eb0127071404944898006012c22c8c930bde010478a8dad091226ec246cdb3048d122622c8c931e2a14142378cd10006339466e845b01f2310c025805b0bde01042898ceb0b9e1b8476d8247010e31cc19c81cd1d6111be025800319ca266430b80928097012c5f84459800609ec67240f98006339407c827b19250b7e6d18cd081f317bc02080df0612))))) (q (q (q (ReplayFast.packedGroup 6 0x7d43cf849518620e2466c401f803a00840018cc3000e33942e88aed003e1f9c67485f5143200e429a8c308043001c6728cb70c5a194a00fc00719ca000c6618aed15de0044005806500be01b46218bf119a20a2465b8ef900420afc15b8c3105da007c0f740219df2090412283530b82170c172825b053a0e1a00ec0031986001c67285d115da2bbc00e8bf100420a1c1448275050232b465b8ca11926009c0168cd9007e339c30e87bd1b1606640f784b1186200e415f812901ae286201fc5e905822c34121800d00160d741a98e8b05ca171c14e838704b100b601f8cd1000e33941438cad004e000c66180210ba20e242088c310f7a00b46c587b319cd00fe0038ce5051232dc1438cad004e0a0464982751942000c66185d115da2bbc51282c5071230c2016c00719ca0a041648c92804f001c0208ce4803b009c668801d1942001c6728003198600fc649827b04fe32b465b85031862011466e81f51d3e238c0164045803a32840038ce5007e324c13f8cb70702319c13d8cad191e33a40138cd10bf2000c661876d0ede378c6808e4d18e6197c621403f804e334400e8ca100be001c6728003006600fc6568285038a32dc66e8dc91db60e040e48527031615244d1403f99e600cc0018cc30a061e840958c31005b310c3c78cd8805709ec0e280331925009e07c801d800e33940018cc30bf60074649803304e609bc65b8cad1b9229a46758ce7004e334403085bb010e33640fa802988163372013c00319860074649800719ca09bc6568a6919ce009c61881ef0ede378c0198273196e3b6c63985fb1a02337471a8e9f025608a2013c01d1926001c6728273196e09bc65680031986009c2ca812519a2074c66e4027800e339467d812504de32b200ec00704d23392003c0071942007464986db04ca32da00ec02719ba1b7c00e401f833633a200ec01d17e2009c66e8eeb18e600a4633813b0006330c015801f196e07441898a48805300745f8802719ba3bac6398499003e001c6508f0f03e632dc1ce837f07622202013c01d17e238c46688f29003e001c65080031986153c0168c671e1e3c6c0148ceb0a5a15242ec85071902017409f86c30efa3da46c58026805b1b3400f8003198600b465b8ceb0bb235fc296803e805b00745f88e3119a2007c0038ca10006330c6e4802c804f009c618403f803a2fc40038ca11c62334400f8003198600a463386cd005b33ac60d899e805332dc0038ca1003a2fc47188cd10c063ca42f283e1003e000c6618aef1e3633ac283843718e6164c4fc8eb714c5007e00e8bf10006330c22586d919ba113c73d8cd0803b014c03180078052014400e8c93000e29ea00ec01d000e2fc4576801f195a04440858c31188600e40328a40803f00740038bf11ca22b5c621810518610076014867d003e001c5f8800319860074633802b195a00b46218047007e1de43888073050611a4538403f995a00a450d800717e20074633800319862bb42eb8f2119ba1b4c67583a1133e09e425d8453192630c4668803900da2902016c029003e001c5f8800319860074633802b1dfe3344229804d00e61c346c5899f008900a60038bf119b200b40148cb7012e007463380031986001c5f88cd908ca00b40148cb704fa324c00f802b1ca22b5c6218c31008e023c25b80730e1a1c5420680ae805b33645f88117065639446564029800e2fc471e8c730092000c6618465003e0074633802b00e61c346c5899f0095007e0038bf1003a319c0ed81cf196e38f463940078006330c00e8c6700562bb451c8c93003e30c40038c43011e00a466c84b7021200b46568c8f19d200fc05882ad0ce100fe25b85dd0e321f2c8518670805b310c6188cd90006330c25b8309054e2454099871704ee1dcc65b80251c36118466e40298006330c015866f19ce12ec156867d195a2454014871919a21f2c5178e7319d100a61568003198612ec0158683122a113c38c8cdd0e821b4c0148cea800f007c618800319862bb451c8c930bba017c00e8c671ca21f946568ce9000e336477f866f19a2339c25d873f1ce6113c3e58cdd1b561b4c1d08cea800f0a9c0018cc3022a001c02b401f8006330c5768a391926177402f8db90c16392c1fa837b003a319c017802d003e39443f282f1023a1f547198c45010633442258499034633746398055007d00b624b8fd2803f310c017805f19b2007c01680579cce3342016cc73009e000c6618aed1472324c2ee860b1c960dec02f801d18ce10b4226803f19ba1264223802d010d00fe0e48724805b2bb451c8c93003a319c65b81fb007e292200fc02f0006330c5768a39192617743058e4b00be00746338e3d196e3c94668844d005a07b466e801f140500b63cf802c807f000c661844d133e007e3b782771bc632b47268c8f19d10076305800315da2bbc00e852d007e007c5f88a3d00be392c0188ebb19ba36e41fa81c9027e079c36189f90722005c63c8d510532161c2be858907be026c10b81851cee376200fc03f19b2000c6618aed00de0084232801f18e6012402b8c931e1e253c78d8cb700ca33ac0ea832b0bb201cc3868d8b081e12d425b8ce7059230c202bc27d00a71b6c65b401f9c7a32dc305801f15f900fe00e860b00a62fc402b849308fe00fc66e40579412014c5f8801d0a5a1f44305803f8392) (q (ReplayFast.packedGroup 6 0xc6c6e6439b8b6e16ca1c9c69711f10e464ff881911da241484a838d8d2e2e5a1c5c37d07ca08747cc83e712fa0eb418d85bf13650e261d28697012d0e1e27c859b10450e0e00b856b02be1b141bf4351864e0d420d2c1a5002d0d461f2814702ca0d4400b823501720b2a1c0c43d09390df677a837c86ff15a400b851b1ef50df60b988171eea02e400b81af06df15ac302403787ca16742b18063006e350a08cc3a713ed03864f580e102310d9644f835d8ab626da0a0c14105f90cfe3a483eb051e0cfc38443598196005a137c4fd04dd0cae14c81b920f50c4e1da8ee6861f169c38389ea85ef403c7de401f87f20a4c1f282e9003e075c57c8b891e82354200fc1a102ca007a179c63717850bb60eb858702ca30d2174c3e520890b9626e84d685c316cc6c18dd085bf15bc07342c98e5e3142163c3e913290b163718db68587051400b42c1852a3f1215fc3ed07d62392020c0410ded0ace187828f05650af61fc82090c960f84149831f146e143456586f5019e28d45ab89d4857710542b680d685730c7c3aa42a7863e0a4c1f283f9041228dc5658e0f146a0c0c4ea80f501e60a9c5ab42ad968a0f8c19683b51ece06e40098b2115f23f92153c583144d0a763d387b1201e2732144c3ab1571049e18d90a0822b049c375410792922804083811520b109f619689c884f7190c0824141828201a40e342798d1e1b8213bc72d0fd609ce36b86ec84df05b470442178b3620a42108d06824315bc090417f8d4a3f32092c6b30d5e172a08ec3eb024900de10b817f04a200dc4e98067023909b62d58fa7046509ae7ae878084cf2fcc5fe832313c9099620a80d6819b02ec066801684c708741e08f98821f169c1f685b30806043c113425d87720dd212dc7f70ed61f620fac21d1f060f0c1e080bf016607d20e2c5f7018e167c8198165038909661d28096813305cc40b8f750ff206bc03a81f8809b01347cd817102ca07aa04ac5ab068213e42ce82070132353c6a1852304361a841e083c9083a0df410980951f4d02662d584f902da05fc12880991f4e005c21e811c84a316ac27c859d040e08b46a884c51f4e0f4473f424b87ca3d12026c1ab1f323e6c02683cb078203b46a190530ff1091e0d5856b02e61812121cdd1061a40ea120c501036a05ac6254229834606b43fc41f587b207ac5c4822a83df07ac26141c5843e0f040f5822b098a069c0e28b8883d703b475741e19f3a074c757416382ea08748198f83078602ec1ec8b89002e0f042b881630455075e1fc8af9045507560e983f70b3a08ac6a881b30b121fe402381ce83a703b47cb41cf9b3239620e2c589008d0666076819883370ed4781419981d236642fb418b82f2005c2108522830b0e8c754413f9c32151435983788257054c26889c482530cb470340e7882a039c3478a53212e18dc2098dd6824f1a3c376863714a5049618a8c90824702040fc4121810207f208ec5ab1e91045e2a587b882232be4119410b951e06041f18fdd05720dba082c29307860ccc16682c314c903e66c2877081cf166c5a986eb028e1fd47368d0681af18ac27384a48163156c7b585110fea15dc3af89ec815f0f940628a64812f29fc37540478ff2356c04d40418082011a049c1650ff1023658d821480e727142ad85b880db0c546e64065824a0a6404d406387ca087a02bc05700c621540ad888880c705440aa88c680af22d443d815312dd01563468df90afe163c26b8f1880a70b1c122405182f615bc4f3858f1c11013610c821b078215f4109404b89d204da024c3e30f59011e37e8c24808b0eb44ed40418dee1bf423b403f9ba218f479b40398cf6278a016c669060d00ae2d387ee805316bc7b540278db61f7a012c59d1b32353a010cd891a41007611d8ae4800f013c04786f88007000c661800719ca0074225845108c611ac6688cd917e200846568da30b76281a010c00719ca000c661801d08d62fc42288cd100c2119c66e844b0055007e29f8212803b007c6738021003a2fc2010c0271942001c6728aed15de0a1c1448281195a32dc01f8c92803b007c6738027194200740038ce50006330c02f8021192609ec13f8cad196e1424241849503ea334466c879f186200943c7876f1886378c1758e87071601546394021803e339c0138ca100be00740108ce9000e33945768aef14d20b242f4803320e632b461882470cba196c15d82850c2e32dc6688a21070e2bfc54f82f71885009e0038ce504ea09a41378bf1192629a46564021800e33940138cad0042328413a826917e229a46494021804e32b40038ce515da2bbc010803f191e0e346494027800e33945768aef050e09bc13d828517e232846498cb70066196c179401f800e33940018cc3003e32b4143826f04f60a145f88ca1192632dc0138c310d061cfc5428c42804f3724675805f003a001c672800319862bb457782c505e633a42fa802719a21204241802919b1009e0038ce50bea00740018cc3004e336424a812719ba07340f585071d8631ca013c00719ca17d400183651985007e00e80031986001c67285d1003e328413a826904e62fc46498cb70a1200cc6e481f5090612543ce8ceb19a2336462184b508ae1e3c3be8c311b160afc63783a106c2319a00fc01d0006330c0038ce50ba2008400f802719260a045f8850900be) (ReplayFast.packedGroup 6 0x9d6315802100ae10f4130843308da327466d827517cd10ce1f080831d924104018845484e3008402b8fa10b5609c427c8e290a8609840448f0906f336cc83289e284e33e8407dcd31011236a45f38c9d04e209d465986db19b503760d585491f1a119c70c864b102e033c06e84e702be135c218842c81bb13fc325881701ba170421f8429085a03ec05e8bc281bb0ee41bc843301ba0f2c5c640cf87c208ec067817708a910ce32585cb088a28c40058667090910c605e80fa882319b430f846484f30c2433d8279172d0e9e353843080d713e42a1806b1c51015e01b8057074e234a02bc0570ac600841f080370b560624208829307f20c7c1c58d51166e3b5420e89d6831316ac10485630d4a13e47e68e7d0b363fec3cd838f0a2a10dc0c4441191a61044545896088270fa4478405780ae0e9c02b8021006e10cc1fc829307c208245658a37146a0c7c15e8303166e18dc1c5823b08260e8221ac3eb12c110ce02b8021025242545c287630ed21cbc6a6875f1a8226cc219812909c61d8c39789c512c226444d088990bb6159c1dc83a9049a16b46d48d14886738fc2da44118ec61cbc3b889ac87930fa44c842ff89c2232a169c4e3118900864268021006e25f416982ff074f041c480434b9f9a10d47f042ff9142043c7b586eb119e1a3c7e6837c85a725f401080570ace063427c8fa913220fa412c83a50d1e26fc7e689ac84170fa4810418da04626ca02bc03711a500f627c85631f510086426844d006e008448085a70b6625f41c288d280430e3c10485ab004213e401e84dd0822166c325843700ae16640c4c4ab1f4e04762b1811b206900f601084f90b56082401b85631f5200f409f8e1901ba1aac1fc818d023900f627c85631f5216ac104803d07f20c7c6a883c90a8606240c6c59b086e046a0c4c4ef0d8a062201ec0370ac613e42d58209071e0d2c2cd864b086e16642558ab507820f3408d90351f4e108406780570a4600f4169411b8ac61acc21940578842033c26a4021806e008427185e68043015c01b80211f4215ac277864b0b56046c14983f9063e0e2c6a880cf079202241678f150bce114430f866315b9046e2a785b50f621dac7d0856b074d008601b805709de00842f381ab0c9616ac1c7867f031a140424180cf022227fc08d418d835616ac70c85450d661b143c48445200607f208dc09d0982033c265820b031a0bfc2ac85b50f561ec438f876b091207f4037831b02350bfe84a899312fe235c1d290908043015c27780371f42192c2d5867f0cce11ac14983f90716084c17f80cf0042120e61c82ce88d7179c23587b10ed60e9a235c4870b690d262d5822d1aa206d40dd83c1079a354c216405780ae15ac7d086dd0313114c6584057806e015c7cd8547027e140401b85e703563ee40c681890ab216d43d8876b09122e020c4c4830c960d2202bc18908d6317c2438056827f06ac2d5813e890b10a469e430f89c20c3a1c2c7a70f621dac17b411da12a121408e8385075a26fa1c2c95b070a262a08ec977023a251a242c8b3117223041c2c24d07090d2e27c85631f520d2c84a880d102a4084418434b89f2158c7d49095090a104422984010ec61da4397875f0b6a1574449877110bd0d262f384e312fe258c46b831507d62dd45cb834906964244643809d1e95117e22f884e89130e8c3df44878ab2157444e446b8312318466984e300ad117e40a90231061114622f846b08a217b2235ccc908d62f8a22fccb9197a117c5f0420b84163ed2242c953133604744644483935e235c08e8962885b10b405e801689030f9400b835902e2088223fc2d1059e00f46fa44798b4e415a23bc5171b462772239c83d0ab22122094c3b5025111be375868f0c561b82236c80d0ab6213a234c3e5040e0f7c5c882930cb100de01b884c88cf15fc77244658c6a172a231c23d15f62caa230c64d0c8a172a216c42d002d11762558d9888b71b3c36e837288b32cbc22bc0011d1d115659783d320fa21ca229c155089f22141d2887e889b138c4d044479ed622721d3d095074e1e045458946874f0e9c43f411187f204420aac3ab075e25a208cc11912f902c60aa80b0887315642da44378c6628c2219c4f90d360494218c41f1ff510b66fa8e888823138c2708996881f164485b838e881b160404d43c99b463c8c6bb439d863625521cdc1b10f8d0df62d383ed135a13841ce410f8fd61fd43fb8d490ebe1dac08741a5835e06921acc0b906b100de01b8d4506fa0e6c1a0889907da169c4d6897d09c21f843c0439b806e0df41cd85a71a8a081c44c840d0f4a35244f58dd512c228744c8439b9a8a0fb42d383c9073510364f685b309c226ba1e4c9b313be25f21cdc89310fe2274270839a86fb00dc1be8d4507920f4627089ac87930f9410e85a70b661e9c6a6897d1ed626ca1a8c4e1111900de1a88901006e3e846a283c907a23bd44bf897710fe25a42ad878c87a335141c5889907a2102e2ad89b287a3258454587690ebe1aa44d643c9806e3e841f283c90716032c10c803d07410f261d38119932204644d943a790f22274442831520790e86149831f05950e4602d822c871716ac1fc8d51042606d457c435187ca08741be838b07220a4c2b582e9120a23b47b58697063e1fc412c875311e21adc1fa83b720922d3c1a887a2873b))) (q (q (ReplayFast.packedGroup 6 0xf601e827911a6240c49d403d800a258444c88d307d64084039803d0b6a153c2ae897d134204a44c883ab1b4a1d8c3b3872f0e8e35046d4832309da18ac0ee8311030e0a2a01ed0210f4e1ec46a6876b0dda10042018da50c6e0e8c1848d2512f200f44b3427b87c2062213cc9090a1e22ba13ac3a304e30c240c442698622291a12ac3eb061a100a128c5ab04a208ec07680e913a6073c1e080bf1f4e084a128c20d1f42113c121888310fa2254433869706520f940628f6f069d08f62d5820709f216742b18095071e166411d80e901da0d8c2998024847716742d58251017e1312106c5ab0482083405f80b303d63e9c116420d8b5609040be81ef1f4e07ac106417d87c605f410c4223908a18f4412420d9aa20f3420684c4838324ec53389ac837f1b1436e854882bf0a4c0af41899a9a062207dc0fb1019045e08b87de831f27fc73a41899e9a0b22086cc4f021a301a0c3cc031a1e09a4693415f84a6057c26683de82bf0cd412a827a822f41046f040fd8afa38ba07bcbfd1b7a128a072c2d10d020a5c85840dd80ba01847a440d5935e25dc0588892819f045c67b8d1104d234a205ec73b1a921cbc6a687a5031d015e16885e90595010612981bf1cc900de00b8359013500863958cf8803727b46c289c4802b126c01a84a2800b001418f8021146e00dc02b8f31146a005432582bd146214346ba85cb013a187c6b884dd0b661e9c3978215102900560028021146e3cc451a831f07c200dc00a8a1d065a0ed4706820d20da0aa200ac057006e00542b1856b0ace006a00ac057008235d40108f31000a0c7c51b829307c200541dc80bd14d619cc33686431b661b847a3868f1f221bac3fa875f1a5e16ca05ec0210772001451b8f31146a0c7c149803707c214341668b37145227447eb83010cba290435986810dc21374042c68f0a7616ca00ac041000a008451b8f31146a0c7c1498057006e005453586730cda190c0428db3017a10ec2a484a31c3a186205ec6a509f20f844eb90650a4e0394597816f08ce27440e0408587c23d1c7c8801a802b28dc7988a35063e0a4c1f0850d059a2cdc4e88fd704760c0406a865d1b120054359866a808300dc0108005146e3cc451a831f0526015c1f085ab07f20e2c6a88d770476398c59b8b2f0ce619b4321803b0c2e127c0204011865a1adc1fa83b507363c0c1b98ff71bb1001600280570ac6159c36e86d90022384c7508f151b46010622888428037203440a884f1a5e01ca008c56b0ace0222002c0370042001400d805700820ee440b8f31019e03f42168011035e0e0c1b781ff071e11dc0a3806100be42541fd8f0d0d661b040428fb30dfe08f41ab8ac6810b0c2433f8b7501ee2042020c64b070e0ee440b8f3107c206ac7cc8f9b01ba0dbc1e590370d6605dc5c680170b9602f4518866908fd006e002802107c2010407e808509f2166c3528e7d074e03947e6879b02de0e3c044842d02be0cb435b83b5037e0dc42a4801b1cc9057e27c83fb1b52057c5ef8357030e1b0475041879e6201ac2c68db30c3e2b1a0afc6a50db61112042c0410042015c236880701f60ed435b8d750b621e9c6a6846f010905767b686e081f720d40c9881e81af0c445ba408580ae00dc1c880418042015c00281891f42192c79883e101f618ac27382b701ae128c20b843d0876172c14b8a310cd20b442188348800b00840c383b9102e073401b805707c20ce42968041089618ac4ff8da9212a021435d8a6b16960dfc14a827502be14140bd827106de423c09281ab0c6a03f4334809b02ba02742af87970e4200141d48838800b3164848800482bf3a842d0815f044509d633f82d11072205404e83a92121088e24d8f190dfe3d6418483a90446203a0afc20d08f617c409286e5095a14f2042c187004201044ff8da90c560ee47988817006e2ba40af86291b663a8403f851b085637d4042843b1f22199c30c4085841a0f8432185cb0dca12b431a8669166e30347cd8c3a808300840c383b900ae00dc4e3842309de11dc13a86bb0d8229ac5a58e8d1d421e2404280f713a2010441d42758042061c1dc8f31212a09e46d482751e1a395c0d783790c4a187c3308ac308210de67508de10476021213ac2751e12369c03081fe84eb30fc7504271847a106a0c3c271006e00841f083790d6e1aec36086c507f6061c7468ea1011210cc4e8843d00ba118c7a481250afa163414b84591a9d061e1bc86c50d821adc138802100ae0f8401b839104ea10dc2199005001601740c38c53100d0de61388021087e13e435283790c5636cc1da83fb1b521114219843d00ba1522222c9e30fbe0d8450f85850a490de635284f91e620f8404483791b5236f419683b50a860dc42be8f8886f30de4312861f0db619842e58bdf052e3e242c08410887f09c4010803700ae0f841c8862b087e0ed42228433087a017472f4445886e36f4750443f806e09c40108057072218ac1f082750a9210dc02e8432872334c46ba85b10f4e1cbc4038813138a2122138c2711f42008436086c51b523a8415bc5ab086606ec1c8427184e23e842d580211e6210fc27c806b0d4a150c21d82610c56190c6d98433004e278c33482b7047a0d842e5908f0c6910fe1388fa100420f8401b862b04ea15240dd8433086f128c25086730cfe3c64167803b1bf9) (ReplayFast.packedGroup 6 0x15f42c481b3008e289a051c057136a16942ab85b10f4e1ec46a6876b04d20fea018c03d012e015c4da85a50aae16c43d287a70f6235246a6876b118600c441887d9104d00c6051840b01e20c8401840a392c20fac12a87811231015e4da85a50aae16c43d287b11a921dac46180570146207c13482a71059028e1038063143a0252031c0c507ca3bd4031821903a6160c0b58df514c5025613488e680af26d42d285570b621e946a488c30f4e353404a8057103e04143764095936a16942ab85b10f621dac0518831012a1e02051c97d0f020fac82780b112c5025e01e8097136a138444d87a70e5e1dc44694097807a025c051814f11b223040e8c5a50aae0eac1f4822e829f053c34f87a70f621cbc3b58da506f1053e1638995085a2502051c03d012e26d42d285570b621ec43b580a31156052618b8a46814700f404b89b50b4a155c2d887a70e5e3ebc41385a50aae16c43d3872f042a028c6a0814f0292051c7d789c51af2104c10187a51a92230c1b38d4d06f611d437586ed0d1e18e431d84b309761d3c27a81d112160ec4190832d076a0dcc1ba83c513ca1ddc3338d2a83a316942ab85b10f4e353437587b10ed61d7c3d283eb1ba610040ed81d105b1025e1df82e3012e16942ab85b10f621dac1458da511810a2e2d887a707c20b141f4909510720c746b941dd8b4a155c154409785c60f8442588d9058e26541d5900921221d8c04e8d4d0dda025c31b8a6512c9025e1d590090ec61cbc6a081470ed21d7c3b387471a9a025c23a86ed0d1e16d431b81dd0646366c11a831105150b8e0aa83df0b4a155c2d887a70e5e08bc1f482e311810f7e16383de877f0efc4da85a50aae16c43d28d4911860aa43d38d4d065a112c40a88a311660c7452686ed0c6e1bd2225c5a50aae16c413e87a6888b0f84149870f14990aa615485b0877f26d446985a50aae16c43d3872f1af225f216cc6990fae1bcc37d86f1077e10bc12782d900b10f7e4c0902111b10b363d8876b07621efa0aeca1d063e0572160c2c1147d041631b8104858b0ec4117415f820a0b143248643146a3972082c31f05260fdc1f2820714ca0b3437a80b902be0f7c17e80f5020909f61f083b504f910fe1168593025900c61fb8d51045615f4018443781e23f0c3ad403183a607540d987f90f6e04b4018821a883701a420d8134886b2b2c51a443386ba26540c98906886316944da42778ec209dc20143dd943a05761ee815c836f0fa44c540418d6e0fd410383e3076a0cf41968f31062601046f585cb036e28ac7d88fdf002e0dc414c835886c70fb4144403d807a26b20e0c5a707da077c2d8822f06c62fea093c865100a3e4c42b403d807a00140e0884d007b049c2d58521007910b61d589da88571cbc1bc440d86321e1a093c1271131076627082e0824f049c480419b9a9a17aa093c19b000a169c09385b10b66138441283ed1ba218f43f581d91f55049e0cd80050f4e353420684e1024d095e12b8300866b3694477419b8336240202bc321040e0f9414980c5143a1d1402b8f3b04310b2607580ef002d066e0cd803d07da169c19a89ed13663e3c4be826b0c6e18f4057893a84f3370c29e415d876a05720efc1df14a23ef439681d983b217220cdc03d1202169c0cd83350b6216cc1a48279051222f20cdc5a70d6e066c2d885b304f2234a0efcd4114a2077c7de419b87ea1e943d387b11a921cbc3b583ed1a7e1e040c882c9033622e2211c8a10a1e237220dc6670271104e6bc8faf12310b8e6bc8968805f04cc09a802f01b509361f7824d05c510462ac8028856b18f47d780ad0e5a1ccc37787570e960ad2207c4df110d10366e888268817374447043fb9ba2242a1e8c8630aba23d21c8c899071315744d04383816223f21bfc649157908fe3538183047d0de64608faf12490d9e4708faf11450d8e0e8878a806f37d401b40538bd2014a1acc36708ad0d5e2c5840e82170f4c085434f8aa61cc21a4c3ed08250b5600289b480b7016c16a433d87ea12fa17cc3ed13950b461f489fa84470fe44ea415d87c20be2072c3eb07da239a04ac3eb105900f64d6803d09be26844d68095007a13840728005103a208411183ed0d1103962b38899012a00f426e89010c560cf40ae827911a63e3c1f685a712c225f411e83af04d624ec4e58637064603141f2819101ca1a0437a82d10a920f4c1e6843b08d10cf6205815d87da169c2d88193045e1e9c4c883a31a9a1adc0ae427988ea29447de873b03b234fa04ac095135909461e8884c82330fac4ad4095807a138404a8005105608f44124095807a159c13c820d1f42025408c825110e909e619e88d3086a11d43b18da504f204a44c8433d90ea21641f584750ec60c44201427991a640844be403d807a09e443c88e70b4e16cc19ac7b10ed611f215bc3a3031109e613c803d056e2402164cd4103a23ef215bc5a70b660aa63d8876b04d109e601e852d10c20fb42d385b30f4a352411287b10ed61e9c6a6905901c6081485086eb1f7a0b643ae8687067a04f211ec3eb04f1061e4ad8a67121501ce1708dd10c7a15e425e403d935a00f40c3896100e607044264073847a01ca13cc30d0e4d061e01e8005209e08347d0909500e6061c13c87690ebe3ce42da42798f0236944a1418790ee21bc1c4887080e73e84106811904a1)) (q (ReplayFast.packedGroup 6 0x13f40b7845b1cf9061e1368fa70a9a054e28081ea80ab0324275864b09aa283c1918d710c3e1b0436680550b95032e2b68114814b014405280cb01f735747ba80bf01660caa065c0cb1276234c48189ac819724ec02880a507d60c3412a87630e5e234c5ba8215028e02745cb86890d1e18dc12e84eb1fc5029602880a507c61eb40108867004208f444940a591a60294010886712062232052c93b113209543b4875f0d3e0fac1868b7502a6051c4da824d1365014605280fb128a20b402881870772032c16a909511660c6c2d28c911b9637345cb868912b6153c2aa855109ba1a3c31b895314a6258a0c3c3e1077208241fb832d0c462e345c886b080a320ac11689b50b4a061c48584db11663e5457085550aa218dc4a9805112c508b60948247212a242c34288b2814b0acc16a80a5105e0c542d283eb1b9e2e5c3448dcb09ba138c270868f0c6e153c2a8897f12ee294c4b940a5814a03ec15983b901960f8416a85a507d62054116884f213e15443d382711b9508b61f082d50b4a0fac2b886a51e8620e416883110ec6372c6e684750aaa1374423816181ce210a052c0fb05660ee406580a505a9032e0b98f751476032c05c857d171208b480381f6814b0c541f083b90b4a0a7c1f581cd1b9e372c2708551014a0b4c46640a595161d8c39783eb062a16946e58551172e1a242ea8dcf09c21da43b0820316ea272410a8327014a027c3ab82910c7e1f0c3e484a70e461d4427b8160856721344be80fb062a0fac16682b3048e0f8c4da821d0b4a37346e584e10aa226ba159c31507d62a2c3b1872f0e920acc4558c91126d0ace7c382b311990b3626d82cc85a7235c6e7817b0d4a292c16942cd91a61cd449d424d8d4a3f0207dc24d01f621e440683eb062a2a2c3b187691a9a1d7c43e8129136a169484f8dcf0b62137427184e10a9e22744458115112503ee07d882d01f609344a28129136a0b3434f40fb849a0ec441783eb025226d42d2869f0aae1e9c6e58d4d061a1bac34780fb10490ec654587690ebe1a7c1d5cfa1136909364c8896112fa22646d287690ebe1a7c16a893b1b4a1da43af869f136a1d8c39783ab00420fa412683b1102a27cc427859b0be50ec67c388d2864b15743f6424d909a36943b4875f0d3e26d47c782d50ec21d341d583e91f5618dc4d9855b0b6a137422683250c561a04328824c873f13ac064864b14ae283a06dc135025a13ac06d439789d6031c099437989da3fb2152c2771f560a94848437389da420a0c5c59b03150dc61cb8169105105261f68148858713ac82541f180f607c4161436798de0b1a1acc571076e07f211dc19904750ac637482b0801f003c00581ca867f01f403b8016866b030454b432b971215fc2be8213045a0f2c076839f03d50c2e84980db02f2311a182c0eb1f4505a619981691ea90b8e27583f703a608ac171813285570edc15542e3836620a216cc2451c250a861508756858f09247b884d8827f04fc7cd42c187a60cc44ec421b82f207e2108c3f70fb507be397833f0421053e18e8293029d00de06281eb03de069c01b417182e2086a114c3b7045207fa155c1b10ad607fa154c31720990a2e2b88f8302ea08a40fd414f8f26053a13ec5710b7909a603a80168433059c0bb8016841b064473741db8e7229620eac63d03aa374201fc03f068a14420eac3050fe5073e8148fbc815b02b4220416b87c628ec0b581958ff2087a0a4d00b075a0ff2031c20d00c504661f583a50652109c3634019863a0064005831d05260f3c00c8fd11ea102b6221860f1b460c02055c86d0a1e217a054c0ad015602a442840ad8ff602b43ff40d5827611c2010c195040e008401e89b10d3e1e943d387b11a9235343b588c30dd6369447d868f13160fdc06a83e3076a0cb407d8f671fee0dc449b835904aa0cac4ad40d5804236944c5819512ee03541d7878102aa101408c884702920c6449b4195807a008446689b10d3e1e9c3d8872f1a9a1dac10a8d791b4a25dc4c586ed04fa24dc1558a4682fb0a6400b415f86163df20aac1d303aa03a44e981cf1b320f0c05f87f91f8a3d520a4c31f0291018e1f280c50646018c0be821913ea05ac2be81eb087d05261fb83e504120a4c0af40fb87c208241fb83b5065a3d9c7fb837117222e341ac86b10581028e1f58780812f1b7436d8c08812b0554202900906322492010c021007a26d427082cd113500c607287808043025c01e8031004202544da85a50aae16c43d287a90f623524395876b1186028c19a80fb1b4a20e207dc3f90aae03c41158d51032215f451d814703b5028e2d285570b621ec43b5909501460eac0a440a3924a09544a6409582aa26d42d28557079208ba010c0a3012a00844da8557054e03ea010c0c500420c742d285571dbe16c431b8538829f0fe421b4095829e02544da81dd105902561f280c5004216942ab81950b621ea43d8872b0ed6025477a8219028e05ac0f7819103b70ec40f14021818a2a3c1f28995136e10cc1d5855b1dea08646d2814702d61d9401081ee8147053c0aa80a2829f0f9c1f49095069220e4149831d086d028e05181498b4a155c11740a3909626048278057816226da018c097007a015c01880a3136a16942ab85b10f4a1e9c3d88d491a9a1dac461814f0292209a0a7c40b020b03c429081d30eb6) (ReplayFast.packedGroup 6 0x19fc33a8ff11d42384c17589e500b703f46a84015936a016c00a81179c26279424f8575006a302a02dc9b509ce045c01ac55703c900560448083002a1b3c1fd400b8672035c15e83f90016187c36d86610cf61b342058adc80170ce406b82bd00b600d44da83f9001619fc33a823105062a9c06984d5174227946a882eb13c5002e19c80d707f21f7c005811f0dba3cbc2e0824504960b6a08fc7df0282384c7708ad280171f7c6c483f90412002c530825f0456084c2e0861505e2162c00181c9023e1b7450a82da850708ac1098e0b174108c65308213174200ec07e403587f202248028fb72086139c10981d70afa162401a411789ce15d4193405b8672035c1fc82090b560e2c6a881170cfe19ec33a82eb05ce016c7508a1513c5016e02d8fee822f0ce406b85ab04620fe4109838b1e6210b408b8d8904be36841ab85c10506022427382e885070ce406b83f90b56084c11881171b42000c6a882f107160af41048427023e1b7450a82db1a620c6c5ee411f8672384c4f28af108a20da41fe8283023e2f52141c283050e32d2216c6250c3e19846418adc884f159c20c42f587f2082407980f505ea4182156c32d07f208241f182ad083f37ac515426d87f23f0c115414187f2354411585ab1f860f140a041bb806634220dac0f107f23dcc0dd81b504da0936414824c8663077457983d30662342c18142d387c603cc07a8b2105a5102e1e983c50815104e1e983c51fed102e2f08af2880f0fec041411f97d22fbc08f8be087fb32ac6518b3318ad0fee8208e4687bf3fdc7fc41e58aa2155444441e3979e20320cbc7a90e56078c0f2819700e220ca1ecc0f301ea09141bb43cf81fa08ca1e4c3f904120a4c51b83e1086a1e52187c32d07c606e4187437f81b2049c0548c2882fb05f47dd435186a2201a12bc65704ad0db61e98f1e866b19e43338c0b1cc20c02193c4e70cf20224605430f96423f6a177c5b304e71e9c6a68272856f2b947fc414194c23fe41e98140852f12ac1364295863a0a4c1f088a6806b00d4269424d85323a22123c4f91b2d09061fc8241168a2be47f2826c83bb17142e086b883a341bc1ba41258b0e060c210852881af0744037896103ba091c352824d076a0f1c09283e11ece051c1f580d710bd0936037896103a20774123802b0b4a09341a0888504bb0f8452c819d101a217c39d82f906460ada126c96100de07440ee824706820496436812510bd091e123831118d507760e8801b10c5074603781dd12c1038607080210a1e21aa0c4cf050b9501be03789b4824b169c1f5825504ee1d8c2ed8d490e5e09d469f40e180422242037c06f12c2006c07089010b4e049402ac3eb00aa234a092c30f007a026442640f789da03da070c8f7007a03840bd89ff024a169c4d488cb03a2261a0bdc3b90d4a271c0bd862b010213b40908ae90a824212070c5a701c104962d3803d013203863f7884481bb0f843d387b114160622037c06f1369034646a855b10b901be0378f3106da25840688817070e04942d389b311a624ec2ed825481a30344037896106da0fcc00d8295052e09340a388d316ea0c3412e40d186da258406888171f160f3406f83e105aa192c50680c906460cd46fa84eb00ea04c2068c36d12c2034435285630f36050c06e83cc81a30db44b08f8b01be0a5c16a80c906460bba037c0d1168a167c7c783e306da25841e6854f052e205c1dc809902e6088404e80bb034a07f4037851b20ba0384239429793660f342ad889881a33e3c06882d4824b0f8416a864b141a0324191833506fe37d42758297035e0f240928326879b169c2d887b10ed6095449d40dd87c20b543258a0d01920c8c6fa84eb1742037409b43c9847a0b521b6c01b1201034606383e30bfe13ac3258a0d06460dfc11e82cf052e03442b3862b06da049437043bf84aa237214ac3e105aa2834064832309d60a540998f3f026d0ec652f8d3e827b04f43ab415f813a057a112c40b11f508363f587f51a921c14112820d1a81012e040804a86e718ac07b432b8aa20662193c56b1f1a119c78684d708761182179c55102b30c5c635400787da169c3d287a71a921cbc69f8227000e35020a6c62b06e5001e10a8159029a001a04cc56b013109d606a822683330f841f685a70b6231ac11782750f4d035602780d51a8105b62f987a682ab05540cc816d045639ac09742e98ace0052169cae51fb50b363138aa285670854376809d05e509ce4468dd110cd09c60bf88c484bb219c2ad855d12720d2c494424b8aae091e2a8889c81cf153c2ab855501ce222a01bc24b13ea0ba40b28581006d085e07680e907b205e410b81ea8037006c4be423d8192192c7a58a0e845b1cbc6a6827283a3176c1684143930605bc0a18e7c830f107c7b2401b80362582095c8cb047a22a207dc55d045d029627480e6811b169444b40638366260a028c8d10aa2233a00dc0a500a2006c07d88d307720c8c1f081890ec633ba00dc0a500a2006c046802100c6217a046cd4511a5006e1f5801b007a0084449889f0b4a0156188808d0d1212e46e6401b814a014406483e10c960c8c2758a0d09aa2e8419a837f07a60f3414b8295080e015432c860d0c1e18440c38799025608b444c801b03a104ae0f581311cd608ca00dc55b003615dc09541d1932607444db422d8d4a)))) (q (q (q (ReplayFast.packedGroup 6 0x35c00586a5010a0ed402483f91d7e022c0a1817d00d2009a045c6dd010901262cd84210306364c02440858672035c005859b0d4a0fe404280f10112022c04b80ad0466161c0708ffb20ce105457d83031c9e198407e8c0b1116155444b40fd9816155c4da40e18672035c005808501e20fe4352808b012e02b44c1817d04ae08cc2c384eb01a2191c32082c1204d03462c480fd20a235ea056c33901ae002c04283f90d4a03c4045809701123f0c1e2840b18fe05f4735806917f9021635283f9010a0cb419e806300262be46a8858703ae0fe47e2829909563e8c17e8655072a284c32083990cce061a009c59b0842060c009852909f61902042c59b0d4a0fe40428181168a042c16983751f86279405640858b361a941fc80d1010a260c109812503ad02162cd83f914c22a9c04280d307a60f1457d8fdb0e7a27946aa8fff09b103462b182470715033e4f2851906e9014e2cd835306c2014c4f283d50a51030e2cd842103062984056cfe70a51025e078832d00c606e412680168117166c2108183047e104c009852909f62762044c563048e06d2042c26d15f213f40b781d080e31a941fc82090b56158c0bf8143071e2be414b8dae802710840c18fbf1fe5002e19c80d700260c840058021007a0234009833901ae0d4418f802105dd0076010837e80270ce406b8013003a002c01083c900e201dc1398021213e223c42d850f10d101767dd8e4f00fa424c4f740138672035c00e80f107f2004c11585210afa05ac02e841a8027002c010833901ae00f400e83c9011a01dc00983a3049616c43d8876b0fa621b2009c00b003a0ce406b829b079201dc00983c507a6104c7fc875a80b7008401e808d0672035c1fc83310dc2153c13985b080270ce406b83c90d461a74009805b0c9e28d430f8fc680ef008401e80e110b901c61fc8105086d007600e90050672035c0058021007a0d4403883b505f602141498e6303ad01c6038801d0672035c1fc840701ea01dc7ab401d801600f419c80d7136a00841fc8209003a0ed41a880850526285412586dd05b5021e149826c810b00f44da807d804200d603e886c803b002c010803506a201c419c80d7010603d407983e1054e42041d0801d0889020e0108351007a26d42d282ee80fb16942d987b10ed60c5c4aa888480e3002c01e805b136900d6005802106a2002c03e8071007a0ce406b83f900ee0c0c17e86610a3a00d478c808a806b127c01a4077882601da03ec03d136a00841a8805a80e3002c01e833901ae26d41fc84dd00b601c44a88077801600f419c80d7136a169401083f904120f4c1e283db05260a6403b830f0b661e9c3d887490ed621b418b8403051a18f40db40779ff208aa038c03d0672035c4da84dd00b60fe4209895080b71694042404987f229841154035807a15d40448021136a07940868d33100a20242048802802b14745fe401386421a8c34e8c83146a1dda005c00b00920ce406b832101e20af41fc8035002600541da86d11c9e0f4c1e281bb1db61d6a00ac321002a021c7fa90711ead00562758321018604ca009c035001613ac19c80d7064203c41fc862b00fa01dc0da8013076a393c0be86dd002a04e4340851d0936133c09940158672035c36886dd0cae0b3464186c5066d004e19c80d7001600d403e81b50c560124275832101e20af41fc805b0026005437087771c9e1ad432a82cd0d61004e19c80d7001600d403e81b500ee18ac02484eb064203c415e83f90d1e1a8c34e8245146a1ddc1828681078a21cc31b82b7028e08cc2d18071002615442ab8b5310b501c60098b5301a1016e02484eb064203c415e83f90d9e00541718e4e806b0ce406b800b01e213ac345401587a60f1457d83df0e7a27941e740138e061b9a005c33901ae0af400583e3048226d400a867f0cf619d4009824b1de21b7419c80d7055a2d1412083f9006a0e3c038805b01e603d4173906280e311046c485c1048a302202dc33901ae3f9436286d10dba09044da8b4507f2016c4f2809706ee01a43f18071050234e469b853718f501c660b8bd70a6e304201ac6dd094a128c4f28d89012d004e19c80d700160f8c778833901ae002c5a282bd002a19d4334867b0cfe0ab41208013006a1b840ee82d8806b2d1435182d880272d141698fe5055a09041f186cf0aea004c83d8035093e03f47d68110806b0fe410489e5082e2bec1838acb1e0a3ff200ac00b07c60ce406b82bd002a189430f86db0cc21b345118af2802b0ce406b800b055a09044da8b45002a0e8c36e86d10d8a020c01a824b0672035c1568241057a033c1c780ad022e04344218c0f13ca0b740388806822f2d141f182bd07b20bd43238680819f128c2528d8913ca300201ac33901ae09044da84e7006a0ce406b824109ce02b426e82ad136a2d142cf83e3057a16d43d8876b0f7e210c60789e5099210a406781170b822b4a08bc22103c6051c0cb408387f2022482180831b02139c119825700be0c042c382cd15ea28d2086cc13021a2f4a00ac33901ae002c1568241136a2d1415e82d3002a2ff46c4811709ce15d401a8334802b0f8c778400b8672035c15e800b065a0ed400a86250d82198433686790cf61b34189840b03663c1411183991f7e284c2bf8f5a802b0ce406b800b02520cb41da81b9067a112415e83f9002a) (ReplayFast.packedGroup 6 0x64400083b9010207f40a3807d862e2dd203bc08115d208347b640658a9e15440324071862e100a034c01d0832005a032c5a70bb602f419c8001077208140e683ed04ee34fc2018401044e0644027806514aa07ea032c6eb0dda1a44151813c80c71d64317863f094e1f0a02ec5511271002e469810700062374081800b000622840008f87120a1cbc2a88763136a012402dc31900a70d2420140498d6e0e6a005c0031142000c0008049014e3e1c7ca872f0b4a1d8c4da856b18561ed406c83e9001623c2024c00311c100e618c8c6a8067067417c400f801e3f6c1e5832f001e072c7ed905b00d23952013c5a71201000e0008003005e0ee43ad81a703421e4c1fc80f1004e08040bb832102f9009e0008003005e0ee43ad879307f203c40f483211f860f14013402f8eb6069c0d085210b121e4c07883f900f62e24032817c804f3f0c1b6812c80070fe4000800309b63dd40b98d5d0afa354470f83b91fd5000e0008003065a06a43d783b31e9e355c7ce858701e608640fd81f7028a075c01986be80070004017802700720fe47cc83b900060122013c16702ee014a001c00107f23e644da8621007200bc1dc868f0d461b3479380270006059c029c1e703ad000e00083f91f3226d41dc802f0072188434786cd0d463c9c01386bb00061a7451a81fb10e606841118af90cfe0c1c0488d8900a614c4664827f195d014e659827f19b5009e03f80271966336c13f8c88804f15540134039805e00041fc81ed045600040f9857307722fdc3678374805f00041fc8f99077210c402d802f040207fc0b38177034e2be400b817d0532014a017c54f0ae616c43d387b10e5e1dac01786d91c263a844f28d8908a100be01c802f042a232202dc00107f20ee410486cf040207fc0b3817706d60d6c0d38af9002e354414c8dfe804f154401340538cd219ec07f830680930dd4019803b848a3b5c0ee86e080730b44419402f873a246c05388ba804f20fc4638b3f12550006013833901ae00bc18e83dd005e009c1f0833901ae0a4c0008a0d007a41fc01c8341015e18dc37687f50ebe00442d84039805e009c19c80d700020a4c1f08a0d007a41fc18e8103006a218c01c8035110900e61f0825d10ba0ea40e7402f804e0ce406b815d0002009c00282d5006a00e41a0889d0aa2218c0178c6b06361ff201cc0350002218c01c8853020e200201cc035004e000416a88630b4a0974083885e806b00d40104027807200ec0108027078e02ac449402780760084000804910c6009c436888503b63742024c03d113d00e601d8021007a000401c404189ce222a01dc03511310046125836480173cc41da833d00161adc00886410dc20f143128661031100e6431889d113e0bcc43640358672035c01a85570ab600e41a0803b0b4e0fb414489b50082263201dc55b0002241201cc0350aba156c2ab854f0672035c01d85a703820fb4144803904e226d201cc8c7117e00e446a403b8ab6155c0008905120e05fc1e840398c560ed40058eaa806b00d42d383ed058900d60008900805f22741f689fc804f0084449401d853203ac25580b70135004e2748dd680170cf4351869d1456320c3208a351e09000619c80d70016004c00e831f079200f41048a1d07c20a4c35283f9004e03cc07a8001142a0b2c01789cf06ed00be6fd818314c200ec10985870169000607a80f30002273c83d400187c20a4c84088a70001009e1048a1d010d007619c80d7057a004a000c3e105260fe4104808701e603d457c9061130600046c640138672035c009803d004200741da802f0642009c4da402f803a0ed400580130672035c1fc803501e20d0403b805d00fa137414c834101e200ba00ec0130672035c00e8321010500760058013004200f419c80d70d4a00e40788c8508620d445478127003a02a433c8c2d18420a1461140398672035c01c875b00920cb419c80d70372002c031801300720d0403b85a500421a941fc805b002e0a6418282fd072a19843338db30a9e15b471085b102621e9c04e872f042a215c029885080b708fc20982fd06060e540384053881e3e02024c013001600e41a080770672035c35283f900ba0f14205805a8073002c00980210672035c3528039065a0d040dc80d9080e2f344064039802600d601e89b50042009e1a880348027002c19c80d70d4a0fe4104802700260ed402480530f3a0bac1738a150071014e19c80d707f2014c1154071a0d228d2029c33901ae002c1fc86a5004e0c8400983b5009201c475f8aa7010a050c0e3806900a6279401c40538b36149c0c08052810b002c19c80d7004e1b74009c6a507f20224042832d067a06e4009801715f208ac6a882990cfe19d4068867b0386368401640858d4a02241fc804900e22be404240898b3613f40b78143019e14a2042c3f904560fe43528049154e02144f280cf15f6050c00b80690059021655383f9064201242cd834100a7034c6a885890c01009e19c80d70016166c35283f9041202141da802701e202240618053130608cc0be85870b16095c36e8525074e0d541af8c830d8a405a029c20907f21a941da80f10112030c275805306823f0c5538c050b26036a013c085076a002c19c80d70d4a0fe4013804915f21b740a140498b3610840c18d930a52298476840278672035c1fc822b0672)) (q (ReplayFast.packedGroup 6 0xbfc40a404d80a6013402185a5001a209c49b806381f216ca029c8ab009b16940268f93008600342d987a70e5e3ebc423404d8086169402681d91199013600688128087003c021804d00a6018c26e84e305be24a2031c0530b4a010c2d987a71a9a1cbc3d28203009a003c2cd84b10ae2085404f86ed0dd6165c2ea84f100c5014e454804d8006010c4be88d31f0e1ccc3a580a70d0a12bc18c83bd055e0d141a38b528087000c007800d0b36169440a88310ae2010c023c5b30cee13740b040438ae21e9c00e85971072161c6ab401d92d61ec2006c043001a00740078571005e2494287898a8087003400781f50ae200bc460400d801e00ec00e8043001a006c0fa88d1040625044d8805312c9010e2d2801d001e07d4006801b074a0ca41f480430406256415290911f561da449b84b920bd010e45588cd048622ca01dcf9b01da03a40bc81ab0aca048c026402f8f260edc01d400d86f6007400783f90a421d6c0788047005e161c2be81a7034215c4190812d061600340be401d801e00742b889b5009a13a4032403f8ae20204132401d8b4a003c2b88003007e007400d8043010e022449283eb061a02946e58555130902261f782030b4a0e9408c80a5045e15544974087838a234a042c3a50549010e001800f003a258201fc59b1aae3e740e981a90b1203a41b8816906ce005c0bc807b205900762cd85210eb600bc00e803f0b12069c0d08b8903d220a421082c7008501967cc8f9b0796085a026c4f9027d00fe290875b003a161c0d381a10315003e00789b280530edc818400f807e003c4da8f990a8e3e841f3801b009a42341c6400f801e00fc014404d905a208481e8838805315442d282510052020a007c03f001e167c0268f9b03563e642a3856b205e0f0410f80cd206e019c0df404d936a13cc2a884312066167c0328d57009a162400d896107d6021441088270b7e0a3c7b58697005214441a287f3056213743a5863702be135a042d08d1b9501960328f6b0fee25ac4c84065800620c448c8969063241da026cd5703520bb201fc00f007e24e40328047003607144b1898d074a090c4d7403f9276003c03280470036013401f8085010e263a042c047009a257a01fc065008e006c0e2855109e60214186828f010e261c01f8242810f0c3481e4085808e2582032c0471aae074c1fb83b70afa1f6c1e183330329011e290875b01e215f42c481a703421fe40238171002d003e4d988d3001e000c03280830e5e1d8c3ec893a8107000c4be4065a01620c47c3891880930fac459403b87ee00ea007c9b30092003c811801a801f01944688f9907ce3e84024801b001e2294188838c801f012400d800f061a0e32032c0490036017e2db909e8093234c3ad81a1034e151c218879301e200bc02f808300ca0124805872f0ec625644c74065a13e01943d383e90855020e0db89b100cb154484f8dcb0f4e0c243978b050259017e2188003105204bc09684dd061216cc3d38dcd0e5e0fa4805896880bb000c45b4053851e0fbc15a4049800625ea01dc1a903fe1f6c03d833303c100b619981ea801f425400d88a5116222b41d283170b7d002e1d488c08007003c00583390002000c037801b12c2012431085511209003e0058339000601bc00d89610002003c31088de801f427c3d8876b077d002e01d83390002002c0b983b9000601bc4b0802d0a9e1554310800f1eea17dc844809d03aa02044cd400f8aa2213c2d48d490ec20952005c339000601bc4b0803b0092154400081cd001e09546b4800a809316942d887b10ed6095201dc33900060004037852d005a1884024402d80060f344b0400f8002188446b400b87da169c13b85c91a9209d2001c0010c42000c000800b07c605cc01d83b900ca00b42fb809911c20c8483f80530b62153c00781fa80a71e9c6a68dd111f500b6001803b0002002c02e802d136a014c02dd09f1209014e03287b10ed6016c40f402d80ba000c01d800100160194835802d00a6017c3b1819b1035017e02d87631a9a089202ec00311c200ee000800b02e60f8c01d8f75016602fc1dc83ed00ba01d45728fe880bb08040fb854f20f100ee000800b00ca0ee402f89b500ba000c0418087168a02142a78551106e043c375868f00763dfa043c5a7010a15444c481d9106d021663583191071020e1f68a59033a35245fd87610aa2016c427405f8002002c02f802d8ad601941dc881702e60f8c5a2859f1fb608841e583d3019a06bc82d81fd005a393a02fc05f00ba01fe2d3884704a20b8202fc00b00ba00040b98a110ec2352469f819106dd0176005800100be26d403283ed00ba2fec0ce891e80bf00040058173102e0ee42b583e300fe2d142cf8fdb04420f2c1e980bb019a069482d81fd1eae00b602f802c80ff209c49b908b0f0d01960b983e3040e0cb41fa841f1385012649f85511281002e005893a800f0fb42d385b11f162fec3d3872f000e0352005c04902b2002c024c0031201002e03288cf00ca002c2a8855910262314000854f00922362034c3170e85012631584ed0102129425183210772205c024843d00d23c646c486fe80cb002c2d382050a9e019442783ed04ee352469f822700fe09dc19c8001039a269406a85550e5e1cdc4db87630fee012420184010dda264c1518f5e80ff0fb413b8d491a7e) (ReplayFast.packedGroup 6 0x5e403282c9083a3e7c29384a503623e9435e846680ff1e9c80f87b0806f00244698d9d018a0c8c516813709da04b406f84dd138200dc82c88f311d6009c20888fc80eb362413340698c96283c03480c90a19002e00583ad07ba22e2038c38702f501be275823c80d30e7c161405b81820a52026c29f001100d60e6803480970ce406b4045867201ba010c1cd0041010e0a7801a807f13742d987a70e5e353415985968053056c00bc5a70f1616c2006c62b06f1002600480870b4e003400b8931005216cc27088248053021c006804d0089002601f800901020aac040800309da18ac67f8fed087a10ec124825f13c500260258029007e0024043800d002e010c02d892b0d2e096423b891a80b7169c26f85b3009b1ec43b580708097000c0068912805300fc004800d002e000c488804b010200a4499869704b20aac48e404b8006005c0068911010e169c0048043124e01a4499403f8012021c1f685a7001a012c026805b0ae6020401f8075127a13b434b8259172e248c1848229026d00fe040817504fa07e41d1803e80eb021c2d38009001a012c026803300b602042b98075076e07fc0c883ad05f1016e004800d010e012c02685a700b624b426f85b308221ec449e876b01162564491405b80120034043804b009a0fb42d3803300b605d42b8808b0112155448d405b8006169c02d84df0b6602143d3407580be248202dc05f125501360018917009a243c04084ed0c5633fc7f682491c263a444f1404d8006169c1f684df0aaa16cc5fd87a7033a3534486808b0099012e00180870b4e003400b8009122224d4019805f123a022c499402982ea285c0488e59083a02cc0d2400d801a012c014840d00fd012e014804b001200341f685a70ad6374431e874300b60b843f58fab061213746a483a31a7e089c0c880df03fe04cc03a8092812305d42b284f9043a39640fd81f9078602cc03a81f0801b00a4006800311d6096c6e8408389be10e2021c17509f2010c72c40298012012c0148b650d1e003400b88f707da0242014c017001a23dc0418029135d024618b8b9680d33dac2ac870280b70fb46e880970fea153c3af85b08097012c001800d0012005c83f89b500b602641f68a110ec2352411380df1a7e064418c878702ea25dc03483b706b23af411b83ad0c0e19fc048409994ce23ea025c099009601fe00b807e8133016c0048175001a005c2b8808b0692021c04c809713610266043800d0012022c1a4817520fe005c001857100d2025e6e8863d0fd63eac6a483a3076102265fd822f03223642034c98b006625da02dc01700b6022403489b081130bcc4d9405b801a005c001808900b623fa045c3b7051502263d38d4d1ba21bac1c988e8802f005c49d40859a9a01364898f6b1271005e04383ed002e0c640048003009a26d45cb868f16ca01f64d9869712f9013604383ed002e28443b18d4d063201342b88dcf09ba0454226404d810e005c50887690ebe427c4d94017802e2132025c00d1039005e00487ad078a17dc0b29033018e26f42cf800d00fa169c1f6801701be0b2411384791a9213743b084030612012c09b80751ec2040200bce89009a005c26e80751b9a0c24096407d801a00244de87ad078a17dc0b29033018e000c275804d0592236c072807d0fee1dac62483fe80fb23ac7b588fc809b3a24134812e8013013400480870b4e037c1f682270e7635243b0807d00060bdc489407d87da169c06f82271a921d84201822d0e7501960d18168809b002402680df0b4e0fb41138d490ec2000c03e406389c2018a02ac3e9010900264698009010e041c426400980ca003407280090112169c4d6808b00aa0aa4484408b825622ba044c00d084623da041c00312ed01ce26f896c80cb1ab400480870b4e234c041806512620e142d984df1251019628789ac807f064417c40098012019404388d3007e166c4b083cd1342155449d89b500e60952043c00d120101ce2f9876280cb002403988d309d60194397876300063ef41d6897c80fb22a43ec88b680e713ac0068003009a019439787630f4e00fc03988eb11fe256423b88ee80e719dc47a406586421c6a007c3b7035a07f2004c00f00ca0024022893920161cbc3b18071875a3ef2022c00312250026032807100e600241f68045135d0026258807d00e60fb42d3820502060734043895d04aa0c343b0876321422dd46a481ef02ae052c69f82270142038c38080090f221ca42728555010a067a043c32107da0814001808513260edc16183ad0c0d0216194808480fb0fb42d382051b9608bc2d887a50f4e1cbc6a0821506760a82039c3ed02b601f2038c065000625e41f685a70bb601c2019c3a50065019645488cf00ba00a61f683170719003e0068029001e2282026c00d114100a6006800311d5003e8118904801b24ec006804d005226d4007825104c6021c46980a700e626b2026c00f005226d42b8859b041216ac0d584f90a8a38ac08e86e5095214f2021c57102ea167470b85230d423072014c065001e010c0ba85a5001a000c0448919009a15c42d980290f6225ac49240898086003c0328087001a3e0c04e85a5000609444be83190b6637343d387b1077a1d246a6876b055e10141a386ea810f00344264065801e058c021404d904e138449b4043809a0034021825080a7))) (q (q (ReplayFast.packedGroup 6 0x11e05889b280632264003800905aa169402784b10056006c02583eb008e2a2c018876309ba353402680cb089901361f58315172e1a543498a8b0ec61cbc003800905aa16946e586890ed61d84018805f009a016446b4047800e002416a85a50672117c40a807f0ae2011a027c02b0036012c00a804f00b626d402685a507d601b4545831500621d843b1876b0d122e5c6e584e100a61cbc349869500b3080c5ba821502ae052c1a1809f022604243ab82910c7e1f0c37886f3094e093c217857b0a5e0162036c0151099018e00a804f136a16944d7845f00c6235a02ec2392015016e00a804f10be224c406808d00c5012e025802b0036016c024889d1ed61fdc3b582551a8a21b202dc02b0036005402789b50b4a017c4d7884f09c200c2025c05b113100c61f5806c805724044b0802b000e012c00a84eb0062008c038897d1af2054439b80170fee153c2ae8115134100c6015802300ba234c003804b002a031c4be83f30b4e00c4135855d0c6e2c444d0405d8056001c0258023005a25f405888d7005600542cf80c70b4e0d8c01580150162017403086b7132501c64d9897d0ab600a2009c0c709d2004a037c81f10c623b40108d7901621b2c3978905120e1e9c1a5832511e900ae480802b12c101a622685b2805700ac426406787d201fa030c3af0b4e0fb47de82f904d608bc3b481910c6e153c3af8f8d05ca16ca02ec3af20fe0afc1ae822e80b7367400440499a8a0022009c01309560122027c03d000a0022024cfe10ac21054137833f07023662022c62b09ce0aec20a856d04de126c03080cd1bae117480840439f0e402c49f403b8b3a411a01bc339046a3b2c84c834d1a8100c61d783eb045d00be0038894805b008c016802f0aae16942d887a51a9200d446188ec805f0054016801b0046155c2d285b10f4e1cbc078832109d61c6c016801500360064034805c805b008c1a78557002a169429685b10f621dac017802d00620ae41d786c9080a0c5c47040318aae16942d887b10ed600c2016c01509d6001c00c802d0f020fac4b1402f8046155c2d285b10f621dac3658015005e01a43ec88aa805f01243c0402d8f5a0f042fb80c702a9008e003889880330c840788396802b001c006c0211131001e004802300d200240118293063a00540038081001a00ec0048023000e02040168573006e0c741f689f10746169c02185b3002a13740a68019001a3c6410785a10c5601dc10686131b7e1bb4017863720061bd434082cf04f21122021c7a50f4e35243978d3f1a8206440a3802e800f008c00a802d00120c7401b800709ba024c021805b146e01147988817146a0b2409c8da304f61cec69f81911e1a29ac3608680808b0fb406e80888087001c01b818d00e5001e01b85a70b661ec43b58fbd07461e9c3978d41028e1e946a48d3f03220b5c0e6810303f6153c1f6807f000d008e00a802d0012008c02184dd009e020406483230c9618ac0a681310d02019c626852d008a0e7a027c02d002a008c0378008808700dc2d380090b661e943d387b11a921cbc3b58d3f1a823ef40c88147074600bc037402380120c8c02780810046010c26e8093001a18ac0c78266809f00dc011852d008a010c039896109ba00241918093009e01ec21283ad0622052468e83d71351013e004802300860c8c296804500e6021c01b404380864282011c009004613741918093009e02042b98372809f00240118037010601cc02281990aaa15444ce4023806e169c00481cd20b216cc3d287a71a921cbc69f82151a82013c047813b00460e144da8a33065625f2021c31112c100be0408bbc802b002400a802f070e0e7a017c02f002a00b404884dd00120c74049804301020214006862b00ea0532021c0710122002418e8097006d00be00a852d001201141cf8043005a00540178571010201f426e809306e500be03e852d008a00dc004807306460eb40174015805a024426e80150012166c064864b073e36d42c78822802b00b4045809100120c7426e809301320204315801502990266004831d006e271c04bc02f075a01ce0398974805f3ef4017876281270fb401b85a7074641547c29090812315c42d380370b661e943d387b11a921cbc3b58d3f1a8206147de408b80120c8c01683ed006e022c040862b029a27c428e83a317f9022e4b08311005e3652041c385011101f62d38037214216cc18487a50f4e1ec46a4872f0ed634fc6a08fbd0322051c1d18121005d00b600483230059010e191800880770f8451b8f46805b0024016814f120100be3978d41028e3534004857120561bac6d68a6e805b00b4004833900862402016c009073e00b401780810c56053413087de805f00dc01d8027005d00ee84a80370012010c041807b00fe022c2188991007601f412c408b8b6616c42a78089027e054c7cd4089934219dc26f89aa810700240218037011201fc4d089ad010626ca044c009008600dc2b8803b0862022426e808a811304d409b80e901da03045c4821a805b0edc01680810ae618ac07b402d806e11dc218802d005f0224475402d806e0edc0178f9d0352153c2d887a70e5e35040a381f700f600b4108408981120394045c07f0b65022647b84df11e5021e1f683ad13e102161fa8293063a0204032808502620bf41298f68810b03bc07580810ade) (ReplayFast.packedGroup 5 0x16005802b0aaa153c009801900120014007801b002e231200cc009000a003c0284017882a0c7c15d862b09ce01e46b88c4d0935004e007802b0b4a002400d881500a6010c2d9400b8016006c01280131af21cbc3d385b10b46148401340138016004c003801b10c600b401840138b4e004c0058015000e003c00c8029002e16c40a887a7113a00b42cd85f3113d006642f81931181004e005801b004a004c00e80150b36001c00d802d113e06f4013816d0b61004e012800b000e006c009801902a2005c1c181bd00ad00766bc81510e5e005c3d385b1086206f44804019800e227444f8029037a218a005c01900160074012802105aa26d401e84f90ac6114c01d859b0b2e12bc3b1803310d9008636589b900ce221200ec02b003a26e43d3872f1a823534807900d0dd61a3c1a18571006e322200ec02b0b4a003c460801d0b61002e0058021006a00e44da8fa1020e01ba01ac80d006a1b2c1d540218032002c01589b90f4e0edc2b8900f1965002e007804510be002c0108fa1009626d2005c00f102a006c16a831f0d3e1ec43b5800a808b003c40a801b001200ac2d285b100871ec43b5831f0017003c00d800b0f7d00ee406820b107100d640681c1103d0066007845f006a0064015803993720c6c14e4019806a004c00c87370fee011c2234035801e235c058805f0056217a012c00f11a5008640a88ab0072228a009c6cb0025006616a802b1af2010c406401380ba2272007c013001e00d44be40138036003c01080130076006402482b9040e012c4da84f90b5601142b1838f1f5236bc01984a90ec6046c6a6806b004a1baa025c3af0d3e1ec43b5908b08090126023800e8027004c480403b81e63f92019cda5006a025441c40138066003c010803b018e0ebc2d3836307da1b242cf8049002608bc2ae89a700c1012600786c9136900ee007802100660ebc7de87690ebe0fb42d3804500d203ec4214033801e169c1d78fbd0ed21d7c4f689b2801f003c44c401f873a23c2007c00f0036002400f8900801f01241be800e80631dd444b400f8046201c00d8009001e00ac00f82071062207c6a28a1d1072067412883f0801f00ac2d2801b0012007c14983e5103e017c427859d02ea00ec2b880b900660c7c41c83f500ca12047ab800e8057002400382d48037006c4b040258d1e009200dc02b003600c401080b1009a012c02789b51366234c6bc834b0e5e1e9c02c404b809a00ac00d80310042012c05187690ebe011402cc3251341013e36588d2809b0134015801b00620fac81088d2809b012c01880210056006c05187690ebe1a7c426823b1369012e015801b0062)) (q (ReplayFast.packedGroup 3 0x169412885390b6500260028001000e006c00183e1004a0c7c6b9873b0ec60f74004801f103d002600280010056001c52c8107107100164be8005002a0094005854f001202941c4802280130094004800b000a408c00d800d04060054003839f0fd2077c02a8383037a264a006c007002100260129023005e0016002800b001a00948118009136a26cc1a583908013155c2aa824b0082039a002c009000a002c01585550a9e005c4d0859b005616940094017801600ac2a889b28027105401f82de801300ac002800b0aa2004c004854f0b4a006c18f82510b661e9c03f8d4d201e40ac1dd86eb0d1e00da009c00f00c5) (ReplayFast.packedGroup 1 0x3c00280090036000c15e8293063e000400383f904120f845658a37146a0c0c59b86370056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28109 : (runProg 6 (evenMask 217) (s28109,get4 s28109 0) p28109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h56 h62 h63 h80 h84 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u17 := (R (R (R (R Z4645 u39 39) u63 63) u103 103) u127 127)
  have u81 := (R (R (R (R Z4646 u39 39) u63 63) u103 103) u127 127)
  have u33 := (R (R (R (R Z4647 u39 39) u63 63) u103 103) u127 127)
  have u97 := (R (R (R (R Z4648 u39 39) u63 63) u103 103) u127 127)
  have u32 := (R (R (R (R (R Z5731 u39 39) u63 63) u96 96) u103 103) u127 127)
  have u48 := (R (R (R (R (R Z5831 u39 39) u63 63) u103 103) u112 112) u127 127)
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have good : Claims4 f s28109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),(R (R Z6042 u16 16) u80 80),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z6811,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,(R u49 Z2589 49)⟩,⟨⟨Z185,Z4992,Z185,Z185⟩,⟨(R u20 Z1005 20),Z6208,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1851,(R (R Z7400 u16 16) u80 80),Z1851,Z1851⟩,(R u120 Z2889 120)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z5291 u39 39) u63 63) u103 103) u127 127),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1197,Z6386,Z1197,Z1197⟩,⟨(R u109 Z2122 109),Z7525,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3327⟩,⟨⟨Z504,(R (R Z5642 u63 63) u127 127),Z504,Z504⟩,⟨Z1370,Z6558,Z1370,Z1370⟩,(R u109 Z2315 109),Z3647⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z722,Z6082,Z722,Z722⟩,⟨Z1756,(R (R Z6934 u16 16) u80 80),Z1756,Z1756⟩,(R u120 Z2660 120)⟩,⟨⟨Z255,(R (R Z5065 u39 39) u103 103),Z255,Z255⟩,⟨Z1098,Z6252,Z1098,Z1098⟩,⟨Z1868,(R (R Z7421 u16 16) u80 80),Z1868,Z1868⟩,(R u124 Z2986 124)⟩,⟨⟨Z385,Z5447,Z385,Z385⟩,⟨(R u120 Z1237 120),Z6434,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2183,Z7636,Z2183,Z2183⟩,Z3413⟩,⟨⟨Z539,(R (R (R (R Z5767 u39 39) u63 63) u103 103) u127 127),Z539,Z539⟩,⟨Z1412,Z6602,Z1412,Z1412⟩,(R (R Z2381 u112 112) u126 126),Z3741⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z6128,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7076 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u120 Z2763 120)⟩,⟨⟨Z285,(R (R Z5137 u63 63) u127 127),Z285,Z285⟩,⟨Z1134,(R (R Z6293 u16 16) u80 80),Z1134,Z1134⟩,⟨Z1954,(R (R Z7450 u16 16) u80 80),Z1954,Z1954⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z5498 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z6472,Z1316,Z1316⟩,Z2235,Z3495⟩,⟨⟨Z559,Z5962,Z559,Z559⟩,⟨(R u93 Z1484 93),Z6664,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2506 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4929 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z988 u81 81),Z6164,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1829,(R (R Z7195 u16 16) u80 80),Z1829,Z1829⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z308,(R (R Z5221 u63 63) u127 127),Z308,Z308⟩,⟨Z1167,(R (R Z6326 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u48 Z2045 48),(R (R Z7475 u16 16) u80 80),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u124 Z3102 124)⟩,⟨⟨Z483,(R (R (R (R Z5565 u39 39) u63 63) u103 103) u127 127),Z483,Z483⟩,⟨Z1347,Z6512,Z1347,Z1347⟩,Z2270,Z3614⟩,⟨⟨Z585,Z5998,Z585,Z585⟩,⟨(R u93 Z1531 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2550 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4744,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u109 (R u93 Z660 93) 109),Z6054,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z6823,Z1723,Z1723⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z192 u84 84),Z5014,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1009 20),Z6220,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1856,(R (R Z7404 u16 16) u80 80),Z1856,Z1856⟩,(R u113 Z2927 113)⟩,⟨⟨Z357,(R (R Z5423 u39 39) u103 103),Z357,Z357⟩,⟨Z1201,Z6406,Z1201,Z1201⟩,⟨Z2151,Z7546,Z2151,Z2151⟩,Z3340⟩,⟨⟨Z508,Z5673,Z508,Z508⟩,⟨Z1391,Z6570,Z1391,Z1391⟩,(R u109 Z2319 109),Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z767,Z6094,Z767,Z767⟩,⟨(R Z1762 u97 97),(R (R Z6938 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u124 Z2668 124)⟩,⟨⟨Z262,(R (R Z5094 u39 39) u103 103),Z262,Z262⟩,⟨Z1108,Z6260,Z1108,Z1108⟩,⟨(R u109 Z1905 109),(R (R Z7428 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z395,(R (R Z5465 u39 39) u103 103),Z395,Z395⟩,⟨(R u29 Z1255 29),Z6444,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2187,Z7667,Z2187,Z2187⟩,Z3427⟩,⟨⟨Z544,(R (R Z5789 u39 39) u103 103),Z544,Z544⟩,⟨(R u32 (R u20 Z1418 20) 32),Z6616,(R u32 (R u20 Z1418 20) 32),(R u32 (R u20 Z1418 20) 32)⟩,(R u45 Z2395 45),Z3760⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4876 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),Z6136,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z7086,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u120 Z2773 120)⟩,⟨⟨Z289,(R (R Z5156 u63 63) u127 127),Z289,Z289⟩,⟨Z1140,(R (R Z6300 u16 16) u80 80),Z1140,Z1140⟩,⟨Z1963,(R (R Z7455 u16 16) u80 80),Z1963,Z1963⟩,(R u124 Z3087 124)⟩,⟨⟨Z460,(R (R Z5524 u39 39) u103 103),Z460,Z460⟩,⟨Z1323,Z6484,Z1323,Z1323⟩,Z2239,Z3528⟩,⟨⟨Z563,(R (R Z5970 u16 16) u80 80),Z563,Z563⟩,⟨(R u93 Z1488 93),Z6680,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2512 113),Z3814⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4959,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z993 20),Z6178,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1833,(R (R Z7293 u16 16) u80 80),Z1833,Z1833⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z328,Z5238,Z328,Z328⟩,⟨Z1179,(R (R Z6334 u16 16) u80 80),Z1179,Z1179⟩,⟨Z2069,(R (R Z7484 u16 16) u80 80),Z2069,Z2069⟩,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩,⟨⟨Z489,(R (R Z5597 u63 63) u127 127),Z489,Z489⟩,⟨Z1351,Z6524,Z1351,Z1351⟩,Z2277,Z3618⟩,⟨⟨Z595,Z6006,Z595,Z595⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z6787 u16 16) u80 80),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,(R u113 Z2555 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z6062,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1736 u33 33),Z6849,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u1 Z207 1),Z5023,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1057 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R (R Z7408 u16 16) u80 80),Z1860,Z1860⟩,(R u62 Z2952 62)⟩,⟨⟨Z365,Z5434,Z365,Z365⟩,⟨(R u32 (R u20 Z1206 20) 32),Z6414,(R u32 (R u20 Z1206 20) 32),(R u32 (R u20 Z1206 20) 32)⟩,⟨(R Z2159 u46 46),Z7571,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3359⟩,⟨⟨Z512,(R (R (R (R Z5686 u39 39) u63 63) u103 103) u127 127),Z512,Z512⟩,⟨Z1400,Z6578,Z1400,Z1400⟩,(R u109 Z2323 109),Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4837 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z6108,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6944 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u113 Z2708 113)⟩,⟨⟨Z270,Z5108,Z270,Z270⟩,⟨(R Z1117 u30 30),Z6270,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1924,(R (R Z7436 u16 16) u80 80),Z1924,Z1924⟩,(R u124 Z3029 124)⟩,⟨⟨Z402,(R (R Z5473 u39 39) u103 103),Z402,Z402⟩,⟨(R u93 Z1287 93),Z6456,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,Z7734,Z2197,Z2197⟩,Z3454⟩,⟨⟨Z548,(R (R Z5806 u63 63) u127 127),Z548,Z548⟩,⟨(R u32 (R u20 Z1430 20) 32),Z6636,(R u32 (R u20 Z1430 20) 32),(R u32 (R u20 Z1430 20) 32)⟩,(R (R u48 (R (R Z2458 u16 16) u46 46) 48) u64 64),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4906,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z962 u17 17),Z6144,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1821,Z7145,Z1821,Z1821⟩,Z2787⟩,⟨⟨Z293,(R (R Z5166 u39 39) u103 103),Z293,Z293⟩,⟨Z1145,(R (R Z6308 u16 16) u80 80),Z1145,Z1145⟩,⟨Z1971,(R (R Z7459 u16 16) u80 80),Z1971,Z1971⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z471,(R (R Z5543 u39 39) u103 103),Z471,Z471⟩,⟨(R Z1332 u30 30),Z6496,(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u48 Z2243 48),Z3555⟩,⟨⟨Z568,Z5980,Z568,Z568⟩,⟨(R u93 Z1492 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2525 49),Z3823⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4967,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z997 20),Z6188,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1837,(R (R Z7301 u16 16) u80 80),Z1837,Z1837⟩,(R u120 Z2879 120)⟩,⟨⟨Z334,(R (R Z5257 u63 63) u127 127),Z334,Z334⟩,⟨Z1186,Z6350,Z1186,Z1186⟩,⟨Z2083,Z7494,Z2083,Z2083⟩,Z3317⟩,⟨⟨Z496,Z5611,Z496,Z496⟩,⟨Z1355,Z6538,Z1355,Z1355⟩,(R u124 Z2284 124),Z3633⟩,⟨⟨Z605,Z6018,Z605,Z605⟩,⟨(R u29 Z1565 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2574,Z3876⟩⟩⟩,⟨⟨⟨⟨Z35,Z4770,Z35,Z35⟩,⟨(R Z718 u80 80),Z6074,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1751,(R (R Z6886 u16 16) u80 80),Z1751,Z1751⟩,Z2626⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z5035 u39 39) u63 63) u103 103) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),Z6244,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R Z7414 u16 16) u80 80),Z1864,Z1864⟩,(R Z2970 u60 60)⟩,⟨⟨(R Z374 u16 16),(R (R Z5442 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u32 Z1215 32),Z6424,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2177,Z7606,Z2177,Z2177⟩,Z3378⟩,⟨⟨Z524,Z5754,Z524,Z524⟩,⟨Z1408,Z6588,Z1408,Z1408⟩,(R u109 Z2328 109),Z3729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4848 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z908 u17 17),Z6120,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7068 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u62 Z2742 62)⟩,⟨⟨Z281,(R (R Z5126 u63 63) u127 127),Z281,Z281⟩,⟨Z1127,Z6282,Z1127,Z1127⟩,⟨Z1940,(R (R Z7444 u16 16) u80 80),Z1940,Z1940⟩,(R Z3051 u127 127)⟩,⟨⟨Z406,(R (R Z5481 u39 39) u103 103),Z406,Z406⟩,⟨Z1307,Z6464,Z1307,Z1307⟩,⟨Z2223,Z7821,Z2223,Z2223⟩,Z3460⟩,⟨⟨Z555,Z5954,Z555,Z555⟩,⟨(R u124 Z1455 124),Z6648,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u49 Z2495 49),Z3774⟩⟩,⟨⟨⟨Z113,(R (R Z4913 u39 39) u103 103),Z113,Z113⟩,⟨(R (R Z983 u81 81) u84 84),Z6154,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1825,(R (R Z7191 u16 16) u80 80),Z1825,Z1825⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z297,(R (R Z5182 u63 63) u127 127),Z297,Z297⟩,⟨Z1151,(R (R Z6316 u16 16) u80 80),Z1151,Z1151⟩,⟨Z1975,(R (R Z7466 u16 16) u80 80),Z1975,Z1975⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z477,Z5553,Z477,Z477⟩,⟨Z1342,Z6504,Z1342,Z1342⟩,(R u48 Z2253 48),Z3591⟩,⟨⟨Z575,Z5988,Z575,Z575⟩,⟨(R u93 Z1496 93),(R (R Z6779 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2530 49),Z3843⟩⟩,⟨⟨⟨Z176,(R (R Z4978 u63 63) u127 127),Z176,Z176⟩,⟨(R u20 Z1001 20),Z6198,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1847,Z7318,Z1847,Z1847⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R Z348 u103 103),Z5278,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1192,Z6366,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z7506,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3321⟩,⟨⟨Z500,(R (R Z5625 u39 39) u103 103),Z500,Z500⟩,⟨Z1359,Z6546,Z1359,Z1359⟩,(R u45 Z2303 45),Z3641⟩,⟨⟨(R Z613 u80 80),Z6030,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1593 93),Z6799,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2578 49),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z6046,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z6812,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z188 u84 84),(R (R Z4994 u39 39) u103 103),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1006 20),Z6210,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1853,(R (R Z7401 u16 16) u80 80),Z1853,Z1853⟩,Z2893⟩,⟨⟨Z353,Z5292,Z353,Z353⟩,⟨Z1198,Z6394,Z1198,Z1198⟩,⟨(R u109 Z2128 109),Z7532,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3331⟩,⟨⟨Z505,(R (R Z5664 u39 39) u103 103),Z505,Z505⟩,⟨Z1380,Z6560,Z1380,Z1380⟩,(R u109 Z2316 109),Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4804,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z6084,Z724,Z724⟩,⟨(R Z1759 u97 97),(R (R Z6935 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u124 Z2662 124)⟩,⟨⟨Z256,(R (R Z5072 u63 63) u127 127),Z256,Z256⟩,⟨Z1099,Z6254,Z1099,Z1099⟩,⟨Z1869,(R (R Z7424 u16 16) u80 80),Z1869,Z1869⟩,(R u124 Z2987 124)⟩,⟨⟨Z386,Z5448,Z386,Z386⟩,⟨(R u120 Z1243 120),Z6436,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2184,Z7637,Z2184,Z2184⟩,Z3417⟩,⟨⟨Z541,Z5768,Z541,Z541⟩,⟨Z1413,Z6604,Z1413,Z1413⟩,Z2382,Z3756⟩⟩,⟨⟨⟨Z87,(R (R Z4867 u63 63) u127 127),Z87,Z87⟩,⟨(R (R Z931 u81 81) u84 84),Z6130,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7080 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u120 Z2764 120)⟩,⟨⟨Z286,Z5148,Z286,Z286⟩,⟨Z1137,(R (R Z6294 u16 16) u80 80),Z1137,Z1137⟩,⟨Z1956,(R (R Z7451 u16 16) u80 80),Z1956,Z1956⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨(R u65 Z447 65),Z5509,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z6476,Z1317,Z1317⟩,Z2236,Z3501⟩,⟨⟨Z560,Z5964,Z560,Z560⟩,⟨(R u93 Z1485 93),Z6666,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2507 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4936 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z990 20),Z6170,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1830,(R (R Z7196 u16 16) u80 80),Z1830,Z1830⟩,(R u120 Z2872 120)⟩,⟨⟨Z317,(R (R Z5227 u39 39) u103 103),Z317,Z317⟩,⟨Z1170,(R (R Z6328 u16 16) u80 80),Z1170,Z1170⟩,⟨(R u48 Z2048 48),(R (R Z7476 u16 16) u80 80),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z485,(R (R Z5571 u63 63) u127 127),Z485,Z485⟩,⟨Z1348,Z6516,Z1348,Z1348⟩,(R u124 Z2271 124),Z3615⟩,⟨⟨(R Z588 u16 16),Z6000,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2551 113),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z6056,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1733 u33 33),Z6832,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z193 u84 84),(R (R Z5020 u63 63) u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z1010 20),Z6222,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1857,(R (R Z7405 u16 16) u80 80),Z1857,Z1857⟩,(R u113 Z2933 113)⟩,⟨⟨Z359,(R (R Z5430 u63 63) u127 127),Z359,Z359⟩,⟨(R u20 Z1202 20),Z6408,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2152,Z7550,Z2152,Z2152⟩,Z3351⟩,⟨⟨Z509,(R (R Z5679 u63 63) u127 127),Z509,Z509⟩,⟨Z1394,Z6572,Z1394,Z1394⟩,(R u109 Z2320 109),Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4818 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z6096,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u97 97),(R (R Z6939 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨Z263,(R (R Z5101 u63 63) u127 127),Z263,Z263⟩,⟨Z1111,Z6264,Z1111,Z1111⟩,⟨(R u109 Z1906 109),(R (R Z7431 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2999⟩,⟨⟨Z398,Z5466,Z398,Z398⟩,⟨(R Z1278 u17 17),Z6450,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2188,Z7689,Z2188,Z2188⟩,Z3434⟩,⟨⟨Z545,(R (R Z5790 u39 39) u103 103),Z545,Z545⟩,⟨(R u32 Z1419 32),Z6620,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u109 Z2421 109),Z3761⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4877 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z6138,Z936,Z936⟩,⟨Z1818,Z7089,Z1818,Z1818⟩,(R u120 Z2776 120)⟩,⟨⟨Z290,(R (R Z5157 u39 39) u103 103),Z290,Z290⟩,⟨Z1142,(R (R Z6302 u16 16) u80 80),Z1142,Z1142⟩,⟨Z1965,(R (R Z7456 u16 16) u80 80),Z1965,Z1965⟩,(R u124 Z3088 124)⟩,⟨⟨Z465,Z5526,Z465,Z465⟩,⟨Z1327,Z6486,Z1327,Z1327⟩,Z2240,Z3531⟩,⟨⟨Z564,(R (R Z5972 u16 16) u80 80),Z564,Z564⟩,⟨(R u93 Z1489 93),Z6692,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4960,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z994 20),Z6182,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1834,(R (R Z7296 u16 16) u80 80),Z1834,Z1834⟩,(R u120 Z2876 120)⟩,⟨⟨Z329,(R (R Z5239 u39 39) u103 103),Z329,Z329⟩,⟨Z1180,(R (R Z6336 u16 16) u80 80),Z1180,Z1180⟩,⟨(R u120 Z2072 120),(R (R Z7486 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z491,Z5608,Z491,Z491⟩,⟨Z1352,Z6528,Z1352,Z1352⟩,(R u124 Z2278 124),Z3619⟩,⟨⟨Z599,Z6008,Z599,Z599⟩,⟨(R u32 (R u29 Z1555 29) 32),(R (R Z6788 u16 16) u80 80),(R u32 (R u29 Z1555 29) 32),(R u32 (R u29 Z1555 29) 32)⟩,(R u113 Z2556 113),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4760 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z6064,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1737 u33 33),Z6856,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z221 65),(R (R Z5028 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,(R (R Z7409 u16 16) u80 80),Z1861,Z1861⟩,(R u62 Z2953 62)⟩,⟨⟨Z366,(R (R Z5435 u39 39) u103 103),Z366,Z366⟩,⟨(R u20 Z1207 20),Z6416,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2170,Z7572,Z2170,Z2170⟩,Z3372⟩,⟨⟨Z518,(R (R Z5692 u63 63) u127 127),Z518,Z518⟩,⟨Z1403,Z6580,Z1403,Z1403⟩,(R u109 Z2324 109),Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4839,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z776,(R (R Z6110 u16 16) u80 80),Z776,Z776⟩,⟨(R (R Z1787 u33 33) u39 39),Z6975,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2719 113)⟩,⟨⟨Z275,(R (R Z5114 u63 63) u127 127),Z275,Z275⟩,⟨(R Z1119 u30 30),Z6272,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1934,(R (R Z7437 u16 16) u80 80),Z1934,Z1934⟩,(R u124 Z3033 124)⟩,⟨⟨(R Z403 u80 80),Z5474,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1292 93),Z6458,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,Z7741,Z2198,Z2198⟩,Z3455⟩,⟨⟨Z550,(R (R (R (R Z5822 u39 39) u63 63) u103 103) u127 127),Z550,Z550⟩,⟨Z1442,Z6640,Z1442,Z1442⟩,(R (R u48 (R (R Z2459 u16 16) u46 46) 48) u64 64),Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4909,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z979,Z6146,Z979,Z979⟩,⟨Z1822,(R (R Z7173 u16 16) u80 80),Z1822,Z1822⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z294,(R (R (R (R Z5171 u39 39) u63 63) u103 103) u127 127),Z294,Z294⟩,⟨Z1146,(R (R Z6310 u16 16) u80 80),Z1146,Z1146⟩,⟨Z1972,(R (R Z7461 u16 16) u80 80),Z1972,Z1972⟩,(R u124 Z3092 124)⟩,⟨⟨Z472,(R (R Z5550 u63 63) u127 127),Z472,Z472⟩,⟨Z1335,Z6498,Z1335,Z1335⟩,Z2246,Z3566⟩,⟨⟨Z569,Z5982,Z569,Z569⟩,⟨(R u93 Z1493 93),Z6741,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2526 49),Z3824⟩⟩,⟨⟨⟨Z163,Z4970,Z163,Z163⟩,⟨(R u20 Z998 20),Z6192,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1838,(R (R Z7305 u16 16) u80 80),Z1838,Z1838⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z340,(R (R Z5269 u39 39) u103 103),Z340,Z340⟩,⟨Z1187,Z6354,Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z7495,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3318⟩,⟨⟨Z497,(R (R Z5616 u63 63) u127 127),Z497,Z497⟩,⟨Z1356,Z6540,Z1356,Z1356⟩,(R u124 Z2288 124),Z3635⟩,⟨⟨Z606,Z6020,Z606,Z606⟩,⟨(R u29 Z1567 29),Z6793,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2575,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z719 u80 80),Z6076,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1752,Z6887,Z1752,Z1752⟩,Z2628⟩,⟨⟨Z244,Z5036,Z244,Z244⟩,⟨(R u93 Z1083 93),Z6246,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1865,(R (R Z7415 u16 16) u80 80),Z1865,Z1865⟩,(R u124 Z2975 124)⟩,⟨⟨(R Z379 u16 16),Z5444,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u32 (R u20 Z1218 20) 32),Z6426,(R u32 (R u20 Z1218 20) 32),(R u32 (R u20 Z1218 20) 32)⟩,⟨Z2179,Z7612,Z2179,Z2179⟩,Z3382⟩,⟨⟨Z525,(R (R Z5760 u63 63) u127 127),Z525,Z525⟩,⟨Z1409,Z6592,Z1409,Z1409⟩,(R u109 Z2360 109),Z3733⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,Z6122,Z926,Z926⟩,⟨Z1799,(R (R Z7070 u16 16) u80 80),Z1799,Z1799⟩,(R u62 Z2751 62)⟩,⟨⟨Z282,Z5128,Z282,Z282⟩,⟨Z1128,Z6284,Z1128,Z1128⟩,⟨Z1943,(R (R Z7445 u16 16) u80 80),Z1943,Z1943⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5487 u39 39) u63 63) u103 103) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1310,Z6466,Z1310,Z1310⟩,Z2224,Z3462⟩,⟨⟨Z556,Z5956,Z556,Z556⟩,⟨(R u29 Z1473 29),Z6656,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2496 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4914,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z6156,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1826,(R (R Z7192 u16 16) u80 80),Z1826,Z1826⟩,(R u120 Z2867 120)⟩,⟨⟨Z298,Z5208,Z298,Z298⟩,⟨Z1154,(R (R Z6320 u16 16) u80 80),Z1154,Z1154⟩,⟨Z1976,(R (R Z7468 u16 16) u80 80),Z1976,Z1976⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z478,(R (R Z5558 u63 63) u127 127),Z478,Z478⟩,⟨Z1343,Z6506,Z1343,Z1343⟩,(R u48 Z2255 48),Z3595⟩,⟨⟨Z579,Z5990,Z579,Z579⟩,⟨(R u93 Z1497 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2531 49),Z3847⟩⟩,⟨⟨⟨Z178,Z4981,Z178,Z178⟩,⟨(R u20 Z1002 20),Z6200,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1848,Z7377,Z1848,Z1848⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨(R Z349 u103 103),(R (R Z5284 u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1193,Z6374,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z7516,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3323⟩,⟨⟨Z501,(R (R Z5626 u39 39) u103 103),Z501,Z501⟩,⟨Z1360,Z6548,Z1360,Z1360⟩,(R (R (R u45 Z2312 45) u46 46) u61 61),Z3642⟩,⟨⟨(R Z614 u80 80),Z6032,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6800,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u49 Z2579 49),Z4733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z6050,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z6818,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z190 u84 84),(R (R Z5001 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1007 20),Z6212,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1854,(R (R Z7402 u16 16) u80 80),Z1854,Z1854⟩,(R u49 Z2895 49)⟩,⟨⟨Z354,(R (R Z5297 u63 63) u127 127),Z354,Z354⟩,⟨Z1199,Z6402,Z1199,Z1199⟩,⟨Z2136,Z7533,Z2136,Z2136⟩,Z3337⟩,⟨⟨Z506,(R (R Z5671 u63 63) u127 127),Z506,Z506⟩,⟨Z1382,Z6562,Z1382,Z1382⟩,(R u109 Z2317 109),Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4805 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z747 u16 16),Z6090,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1760 u97 97),(R (R Z6936 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨Z258,Z5088,Z258,Z258⟩,⟨Z1105,Z6256,Z1105,Z1105⟩,⟨Z1870,(R (R Z7425 u16 16) u80 80),Z1870,Z1870⟩,(R u124 Z2988 124)⟩,⟨⟨Z391,(R (R Z5453 u63 63) u127 127),Z391,Z391⟩,⟨(R (R Z1248 u84 84) u96 96),Z6440,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2185,Z7660,Z2185,Z2185⟩,Z3422⟩,⟨⟨Z542,(R (R Z5773 u63 63) u127 127),Z542,Z542⟩,⟨(R u32 Z1414 32),Z6606,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 (R u45 Z2383 45) 48),Z3758⟩⟩,⟨⟨⟨Z88,(R (R Z4868 u39 39) u103 103),Z88,Z88⟩,⟨(R (R Z932 u81 81) u84 84),Z6132,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z7084,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2770⟩,⟨⟨Z287,(R (R Z5149 u39 39) u103 103),Z287,Z287⟩,⟨Z1138,(R (R Z6296 u16 16) u80 80),Z1138,Z1138⟩,⟨Z1957,(R (R Z7453 u16 16) u80 80),Z1957,Z1957⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z455,(R (R Z5513 u39 39) u103 103),Z455,Z455⟩,⟨Z1321,Z6478,Z1321,Z1321⟩,Z2237,Z3506⟩,⟨⟨Z561,Z5966,Z561,Z561⟩,⟨(R u93 Z1486 93),Z6668,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2508 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4957,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z991 20),Z6172,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1831,(R (R Z7199 u16 16) u80 80),Z1831,Z1831⟩,(R u120 Z2873 120)⟩,⟨⟨(R Z322 u39 39),Z5229,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1175,(R (R Z6330 u16 16) u80 80),Z1175,Z1175⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7477 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z486,(R (R Z5576 u63 63) u127 127),Z486,Z486⟩,⟨Z1349,Z6518,Z1349,Z1349⟩,Z2272,Z3616⟩,⟨⟨(R Z591 u16 16),Z6002,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z6785 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2552 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4750 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z6058,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1734 u33 33),Z6833,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2612 113)⟩,⟨⟨Z194,(R (R Z5021 u39 39) u103 103),Z194,Z194⟩,⟨Z1042,Z6224,Z1042,Z1042⟩,⟨Z1858,(R (R Z7406 u16 16) u80 80),Z1858,Z1858⟩,Z2942⟩,⟨⟨Z360,Z5431,Z360,Z360⟩,⟨(R u32 Z1203 32),Z6410,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,Z7567,Z2156,Z2156⟩,Z3352⟩,⟨⟨Z510,(R (R Z5680 u39 39) u103 103),Z510,Z510⟩,⟨Z1395,Z6574,Z1395,Z1395⟩,(R u109 Z2321 109),Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4825 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z6102,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,(R (R Z6940 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2682 49)⟩,⟨⟨Z267,Z5103,Z267,Z267⟩,⟨Z1114,Z6266,Z1114,Z1114⟩,⟨(R u109 Z1917 109),(R (R Z7432 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z400 u80 80),Z5467,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1281 93),Z6452,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z7706,Z2189,Z2189⟩,Z3451⟩,⟨⟨Z546,(R (R (R (R Z5795 u39 39) u63 63) u103 103) u127 127),Z546,Z546⟩,⟨(R u32 (R u20 Z1424 20) 32),Z6630,(R u32 (R u20 Z1424 20) 32),(R u32 (R u20 Z1424 20) 32)⟩,(R u48 Z2440 48),Z3762⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4882 u39 39) u63 63) u103 103) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z941 20),Z6140,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,Z7092,Z1819,Z1819⟩,Z2779⟩,⟨⟨Z291,(R (R Z5164 u63 63) u127 127),Z291,Z291⟩,⟨Z1143,(R (R Z6304 u16 16) u80 80),Z1143,Z1143⟩,⟨Z1966,(R (R Z7457 u16 16) u80 80),Z1966,Z1966⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z466,(R (R Z5531 u63 63) u127 127),Z466,Z466⟩,⟨(R Z1328 u30 30),Z6488,(R Z1328 u30 30),(R Z1328 u30 30)⟩,Z2241,Z3536⟩,⟨⟨Z565,Z5974,Z565,Z565⟩,⟨(R u93 Z1490 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2523 49),Z3818⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4965 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z995 20),Z6184,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1835,(R (R Z7298 u16 16) u80 80),Z1835,Z1835⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z331,(R (R Z5246 u63 63) u127 127),Z331,Z331⟩,⟨Z1181,(R (R Z6342 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u120 Z2075 120),Z7489,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z492,(R (R Z5609 u39 39) u103 103),Z492,Z492⟩,⟨Z1353,Z6534,Z1353,Z1353⟩,(R u124 Z2282 124),Z3620⟩,⟨⟨Z600,Z6012,Z600,Z600⟩,⟨(R u32 (R u29 Z1556 29) 32),(R (R Z6789 u16 16) u80 80),(R u32 (R u29 Z1556 29) 32),(R u32 (R u29 Z1556 29) 32)⟩,(R u113 Z2557 113),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4767 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z6068,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1749,Z6863,Z1749,Z1749⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z5029 u39 39) u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z6238,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,(R (R Z7411 u16 16) u80 80),Z1862,Z1862⟩,(R u62 Z2964 62)⟩,⟨⟨Z369,Z5436,Z369,Z369⟩,⟨(R u32 Z1209 32),Z6420,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2171,Z7581,Z2171,Z2171⟩,Z3373⟩,⟨⟨Z519,(R (R Z5697 u63 63) u127 127),Z519,Z519⟩,⟨Z1406,Z6584,Z1406,Z1406⟩,(R u109 Z2325 109),Z3725⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4841 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,Z6114,Z883,Z883⟩,⟨(R (R Z1788 u33 33) u39 39),Z7039,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,Z2731⟩,⟨⟨Z276,Z5117,Z276,Z276⟩,⟨(R Z1120 u30 30),Z6278,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z1936,(R (R Z7438 u16 16) u80 80),Z1936,Z1936⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z404 u80 80),Z5475,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1293 93),Z6460,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z7748,Z2199,Z2199⟩,Z3456⟩,⟨⟨Z551,(R (R (R (R Z5827 u39 39) u63 63) u103 103) u127 127),Z551,Z551⟩,⟨(R u124 Z1443 124),Z6642,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R u48 (R (R Z2461 u16 16) u46 46) 48) u64 64),Z3767⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4911,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,Z6148,Z980,Z980⟩,⟨Z1823,(R (R Z7188 u16 16) u80 80),Z1823,Z1823⟩,(R u120 Z2817 120)⟩,⟨⟨Z295,Z5172,Z295,Z295⟩,⟨Z1147,(R (R Z6312 u16 16) u80 80),Z1147,Z1147⟩,⟨Z1973,(R (R Z7462 u16 16) u80 80),Z1973,Z1973⟩,(R u124 Z3093 124)⟩,⟨⟨Z475,(R (R Z5551 u39 39) u103 103),Z475,Z475⟩,⟨Z1336,Z6500,Z1336,Z1336⟩,(R u48 Z2247 48),Z3575⟩,⟨⟨Z573,Z5984,Z573,Z573⟩,⟨(R u93 Z1494 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2527 49),Z3830⟩⟩,⟨⟨⟨Z172,(R (R Z4971 u39 39) u103 103),Z172,Z172⟩,⟨(R u20 Z999 20),Z6194,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1845,Z7311,Z1845,Z1845⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z343,(R (R Z5276 u63 63) u127 127),Z343,Z343⟩,⟨Z1190,Z6358,Z1190,Z1190⟩,⟨(R u45 Z2095 45),Z7501,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3319⟩,⟨⟨Z498,(R (R Z5617 u39 39) u103 103),Z498,Z498⟩,⟨Z1357,Z6542,Z1357,Z1357⟩,(R Z2290 u112 112),Z3637⟩,⟨⟨Z611,Z6022,Z611,Z611⟩,⟨(R u93 Z1590 93),Z6794,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4776 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z720 u80 80),Z6078,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1753,Z6894,Z1753,Z1753⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z247,(R (R Z5041 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1091 u81 81),Z6248,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1866,(R (R Z7416 u16 16) u80 80),Z1866,Z1866⟩,(R u124 Z2976 124)⟩,⟨⟨Z380,Z5445,Z380,Z380⟩,⟨Z1230,Z6428,Z1230,Z1230⟩,⟨Z2180,Z7633,Z2180,Z2180⟩,Z3385⟩,⟨⟨Z531,(R (R Z5761 u39 39) u103 103),Z531,Z531⟩,⟨Z1410,Z6594,Z1410,Z1410⟩,(R u109 Z2362 109),Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4860 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z6124,Z927,Z927⟩,⟨Z1800,(R (R Z7073 u16 16) u80 80),Z1800,Z1800⟩,(R u62 Z2754 62)⟩,⟨⟨Z283,(R (R Z5130 u39 39) u103 103),Z283,Z283⟩,⟨Z1132,Z6286,Z1132,Z1132⟩,⟨(R Z1948 u46 46),(R (R Z7447 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u1 Z420 1),Z5488,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1311,Z6468,Z1311,Z1311⟩,Z2229,Z3464⟩,⟨⟨Z557,Z5958,Z557,Z557⟩,⟨(R u29 Z1474 29),Z6658,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2499 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4915,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z6158,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1827,(R (R Z7193 u16 16) u80 80),Z1827,Z1827⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z299,(R (R Z5214 u39 39) u103 103),Z299,Z299⟩,⟨Z1155,(R (R Z6322 u16 16) u80 80),Z1155,Z1155⟩,⟨Z2030,(R (R Z7472 u16 16) u80 80),Z2030,Z2030⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z481,(R (R Z5559 u39 39) u103 103),Z481,Z481⟩,⟨Z1344,Z6508,Z1344,Z1344⟩,(R u48 Z2260 48),Z3596⟩,⟨⟨Z580,Z5992,Z580,Z580⟩,⟨(R u93 Z1498 93),(R (R Z6781 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2532 49),Z3848⟩⟩,⟨⟨⟨Z180,(R (R Z4983 u39 39) u103 103),Z180,Z180⟩,⟨(R u20 Z1003 20),Z6202,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1849,(R (R Z7398 u16 16) u80 80),Z1849,Z1849⟩,(R u120 Z2885 120)⟩,⟨⟨(R Z350 u103 103),(R (R Z5285 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1195,Z6378,Z1195,Z1195⟩,⟨(R u109 Z2116 109),Z7522,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3324⟩,⟨⟨Z502,(R (R (R (R Z5631 u39 39) u63 63) u103 103) u127 127),Z502,Z502⟩,⟨Z1363,Z6552,Z1363,Z1363⟩,(R u109 Z2313 109),Z3644⟩,⟨⟨Z615,Z6034,Z615,Z615⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z6806,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,(R u49 Z2587 49),Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4743 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z6052,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z6822,Z1712,Z1712⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z191 u84 84),(R (R Z5013 u39 39) u103 103),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z1008 20),Z6216,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1855,(R (R Z7403 u16 16) u80 80),Z1855,Z1855⟩,(R u49 Z2902 49)⟩,⟨⟨Z356,(R (R Z5302 u63 63) u127 127),Z356,Z356⟩,⟨Z1200,Z6404,Z1200,Z1200⟩,⟨Z2150,Z7537,Z2150,Z2150⟩,Z3339⟩,⟨⟨Z507,(R (R Z5672 u39 39) u103 103),Z507,Z507⟩,⟨Z1388,Z6564,Z1388,Z1388⟩,(R u109 Z2318 109),Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4812 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z748 u16 16),Z6092,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1761 u97 97),(R (R Z6937 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u120 Z2666 120)⟩,⟨⟨Z261,Z5093,Z261,Z261⟩,⟨Z1107,Z6258,Z1107,Z1107⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z7427 u16 16) u80 80),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2992⟩,⟨⟨Z392,Z5464,Z392,Z392⟩,⟨Z1254,Z6442,Z1254,Z1254⟩,⟨Z2186,Z7661,Z2186,Z2186⟩,Z3424⟩,⟨⟨Z543,(R (R Z5778 u63 63) u127 127),Z543,Z543⟩,⟨Z1416,Z6608,Z1416,Z1416⟩,(R u48 (R u45 Z2386 45) 48),Z3759⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4875 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6134,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z7085,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u120 Z2772 120)⟩,⟨⟨Z288,Z5150,Z288,Z288⟩,⟨Z1139,(R (R Z6298 u16 16) u80 80),Z1139,Z1139⟩,⟨Z1962,(R (R Z7454 u16 16) u80 80),Z1962,Z1962⟩,(R u124 Z3086 124)⟩,⟨⟨Z459,(R (R Z5520 u63 63) u127 127),Z459,Z459⟩,⟨Z1322,Z6480,Z1322,Z1322⟩,Z2238,Z3512⟩,⟨⟨Z562,Z5968,Z562,Z562⟩,⟨(R u93 Z1487 93),Z6676,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2511 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4958 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z992 20),(R (R Z6174 u16 16) u80 80),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1832,(R (R Z7200 u16 16) u80 80),Z1832,Z1832⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R Z323 u39 39),(R (R Z5234 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1177,(R (R Z6332 u16 16) u80 80),Z1177,Z1177⟩,⟨(R u120 Z2068 120),(R (R Z7481 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z488,(R (R Z5590 u39 39) u103 103),Z488,Z488⟩,⟨Z1350,Z6520,Z1350,Z1350⟩,(R u124 Z2276 124),Z3617⟩,⟨⟨Z593,Z6004,Z593,Z593⟩,⟨Z1553,(R (R Z6786 u16 16) u80 80),Z1553,Z1553⟩,(R u113 Z2554 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z671,Z6060,Z671,Z671⟩,⟨(R Z1735 u33 33),Z6841,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u1 Z195 1),Z5022,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z6226,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R (R Z7407 u16 16) u80 80),Z1859,Z1859⟩,Z2946⟩,⟨⟨Z363,Z5433,Z363,Z363⟩,⟨Z1204,Z6412,Z1204,Z1204⟩,⟨(R Z2158 u46 46),Z7570,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3355⟩,⟨⟨Z511,(R (R Z5681 u39 39) u103 103),Z511,Z511⟩,⟨Z1396,Z6576,Z1396,Z1396⟩,(R u109 Z2322 109),Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4830 u39 39) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),Z6106,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1785,(R (R Z6941 u16 16) u80 80),Z1785,Z1785⟩,(R u49 Z2687 49)⟩,⟨⟨Z269,(R (R Z5107 u39 39) u103 103),Z269,Z269⟩,⟨(R Z1116 u30 30),Z6268,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R (R Z1920 u97 97) u103 103),(R (R Z7435 u16 16) u80 80),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u124 Z3028 124)⟩,⟨⟨(R Z401 u80 80),(R (R Z5472 u63 63) u127 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1286 93),Z6454,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2193,Z7712,Z2193,Z2193⟩,Z3452⟩,⟨⟨Z547,(R (R Z5801 u63 63) u127 127),Z547,Z547⟩,⟨(R u32 Z1425 32),Z6632,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4888 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z955,Z6142,Z955,Z955⟩,⟨Z1820,Z7111,Z1820,Z1820⟩,(R Z2785 u126 126)⟩,⟨⟨Z292,(R (R Z5165 u39 39) u103 103),Z292,Z292⟩,⟨Z1144,(R (R Z6306 u16 16) u80 80),Z1144,Z1144⟩,⟨Z1969,(R (R Z7458 u16 16) u80 80),Z1969,Z1969⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z470,Z5542,Z470,Z470⟩,⟨(R Z1330 u30 30),Z6494,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2242,Z3553⟩,⟨⟨Z567,Z5978,Z567,Z567⟩,⟨(R u93 Z1491 93),Z6724,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2524 49),Z3821⟩⟩,⟨⟨⟨Z141,Z4966,Z141,Z141⟩,⟨(R u20 Z996 20),Z6186,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1836,(R (R Z7300 u16 16) u80 80),Z1836,Z1836⟩,(R u120 Z2878 120)⟩,⟨⟨Z332,(R (R Z5250 u39 39) u103 103),Z332,Z332⟩,⟨Z1184,(R (R Z6344 u16 16) u80 80),Z1184,Z1184⟩,⟨(R (R Z2078 u103 103) u112 112),Z7490,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z495,Z5610,Z495,Z495⟩,⟨Z1354,Z6536,Z1354,Z1354⟩,Z2283,Z3632⟩,⟨⟨Z601,Z6016,Z601,Z601⟩,⟨(R u29 Z1564 29),(R (R Z6790 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4769,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z714,Z6070,Z714,Z714⟩,⟨Z1750,Z6867,Z1750,Z1750⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5030 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z6242,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R (R Z7412 u16 16) u80 80),Z1863,Z1863⟩,(R u62 Z2965 62)⟩,⟨⟨Z372,Z5437,Z372,Z372⟩,⟨(R u32 (R u20 Z1212 20) 32),Z6422,(R u32 (R u20 Z1212 20) 32),(R u32 (R u20 Z1212 20) 32)⟩,⟨Z2176,Z7582,Z2176,Z2176⟩,Z3375⟩,⟨⟨Z522,(R (R Z5753 u39 39) u103 103),Z522,Z522⟩,⟨Z1407,Z6586,Z1407,Z1407⟩,(R u109 Z2326 109),Z3726⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4842,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z894 20),Z6118,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1789 u33 33),Z7054,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2734⟩,⟨⟨Z277,(R (R Z5119 u39 39) u103 103),Z277,Z277⟩,⟨Z1122,Z6280,Z1122,Z1122⟩,⟨Z1937,(R (R Z7442 u16 16) u80 80),Z1937,Z1937⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z405 u80 80),(R (R Z5480 u63 63) u127 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1299 93),Z6462,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z7776,Z2209,Z2209⟩,Z3458⟩,⟨⟨Z554,(R (R Z5842 u63 63) u127 127),Z554,Z554⟩,⟨(R u124 Z1449 124),Z6644,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u49 Z2490 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4912,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z981,Z6152,Z981,Z981⟩,⟨Z1824,(R (R Z7190 u16 16) u80 80),Z1824,Z1824⟩,(R u120 Z2820 120)⟩,⟨⟨Z296,(R (R Z5177 u63 63) u127 127),Z296,Z296⟩,⟨Z1148,(R (R Z6314 u16 16) u80 80),Z1148,Z1148⟩,⟨Z1974,(R (R Z7463 u16 16) u80 80),Z1974,Z1974⟩,(R u124 Z3094 124)⟩,⟨⟨Z476,Z5552,Z476,Z476⟩,⟨Z1341,Z6502,Z1341,Z1341⟩,(R u48 Z2249 48),Z3589⟩,⟨⟨Z574,Z5986,Z574,Z574⟩,⟨(R u93 Z1495 93),Z6772,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2528 49),Z3842⟩⟩,⟨⟨⟨Z174,Z4972,Z174,Z174⟩,⟨(R u20 Z1000 20),Z6196,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1846,Z7313,Z1846,Z1846⟩,(R u120 Z2882 120)⟩,⟨⟨Z347,(R (R Z5277 u39 39) u103 103),Z347,Z347⟩,⟨Z1191,Z6362,Z1191,Z1191⟩,⟨(R u45 Z2096 45),Z7505,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3320⟩,⟨⟨Z499,(R (R Z5624 u63 63) u127 127),Z499,Z499⟩,⟨Z1358,Z6544,Z1358,Z1358⟩,(R u45 Z2302 45),Z3639⟩,⟨⟨(R Z612 u80 80),Z6024,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1591 93),Z6795,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2577 49),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4783 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z721 u80 80),Z6080,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1755,(R (R Z6932 u16 16) u80 80),Z1755,Z1755⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨Z249,(R (R Z5046 u63 63) u127 127),Z249,Z249⟩,⟨Z1095,Z6250,Z1095,Z1095⟩,⟨Z1867,(R (R Z7417 u16 16) u80 80),Z1867,Z1867⟩,Z2982⟩,⟨⟨Z382,(R (R Z5446 u39 39) u103 103),Z382,Z382⟩,⟨(R u120 Z1231 120),Z6432,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2182,Z7635,Z2182,Z2182⟩,Z3395⟩,⟨⟨Z536,(R (R Z5762 u39 39) u103 103),Z536,Z536⟩,⟨Z1411,Z6596,Z1411,Z1411⟩,(R u109 Z2364 109),Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z929,Z6126,Z929,Z929⟩,⟨Z1811,(R (R Z7074 u16 16) u80 80),Z1811,Z1811⟩,(R Z2757 u56 56)⟩,⟨⟨Z284,Z5131,Z284,Z284⟩,⟨Z1133,Z6288,Z1133,Z1133⟩,⟨Z1951,(R (R Z7448 u16 16) u80 80),Z1951,Z1951⟩,(R u124 Z3081 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5493 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,Z6470,Z1315,Z1315⟩,Z2232,Z3467⟩,⟨⟨Z558,Z5960,Z558,Z558⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z6660,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4920 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6162,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1828,(R (R Z7194 u16 16) u80 80),Z1828,Z1828⟩,(R u120 Z2870 120)⟩,⟨⟨Z300,Z5215,Z300,Z300⟩,⟨Z1158,(R (R Z6324 u16 16) u80 80),Z1158,Z1158⟩,⟨(R u48 Z2041 48),(R (R Z7474 u16 16) u80 80),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u124 Z3098 124)⟩,⟨⟨Z482,(R (R Z5560 u39 39) u103 103),Z482,Z482⟩,⟨Z1345,Z6510,Z1345,Z1345⟩,(R Z2266 u60 60),Z3613⟩,⟨⟨Z581,Z5996,Z581,Z581⟩,⟨(R u93 Z1499 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2549 113),Z3850⟩⟩,⟨⟨⟨Z182,(R (R Z4990 u63 63) u127 127),Z182,Z182⟩,⟨(R u20 Z1004 20),Z6206,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1850,(R (R Z7399 u16 16) u80 80),Z1850,Z1850⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R Z351 u103 103),(R (R Z5286 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1196,Z6382,Z1196,Z1196⟩,⟨(R u109 Z2121 109),Z7524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3326⟩,⟨⟨Z503,(R (R Z5637 u63 63) u127 127),Z503,Z503⟩,⟨Z1368,Z6556,Z1368,Z1368⟩,(R u109 Z2314 109),Z3645⟩,⟨⟨(R Z616 u80 80),Z6036,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6807,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u49 Z2588 49),Z4736⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28109 ok28109)
