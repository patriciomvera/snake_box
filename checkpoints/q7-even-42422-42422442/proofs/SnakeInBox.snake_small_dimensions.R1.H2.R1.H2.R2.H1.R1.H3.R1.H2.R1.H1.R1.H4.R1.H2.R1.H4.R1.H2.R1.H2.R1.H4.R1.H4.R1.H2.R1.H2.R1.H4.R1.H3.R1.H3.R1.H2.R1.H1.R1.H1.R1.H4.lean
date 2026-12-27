import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s37229 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 1044912086343876620) (lf 57349)) (node (lf 15369347237) (lf 900814488306286608) (lf 118753162035268) (lf 15369347237)) (node (lf 14430036103) (lf 138551351476276) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 101158828245019) (lf 7986815079) (lf 7986815079))) (node (node (lf 4899086345) (lf 100060054863888) (lf 828743699055116308) (lf 4899086345)) (node (lf 846771849111306380) (lf 6420241642551826022428) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129757137707148) (lf 7822338331533634011208) (lf 129757137707148) (lf 129757137707148)) (node (lf 7449960495) (lf 1130538759688732742) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035389090457605750792) (lf 918828892922937388) (lf 1107967979624628246) (lf 10035389090457605750792)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 1130484879725854732) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986815033) (lf 8707529810309797806088) (lf 7986815033) (lf 7986815033))) (node (node (lf 5973155849) (lf 963880277192015939) (lf 1107976775717486630) (lf 5973155849)) (node (lf 2056371) (lf 138551351410732) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1130531059751780372) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 639588116121894924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3539287) (lf 9076473702282449567758) (lf 1597579)) (node (lf 15503581351) (lf 918833285130780688) (lf 1062958370958999622) (lf 15503581351)) (node (lf 57730333745221) (lf 131956429193268) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 138005084799024) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626571) (lf 16911982608) (lf 1044916484390289428) (lf 42332338626571)) (node (lf 91276186993368266130636814) (lf 6715425576528734748700) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010118275088) (lf 131956429389900) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16175186152) (lf 1071975468972752984) (lf 16175186152) (lf 16175186152))) (node (node (lf 46732801187861) (lf 123158389964846) (lf 6789149506826970382372) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 1008906382692761630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 1044920335097200652) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664527037) (lf 7305658325498614562824) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 33537050976269) (lf 963886874261880899) (lf 1071957873766367280) (lf 33537050976269)) (node (lf 12684992669) (lf 138553498894380) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130512368188047382) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 8781316788803793485836) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000343173) (lf 3195245) (lf 972855590743572494) (lf 10000343173)) (node (lf 15637880969) (lf 117660629778448) (lf 1062977062656868432) (lf 15637880969)) (node (lf 127556839325832) (lf 1080976072969388086) (lf 127556839325832) (lf 127556839325832)) (node (lf 15906726059) (lf 1130534360702631992) (lf 15906726059) (lf 15906726059))) (node (node (lf 918820095354028164) (lf 123155771580444) (lf 9076843000750429503508) (lf 918820095354028164)) (node (lf 167129056133136) (lf 954868684588482588) (lf 167129056133136) (lf 167129056133136)) (node (lf 64327403610181) (lf 698140414741495816) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 1108016360619688046) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563219) (lf 900827140072210486) (lf 1098968476816900132) (lf 2080563219)) (node (lf 9076653869361651925158) (lf 1008918477320847390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622493385) (lf 137998239301646) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 8707691939896383438856) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777399822) (lf 16913268899) (lf 129749620490288) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 963875885051199534) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 90170355908644) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 8560027917512914272268) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 675621311187435540) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 138552692867088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 138551888445512) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823949) (lf 138005084799044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745222791) (lf 954849988058832926) (lf 82467935879190) (lf 11745222791)) (node (lf 64325255864357) (lf 1080980469271134236) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098997070630109332) (lf 972862740790706184) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 135805995245751) (lf 5534662808028219293704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145159) (lf 117660630409302) (lf 9076689887159191650340) (lf 118209782145159)) (node (lf 499763) (lf 7822230229749414133804) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 698140415546802196) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 9002902895471056437256) (lf 3408145) (lf 3408145))) (node (node (lf 15033958556) (lf 131951864545296) (lf 8560181064089500958776) (lf 15033958556)) (node (lf 97926681079912863791333380) (lf 131956429144110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 137999849914406) (lf 7047258181) (lf 7047258181)) (node (lf 3342661) (lf 828739302619283468) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 8560262104693537964044) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 123156845395984) (lf 134148203872324) (lf 99517413499013)) (node (lf 48933166964805) (lf 1080973873811882036) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 16844881968) (lf 7449927751) (lf 7449927751))) (node (node (lf 109960357789828) (lf 112155286855696) (lf 972858889278455828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 7379472334386467536924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845511) (lf 1135019269705793608) (lf 16040845511) (lf 16040845511)) (node (lf 132507192090799) (lf 138004279394384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 123158389948460) (lf 972859988790345750) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 864790095105261598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 76969035390988) (lf 122610110881991) (lf 122610110881991)) (node (lf 958521) (lf 675614715459846152) (lf 958521) (lf 958521))) (node (node (lf 1261056277933637640) (lf 131954817695811) (lf 891803991053746214) (lf 1261056277933637640)) (node (lf 9224227824150015983770) (lf 1008916279237083180) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 1098963531162615828) (lf 16980386013) (lf 16980386013)) (node (lf 3490079) (lf 9076437672385918910476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3473755) (lf 738668408778031118) (lf 1089541)) (node (lf 127005875364007) (lf 138550545121296) (lf 8560262136579375169606) (lf 127005875364007)) (node (lf 48933703852041) (lf 918839889314283574) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 138001057873976) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42334217707533) (lf 878297595318222876) (lf 1107966880113000468) (lf 42334217707533)) (node (lf 105015105872015) (lf 1008905283046899740) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839167571) (lf 1080981572540874836) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 1071984265065775208) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 7969741127546529169444) (lf 117110136283283)) (node (lf 135802102669491) (lf 918839887703670814) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 1098963530625744908) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548160517701820) (lf 9076545756577952743432) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164998020038606860) (lf 131955623100483) (lf 5369266224) (lf 10478164998020038606860)) (node (lf 1564735) (lf 1008905284254859310) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 1044920335768289302) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 7305586270103599759372) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 9076626824669780443150) (lf 11074183301)) (node (lf 1044936279761125512) (lf 918844280247222288) (lf 1099008059235991632) (lf 1044936279761125512)) (node (lf 1663051) (lf 1135023666544410678) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 108862053597252) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 131951864864796) (lf 738672805482364950) (lf 918828892453707908)) (node (lf 3557187603) (lf 138551351279644) (lf 3557187603) (lf 3557187603)) (node (lf 102762089264516544363790356) (lf 1130494775062216712) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 5460866824533992112136) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838725143) (lf 123157516673078) (lf 828752496758816804) (lf 5838725143)) (node (lf 9076653868811560468630) (lf 1080980469405351966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866671304) (lf 137998239399950) (lf 123159866671304) (lf 123159866671304)) (node (lf 3178761) (lf 74772159954952) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 16913399875) (lf 1062968266563715120) (lf 14966579351)) (node (lf 106115624304824) (lf 7527172397661583638574) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 137999715794980) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 8560036924712169029644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 7969669061156398088212) (lf 13355786375)) (node (lf 59926672416805) (lf 16107962384) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 131955087114316) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 138001997496390) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854093) (lf 123155906060318) (lf 828744799372115990) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 1135024764311224348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1062934733338279944) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928128694) (lf 7305550239107557474312) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 963870385950048390) (lf 15033983168) (lf 1071946878650286116) (lf 963870385950048390)) (node (lf 11584834534455200006170) (lf 864791195556429868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 1062924286098538504) (lf 3277079) (lf 3277079))) (node (node (lf 1351843) (lf 105563719712784) (lf 1098979471933440056) (lf 1351843)) (node (lf 56630687899719) (lf 7379517383576880857140) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 137999850012710) (lf 7315693605) (lf 7315693605)) (node (lf 3260743) (lf 9076626823570268815372) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 9076861010750892507148) (lf 1335429)) (node (lf 56628540203047) (lf 918829986595848208) (lf 1098997064119550020) (lf 56628540203047)) (node (lf 57729796874311) (lf 1080976072835170356) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 16844980272) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 117653516083216) (lf 828743700665794580) (lf 9597722763)) (node (lf 26941189349391) (lf 1008900885000323100) (lf 26941189349391) (lf 26941189349391)) (node (lf 130856783528134) (lf 1008923977697640520) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 138004682096720) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 138551552737324) (lf 1107967979624726550) (lf 14161207443)) (node (lf 65424767508519) (lf 1008905283181117470) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 85221546950668) (lf 119311441649815) (lf 119311441649815)) (node (lf 860249) (lf 8559964864919107715080) (lf 860249) (lf 860249))) (node (node (lf 253979) (lf 963882476215304259) (lf 1062940778772955174) (lf 253979)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 747682760361295894) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 666609713886167052) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 8560027918612425900046) (lf 4630585349)) (node (lf 11208532105) (lf 954863182198259728) (lf 9076843028238220197958) (lf 11208532105)) (node (lf 99135754527523827993837576) (lf 131954281726006) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16175145189) (lf 138001057972280) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049483) (lf 900805692213190684) (lf 9076689878363098628116) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 7379517370382741323804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 138553499238486) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 1108013062084804712) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 123157383241780) (lf 828752495148138532) (lf 117110136283269)) (node (lf 101717107859607) (lf 131954281529374) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 1130485979371716622) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 74772159791112) (lf 3162371) (lf 3162371))) (node (node (lf 12684861581) (lf 131955757334595) (lf 130849266237488) (lf 12684861581)) (node (lf 4228243487) (lf 7379517380278345973806) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095064) (lf 1071941933532561430) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178801) (lf 9076473701182937939980) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 8560181040999756775438) (lf 1543577607)) (node (lf 3154485291) (lf 138551887462416) (lf 9076843038133824847960) (lf 3154485291)) (node (lf 1925323) (lf 131956429209654) (lf 1925323) (lf 1925323)) (node (lf 13429720636300764741676) (lf 118757658394692) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9961376916589078724614) (lf 774708756708950046) (lf 8560027923010472411158) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 1080973872201269276) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 1130504670667014152) (lf 134704738771155) (lf 134704738771155)) (node (lf 1103514964915290292) (lf 630578717843881992) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 109964048269347) (lf 891802890871013412) (lf 47832447049751)) (node (lf 466999) (lf 1135024764445442078) (lf 466999) (lf 466999)) (node (lf 761883) (lf 1130531059349127182) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 1071931485487398920) (lf 3326217) (lf 3326217))) (node (node (lf 12953313437) (lf 810733698323546128) (lf 891813885987291192) (lf 12953313437)) (node (lf 680003) (lf 1008918478394589230) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 76971183046668) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 94568939094032) (lf 738671707312914452) (lf 11208417415)) (node (lf 90673421184014633310388236) (lf 6641539521041959993372) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939107644646129676) (lf 131955623985236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 1130531063107223622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398543) (lf 138549068849182) (lf 8707691947592964833302) (lf 44533509398543)) (node (lf 134702591025331) (lf 6715389548831227346974) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 1098963530357309448) (lf 47834326425623) (lf 47834326425623)) (node (lf 974965) (lf 5534689829625983565832) (lf 974965) (lf 974965))) (node (node (lf 3825393685) (lf 16913006755) (lf 8707836070477622345764) (lf 3825393685)) (node (lf 1548443) (lf 1008906383632285740) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130504671472320532) (lf 1728715) (lf 1728715)) (node (lf 3490073) (lf 8560262102494514708488) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 963857187447488528) (lf 9076861034940148318264) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1080963978207084596) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906709733) (lf 1130531060959739942) (lf 15906709733) (lf 15906709733)) (node (lf 3408201) (lf 1062926485121695756) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 666610815545278478) (lf 1335431)) (node (lf 10847144912192639614982) (lf 138550142418960) (lf 1108013059601662020) (lf 10847144912192639614982)) (node (lf 57729259986953) (lf 1135023666410192948) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 138004279394352) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 16107462672) (lf 9002839851673342902292) (lf 13624270987)) (node (lf 61026184060943) (lf 6715398554930970476572) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783495310) (lf 1008922878454431820) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507124990184) (lf 138005219033168) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 46731190509587) (lf 900827139535339566) (lf 9076861016248450646038) (lf 46731190509587)) (node (lf 65424633159703) (lf 7379517371482252951582) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 85221547048972) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872483031964266987576) (lf 738665108900970504) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 1302683) (lf 131955086164035) (lf 891813885987192880) (lf 1302683)) (node (lf 16980123837) (lf 1080980470344876076) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1130504671606538262) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 666609716033650700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 747675606690611214) (lf 2483200005)) (node (lf 15637733513) (lf 138550679355408) (lf 1062968266563715152) (lf 15637733513)) (node (lf 128106595147913) (lf 1080973873946099766) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1130531062167699512) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 1107966880113098772) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 1080963976596471836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 698134917183275016) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 1108015261108060268) (lf 7852564533) (lf 7852564533))) (node (node (lf 954862087049461892) (lf 138550545244212) (lf 972867685371478052) (lf 954862087049461892)) (node (lf 135801968418967) (lf 1008916278297559070) (lf 135801968418967) (lf 135801968418967)) (node (lf 729161) (lf 85221681004558) (lf 729161) (lf 729161)) (node (lf 3293443) (lf 7305739390291907379208) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 16107962531) (lf 1062958370958917680) (lf 1302559)) (node (lf 12953575599) (lf 1080963977804431406) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 747687708499165220) (lf 843843) (lf 843843)) (node (lf 3375413) (lf 738667309266403340) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3539321) (lf 1071934784022380558) (lf 2617368583)) (node (lf 11611234443) (lf 138552155930640) (lf 9076897090125446414440) (lf 11611234443)) (node (lf 42336231399437) (lf 954873085050912840) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 129752774836292) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480971) (lf 105564056305694) (lf 747680006079299606) (lf 10671480971)) (node (lf 8929043885775664726162) (lf 1008918477186629660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771093) (lf 1130512367248523272) (lf 134704738771093) (lf 134704738771093)) (node (lf 974903) (lf 630578719991365640) (lf 974903) (lf 974903))) (node (node (lf 118209782145171) (lf 112163072270412) (lf 891802891542118436) (lf 118209782145171)) (node (lf 12953526455) (lf 1008901985585709100) (lf 12953526455) (lf 12953526455)) (node (lf 679963) (lf 1098963530759962638) (lf 679963) (lf 679963)) (node (lf 3244301) (lf 7969885227341442498568) (lf 3244301) (lf 3244301))) (node (node (lf 12886196380) (lf 918820090991050768) (lf 1062950674377506872) (lf 12886196380)) (node (lf 46734412161093) (lf 1080980470479093806) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 91269867372582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1098955282677366796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 107214061027344) (lf 9002749779680795328532) (lf 1122313)) (node (lf 130303739125925) (lf 7822131141761518780444) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960038027404) (lf 138552827969622) (lf 120960038027404) (lf 120960038027404)) (node (lf 9298240007368015970476) (lf 1130534361642156102) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44533509398537) (lf 819749701120606252) (lf 82468741349398) (lf 44533509398537)) (node (lf 101716973625493) (lf 7822194193255813709854) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 639588114712608780) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974953) (lf 7305577260705321746440) (lf 974953) (lf 974953))) (node (node (lf 5973155863) (lf 918844280247222339) (lf 9076861023945032040484) (lf 5973155863)) (node (lf 1564827) (lf 918839888643194924) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 85222083919892) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 9076842994153359736840) (lf 3440925) (lf 3440925))) (node (node (lf 10773348927598900822020) (lf 783720896249823248) (lf 1062958370958917700) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 954868686199095348) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1098969578946330662) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 8707754992490189996044) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 1062926485121794060) (lf 90117)) (node (lf 12148056197) (lf 918828887084204048) (lf 127550328799300) (lf 12148056197)) (node (lf 8486466154191170060422) (lf 7527172400960118521908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 101165472088112) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205138888510980100) (lf 12886237200) (lf 81368424251412) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 6641602571436743295004) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 7896125307828606435400) (lf 16040681671) (lf 16040681671)) (node (lf 7449927727) (lf 118757658394704) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389090457605734408) (lf 918828887084392492) (lf 891795194960723990) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 7822203200455068467230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 698140415009931276) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986683961) (lf 6124994647185017716744) (lf 7986683961) (lf 7986683961))) (node (node (lf 1261038683465875464) (lf 963880284506996808) (lf 9076626837863919976486) (lf 1261038683465875464)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 1062934734143586324) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 6789041407241773760524) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3359067) (lf 6125057700878335901710) (lf 1335443)) (node (lf 12282290311) (lf 954862082686615568) (lf 1071965570347958342) (lf 12282290311)) (node (lf 48933166948361) (lf 138553498959924) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 135250333057072) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957888523) (lf 711654507528044572) (lf 1062930883168206868) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 864790094971043868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 138553499156556) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16175169768) (lf 1130537661385048152) (lf 16175169768) (lf 16175169768))) (node (node (lf 83418980840616371454885892) (lf 131953073610798) (lf 747687702660694052) (lf 83418980840616371454885892)) (node (lf 93696104730989123407757334) (lf 1080963976730689566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1062934733606715404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548161054703836) (lf 747672310303211528) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10478020865789331144716) (lf 123159530725460) (lf 1098979471933243440) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 138554572636204) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 85222218137622) (lf 1843423) (lf 1843423)) (node (lf 3375405) (lf 9002677717688710758412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3244397) (lf 1044913185855242254) (lf 11074084997)) (node (lf 101166211170440) (lf 15033958416) (lf 1099005860212703312) (lf 101166211170440)) (node (lf 1044953874296258696) (lf 1135019268497834038) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943819) (lf 1130537659237564472) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 123156242333724) (lf 9076861015148939018260) (lf 918828891447050372)) (node (lf 167129056116752) (lf 963875883843239964) (lf 167129056116752) (lf 167129056116752)) (node (lf 48933972254741) (lf 738675560167014408) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1130538762373087342) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691175955) (lf 918834384642531382) (lf 1107975676205858852) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 1080976071358775326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687700) (lf 891797947900542990) (lf 123159866687700) (lf 123159866687700)) (node (lf 3514795) (lf 9002839845076273135624) (lf 3514795) (lf 3514795))) (node (node (lf 10551960982613777367054) (lf 16913268803) (lf 130849266335792) (lf 10551960982613777367054)) (node (lf 864796144030826654) (lf 123158188638254) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 891802896575283236) (lf 1876163) (lf 1876163)) (node (lf 3522869) (lf 8707601870102859120652) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 6789077440436839301140) (lf 9597689991)) (node (lf 1417261) (lf 123159664312336) (lf 1417261) (lf 1417261)) (node (lf 59929625468997) (lf 954875284074168396) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057823917) (lf 135250333057092) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 963857187447791646) (lf 82468741185558) (lf 11745353871)) (node (lf 64324987297813) (lf 1135023664799580188) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 1130522262853320712) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 639585917098639368) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 819742003734659206) (lf 117660629778499) (lf 972867685371740196) (lf 819742003734659206)) (node (lf 499755) (lf 1008905284120641580) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 9076689871766028861448) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 138548934311952) (lf 9076689898154307928120) (lf 303139)) (node (lf 97926681115941660810297348) (lf 138553498910766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 8560117989505461846028) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 8707836057283482812428) (lf 1106053)) (node (lf 8412526040113556504708) (lf 131952938418192) (lf 135247849717828) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1135017069340327988) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 108862053597232) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 112163272884240) (lf 1044916484390125588) (lf 1138699)) (node (lf 1062952877763625100) (lf 7527046286976412385308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 1008922878185996360) (lf 14966907023) (lf 14966907023)) (node (lf 16175194343) (lf 129752774836304) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 131952938606636) (lf 1044917583902015510) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7379508364282998194206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653084887) (lf 85221546786828) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 7305586267904576503816) (lf 7852597337) (lf 7852597337))) (node (node (lf 1261056277933621256) (lf 138551887462467) (lf 9076689888258703278118) (lf 1261056277933621256)) (node (lf 1548349) (lf 1080973873275011116) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 1107970730417373204) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 5534689831825006821388) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3539291) (lf 7305649321597894688782) (lf 872488965)) (node (lf 127005338427527) (lf 105565330522128) (lf 9002983994349209714758) (lf 127005338427527)) (node (lf 57729796874249) (lf 954868686333313078) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 891813891691561016) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 810737553593761820) (lf 891794095449096212) (lf 42334217805837)) (node (lf 131404458746023) (lf 1080962877084827676) (lf 131404458746023) (lf 131404458746023)) (node (lf 7718215763) (lf 1135024768069320788) (lf 7718215763) (lf 7718215763)) (node (lf 16443662515) (lf 1130534363923857512) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 105565197197364) (lf 8560036937906308562980) (lf 99516339626117)) (node (lf 105015777091751) (lf 954868684722700318) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401685) (lf 1107970729880502284) (lf 5973401685) (lf 5973401685)) (node (lf 9335178535360133824700) (lf 828737101985349640) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663780156267462668) (lf 138552693514324) (lf 118753161936944) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 1080962878292787246) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1130531059885998102) (lf 1826975) (lf 1826975)) (node (lf 3506477) (lf 675616915288408076) (lf 3506477) (lf 3506477)))) (node (node (node (lf 738671712145571973) (lf 3342703) (lf 891790796243107854) (lf 738671712145571973)) (node (lf 127555698213000) (lf 963880277192015888) (lf 1108015258624950352) (lf 127555698213000)) (node (lf 1679563) (lf 1008923976489680950) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 138001997414468) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 138549405122588) (lf 738672806824542230) (lf 1171471)) (node (lf 7717953587) (lf 7527172387765978988572) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632852) (lf 85221278351368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 5534653800828964536328) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3691175943) (lf 123158390030390) (lf 7969822192339821985828) (lf 3691175943)) (node (lf 1515577) (lf 1135023664933797918) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 972862741193359374) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 972852292208853000) (lf 3211529) (lf 3211529))) (node (node (lf 12819095695) (lf 16913400003) (lf 1108004263508508720) (lf 12819095695)) (node (lf 565315) (lf 1008916279371300910) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 972867689868099620) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 828739301008605196) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 85766403489808) (lf 8707538824106122330132) (lf 10134610055)) (node (lf 59926672416781) (lf 16913268752) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 138552156880972) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590605) (lf 972886381565771846) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 123158389833758) (lf 7305739397988488773654) (lf 44531361898509)) (node (lf 93091568025196665124454420) (lf 131956428996636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 1130533257969762312) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 639585919246123016) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386419851398) (lf 16107700387) (lf 1098968476817162276) (lf 963870386419851398)) (node (lf 1564861) (lf 7379517379178834346028) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 85222083657748) (lf 1827019) (lf 1827019)) (node (lf 3375385) (lf 1071931485487497224) (lf 3375385) (lf 3375385))) (node (node (lf 1368227) (lf 900806791724777488) (lf 1107986671322398776) (lf 1368227)) (node (lf 47833655336967) (lf 7527091336166825705524) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 972868789379727398) (lf 7852564549) (lf 7852564549)) (node (lf 3293511) (lf 891789696731480076) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 666610813397794830) (lf 1597573)) (node (lf 10846928735012479320070) (lf 954858784151683088) (lf 1108004263508508740) (lf 10846928735012479320070)) (node (lf 44535120453641) (lf 1135019268363616308) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 118757658394672) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 15033720848) (lf 7969822183543728963604) (lf 11476770955)) (node (lf 26941189316623) (lf 1080958479038251036) (lf 26941189316623) (lf 26941189316623)) (node (lf 122059348295822) (lf 1135024767264014408) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 134150821412944) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161436819) (lf 810743601377476654) (lf 9076770944255903072278) (lf 14161436819)) (node (lf 65424767508503) (lf 1080962877219045406) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 137998105083916) (lf 135804250415255) (lf 135804250415255)) (node (lf 860217) (lf 8707538817509052563464) (lf 860217) (lf 860217))) (node (node (lf 221203) (lf 123158993854540) (lf 1071947978161913894) (lf 221203)) (node (lf 12953559221) (lf 1008918478260371500) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 1130494776001740822) (lf 16980353229) (lf 16980353229)) (node (lf 3260709) (lf 6789068428839538032652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 8781388847497343172622) (lf 1409392645)) (node (lf 15637733541) (lf 963870381587218448) (lf 9076861042636729712710) (lf 15637733541)) (node (lf 99135754527527676485877768) (lf 138551351492662) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241481) (lf 972878684984377400) (lf 15638241481) (lf 15638241481))) (node (node (lf 112710479093899) (lf 900805692213452828) (lf 972858889278717972) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 7527091322972686172188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 138554572980310) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 123157382455348) (lf 90164517273636) (lf 810733704834072708)) (node (lf 135802102669479) (lf 138551351296030) (lf 135802102669479) (lf 135802102669479)) (node (lf 729175) (lf 738675560569667598) (lf 729175) (lf 729175)) (node (lf 3187075) (lf 972852292208689160) (lf 3187075) (lf 3187075))) (node (node (lf 14832345229) (lf 138552827732054) (lf 135247849619504) (lf 14832345229)) (node (lf 516143) (lf 7527091332868290822190) (lf 516143) (lf 516143)) (node (lf 843877) (lf 1130534358420930582) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 6125057699778824273932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 972855590743834638) (lf 2617319431)) (node (lf 3154468875) (lf 954875276826345488) (lf 9076861052532334362712) (lf 3154468875)) (node (lf 1663115) (lf 138553498976310) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 138003205521476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448974183116652550) (lf 783715955963707422) (lf 8781388851895389683734) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 1135017067729715228) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530389) (lf 85221278515208) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 6789032397843495747592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84023517546408279781031942) (lf 109964049014856) (lf 90165322743844) (lf 84023517546408279781031942)) (node (lf 466997) (lf 131956429013022) (lf 466997) (lf 466997)) (node (lf 778323) (lf 1062934733740933134) (lf 778323) (lf 778323)) (node (lf 3358987) (lf 1098953083654275080) (lf 3358987) (lf 3358987))) (node (node (lf 15100797085) (lf 819740897712504848) (lf 101160439021624) (lf 15100797085)) (node (lf 1630403) (lf 1080976072432517166) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1071946881670430756) (lf 1925283) (lf 1925283)) (node (lf 3522875) (lf 972854491231944716) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 94562496643088) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 90673421238059478307651596) (lf 6715326497336932417564) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 138552693751892) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 1062958374113345606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175837705) (lf 783720904101576748) (lf 9002839852772854530070) (lf 26939175837705)) (node (lf 134702322573477) (lf 864785697058684958) (lf 134702322573477) (lf 134702322573477)) (node (lf 65427317907527) (lf 1130537656016338952) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986913385) (lf 666607514862911496) (lf 7986913385) (lf 7986913385))) (node (node (lf 5972877333) (lf 16913006659) (lf 8781695104366632828964) (lf 5972877333)) (node (lf 2056381) (lf 1080963977670213676) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 85222083821588) (lf 2056403) (lf 2056403)) (node (lf 3522841) (lf 8707836055084459556872) (lf 3522841) (lf 3522841))) (node (node (lf 29140078338053) (lf 123155905757200) (lf 108857020432452) (lf 29140078338053)) (node (lf 98531217821732469624815622) (lf 1135007173735530548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1062940781927301158) (lf 16443580645) (lf 16443580645)) (node (lf 3424585) (lf 891789697402585100) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 8559955861018387841038) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 819754091852234768) (lf 1108015258624950340) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1008923976355463220) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 129752774836272) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 16107724816) (lf 891794094777991188) (lf 13624500363)) (node (lf 25841409253391) (lf 7379481341585722294300) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 1080980472492359756) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507124990184) (lf 1044953871208480856) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3557007381) (lf 918829992434565166) (lf 9076870023447705403414) (lf 3557007381)) (node (lf 93694038668630720082395158) (lf 7527091324072197799966) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 137998105182220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 738665111048454152) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 131955087138892) (lf 101160438923312) (lf 1269907)) (node (lf 12685058221) (lf 1008923975818592300) (lf 12685058221) (lf 12685058221)) (node (lf 778327) (lf 85222218039318) (lf 778327) (lf 778327)) (node (lf 3211559) (lf 7969660049559096819724) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3228009) (lf 747675608838094862) (lf 4630683653)) (node (lf 12416491657) (lf 109964048269328) (lf 1071975465952673872) (lf 12416491657)) (node (lf 128107668906121) (lf 1135017069474545718) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 1062950677531951160) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835717) (lf 954852741669879836) (lf 9002983966861419020308) (lf 112711552835717)) (node (lf 26941189365777) (lf 1135007172124917788) (lf 26941189365777) (lf 26941189365777)) (node (lf 8929188018558074372242) (lf 1130480481410842632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1130538762238869612) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957683957892) (lf 105565331415094) (lf 1044925280483147812) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 1135017067863932958) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709622509781) (lf 828747553117241358) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326211) (lf 828737103596027912) (lf 3326211) (lf 3326211))) (node (node (lf 10551816850382935736334) (lf 16107962435) (lf 1107994367903711280) (lf 10551816850382935736334)) (node (lf 12953575583) (lf 1135007173332877358) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 90170355744804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 7305649320498383061004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 9076770939857856561166) (lf 4764852231)) (node (lf 15772000427) (lf 963886874261880848) (lf 9076870070726705397868) (lf 15772000427)) (node (lf 51132727140421) (lf 963880284305670216) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127639725) (lf 138004547862596) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11745222795) (lf 105563720015902) (lf 7305658333195195957270) (lf 11745222795)) (node (lf 1482805) (lf 1080976071224557596) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 74772159619080) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7986798679) (lf 7969624018563054534664) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985488007) (lf 112163071557699) (lf 7969885242734605287460) (lf 100615985488007)) (node (lf 12953526453) (lf 864790096044785708) (lf 12953526453) (lf 12953526453)) (node (lf 614427) (lf 1130537656418992142) (lf 614427) (lf 614427)) (node (lf 3162383) (lf 8560181037701221892104) (lf 3162383) (lf 3162383))) (node (node (lf 15033680028) (lf 954848888546885648) (lf 1107986671322300472) (lf 15033680028)) (node (lf 42336097181701) (lf 1008923975952810030) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876069) (lf 137999849750566) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1107962482066325516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1140924423) (lf 98966985670672) (lf 747678906567671828) (lf 1140924423)) (node (lf 130303739125901) (lf 7895918118056491204636) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049612) (lf 16107962560) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298226494919463764140) (lf 1098987171132375110) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035244958226898321416) (lf 105564660326444) (lf 972859988790247446) (lf 10035244958226898321416)) (node (lf 134702591025317) (lf 1008900885134540830) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 698136016963354636) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974937) (lf 666607517010395144) (lf 974937) (lf 974937))) (node (node (lf 3825377289) (lf 918844288233209928) (lf 828753594659766310) (lf 3825377289)) (node (lf 2056383) (lf 963875884916981804) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 972862741596012564) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473693) (lf 9076861008551869251592) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414894044026257412) (lf 810742494416699408) (lf 1071965570347876420) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 963875885453852724) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1130537658029604902) (lf 16443547813) (lf 16443547813)) (node (lf 3391821) (lf 9002902897670079692812) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 1098955282677628940) (lf 90119)) (node (lf 15369412773) (lf 954857684640038928) (lf 129749620490308) (lf 15369412773)) (node (lf 1646665) (lf 7822320306140008218676) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 138001057775664) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 12885450768) (lf 891794094777827348) (lf 13490004103)) (node (lf 1062944631225090188) (lf 6715389547731715719196) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 1008918480139419720) (lf 13624729743) (lf 13624729743)) (node (lf 1648378493627318318) (lf 138003205521488) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1204243) (lf 918841537910636588) (lf 8560181045397803286550) (lf 1204243)) (node (lf 9002857885867424759956) (lf 1008901984646184990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415315) (lf 738675560435449868) (lf 135804250415315) (lf 135804250415315)) (node (lf 958569) (lf 675614714117668872) (lf 958569) (lf 958569))) (node (node (lf 1261056275651919880) (lf 123158724673603) (lf 891803990382641190) (lf 1261056275651919880)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045)) (node (lf 3440927) (lf 639588118269378572) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3391835) (lf 738668407435853838) (lf 1597587)) (node (lf 15503646887) (lf 123157382332432) (lf 1098987168514834502) (lf 15503646887)) (node (lf 57729259970569) (lf 138554572701748) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 138005219033136) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 774708756574732316) (lf 1071938082557165588) (lf 24740957921293)) (node (lf 96218744414351) (lf 7379508363183486566428) (lf 96218744414351) (lf 96218744414351)) (node (lf 184723389874192) (lf 138554572898380) (lf 184723389874192) (lf 184723389874192)) (node (lf 1990771) (lf 1062977065811017832) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 131954482987054) (lf 7305658340891777351716) (lf 99516339626131)) (node (lf 101717107957927) (lf 1135007172259135518) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1130533258238197772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703804) (lf 8707610875103090622472) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478164980977407000588) (lf 123159530078275) (lf 1107986671322202160) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 864790096179003438) (lf 16980091037) (lf 16980091037)) (node (lf 15101321375) (lf 137998776270870) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 9076464693983683182604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 1107963581577953294) (lf 10000375941)) (node (lf 127555698213028) (lf 16107700240) (lf 1108013059601662032) (lf 127555698213028)) (node (lf 1044953874296258696) (lf 1008922876978036790) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 1107986671322202139) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707914) (lf 123155771842588) (lf 9076897043945958047764) (lf 918828892453707914)) (node (lf 1466419) (lf 123158188490780) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 747672307484549128) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1130538762775740532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838659603) (lf 963877534855512118) (lf 828752495953510436) (lf 5838659603)) (node (lf 9076626847213796245654) (lf 1135019266887221278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374647496) (lf 1130512367651176462) (lf 119311374647496) (lf 119311374647496)) (node (lf 3547567) (lf 9076626821371245559816) (lf 3547567) (lf 3547567))) (node (node (lf 10671546511) (lf 16913268931) (lf 134148203872304) (lf 10671546511)) (node (lf 12953575609) (lf 131954281660462) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130512369127571492) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 9002749775282748817420) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 675621312529612820) (lf 10134560903)) (node (lf 26941055131685) (lf 131955757334544) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132458639373) (lf 963882483328925772) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091597) (lf 138005219033156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 783713206178758790) (lf 123155905798174) (lf 972859988790083606) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 1008923974744850460) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269854716052) (lf 1044920334828765192) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 135805928259798) (lf 6789041405042750504968) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 963857191810515078) (lf 15033958563) (lf 1044925280483409956) (lf 963857191810515078)) (node (lf 516147) (lf 1080962878158569516) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 738675560972320788) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 972852292208951304) (lf 3277077) (lf 3277077))) (node (node (lf 319523) (lf 774706000279355408) (lf 1044936275599687736) (lf 319523)) (node (lf 97926681115943859833552900) (lf 138554572652590) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1130512369261789222) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 8707691942095406694412) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 9076770938758344933388) (lf 1138821)) (node (lf 1368103) (lf 138550008184848) (lf 1044953867785797700) (lf 1368103)) (node (lf 40136939708425) (lf 7822338320538517733428) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 138001997414448) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 116553870237712) (lf 828743699860488212) (lf 1006739467)) (node (lf 1433647) (lf 7822194192156302082076) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 1080980472223924296) (lf 16040648847) (lf 16040648847)) (node (lf 132507192058031) (lf 138004547862608) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 138550009159724) (lf 1062931982679932950) (lf 14161191059)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 828747552983023628) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852597305) (lf 675614716265152520) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269787) (lf 138551888470088) (lf 972868784883367974) (lf 1269787)) (node (lf 4094074925) (lf 1135017068803457068) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 1130538756333289492) (lf 14832804045) (lf 14832804045)) (node (lf 3178789) (lf 6051198665889813790732) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 738668409583337486) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 900819985864507408) (lf 9076770970644182138950) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 963875885588070454) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 1130512370469748792) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000833945388945089052676) (lf 105564056289308) (lf 7969885233938512265236) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 1135006072613273628) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933395) (lf 138553499222100) (lf 5704933395) (lf 5704933395)) (node (lf 16577880275) (lf 1099005862830047336) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 105565196410932) (lf 9002758795676143108132) (lf 117108525670533)) (node (lf 105015777091735) (lf 963875883977457694) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401685) (lf 698139315632504846) (lf 5973401685) (lf 5973401685)) (node (lf 974959) (lf 74771354484744) (lf 974959) (lf 974959))) (node (node (lf 10537312397) (lf 138552692867139) (lf 127550328700976) (lf 10537312397)) (node (lf 4228309023) (lf 1135006073821233198) (lf 4228309023) (lf 4228309023)) (node (lf 15101321433) (lf 1062934734277804054) (lf 15101321433) (lf 15101321433)) (node (lf 3359023) (lf 7969669056758351577100) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3482023) (lf 78070694838286) (lf 1105927)) (node (lf 127555698196616) (lf 123158724673552) (lf 8707908156658962727000) (lf 127555698196616)) (node (lf 15772262603) (lf 1080981570527608886) (lf 15772262603) (lf 15772262603)) (node (lf 59930564993069) (lf 10402529348) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 25840603766799) (lf 138548934631452) (lf 7305649325995941199894) (lf 25840603766799)) (node (lf 12282405043) (lf 7822320292945868685340) (lf 12282405043) (lf 12282405043)) (node (lf 102762974708232082422267924) (lf 137997836484616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041812513980596) (lf 6051162634893771505672) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 131954483052598) (lf 8560118002699601379364) (lf 5838921751)) (node (lf 3825655861) (lf 1008923974879068190) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 1130522263255973902) (lf 761939) (lf 761939)) (node (lf 3227913) (lf 1044909887320522760) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 711654505045000208) (lf 1099008059235991600) (lf 14966841503)) (node (lf 581699) (lf 1080973873409228846) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1044925280483049499) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 76970377740300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 89620801110032) (lf 9076473705580984451092) (lf 11208351879)) (node (lf 59926403915789) (lf 16913399824) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 963886881375436884) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590573) (lf 1130522267014070342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 131951999082526) (lf 828744800177422358) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 138553498763292) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426915254295) (lf 1071941932593037320) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805122822326) (lf 7969633025762309292040) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7896026205551422750854) (lf 16107700291) (lf 1107975676206120996) (lf 7896026205551422750854)) (node (lf 1548467) (lf 7527091331768779194412) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 137998641790996) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 1098953083654373384) (lf 3408153) (lf 3408153))) (node (node (lf 1400995) (lf 918821190502694928) (lf 8781623057767711047736) (lf 1400995)) (node (lf 12027736550504451858498) (lf 7822239241346715402292) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564517) (lf 1130522264866586662) (lf 7852564517) (lf 7852564517)) (node (lf 3342663) (lf 76971183210508) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 6789068429939049660430) (lf 1138823)) (node (lf 10847144912193109418018) (lf 963865983540641808) (lf 1062977062656868420) (lf 10847144912193109418018)) (node (lf 57730333745223) (lf 1008922876843819060) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 138003205521456) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 15032934416) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 61026184060967) (lf 1135001674566696988) (lf 61026184060967) (lf 61026184060967)) (node (lf 130855441318030) (lf 138553499123784) (lf 130855441318030) (lf 130855441318030)) (node (lf 1080995317913796782) (lf 138005084799056) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 9003056025554968707094) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1135006072747491358) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 891797947766325260) (lf 118211661586583) (lf 118211661586583)) (node (lf 729145) (lf 9076473698983914684424) (lf 729145) (lf 729145))) (node (node (lf 221195) (lf 123158993141827) (lf 9076861025044543668262) (lf 221195)) (node (lf 12953559213) (lf 1080976072298299436) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 85222217875478) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 666609715228344332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 9002749776382260445198) (lf 2483134469)) (node (lf 12416508041) (lf 123157516566544) (lf 9076870049835984470086) (lf 12416508041)) (node (lf 128107668906183) (lf 7527172402059630149686) (lf 128107668906183) (lf 128107668906183)) (node (lf 16175145161) (lf 1130522266074546232) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552835723) (lf 918823944650850332) (lf 1044916484390387732) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 7896026204447548293148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 16913400032) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 1071986464089030764) (lf 2007157) (lf 2007157))) (node (node (lf 954848892909928580) (lf 123158390014004) (lf 891802890870849572) (lf 954848892909928580)) (node (lf 135802102669463) (lf 7527172388865490616350) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 747682759824424974) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 1062924286098276360) (lf 3195139) (lf 3195139))) (node (node (lf 121506572181645) (lf 138552827101251) (lf 108857020432432) (lf 121506572181645)) (node (lf 516127) (lf 7896026214343152943150) (lf 516127) (lf 516127)) (node (lf 876645) (lf 1130537656955863062) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 738667307924226060) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 1044913185855504398) (lf 4764803079)) (node (lf 7181033515) (lf 963882476215304208) (lf 9076897081329353392216) (lf 7181033515)) (node (lf 1679437) (lf 138554572718134) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 127553751547972) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448981879765196806) (lf 810737553727979550) (lf 9076536757075279380502) (lf 9961448981879765196806)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 137997836648456) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 630578719186059272) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 109964048269379) (lf 972867685371641892) (lf 100615985488019)) (node (lf 106115288719541) (lf 138553498779678) (lf 106115288719541) (lf 106115288719541)) (node (lf 778267) (lf 1071941932995690510) (lf 778267) (lf 778267)) (node (lf 3457291) (lf 1107960283043233800) (lf 3457291) (lf 3457291))) (node (node (lf 15101075615) (lf 105563585478672) (lf 972878680487919672) (lf 15101075615)) (node (lf 1663171) (lf 1135019267960963118) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1098968479434702884) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 1044912086343614476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 107213926793232) (lf 738671708118220820) (lf 13356032135)) (node (lf 90673421238057828838834188) (lf 7379409283991684235292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 123159665180758) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 1130533262130511942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44531361882121) (lf 878297596391964716) (lf 9076626829067826954262) (lf 44531361882121)) (node (lf 134702322573461) (lf 7379472335485979164702) (lf 134702322573461) (lf 134702322573461)) (node (lf 52232641372183) (lf 1107970729612066824) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986913369) (lf 6789068426640514777096) (lf 7986913369) (lf 7986913369))) (node (node (lf 3825393673) (lf 16913031360) (lf 9003056033251550101540) (lf 3825393673)) (node (lf 1564851) (lf 1135007173198659628) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 137998641954836) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 9076770936559321677832) (lf 3375389) (lf 3375389))) (node (node (lf 55528894341157) (lf 131951998779408) (lf 972886377069330500) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 900825490670551092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241445) (lf 1130533259983028262) (lf 15638241445) (lf 15638241445)) (node (lf 3457353) (lf 7969885229540465754124) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 6051207674188580175886) (lf 1204363)) (node (lf 12282355879) (lf 105565196288016) (lf 972886377069412422) (lf 12282355879)) (node (lf 57729796874309) (lf 1080981570393391156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 130852286480432) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 16911720464) (lf 81369229721620) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1008901984511967260) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388905489) (lf 1080981572004003916) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507124990184) (lf 1130531064315183192) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704491029) (lf 918841538044854318) (lf 9076897045045469675542) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 7822239229252087496734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8191327264458147414166) (lf 972862741059141644) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 747672308155727880) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 138552155930691) (lf 972878680487821360) (lf 1269899)) (node (lf 12685058205) (lf 1135024765384966188) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 137998776172566) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 8559955859918876213260) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3309929) (lf 828740400520232974) (lf 4630814725)) (node (lf 15637880997) (lf 112163071557648) (lf 1098997064119550032) (lf 15637880997)) (node (lf 127557845983430) (lf 7896125297933001785398) (lf 127557845983430) (lf 127557845983430)) (node (lf 16040960235) (lf 1130533261190987832) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552966797) (lf 954848888547205148) (lf 9076770943156391444500) (lf 112711552966797)) (node (lf 167129056133164) (lf 900825489059938332) (lf 167129056133164) (lf 167129056133164)) (node (lf 1744981) (lf 698136016694919176) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 1099009161364930670) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 954862087519248516) (lf 107215270101046) (lf 1062939679261065252) (lf 954862087519248516)) (node (lf 135801968320663) (lf 7822338308443889827870) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764553) (lf 1130504671069667342) (lf 119311441764553) (lf 119311441764553)) (node (lf 3350935) (lf 7969822176946659196936) (lf 3350935) (lf 3350935))) (node (node (lf 10551960965571011592206) (lf 16107962563) (lf 118753162035248) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 900825490267897902) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 137999715532836) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 738667310071709708) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 9076861011850404134926) (lf 2617434119)) (node (lf 11745452171) (lf 123159530078224) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 123158725656648) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 130852286480452) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911367) (lf 900806791724818462) (lf 9076545764274534137878) (lf 96217938911367)) (node (lf 29140480991253) (lf 1135019266753003548) (lf 29140480991253) (lf 29140480991253)) (node (lf 990910679573217428) (lf 85221278613512) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 7986667575) (lf 9076428662987640897544) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532423) (lf 116561118781524) (lf 8560181053094384680996) (lf 118208171532423)) (node (lf 105565532897460) (lf 7379508371979579588652) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765570287955020955674) (lf 1107970730014720014) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211535) (lf 8707754990291166740488) (lf 3211535) (lf 3211535))) (node (node (lf 123158188507292) (lf 963856087935844368) (lf 891813886658396216) (lf 123158188507292)) (node (lf 97926681115943860034904130) (lf 1080981569990737966) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130504672680280102) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 828739301813977100) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899020807) (lf 98960543219728) (lf 747678907372978196) (lf 4899020807)) (node (lf 130304812884133) (lf 1008893188418813980) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 16913268928) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 1130537660177088582) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10035389073414974177288) (lf 105564659540012) (lf 1044917583901917206) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 1080958479172468766) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 666609712476880908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974905) (lf 7969660047360073564168) (lf 974905) (lf 974905))) (node (node (lf 5972860937) (lf 954873077803057219) (lf 891803990382477350) (lf 5972860937)) (node (lf 1466539) (lf 123158188621868) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 1130522263658627092) (lf 1810525) (lf 1810525)) (node (lf 3490077) (lf 5460875833932270125068) (lf 3490077) (lf 3490077))) (node (node (lf 12148121765) (lf 819749693805658128) (lf 1098987168514752580) (lf 12148121765)) (node (lf 127008023060679) (lf 123158188687412) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 1107976778201088038) (lf 1892455) (lf 1892455)) (node (lf 3440973) (lf 9076689873965052117004) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 548875) (lf 3211601) (lf 1107962482066587660) (lf 548875)) (node (lf 15369281669) (lf 963864884028997648) (lf 130849266335812) (lf 15369281669)) (node (lf 44535120453701) (lf 1008916279773954100) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 10402431024) (lf 7986864231) (lf 7986864231))) (node (node (lf 13490004101) (lf 112155286593552) (lf 81369229557780) (lf 13490004101)) (node (lf 1062952877763674252) (lf 864785696924467228) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 1080976074177347656) (lf 16040681615) (lf 16040681615)) (node (lf 16175194347) (lf 127553751547984) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 123156846370860) (lf 9076689879462610255894) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 6715425577628246376478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 747682759690207244) (lf 119311441748119) (lf 119311441748119)) (node (lf 958553) (lf 6789077433839769534472) (lf 958553) (lf 958553))) (node (node (lf 1261056277933637652) (lf 123158725681224) (lf 91264834371622) (lf 1261056277933637652)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 1071941933398343700) (lf 15101305037) (lf 15101305037)) (node (lf 3473695) (lf 8559928838321111941132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 6789140487533087719438) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 131953475354640) (lf 1107994367903793222) (lf 100617059360903)) (node (lf 57730333810761) (lf 900825490804768822) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 101165472186424) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 783715955829489692) (lf 1098959680724041748) (lf 42333143965709)) (node (lf 131403384971407) (lf 7527082315773431414812) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1008923978502946900) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1130533264412213352) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 138550143377454) (lf 747687703466000420) (lf 117108525670547)) (node (lf 101717107957911) (lf 900825489194156062) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 1071941932861472780) (lf 1777753) (lf 1777753)) (node (lf 1139548161054572732) (lf 8781397851398063046664) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164998020038606868) (lf 123159530987604) (lf 108856349327408) (lf 10478164998020038606868)) (node (lf 9298023808193998979228) (lf 7822230230848925761582) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827031) (lf 1130522263792844822) (lf 1827031) (lf 1827031)) (node (lf 3440941) (lf 675616914483101708) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 828740402130911246) (lf 11074117765)) (node (lf 127554490237064) (lf 16913006608) (lf 1071986461069115472) (lf 127554490237064)) (node (lf 127557845983368) (lf 1080980471015964726) (lf 127557845983368) (lf 127557845983368)) (node (lf 15772246187) (lf 1130538758749208632) (lf 15772246187) (lf 15772246187))) (node (node (lf 7527046286980775231620) (lf 123158389817372) (lf 6125057705276382412822) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 131954281512988) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 747682759421771784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 5239505895649074839560) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691241495) (lf 123157517459510) (lf 7305739405685070168100) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 1008922875367424030) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687688) (lf 85221681266702) (lf 123159866687688) (lf 123159866687688)) (node (lf 3383707) (lf 891787497708224520) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 16913399971) (lf 135247849717808) (lf 12819095703)) (node (lf 12953559225) (lf 138551351427118) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 90170356006948) (lf 1925351) (lf 1925351)) (node (lf 3408183) (lf 747674509326467084) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 675621313334919188) (lf 11208302727)) (node (lf 26941055082509) (lf 138552827101200) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 123158994092108) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 108862053679174) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9346855575561) (lf 123156242350110) (lf 1107967979624464406) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 1080981568782778396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1130531058946473992) (lf 1761367) (lf 1761367)) (node (lf 135805928259766) (lf 639585918440816648) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 963870386419851410) (lf 15033958467) (lf 1062939679261327396) (lf 963870386419851410)) (node (lf 417835) (lf 1135006073687015468) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 3162391) (lf 1044909887320621064) (lf 3162391) (lf 3162391))) (node (node (lf 417827) (lf 819741997224149008) (lf 1062950674377605176) (lf 417827)) (node (lf 1630279) (lf 864791196093300788) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 91269867634726) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 9002839847275296391180) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 9076842996352382992396) (lf 1204357)) (node (lf 30239724199943) (lf 900815587817930768) (lf 1062968266563715140) (lf 30239724199943)) (node (lf 48933703852103) (lf 1008918478797242420) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 10402529328) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 117658683621392) (lf 7305739396888977145876) (lf 80396297311661228071944203)) (node (lf 26941189349415) (lf 7895981168451274506268) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040845455) (lf 1135023667752370248) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 130852286480464) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 138550008373292) (lf 1098960780235767830) (lf 12013723795)) (node (lf 31339772698647) (lf 7896017198347805163550) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 1130504670935449612) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852466233) (lf 7969669054559328321544) (lf 7852466233) (lf 7852466233))) (node (node (lf 237595) (lf 954875276826345539) (lf 1044926379995037734) (lf 237595)) (node (lf 4094074909) (lf 7822338316140471222316) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 738675561106538518) (lf 16980353237) (lf 16980353237)) (node (lf 3195173) (lf 6124985642184786214924) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7969732108252646506510) (lf 2483101701)) (node (lf 12416508069) (lf 918834384642424848) (lf 9003056051943247773766) (lf 12416508069)) (node (lf 99135164195684672269221896) (lf 123158188703798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257865) (lf 101165472284728) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 105563585798172) (lf 8560181044298291658772) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 864791194482688028) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 138554572963924) (lf 14430150867) (lf 14430150867)) (node (lf 16577880243) (lf 1130537662458789992) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 9076545771971115532324) (lf 117110136348821)) (node (lf 135802505339063) (lf 123158188507166) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401673) (lf 698140415144149006) (lf 5973401673) (lf 5973401673)) (node (lf 1720439936224313406) (lf 891787497708060680) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14832345237) (lf 123159664312387) (lf 129749620391984) (lf 14832345237)) (node (lf 516151) (lf 864791195690647598) (lf 516151) (lf 516151)) (node (lf 15101305049) (lf 1130533258909286422) (lf 15101305049) (lf 15101305049)) (node (lf 3457327) (lf 8559964867118130970636) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3178869) (lf 891790796914212878) (lf 1006706695)) (node (lf 1400875) (lf 131954817695760) (lf 9003056061838852423768) (lf 1400875)) (node (lf 13758980235) (lf 1135024766056054838) (lf 13758980235) (lf 13758980235)) (node (lf 1639370194860933196) (lf 16844980292) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 81604190059559036492267526) (lf 138551552606236) (lf 738672807629848598) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 1008916278163341340) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400518164) (lf 828747552714588168) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135041812513849524) (lf 6124949611188743929864) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30238650327059) (lf 138550680248374) (lf 8707691955289546227748) (lf 30238650327059)) (node (lf 3825655861) (lf 1080981568916996126) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 1044920335231418382) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 1062924286098440200) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140077751713934) (lf 774704900767711248) (lf 1108015258624950320) (lf 8191210140077751713934)) (node (lf 614467) (lf 1135017068937674798) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 891789696731316236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355835527) (lf 86865915133968) (lf 738671705970737172) (lf 13355835527)) (node (lf 90671650296583557193433100) (lf 6346391615862070296604) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939109294114947084) (lf 123159530963028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 1044943975603830854) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 138549405138974) (lf 7969822184643240591382) (lf 44531361898505)) (node (lf 101716973740181) (lf 138554572505116) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426781003847) (lf 1130534357481406472) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 8707502788712033533960) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1543675913) (lf 16107724992) (lf 8560262117887677497380) (lf 1543675913)) (node (lf 1548459) (lf 7896026213243641315372) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 828747553519894548) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 1107960283043332104) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 954849988058529808) (lf 9076770962947600744504) (lf 1466531)) (node (lf 12027664485213765386246) (lf 1008906384169156660) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6778560549) (lf 1044926383417786406) (lf 6778560549) (lf 6778560549)) (node (lf 3375433) (lf 972854491232108556) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 666610814739972110) (lf 1204359)) (node (lf 10847144907794593103878) (lf 123156979630096) (lf 1099005860212703300) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1080980470881746996) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 127553751547952) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 15033982992) (lf 8707691946493453205524) (lf 11476787339)) (node (lf 34637904994319) (lf 6641611578635998052380) (lf 34637904994319) (lf 34637904994319)) (node (lf 130856783528078) (lf 138554572865608) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107241) (lf 135250333057104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 105564794544174) (lf 9076843001849941131286) (lf 1220629)) (node (lf 34638307581975) (lf 864791194616905758) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 1130512367516958732) (lf 135804116164759) (lf 135804116164759)) (node (lf 7047159865) (lf 6125057697579801018376) (lf 7047159865) (lf 7047159865))) (node (node (lf 1286299) (lf 123158994116684) (lf 101159633616944) (lf 1286299)) (node (lf 12953559197) (lf 1135019267826745388) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 137998776008726) (lf 16980353181) (lf 16980353181)) (node (lf 3326245) (lf 7305577262904345001996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 9076536752677232869390) (lf 4630618117)) (node (lf 15637880999) (lf 131953609588752) (lf 1044953867785797712) (lf 15637880999)) (node (lf 119310502125705) (lf 1008916279908171830) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 1044936279022436408) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 1062930883168305172) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 1008906382558543900) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 630578716434595848) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 1130537662727225452) (lf 7852679221) (lf 7852679221))) (node (node (lf 954862087519248530) (lf 138550546030644) (lf 90165322580004) (lf 954862087519248530)) (node (lf 100617327796375) (lf 7822320294045380313118) (lf 100617327796375) (lf 100617327796375)) (node (lf 729173) (lf 1130494775464869902) (lf 729173) (lf 729173)) (node (lf 3219847) (lf 828737102790721544) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 16107962403) (lf 1044943972181000240) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 1008906383766503470) (lf 12953575607) (lf 12953575607)) (node (lf 876647) (lf 1130538756467507222) (lf 876647) (lf 876647)) (node (lf 3309873) (lf 6789140486433576091660) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1062927584633421838) (lf 1543626759)) (node (lf 11745468587) (lf 123158993141776) (lf 9076861061328427384936) (lf 11745468587)) (node (lf 59928820162635) (lf 918844288031883336) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057873069) (lf 138004279394372) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938911371) (lf 819744752982736926) (lf 747680004737122326) (lf 96217938911371)) (node (lf 16308920467) (lf 7896125283639350624284) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237781) (lf 891797947497889800) (lf 121510599237781) (lf 121510599237781)) (node (lf 974935) (lf 7305541231908302716936) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 109964250579016) (lf 1044925280483311652) (lf 118208171532435)) (node (lf 12416639157) (lf 138554572521502) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1130534357884059662) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 891787498379329544) (lf 3195149) (lf 3195149))) (node (node (lf 15101075613) (lf 900805692213133328) (lf 1044936275599589432) (lf 15101075613)) (node (lf 1728707) (lf 1008922876441165870) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1107975678689460260) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071933684510490636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 95668450738192) (lf 8560027921910960783380) (lf 7305658333200028598407)) (node (lf 90673421238059478307602444) (lf 7526983236581629083676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129757137707210) (lf 131955758202966) (lf 129757137707210) (lf 129757137707210)) (node (lf 8855504637150434525356) (lf 1071965573368102982) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 44533509398541) (lf 810742501865848876) (lf 891795194289618966) (lf 44533509398541)) (node (lf 103916265447573) (lf 7527046288075924013086) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1130538755527983112) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 666607516205088776) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972877321) (lf 918844280247222307) (lf 9076843009546522525732) (lf 5972877321)) (node (lf 1564843) (lf 900825490133680172) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 891797948303196180) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 8707908112678497615880) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 138549068546064) (lf 1044943972181000260) (lf 10773348923200854310916)) (node (lf 14430052551) (lf 918839889180065844) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 1071947981182058534) (lf 16443613413) (lf 16443613413)) (node (lf 3539273) (lf 8560181039900245147660) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 675618012652552206) (lf 1335435)) (node (lf 11745419399) (lf 900818886352863248) (lf 1044943972181082182) (lf 11745419399)) (node (lf 44535120437257) (lf 1135024765921837108) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 134150821412912) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 16912769040) (lf 972858889278619668) (lf 1155085)) (node (lf 61026049777679) (lf 1080959578549895196) (lf 61026049777679) (lf 61026049777679)) (node (lf 184723389907016) (lf 1135024767532449868) (lf 184723389907016) (lf 184723389907016)) (node (lf 16175186156) (lf 1062968269717995608) (lf 16175186156) (lf 16175186156))) (node (node (lf 5704687637) (lf 123156979802158) (lf 747687701318516772) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 7896026205547059920926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1044912086343442444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 747672309497905160) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 138552156905548) (lf 1062950674377408560) (lf 1286173)) (node (lf 16980091061) (lf 131956429127724) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 891797948437413910) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 8707529812508821061644) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 78070694674446) (lf 9463472261)) (node (lf 15637717129) (lf 116561118134288) (lf 1108004263508508752) (lf 15637717129)) (node (lf 118760746303624) (lf 1008918478931460150) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906726091) (lf 1071957876786708536) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907278172292) (lf 963856087936163868) (lf 9003056024455457079316) (lf 774704907278172292)) (node (lf 1369121227842879504) (lf 918839887569453084) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972369477) (lf 698139315229851656) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576213) (lf 1130537662861443182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 900819991971561526) (lf 1071946878650023972) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7896125284738862252062) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 85221681168398) (lf 123709622509769) (lf 123709622509769)) (node (lf 3449251) (lf 8560117987306438590472) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399830) (lf 16913268771) (lf 127550328799280) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 954868685796442158) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 828752501791981604) (lf 1925349) (lf 1925349)) (node (lf 3473717) (lf 7969732107153134878732) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 6124994653782087483412) (lf 4764917767)) (node (lf 15772016811) (lf 131955623100432) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 131954818678856) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 134150821412932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671480967) (lf 918821190502998046) (lf 828744798566744086) (lf 10671480967)) (node (lf 31339638464533) (lf 1008922875233206300) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 137997836746760) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986667575) (lf 5460875831733246869512) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782210711) (lf 116561118134339) (lf 8707755005684329529380) (lf 118209782210711)) (node (lf 516157) (lf 7527082324569524437036) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130538755930636302) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 8781541966586139164680) (lf 3244303) (lf 3244303))) (node (node (lf 15033958558) (lf 123155771523088) (lf 7969885253729721565240) (lf 15033958558)) (node (lf 97926090784102505085681668) (lf 1135024765519183918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 91269867536422) (lf 7852597349) (lf 7852597349)) (node (lf 3293509) (lf 7305739392490930634764) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1140924421) (lf 100066497314832) (lf 9076545763175022510100) (lf 1140924421)) (node (lf 130303739076749) (lf 1080950782456741916) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 16913400000) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 1107994370387132486) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 900814488306475052) (lf 1062931982679834646) (lf 10035389090457605750796)) (node (lf 134702322458773) (lf 864786796570329118) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511405016791359471638) (lf 698139315498287116) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986815065) (lf 8559955857719852957704) (lf 7986815065) (lf 7986815065))) (node (node (lf 5973155861) (lf 963880277192015907) (lf 91264834207782) (lf 5973155861)) (node (lf 1466523) (lf 131954281644076) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 6051171644292049518604) (lf 3522845) (lf 3522845))) (node (node (lf 11611185285) (lf 105564659351568) (lf 1107994367903711300) (lf 11611185285)) (node (lf 15503909063) (lf 131954281709620) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167)) (node (lf 3457357) (lf 972854491232206860) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p37229 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5a9dfc17722c54ef60f280532637183c98d53bb879600c41f153b98e5a45a29dbc237224d4ed6273830d02d14ece1318676a763184497e53afa6de19ca9d4c33d274908b68b2822d2752458c9d7912700a64e643a7882d0f3e4ecc186805303ca185c9da916d0c1e085c9d89169052a44da9dac6e70d4e1c1c8b553b380a607943a7882d0f3e0864109860b22d24ec6246902d052644da9d7d3a727524eb60c09162a7571ddc3c15307a60e1f6a9d4c61707a610d420185110a1e433c8b6805127321d3c416879f2752449c0f2860f063208629d4c61707a610d4201850f22da1bf49d3c237229108b68ac822d22c94e960ba90cea74707943088218845b4e5c116916d2727183497e47b7897a0f8c8a9422da726449c02a939701061d3c41687b72746433c116833302ea4522116c61903d608b29d1c61903d60cf4116c22d051a0b0489b539380aa4e5c9c98082a7430714816539f8526085a9cec3cd03ca184410c83f3061a139c375539b90b61d249ccc083272f00c48a953958fd64de410b53938ea24e463ea87ed262d4e3e0c09148a71b06b402280c8a7170f3430684e907e54e26382916aa70f0cd428986e8a70b186c9c1c70527034aec8b5537fa51a1f929bed16b098a41d29bdc00b002e136417e8138a6f320b43cf53778df245b29bac5cf0d29141e28685070af54dce1f892ef106d4dc614a8216a6df173c365536d879617ac26083e2a6d71d44291c7d50fda0fc21f7c3cd07dd148629085690a454da626183e2a6cf15241fb8542a6cb014401883e1010611540b780ed01e641d481693611f794d8e0229361835a4c8a3b4c3190ed14d7e017802b1f794d7630684f707e54d6e416874e868f18840348402868b0d141ba8346a6b300fc993535780ae023400452e183c64b829aac6cb05a219f23b4c1e50ed14d4e0f28293042e033c9a8c79d269f21443af534d8a22100a9a5c00f0016058a424c00b02c91da6302805d04310c2e4248768860f0c2c1b6830682d7169c1fb851a82cf05ac00b81668da7112c24946cf821204ca33ec6d30b821b3a33cc67d0b7e19e23d4c84d0f514d2635d8c72a68f1264248809901c94d163f19316a68709441515341867a0cd4122533f812202fa99ec3bf078208b299dc3bd067d4ce62eb8026a66f04240b253358b7a16fc34a533381522b6241fc7d5107d4cc642d87e307e107de0f1803504da07da997c10902714cb6351932b8c7a19ea994c09101c94c9e04880c28ddb1a9c36846e98dd21724376532583d6188c11652a187724a823e9c3690fae1f4a432c31f10ca1f2642b87c884b30a0c145825901814c8e04880c0a64306740cb80c0a63f12c4359531d83da096401352fd80aa4bf298dc31104314c6600c85d8a62f18441f8c3cd07e14c561e6806107e54c4e1b8838305014c460f5861f0bb14c3e4188748a61b168c249530b80c64b7a76ec0f701f23b72984ca290d7629823c7c0830f1e4c1e42e874a8f6b21443da53058c52085c981c831106d202e416880aa603216c3d852ffa5de201297ec3cd07e2020c3f192fb90b61d2297cc42b08223362409c85710254bde2ec871d0d5a15ea97ac351184d21560f1928703f51cfe39f8854a5e70f2c1f052f1806a00f47ca43ed879a0fb2977c85b0fc54bb62b3857908f14bae0f181f6a5d3019404452e38e3a4b8a973c3cb0bc210741f052e58eb21e42971c6a90af54b8616f85e3007207e296fc257012e039296ec6c90e4d03260848134818b031400680c88a9f06441d68147037d11ce36286bf0bb111b6236854f08e54b6e27e92d9a5121e12394c5930e5104f638d87270e521a9c2fb85d8826f04dc007813c8e6f002439b87348edf215c3b752d78bc607da96ac50f08054b4e19e92baa5a3025c15280e4a59f077c2c581d8a59b0b541c452cb859a0d02964c1c501ca00740b252c7873e0e8c10552c5886a1a82961c10902d1355e2c6857a908b216c4224d559aae35542bd52c1a57a20e23efc82d0fbd4afe0e28163003a039295ec85d0f1d4aee35386eaa573042c1c447978212012417f81388e7b1cf43cb409d833a027295bc61d0c4a0ac295ac5872567112c23c52b183fe009a957c1eb04594ab61c983c8a557043c0b152a98212058a953c44b092d4a9607182b4a54704b40938026a543095c15a529f8b1a137294ec34b07914a6e0f5862504594a661ca83c88eb321443ac476590921d92421c85110854a5e35386caa52b4a5465a866917414a563328671173d1f0e2c384788e8b1d143e152938b124a461cf928f8e361ca2946c85d0fb5206e431881a8f4b217c3d2528b8c6a111a944c73f103d4a1e3ef882d0f294a161ca926ea5071ef442b8778a5031f6c42e8838a4ff0ecc5de527d8e7e1f2418f527b84ae0ac293cc6150c6d49de12b866f04020a0a93ac5bd0dcd49ce30d86e685730d241be82b8a4e307b40f78388a4df095c14347418e360e8c338872a81ff1d043b180fe8eef217c3bb526d83fa0e6c14047bb90be1eea935c3d507ae15ea934c52b0952132a3a3c747103613f2933c2c7063d49963c6883190b61e62399c733106216ea3d7c84d0f5d1eb643187aca4c7042401344df895e137a3c0c8630f011e26417878890c3218c430526187360a0a3a1c7430ef9497e0c780a5035203fc3b0c77710be1d8292ec4510921) (ReplayFast.packedGroup 6 0x22400781c50c2201841e6816509ce0fd29f7c6150a2615142a385850dca1a9c35684e2a7bf08b478d93ada29201dc2029401219d4e7e8b684f707e94e6e07493998ece3ef2116c22d00ed1f2e43187cb06d11d3e8b2807704723c6c116c40d22a501de116807700de40b40348f1b00e6433c03a9127009a4efc89b81e501da0a4c9cc874f105a1e7c1f082130c1e0c348b693458a1e1ba203bc22d22ca4d141209165045a45649d691270c223c6c03b913700d640b402680ed27360f860f2939e80ef44dc9d69127009a433c8ac8f1b27e64fa48b6861502ee458c9cb816f20ea01dc3089345079a002c00b80f31f7a4fbc0d6813522a61edc9ef87d907c2216c9d187e3029a0fca9f9cf1b219e4e5c9d69159224e01340418611079a1d443a787d5105a1fb43cf83f3029a4e8a9ecc5a30b614f3e35386e4a75b08dc9a2d159275a452403290cf27e6019c8938063205a01948679149079a01340058017002a10ec0b89075279e4d1489b885b01d21f647de81ad22a604d406084bd279a11541ee53cf80ce449c8a48065219e0c3c031902d226e28b41498353141e287c166933aa75b45248ac8f1b275a4524026800b27b201c40359127205a4e5c1e6817b20ea4f3c07393451f7a216c9c687d90f6d4f3e30881e5272e0f3404193cf0e961d3c8b6885d105a144c3ed879f0f6e4e8c0648543061a074c0b353e38be218f434b86768f6f4f343db53a18b660fc239ac30f274508b68b2822d1e361cd4120843922924e849a6916327fe02229d0d0cf229210e4a0053798082022239ac735045a3c6c8b2824122b24524a0190cf079a08e4893913703ca01843089379011210ec9fe93e307e61fac416879f2746085c186829327424aa29f1c4e7224e018408493e302d14ff68a493fd22c54de6308806103ca0034007803f1f7a03a481681c501ca058c98b828d061a4de43f5540380be0f3411c91270c220c3c9d187a10faa1fb41f984eb22c610eca00d40301111cd61168f1b22ca1cd4a0082412291500630b83d30872100ca00851922da4d343819162a8030904867914927e610e496a9400a80701040b89074a803433c8a4916d062608e41a28a2c89cb13642a444e189c21584272538b80c24e2a9ffc04127fb05fc83a537d80c24df498d53f382f2458a9abc39505011cd61168f1b22ca09049f9421b8c2201840f283cd011a0a4c9ab873b0e721cd43ea882d10ba1fb43cf875d07e6086c0a880cea7e745648a48239224e4fcc21d916327f7184403083cd06a214cc9d193e707e54fce8a4808906a20d4c02093f314594fe6069934f0fcd4de69bc821aa7ef15c42b5851aa7e7287c9e2ca3b059a0e4c18053c1a6760ef41be82aea74f1f6c42e806127814d9610b82c126034c043cc4767807e022217bc85b0ecd08b68b2822d274e0bdc9f6914926ca4fcc867934d22c605f483a804527ee4f148b553f78bd6454a9f9c2f7226e03b49f9902ca7eb0c3c10c42f7a2b20bdc89b4523a24e148c9d153cd89b24f348a953ef8bb64fba17bc0f31f7a03b481682f722c606040be8177229241d48678045035a071436793e186b6076217bc0f31f7a03b481693650bb60bdc8a48237224e4f848b693efa2a617ac8b586a727de41d40b790cf038a144c19a8166a7df0bf426c86d085ef05d40bd90cf20ea071402281ad021203240b2853b03b50bbe17b82ef07114e2e9c593e72637079498d53ed82ea0604867934d22c54f6e27386e8a6cb01ec9b293a7a7de3ef29b2d3ed26ca44da9c8c1ad03b14d969c8915926ca45b49d391270c1e07949f990cf038a4ca414682170f3621743ed934d22c64f6c8a9534d8c2e0f4c9a653f38c2e0f4c6e48dc702ee05bc8b19075086a4d84201844b0916140c2bd93f18b5e135c2a453a7a722456430b83d3274e08dc8a4818122c64d3621a934ca7df03cc89b53eda05a03b489b53a7a19e05d49d353eb8cd21a7a9f2c5cb0b9a009a9c8d39127ca449a9f4c3cd06324d749d193e7a6f21faa9f2d36522da4f8489b53e3861a4df49d153e183ca183402a80ed205a4f843f5882d0f3e4e8c10b830d06320a3495f90cea7234d948b68055226e03cc7de93e10fca21743ed9397079a4e449d353e18c1a0fc29b2d13701da40b49b2915925aa458c9c78177219e146419a81c502cd4ea62d3857aa6cb4ea48939137272e18441e6805303ca03b40799365205a3ef48a493e12746085c187828d219e071499453e18f3621743ed939182ea05ec8679075021201140d687b702694df69c887a0a6cb03cc7de80ed205a184402981e50c2a4e5c8a993df07c2085c14693170fc6216c3a4936487c303cc7de83cd0f361e8442e87d50fb61fb41f083e307e61154273936125764df29b2c3cd00a64afc867931702de1f9483a885d008a1f6c9b253df879a014c18683352746433c3cd879910ba216c3ed874926ca05bc0229074a7bb16b42a353db80620f2c0798fbd07c20f8c22a84c326c241d296ac3d30c2a10d496a53d9a74a45229ebc60907e14d8602280ed26c240b29eac1ad008a03029d4c237229218549d493d38d4e4f46384916aa7534ea437345238a461e829e7c053062208649cdd39b0f314f362f5916aa7971aac1c453c98b664bf29e3c083030205dc0be802926be45248679075278b06b417e86cea7871bc48b553c18fca)) (q (ReplayFast.packedGroup 6 0x9860f68260836f065c0db420b83d2082a324c71f0c911c9e38d87268e4b1c6c39247238e361c8a201c3d308050b660f782d889770f5c25d41cf8332073a395c71b0e551d7e310875e9f7b01d494d47418b261d02291c05b00c2408a285c37d06ee0d02003c00722b2148c030850b224d0a2e257851a800f06cc003828b1f7a458a145c28b000e1c5c37f870b229245b48b585191b93188419a92ba851706cc8678dc900ce44dc8a4817120ea4de489b9149219e05e48b181b3086e454c02f9158850b0a141b7828aa70f1a3c34e5137836608d46e4d0cf224e37240d9805d226d4e1634786a0a6bf00ec9af5377835a04cc9b8c01d017d454e0d991378a46001c7ded377108310dc1e9850f068d148e003915922a6001c9ca9137000e148c9bb47a18c7a19ca291d3870a4645243d0800722b2180c0d982350a260cd489393051f79148e3d0800722b2180c1a88523000e1c5c42091628fc706e40ef47a1a2b2001c8a990cf000e142c893938522b2001c30183cd0fc61f543d093a3029a4dc2285c50b229208d40d9477d8efa0da441787d0a71304249c453958e22458a8a9c40b22a54e3e3ea87a090831c048b686230a2621029c4c33d02d10c961928388a70f001c9c2c5e122a54e0e225847ca60b079414a9304a7034c0c314537187e61fac416883d0c514da631e925ca6c3169c28f5169889612427decfbd22d1204642f8810a6bf0f2c2f093689b9337248b1483f879a20fa9a6c62306664aea97dd2e30af6044425d52d183ca0a7c10b43e387960f8a10cc1e50431459e0f2860527e906ce0d99136a2cb0e7c1c4502d83ca4f5c14f93949f7b4e140034f1b81ce020a420c33d000e1c349c047e38fda001c3a7c60307e106ce78d81b30e9e139c3f19159000e05dc86785191081372638880069b8f16d431447e3800e10b41e6860300aa0fcc3f1885b030205dc0be87492292433c83a81090e1645ac17e93c701e63ef402281ad0265210637f916c903f036c013474f800e3c6c0d98627103e091c3a78177219e01c419892c2907f13ac1f9481f9e364e3c0d947db83ca4dc23dbc4f90aba207c42b88268f3318141f0475b8bc217fc31441b38366458a285c713000d06ce0038627049a091c78d850b219e01c419881b307a61894288929b0806059c14680e3080a06e48169153009e03b401880d501064bec3ad41b3800e189c126850b219e091c78d9159088206ca286c27b071106ce02a80070832180c1e6833100e207ac3cc84e707e61f8c42d87490f6e41d4084850d00aa37246e393f10a0e49ac0d9802926be025401347b780aa001c20c833100e237246e3802d010603b4079902d1f7a071495f92ab25a20aa41c481b1078e07623ccc167038a40b40768a4b145a1b749c3916c8a17001c313824d048e142c3cc850f26ed142e78d816f20ea014409f80070c4e091c220850a8f33001c9bb80070c460ccc9c1450ba2b24fc43cc850b272e001c8ac8603079a106427383f30fc6216c3a487e510ba1f6c0f58dc91b8e1edc041854901da03cc2d0902d1f7a49ac292806d0122011425b80268a171e649f88dc91b8e142c282857b272e06ce0038603079a10643cc84e707e61f8c42d87490fd620b441e808301e63ef49b0847503651e66003854509b24e2231cc751107e18a2116c83f0ea106ce8b380778bba18a2003c22d000e18e478d4007a2ca06cc03b8007219e01cc9a68798800f001c420831922da4efc003830d268a06ca9bdc0732699001e003913689a7134c2bd400780ee001c3ccd1630846454a3a7c17d20e9122e245857a800f001c8b681b3045a1d3c03990cf02de41d49bd93c28e9f001c8b68077080a45940d9861707a637246e38403269a169c28190cf02de41d49f8857b09064ee2003c077080a45940d986170ebe433c9df884100a607940d9916525aa001c037874f04251d7e1e980730a32100a003c79d10a21d7c3cc885b0f621e6c42e87db1082014c8b281b300ee101496a93970a1e0054005807300de433c81680ed0526034c15f8007011a098c0b78fbd0a8a41d40d684bd279a031c8a9845507c9210611693b722c908b6116884120ea01040d98077080a08b4425c06901112106420916302fe4522420d165036608b4034934d27591d3e149902c845b45240d98f1b045a3c6c8a4916527da06ca116c073274906ce1168f1b036618e61209164836745643a7822d1e36019c893861100ca433c02683cd22ca452439a87a10faa1fb431c9163036618549cf46398e9e01940bc90ce836744dc3a7822d1e36019c8938065219e45248ac8611009a0f3439a87a10faa1fb49cf9165036617cc9e841b38e9e08b478d804d22b201948678067224e1cd43cc885b0f621e843ea884b00c640b414986110032002c00d801527a637246e385d90c721a148b486430dca0b042858505057a03a42bd82631f7a06cc05f422d845a456224cc85d1081125624a856b09311d3e8ac93df0e9d4fbe42d875a908f214442353dfa2ca09041168f1aa7374c0415f474fa2921d3c38a9162a6cb07949b2474f8e9e45629ccc1c502c91d3e3a7822d1e36449c89b861100c2079403b840527be40b414982170f3a21443af939b01a602349cc53df845a3c6c03b840526f21d3c1168f1b27be449c8a4806100ee10148b293ef22da4c6c3d087d50fda) (q (ReplayFast.packedGroup 6 0x19c94d90cd0c06016c1f887e71012432407884a490af0edc1a3c3c906da0cfa068c34701a241cc81590230066407406a824110ad0d1e06880d500660d1c0034a0f8bd60f8a1a3c241068e4efc507911f108f03c44234a0f80b64b749dc9130868f09048398a0e81a30344019902301aa40c41a39024a57f08649f383f2868f40741a3902b0c0a449c977883721a74d7c814434780d20d1a6e3c14d07e50d1e302805d068e4d7481b90330ed20a5442d879d0b6a4afa42bd3b9204d034606880d50066001c9e180571b8e03c489d9135223e180c42b92c9224e20ac89f830d25de450c41b861b257645042ef86289b8f211c9e141e7861a4b22068c069080617f49ae80d50066001c0f38069011200fc0688847949605340a48a2d13d60a5e2d583bf039d079e86890c721a6016414f82170f3a20c442388371b8e1a1206ac0d5000e4d4c839829681ab035411c80d500ce4a6c0f350cb86d60d22458c68f092903568658007116203540789135080e44ca458d125080e448a06ac00721964d4412093ad000e00cc865939500ae0c3c4588407000e00cc9ca8057061e22c430887350f3e1fac1fa913302920352458d135052622c29cad0cd218e432402d861101e20a4c9b25351a196079e0f38006a67b052451950cb800e00cc034925f080617f486580570ece4cf49ca80f1011a4d44978c29325e14f0607880d4941f451c8669125061e44d40788293145a4f0450753bf80b64efc86353c3a18e016486693bfa5ba43229dcc30f25914ede04a80c0a75b451c2039144a74b18549e753a383d6009a9d0c2d302294e7e2d992f2a197434420e90caa72f00dc3018291262f4dfc1f952fb90121f72839c06924bd3ee616b8114889f113c04e4dc59b8637142bd42b9877a0ae27d9c7390f3d1d6622f92f2815b4e849794033806608e49748065001e05a41868165015a497c020803f000e3ecc964902301a21d6452485ab0da53ece8158fbb01d64c5a056c0650066497c974803f001e001c0b281b9052e019411c80ac852f40ac2039028815b034414b84072266448c30880d480674ba401f8029001e0194003816502d206e4186939725f600cc818902b1efe40a4301939e80674bec003806525d200fc0078165037205a41869397008202b406885ab22da1b4c01940d181e203ac7da403380ca0c349cb92c900b629243ac833d0066180c1f887e725de4d3c41b80d1011a4d7c7dc47599f66117c89140ad805245747dd915120e603ac046845f05221f743ac80ad0236287c1ab93c4a5f7001c03292e9007e003c0b281b902d20c349cb802908061d7c94d935d0bfa4bec8188f7f20524e7e148939da5024d7a97dc065061a4e5c97d80eb1f823ecc7dc805904324c0e981935ea5f70194186939714964bec06a86d7225d4e5e9a9939501d602349cb81e783ce457420e9150a72f100c94d85fd26a2016410c879d269e03429cacfc1083a3ee29c4d35f0bc200ec41c928d07c54bee812911f227e3ed402c92fa8f3301643cc53778c0a085a9afc5e10c514d7630e8402a6a740c420e9028a6a344ac20e9122a67b44ec20e913281ab0164149821726a20352964d1271b9b4f9c8a9497f8c1e4d92458c2c12602084a14bd02b1f76023489291350526016498b80d302124d3c0b4879d061a084a148c45f25cd079e208840722ad068602d92dc820b4b248934033879a04fc89d90311b9a45dc7e0907700b61834046803307e21f9c3f6934f01a60344148829703720594082873b03ce25fc27981bf0f061d4c1c581a1036e22c298fc5690ae2124a98bd135205644948398fbb03ca0a4c02c8033011a034c3ae934f0f3a084c10b830d0b7205a40828736a60b1a5c31b52fb811a0a7c978c0d326a2085a96ed1270c224b5e14992c98fda4e3c10b516d8abe45b2963c5a30da54afe4238684a5371894201525f8c2e100a8b6c563092545ae030939ca05b49ac97d421b81d2086a431c05926a5217e1c8925e90bb01149bb485b8c0a4c1242bc6092059214629c93fa909b01ac95f483580d64b22419c071271120be0278798905b014c1f0482b80c24fa2414c3cd26b91cd60308734904f078c96b48178e364b720d3c18f034d06ee0c881ba838306440e041fb83c607ea0fcc1e303f106a60c781a88357063c0d541a3831e068a0d2c18f03490f761e583dc87bf0f2c1ef43e587960f920dfc191037d06f60c881bc8427079410943f3879a0fca10bc1e5042d08560f2821487eb0f341fa47d788424d7a3c5c7d70f151dfe3eb877e8ee71f5c3b94801905e205a3eac82f10011dc641787708e771f5439d47518faa1d4239cc82d0e711fae41687ea8e63213439847ff909a1ffa3fac84d0fe91d8e42687628fe7215c3f947bd90ae1ef23e6c85f0f991d4e42f87528ff7217c3fd47cf90c61f3a047c863011d1f1643187c490132144404475790ba1d5a004c85b001116ee41a85ba904b20cc2dd455d90561572411c8270ab91f46414855c8f9f208c2ae47cd904a15721b4c7d106d11d563e783688ea71f341b4408f8ea6023a398c755011d002639880088e731ce4004473b8e7600228b1c5cf0ce9456602d93d6a2a701849d1434787a60d1a8a4c1eb267944de38e931e83ef17a40fb512780c24c5a867c03925e11ca638d8728a0eb07a4963411583360452359c71d0d65) (ReplayFast.packedGroup 6 0x4b4e11c9195243600f40fc8f7f0f19459e03291670f361f9411c919500c218448a993b507e5459e946921b007a0f8c25e84c30272430a869d17922ce178c20a8603046a46548698628a4c7494c11f92570e2e08ec8f8516da4a6473c8b680290086010401f921b22f2430c80884c304ce4dcc9ca516d8282494c8b6905d07a60194969919525d2101421c921b24ae492c2f086050c52409c41c9011251a02448b987d722f2430c0f49262a5a70194044823523e210e4969516d8282494c06592e90872495c8b693c523294b5e02c82930c0a4d92431c08d202105060a09011007e4b5c919806910c6495c21c8088949706b40ed4863a5ae48cc0348a4b0282404401f8863232a02248b6c40522d9218e88c886324a54b5e88c8a4b20ba494c96b9302a78b08d48b352d780ae473c30892d726a2492a9e1c23923294ee61d0828294970504808911924a64ee45259303a32a08d411c9302a5a71c5c92b4a4b880a292c8bc92d3246610e490d92570c0a45ca969ca4b22f218449698f7f048220dc92b93bf8bc618a29dcc1412022018c3b3535189d6103c1f9516f852a45bc9194a4b84764b4a0a0d11924a6050482e8a4b26a14e760218088a6a3018c9a853958bde4bac94383e2a6e7106c9254a4ba4a6101488c91cf10c646540bc91f1047609048bc9257006a099c2f18605104e086e95e88390c51050688c9253239e02340748a4b028206e410d919510c708d4969421ba39e218c3088605246610e492b4141949610148e780e9011a446402b925326e648cc29084eb02f227c48f88141272a086c11a9194a72b00dc90d5373813e10e490d9257249611ec1e5803708be0a4444389ed0fb205040044a4ba39e03a4065911924a64e549b991190a72292c0a489eaa72b494c9ca939d0a66292a9ced39d22494eb612091f0a73b0eec2988a40a72b446492993738a4201a49a8c089008205cc861533d8e26495a981d16724ad4bee95e81f8a5a705e48f8517780c602228bac405011145ce01e85e30c5220e494692bd25e64bac22a826326b145be246925aa2db486c82e915d239d459e38b91f0a2bb1814981515b880a4d7c90d5159866240c47de44818f8e0c7a23dc47b0ac612028a6c61100c20a540824dc980763722895c1eb07a61894818912b255d452e15691458c3e4aba895c02702aa0392818c21d01c6059a813d39d05213f061df834289af12e4357811489a7135c269483f80be20fa019c62325a5000e0198003047208d48188713204d00ce0018239000608d47e08003006610148a2914d2256452a8abc27b22ab1904049514b8e121bf48ba93cf22ed20161db83c8815b00dc22f84a3100e201494692ef0159451602d860307e24bbc41b9144a25b16d48965145a6be1c4c8a2514980b6456414c93f8a1a30b341804fc1800608d40198fc1086e149c9a890d09f83000c11a8fc0a0530b5489b425f84be17627e0c03320523f028a3d14922493f067e090d081ab4bbc06a512f8ade15e4249512d85321a12895c3e70c3e1252894c5c70ce544962d581cea2471914049c09304c144861cb83930d9d4346868915d0876456a868c437087245ba81bc29108be407281ad0d326bd40ce30292f0a05f1c4489d502b89b604e2814c7110e2a4532811c45d25cd407697d84a29f831c4c8a54dc989860f7a52dc5870b61223e2c68847889611da387c5890e451c0e8b693d8864f0c9c0b4452380ba459a0f3c2fd09b5000e0198405000610ec21c862f0482079c89087152251079e2919027205e40ac3878703206a40dc35381e70dd5148e02c852322b64b7489c45238a46068438a91468a471c548984003806602140438405000e09142919031225644ec0d0915d086e45bc8ab8a5b000617f4305860f22e645dc2448dc906b20cbc0e7808ba59e16c40ef4003a1a244ac0d0915d07a60a4c078805907c24f04978879b0372022c001808d251a4db47e09175111e45dc31092bb06b207640d68846911f434489586d5063213b499e888f142a05cc01383bd20ee042c1a44a5ba2de296c2fe860f22ee0cd46e4d2bb0e0e45d252dd16f01e24f040dc8165266e044429b853314b6298c2c284dc8a4700cc20285231b92408c812805d0c0a4074815882b206e40a42f0935f10b620dc819883125de186c8b586a70e0a40d280ec4370e2240ba6e4c0330a46101402b8dc9203a448c892501d80661014302912d0f321e7c41887eb106e449c80e512d8c0a10148974dc9880a10dc8aa87112251148e1228033080a3724896902320561814291902922a34dcc9af512d806609146e48405278644b4892805b2247180c1f892ef106e4d7c891512d800e101402c8605225a0c340b381b9278244be89a912725de0354899512d8c0a101410c92c9106220dc80ed35f22a137262028437225a455480e902f0dfe1c2c81b8dc9206944b686391290dfe1c2c8978dc922594556302871122724554981d3030f314d4e0d68136a5ff06b404e50d3906e3dfe977912681ab20dc9af40d18b0e11da019c00701aa03440198067253640ac11c90310c06434c41c928d0ece3dfc14890288067034411c8032a19b4bfc251484782e641da019c0070066035406890cd00ae019c94d823526a6211c89d86030ece0fc47da87e5251a0a448995353a2ba4d463899146852300dc14850cda1a2)))) (q (q (ReplayFast.packedGroup 6 0x1472a11c3ff0bb13dee2e08f7aa8430a3c18e54078cce4a3aa01c07325514afe1d983b51601492e30d86e4a4674b8c368521b8236069a8f8c30906fa0a0a8e7c377050546561dc82b4a2f313442bd515b829a0c7a86dc2c70f95430e09081aaa0e71ddc3b6505d8502404612d86729ef7173c3394f21843a0aba781c7630f0d3aee75d8f2100c2017c7814f219d763c8402e8f0a9d770144029805521b53ae62f793d090c710e483941b5808a04ec0cb81b50af505060a08f7b28063ae4431905d091a48cc0a08f7b2496104c95f94069d73218c82e848d246605047bd924b0826121c24792bf22b63aec75c874b0e924a3495e92ef224e0fc48ca85b303d601b41198237239e45e48f893d1005e4bac0fc901104c60b7c04890c3008a486c9798455018e06d4935857b021a009aa03d4070105507e3088216a2cb1b4436582cd22c950769e880f30f1d4dae2d98216a57f218c82e8141257e3dea8add05d10c605047bd915b257f015495f515ba0ba218c8ad92bea4af042c16c515b82823deca0181411ef6495c20c860326d6456aa0dc06d2295506601780f30f1e496aa0bc605277d4afe2469232941f1314507517389ce0c3495f505da2e64172a0ac5cf0da1504e0a78736a8231f2c3d18272a60700b42119302a81f1e7c202935b010550361c4940b8d560b6282ec1411ef6417402791cf01da486c0188083249650063a688090949496e2f193d0a257180c20c802f0c73178c31c4f1b84c20e22322c64504c116fe2e785bf0da1086e2f185ff04364f42527c02b009e3c6a431d12b149e404492d886324ae17fc9259027243518e631c8082a257218c92b814122563dea8a8c5090a0615ea527c86324ae05047bd8a4f225710ac925511988aa4bca527c86324ae44ac8bc85e324b617fc52786392801293e0a08f7b009a0144029804f00f644648ca905d22a248cc43181c526521a7452783f720615006a05915b82823dec0419401239d44b602281ad271a1b3c25e82db22ce0f8a895d40b02823dec895905d009e44b404180ef249544b6895905d24b6218c92b85ff0e924d6c422883d239e44b4314512b808e454491980912816473c92d886324ae492c03785ff02823dec07c869d149e0fdc8ad883d26b6020c0288053223244ac8ca540b8282500c7bd540985f204ca8a8c1411ef6015492d886324ae17fc8a8921aa80f03e48e7486382823dec8e78863280303e4925534f8bde4c0a998c5ef25e64bac22a8263264d45be998878c90c705047bd916f2466218c90d925b22de48cc30481411ef600c497e525388de1f463ff87d0a2df05047bd916f00a2014c88c934f232945be929924b02823deca00940322dd50060a094011ef545be8e7925b22de492c03783d302823dec04187490e9a20c43da88090fb646540f59409202202440229407004e042488c54098946117c90d5407827e496c8e787db232a07ac8b7924b00de185c1e98091008a501c957802704660b4c11b81ad06860dac1bb828309461154063448b890a122a3edc60b0fb5501e02291cf22de0a3415f8263280b06b499f516fa0ba05047bd916f280700c490d53fb85c24fea8b7d1cf24b60a640a08f7b01da013c8b7874d05831ed4160516f82823dec8b78082a803107c90d53ff88aa4ff62f792f2a7f717b40fc53f98bde1d629fac609005603d497e53f3876e07629f6c44d0c914fa61668342a4a7494c86153df8c16014c077829f27af020c9878216a76b1fac1f8525382823dec0b7817d22324dec929534f82823dec11b937b23e20604929517382823dec8b7d21b083e492a431c413249505060a0916f10c648cc03484370ecd218e43191f122e6180c9a7517390c647c48b9934f8482495a8b9d1cf276a45cc0338063232a41743cc8831106e4f5a8b9d16f007e02249da84052496486c9e99173269e20da9ebd24b27a7104431453cd81ee40da99ec809094545be808886323e2473c11d8241046a45e492b91950bc6099c30293d10f1a1e4495e88310f6a20e43cc905d249603dc31482bf082245ba431c141239e4cf421d924b10c6404407b823f279a45e4142911904ce4dec5009233080e486a9e6c13f239e492c431901101ee4cf41a5823f047245e41429195068a099c18789fc90c7050499e843b007e4ba488c921b267a08fc8bc803d0bde08e48ca8863278a1e6c95e92eb279a07e413190c305b6217217bc2f70f194dfe22a83f126fe4bca9e1d2f3250218a2978c05925e14d3e7bf9194a2e71074813901126be20dc97783f100b645cc82e4863a67a492c0a091cf10c608e48ca86110c1648cc92d937b091a446482e805d061e0a4c10948638f3a4d3c9e181410876473c308860b2466496c034937b091a446482e805d052603c4069876710c54f4601a826725d54f3601d82df03f14f1e27383f4a78b01741878218a76b178490d52f1811a03a49785173a2e608c48bc48239026208a9d6c55f0a3d4b4e25793a8a4c716349c1516d807a17bc98182df22cf1f8439e81f88283494c8e7916d2466498c8bc81410052010401f921b2186404420484c321a7099c9ca4141828201948ba9253028245b4919926322f2434c2f7921aa1a7434c92b917925a6459c90d8109007a430c98187e10e7a07e416f93aca5a7434c92b917905b64b4a9b9c0610c221f6a981c4c307c5) (ReplayFast.packedGroup 6 0xe0c14385790ace4f84691847f1cb2360c6748043276a3a2c07b845f140537262b784929b074f842ee8e591a4600a407994a11ba201246c18ea5084a3724a488e73091a3ad42ff90271d1537269f085dd1cb200a469194a11ba201246c18ea5084a354c527874b251a0a447454d839cb2524c72c94a11ba2360ca51874b0e924a3441892ef294e37247399127294937266e492d5028208cc11e8df3263638ea6e4cd831cb23a7ca448dc8a94f014ca52c2331be5528e079817d02de020c74f8dad00aa4dec73954a19d721e543ef949327f23a2aa49c41f1d15520608e8a8aa7c30dc41c182870bba524ca50826b0af2159ca4094a10af2159c23f93e104d65214a518e4ca7c3159c2bc847f008209ac23393e11af2528e07b8a02a7c3065c545804100860dc41bf819902362d7c9f08300a94300a42bc83710ace0dfc65c8043008211fc68893b51a0a5284690948504823434180835316bd528641387950fbe408c68c5493a92617740148d1901f23444a4285e7083e407680e92f2a93f10ac2468e6ea937104c72654938af2159c23e80f304d60dc41c18287290a280aa45c19702362a2aa43d2f3260f4c1c0415483898a2e3aa40c47f19a6119c5018cb901ee33729d1d2bd0f65266e07c80f31a3124966cd8e27123b0cc49a548a99152397248ccd11083e3462482c19b033205ec0b78dbf1b1e0cc40b148f580a61f6a45cc1811a3922a620f8e8e8bbb0dc41c182870af2066c1bc8567033a266c47a81e903e222e4013847f07a62414454826b2906349c6888d151a0e177415882951a42249411f86351972103448c48a987a6159c2bc847f0706065c1bc8d231d6a396473993a3056237cc14a891d015622a29d1c609006e08c41198ce91d4a03cc206891180aa08b6041822d26bd24161b88383050e159c2bc847f2926241469194891cb124161b88383050e159c2bc819d033623d423f949303d2009c45c81f113360de4a4182b12746520247ac99b06e20e0c143819b06f2159c0ce890529164ed447a82b103d6009c947891091eb4ed4a49819d033223d4a4093a31d6a0a640728d52a74723d4a498579033615bc0ce84611d1e124414a83d32746379aa40d4851a454ed69da94811a454ed6133826b1ba14b7696e8299052637da96ec5790ade159c2ba8d35052a3552482c37107060a1c2bc85671c362414685499b86e20e0c14385790ace266c70d8d0b1172241623e8dbb04da524c2308e0e9173342c70d837107060a1c2bc819b032e159c0ce81e9004e11fc7038467120a22e4052888a93370dc41c182870af2066c1bc8567033a521c9da899b055e526c0f4802708fe0f4ca4f8d0719f6344468a805925ba102c2068d21047e32e2a4fc26b293e23d2a4dc37906e20e0c143948713360abc9da85790ace526c13588f508fe527ea498467293b377c1498d3ea937341c67d8d05052609a447a549987a6124a4cdd3b506e20e0c14385790ace11f44cd826b2931266e4cd8d0504d25266a4294929337066c0ce819903d2009ca42899b0d1e0392a4bc635088152569878082a927066c0ce8901120a009a9dac37107060a1c0cd819d276a009c69181e91ba2099c0cb88a5291624040538870a91715e42b3847ca76b0dc41c18287290e348c2bc856708fe39649da948b1ba14ed66f983d31ce6184472c8037276a3a9411f8ce901e6523620692fca76b37cc1e98e7300c2184472c840b0bc24ed4308883d27a63a2aa43c5790336159c0ce81eb004e0f4c23f94871a4639647398037291a3744118823319d23a940799491884a523e30192fca91b3964a45c267120a522622f8e8aa90f159c2bc847f2906159c2bc847f04d22414a42d4851a22117468c548387a6520c1358905290b119c2308e4ca907066c0cb8d111a2a34142f3822f046208cc6868cb91a4200c421286030c5220e494683e3097a05ec09a8cfe8bbb349c69185dd06e20e0c1438d0b03360de40ce8d0705620a5447a82691a0a07a40138d1107a63454030840b10b523d60cd819d11ea23cc013548184d234120dec1490379205e2c7839f102d51fe05581a88cab195433085d891630fdc07188b08c871c7c321857aa8fb055c0ae8026a8f712bc29e84dca8f30894123547785fe0adaa3ac25d056951ce1ea8476a8e3197c32985d8a8df1b0436385d8a8db17242de86d0a8d7165ca34c665108d0d8e05c81b684ef15c42b5851e84e309dc1b18270a8cf0e4405281a8a8cb480c7b3840d243d3ce6203841f1e71518e10e82b2a8c34544249545f874a1c9aa2ec5050af551062cb9440a6ab4d5418042b78bf6082a159c2b706ee0acaa2dc64b251d142e10e850b0561516636b84fca8af1aec64754558b124a3aa29c4b7022951461cc928ea89f1d7c94d8340a89b114c04e54158bee505433b53758b924dd2a25c6ad0975512619880712551495e3579256a88f1f243aa5445843a0ac2a21c7ab0e8606aa400c5fb0bf21caa2acc2e90f721f043e588010ab2132aa20c3a5251d50fe3d287bb287d0b9e1b3826505cd13f6254852b09f950fe139836705d150f639c88248caf198c32b85d8a87707f41678300a85b0e8ca16543983fa0c02a1bc6190c6d50d62b5847ca867088c19f54318b121c9aa17c31f0f921e12a16c589280d50ae16984b3022950a63bf8818a84f07f41815425895e)) (q (ReplayFast.packedGroup 6 0x4b940574d05805e00ac68253b3891a353a9a6c04928ed452e202914b081a34a4737514b880a3954694c6130c6d347666b840b19a5086e10d89119222337420e8cd2922310942158e4c91873a843ad8e50845b11549d9421b8bba4d34388899b0436347468c822d2956341401794012951086e2ee934d043624442bc8567033a066c10d847903f617e40f488c307a6009c694863d292134a62bc8567043611e42ee934d1336230c38886271a52452c728844708be321a8a5c5dd269a266c10d819d033607a41e98027009252b46b98e9382de522c6cd4d299d0652b4726421b8bba4d344cd87112942086c6949417296534a60038d291ba617fc8138dc09a53177400387111b964d344cd94a1043634a43a5928d295d230e2ee934d0e2207ec4cd88c300563a4c488948f04350cc61568db88437189c2bc856f0ace15d46e294190436014c02780511cee378c6a18d9f22960cc412654b59c9244ac6e049118056266c31385790ace11e422089111aef523c7244911805635dc7338603122135de0f4819b032e067422f902712f62b2c301802704060124601811b1aed3a4e9a681fb0bba1c4446186270af2066c0cb85670aea06741e98e931d0652cc6e581e9004e394423c84470092117c26e8d7b1596047464054b3a832086c0278ea1091a352a749c1fb0bba1c449a688c30c4e3a4c35054b18b9e19eaa56c3d3296220e494694ad052205bca458da2a9631d6c81b8e8e9d27266ca0b83d3005618f430e8d290e964d6c946883d296207a42fc94ad0bb252cc148935f141e180474986a71d2d52ce37c87051cc61a9c72f54b1800e52be1488dc0a95b066c0ce81e9004e01246bc82911ae534a60158a4f01060144a458d28a82f506410d804f00a2522c6d88d29891a34ba461c99b1a3a08b41e994ab1a0a178c01794a90e964d6c94692bd107a07e4a0b8d0703d6344416d8d05005e178c1b8856707c61d6c9af84bd0d76349c2fe86011a5218f4461813d0cf952a60418051295152ae11683d3033606740f48027009233fc0b794a9a916340a116cd150c060154688803104595286015948ea257015489553cd8af215bc2485149811a03a48a4534d9972334c2ee93cd19b934ae287934c918734ac6eb9419043601540278ec11cfe12346ae46ff80aa0fca2eec5dd1c2e230c37f87171c0552361e481d88dff230c2ee8e1703360664a468163066a1bfc711548d91863654a4685272942529e0cd81970ace15d409a81e7026552364618d95291a0104a50c1731ad552366ca81771995230e2ee8e171186381c20e8e0ea917066c0cc851102c9230e2ee8e171186524c0148d0b0af2065c2b3948b008601047038dbb1ad6383c23c829108be1f8439e81f90236021c565548b8bba385c46180291c26342c665948b291a512404154938bc2381aa46c74b251a381c1488e0ea917066c0cc805500a601447058dd91b2a14440b6833d0662388c3808e02a89303d47075339833606742ea93389187177470b819b033a230c01381eb1bb218147078d0b1c0e264e20e90269187383c2ee8e171a160f4c7038e0b05224a3441c8603083a4d7a2eecd0b0af2066c2b3819d0bba230c01383d31c0e382c707847908be101c4bd89931c2610ec66580f500aa02b24c9c5270ade159c2d889969187230c7098371070607a414085d303f617c42bc856f0ace11e433b86971c3a1cb471192d50921230e0f4837107060a042e985dd27ca07ec2f888c30c6a241e9768676918707a41b88383050217c468586370a4e065c2b785670b62230c48380ab132619944e053e5833606749f253b58b8e19ea2eec1fb0be215e41c183710ace4ed434b863d0bba332c0218281294117769da81fb0be218f434b85dd00f2384c7038d0b1c1e4bb4a249492a76b17747098e071a164ed46658e0f2912512607a8423005206640248dbb27f21f843a88083030205dc0298e031b2a51246ec548982fa35aa9dace070082010ca4545dd9c0e00a4685838306f217742fe86130c32185c1588e0b276a332c021804129114ed69da948c8bbb381c01481fb1a160e0c1b885dd0082012466582811b76528c70e8e0f01ea107c9fa93f91c161f849bd87511b2a014404154a5880a10d470593f51c1d528e2f885790ace1a5c31e94a188f219da2eec1fb0be2177434b863d290610ec9769493809652460ff86768bbb35ac7038d0b1c3a52440218ccb1c1e107c9fa85dd1c1552460258e072917342ca44ce0f25da117c6dd8d6b07060dc41bc837f033a066411c82410562380c18080e505be34e40758a20a90717c498254818f3e1fac1fa53b5833a066407380e51a71360e0cd819902c907ee6c181fb1c0d17769bd816f1b2907ee6c18d0b1c3617742f3846703f609b46dd80430092332c6b593b502fa384a9dac043199600a475a92f30fb220c40248d6b0086332c0cd819902de05ec6ca8e0326960594117830d0a2237648a98e0a83f7159c2bc847f1b06342c70d84670bba0dc41c1828703f6010c0248ccb1ad64ed49f0c17b1c054ed69da8d6b05f6522c5af53b59ad6159c2ba8e1f09c6520a0fdc5670af211fc6c18d0b1c36119c2f385dd00520dc41c1828703f6332c6dd84670bce07dc3ca87df25e63ad620f8e0e83f736ec0cb8a8b005201046b5811b032e07ec3ca87df29020f926c1c5dd06e2) (q (ReplayFast.packedGroup 6 0xa040fd85790ace11e4057888b13f2099c6e0841d1b9d222e2bc856f100d02be05185dd0eae03dc1c1874d06e2116414080050af2066c0cb8567033a11e405788b9004d201e9f184968eaf0e0c1b884590502028c2ee81fb0af215bc2b38d0719f6125c23c8d110eae4f8c8ae8d208eaf15e42b384791a224f8c20e8d208e9b15e42b783e709261d341f383710706116414080a3000a17740fd85790ace1d5c9e6880708f2222c20884071ca9222e07b8197111622e604388a99492275c0558a009117066c0ce802701ee06740cc80e50d1e2262403c1fb06e20e0c22c828129451d5e68392ed1a221844203914d1a4e4f8c81a8d208e9b12fc2e883710706116414081fb0b8615e42b384790cee0de43a6868f05611d360ce819901c912fe2bc83e71b9111660028579033615bc0ce81e90086009c1e98493014606740cd85790ace11e40f480050086009c05785dd08b2344468384070c2201840ce819901ca0a340824459833a066c0f48043004e0f4c2bc856f033203dc07284910d1e226a057c3d30bba345472480f708be222a051c0af1cce34642ee821b1a8e03a4051421b87060de40ce819901ca063624682b0815f379c68c80050bba15e42b7819d03320f9c0308611015e03a46a380e509221a4c347828d031a001c10b879b0f3e4af43f5925b27a2449c74385db080a18da057cde7000a06740cc80a301ca0a34057818d9c9a184403082170f3e08fc3f58e870816449a057c61100c234642ee8007042e1e6c95e8eb91c99028e6f38d19000a17741c1819b06e20de40ce82af1a8e0a4c43c8877004e010c140800704ce27e201bc3e7279900160028cdd031a399c02a94170bba266c68c821b014600dc9d88de7046611640034037831a00147338cdd081a3932002c1fb0bba086c0c680a30be215e41c183710ade001422a80371336505c248869727c60a048a58233015e117c7248209a762377a057cd152762341a01bc0051972117c669400583f6177410d818d014615e42b382091972335c07b847919a64f349f18263080e00dc25180ad100e00143ab80ae841306341048413083e3922104c5dd133606341048d1500aa505c68883df81061d2c94693c925e508262ee821b031a028c0fd857907060dc42b3802b041207c40ee828108f239249f193f51cb908262ee821b031a028c0fd857907060dc42b785670aea0f7c1408dc527ea08221efc02b0bba266c10d818d01460f7c1198de300a6020c99e874c87bf17744cd90cd00aa00ac2ee899b0436063405180830e964a34119912707e24e7c6ef4209a946374a08ccdd3047a38fa051c5790336065c2b3819d1a4233947438e6f0056266c20983cd00aa12fc10482671b9e07a423c84411caa2b2c4bb897b0146009c0248d7f02321d2c0414119a51a1cdc08c83de841334846728e871cde266c25f84130af2066c0cb8567033a22a46e781e908f211045658b8312f6009c02482091afe046c60148a980aa104c0158458897f117c72a4459a79250720c6c5dd0436063467289191caa06740cd83d303d6009c0148d211d0e07746e780491afe08bca5441dd883e4fe20c6c91903f60e0c1b885f1031a18f434b82330502241a0c6c919046e06340ee8cdd19da334c20d8ce125aa2eca0eec8a903864b540ee841f0e5a3a5a0eec72d1cc5070e0e18e51083e3a0a0e1c423085239320c6c18d086a0dc41bc83c90ace15bc2d88197033207720c6c5790ace11e41b88379031a32e466e8cd308be0f2462b418d923208cc2ee856f0af2125c06581991232159c23c819b070606341b881970502363c09f937b1172058c10e8d0d04ce2a2457a8b830b064afc2cf81c31b7e11643c190d308be1f3425f8e829b7f389c0c08e509a1b36fc0c08dca917322e46864d8f933628046c78d039a0605d46864d8f84ce36fc0ba8d8ea76735ec0c08d6ea5634dec0b78da29c6705ec7194bd386f20dfc96a937b06852ece3968cf4923317741c18379276624646638bd325620ac46768295198e337465c857906f2159c1bf847919a6106c22f8ce125aa4dec67a834919820c645d952b1a7660f4c97694ae97a74ecc1e985790ace2f4c23c94ae97a7246466393b30bba0e0c1bc82b119da0a5466e8cb90af2159c23c8cd308be2f2431a8bd29bd705f46f549198bba266c9d981fb0be20f4c2bc838303360dc42b3819d2956341c029891908f2505c041874910621f6c9588d26a967020c98787da92332464a55d3b307a652ac2ee899b0af2159c23c94af115252cc02994b78c164d9614a9364a967379c20f8ddea95f07ec2f8838303360dc40ce92b0a95717744cd93b303f617c41e985790706066c1b88567033a11e4a5592b18c7a1a5c33b828103d24ac2a55c02b2956014c04187490e9a20c440487db1d1e397422f84a2a95752ac0ce819b07a607a40138049295b359c0b7817d1b224dec6f554ab805652ac6f38ddf1b724fe675c928727f152ae015805301061d2c3a492bd10621f6c6e98eb91cb94ece10d85dd1a4233947438def1caa52ac754805301e600ac22f841f01061d2c3a4928d10624bcc2d9882d276552ae02980f300561f6c3cf935b0106107c72a54a982f638da869c02b21a552860cd819700925022a48c91d1b5145266838df71bc6452469a5417805600c468854018be219dc2e38636a5cb) (ReplayFast.packedGroup 6 0x393407c94b51ae617e413f820b28ee0be472f870d1c4d1cf603c814f032e06746ac8827018202fc6bb826304fe1f8439e81b29aef115467d8e4c904f356407c88270e96020c6a1c04d1a85209e07c814f0af2065c2b785670aea067494692bd1aee4b9c22a80c704c609fc413948f1b89356600580471b52356422a8d9f251a33ec7248e4d1b8203e48954da9808e002c03c85790ade159c2ba82631b3e4af44138dc5291e03e40d94d9f9a861d2c3f2808301f21d3c7334d43833a066402a8053009e378c6a18d8f855a03926acc1970189354e08f81f89a2334447054d2388aa383c9738e069a43053c131827f104e36ea688c055149e053c0cb819d1a22030405f84551c1e098c13f8e0725ce36ec3f0873d8e7a209a688c603032e011c6dd8d111c0e524c301937e9a230314131916f104d341e13180c69973382c97e8a4f8062381a4fcc02925f9229e00288a7149e01b44fc8cb91a22341c6f18df727ea379a688c005149e01b44fc88a719723444a0b8605000a01342ee80830e9220c49bb8d21052a4bf47054d21800a013430285dd01061d244188219061a4bbc0358e771b6220ac1f993db1d813446002804d0bba385c6908def1d5200aca5949f9800a293c03688a70bba27e46888e6f1a4237bc01593b09a23229c52789f9000a01342ee8d110f3e4d6ca0b80829a23229c52789f90bba3444301941725f934464538a4f13f2053c31e800500d601b40268019003617742bc856f0ace15d47058d151bc6367ca0c87691b8a39fc2fc861b1a2217624fcc9f91d0e10647334d119cde34546f18d9f1cce00ac21580830e9220c43b48e7f0e0a1a9c73d4cfb8bc24bca416c611105932e665c841908263a1a65cce6f0856399a527d12f114f001403c8075114e091a483cdef1bee1d6c6ef48a780f2001403a824b00e6177469188a700f224446d494a11a21229e037807300ea01344838d211b52353c6f788a71971241e005804d00ea01cc03780cf0af215bc5278496819f351c6d18d191bce241c015808d0526033a527c019029e18f42fc801b0c3a1764037807300ea01345278d351a5e33ec302802b01061d249ad8831107a1da43148d5d0bbe1a9c6ac4a4f80ea013400589070e961d2494688310f32341c1488dde920f020c52789069a4700140378d391c2e342c707842b149e1d2c94682911c0d34460b78d7e9a1b45246ec4d05801600fc00247b58af215bc3da4cff8af215bc00287b580c61ed20a7c14f1d1533a60208134997300ac527808d019f033c3a44a0ba4ca4baa3c7c38306e2065c0ce80c1018a011c1414759a74e4ff22dcc19b033a07ac03a802683bb17bc01e878f25d5053e0ee814f1a460e0c1b881fb850607de2bc81970ace11dc06241dd829e348c02385670af211dc990414f813e053c6a985b9141607743ac8ce9029e354c04f8cb91d4a07ec035823d03ed32e63ac8ce901ea00ac02980830e964a341488e58941737cc036800483bb37440ee8e588b731d642dc8ce883bb1d64674802b03ba386a3acc14f1aa6027c505414f829e33a40658579013e15bc249806903f5053e0658579013e15bc0a7800500ea124a0a7c14f0b73107c72c414f811a03ac0278df3029e36b40158a4f0e92033c1498e1a829f37cc015804f0b72293c3a58749251a1d644188219061a053a3acc5b30eb239622dcc413085610a47398ea526f63a7a0a7c74925de066c0cc91271ce601cc0b140cf83ca4fbc41882170426033c2dc814f001118e621586050c7128461498a109767167c0e04a0b80c607ea4fcc413293d266e7078e8f0fb6379a45cc197033207623dac06909251e462bc856f092d1d3692d82c3a7460afa0fbcdad02ea38ea056c5dd000a332c3a68cbd00de01b40358cd7198e330445c80ad03ee08f4667873505861e720fbcccb015a17746748cb9198607dc3c882c38f6a32e4674826b058502b6002874d197a01bc66b806d198e18442ee804d015a331c665936519d902b645c891b080a02b24bbc29527361f6a48dc5f11233184c98240ad99ba00143a68cbd00de335c65c85dd009a02b466948b9800a1d3465e806f19ae01b466386111972339466e8411204e334a3a6cccb000a1d3466b8075198e0a4c1bc80cb07060abc65c85dd06e222e41438ce904d627e245cc8b9019615e42b789190d2e125a48cc74d19ae00141fd88b90be21d3466b86170c6d22e6002874d19ae332c03a8cc7197202342ee804d206633923a6c0cb097d17763a685dd1172266c65c49078336065c0168d05281233fa45cc74d0bba03dc0798cdc8eaf18441fa474d8bba0014031874d19f603dc6a3474d81d203c468c45dd800a342c2ee8d3901d6383a2eec0632892332a051c5dd0146102c2108e6a8bbb392472a84151ca1028e0518e6e88b3181497840a388123a6a002c00501460dc40cb8379033208d4a4640af87a61242051c38306f206740cc80af01460ac407240a3815e1d341b8838308b20a0405185dd033a066410d80e51a2a1d5c34780f714151d5e2bc856f0ace15d468a82671b8902be1b8838308b20a0405185dd03f61d5c05792dd2946222c453925b0f2a1f7c148949c914f353c1498dee911736e41498d32815f1d5c1bc8383055e0dc422c8281032e02bc47988a701564bb448d40af814617743ab80f706f20e0c157837108b2))))) (q (q (q (ReplayFast.packedGroup 6 0x365418c893e8387070c7038eb50016001402281c31ad600b417c823727c10be60e182f91c16002c014802d029e376470786391c3a4f7c6b346398c2e0e0c1bc8829091a0aba17cc00b000a01140e18d6b029e00b402a817b1c0608dc6ec80370c2620a4160c28d0209070e0e193cd005a0b0430c81c3029e15e42b78829055a124a160c2c10386002c00280470052065c6ef8db91bc601542068de701f2020c0ee874b04c64a349ff80c48583014c0e18029029e00b416093cd0c2620a414682f9020a39fc733860f01f24f5a082c61102090be60a781c3005a4f3434b8613002217c4009863d0016001431c83710ace04f2160c2c1081a107c73342c1a93639220e1c00b000a00b40a785790ade185c17c820d038610d4a41821b092d070e0298617008e0114014800b029e070c16088a71aca35e407c808303ba1d2c3a48263251a20c49fe87db08aa4f8c6c348a78386014c0238029029e229c3a58749251a20c43ed88c301f2241498192f31b963a8422a81dd04c64f8a482c047029e16cc2f782171ba60a3441448c3800e4d3c74148a7810605f407c8e82905318f43ebc6970d2918e633980bb0ce90be60a7802d0016001404f8045008e0be431c87d7105208dc0be8e32905f047c08e89d0905300b4005800505f218e40a7809f008a011c3eb8d7b030208dc6b747d78c2e002c2bc83710ade0dfc96a937b086a520c11b849706022f4c06587d701f235e40038e971b4638bc16fc2df06262fa23ebc199032e275c4f58a1f0b3e0ed41c781c10f061ddc39ec11b034518e6016800b000a0114a5642f985f200b40058005008a107c0e192b11af10be60058005008a0b066b9817d1d263942016c079005a24440168e55083e3a1a016c02d1c2e1cf46f787d71cde0be4160861113f10be6016873d1bde014c4538e171caa00c403c814f058218e40418dcf0e9617e413f820b251a092c17c82fb1afe283c75647d7805a1cf46f78053114e385c72a8031029e065c0ce87d7001601bc16086391a9e020c6e7874b0e9209fc9468831018e0f8422a939e8faf0f4c01688a7033606743eb8dcf104f07a402380268faf229c39e802d1bde385c0298e5500620b04041874b257a4a342f7863907c607e4022811f1afd1cf601688a71c2e066439e83d30b7201146bf82c102f61f5c71b805129211f5e01688a71c2e395439e83d30b72011c6e785ef008a35fc03a803101061d2c94692bd120a0f8a39ece550062053c0cb819d1cde015439e8dcf04fe011c06382c108aa0f7a39ec0551caa18e40228d7f058217bc02a8031029e0664041817b0e961d2471b928d257a4bbc1f18a0f03f212f475682db0bee1b443538eb11052524231cce550bde00c40cb819d0582020c0ee874b04c64a3488c80c6858303e4743402d805a0b040188e4c858300b4726802d0e7a0b0431c804d00de383c3eb8de68c730b04016873d0c72379c0298e0f091a1f5e6a380ed292a20ba31cc2c10bc200b439e8e0f04364b7431c804f0fae03b404147d78e924d6c418883d26ee241a31ccd351d1e014c42d42c1805a1cf41e988a70b7201141608d790fae0f4c2dc804700ea178474786390bfe20e49c492bd12091f5e2468e0f0ddb03b46a342c1914e1cf41e985b9008a00b46bc873d114e178401682c10e964a3495e83e300ea0f4c2dc80470bc22412160c3d30b72011402385e11a5a020c160848d0c731d6c74742c1809e351a016c73d114e00b4413800b008a011c31c8d231a421bb424689250bc234b43ad935f1b0e18040bd8ec11c7e0ccc992828d0fae0b043ee47d78eb6283c3eb8ebd1a56230a696c00b033220e441e928d257a4d6c1f1808300a224146b0891d29164eca482cd53120924960cc8dc11ae6178c72e85ff0c5220e495e92e102de2492376cd23008e01141e9814f0dda37046b98d3f0bc6013c041874b26b64af441e81f90c520b8c30085ff1cbe398c6cf8e5c8ddb002c6918047008a1bb40cc87e1251a1d4441c808326be013c02886011a5e357419e934a8ddb17841f186ed0e96020c02780510a6e34bca458d4a8ddb17841f192bd0dda20f49ad8083009e34cc6a98d2c8ddb4af42f083e3097a053c9af86011b5235946c581f905b61aec6c485f70dd936a69af86010eb64af42f083e307a6053c5078d531ba6375c6ea8d9f8c7a1a9c2fb93109a43229c39e802d104e348c02380451b76381ca498d6b1a4234e402780830e9635de94692bd1aa60f8a690c1971a41348e0cb80f901de381c69c8d21891a38742ff935f10724a3495e8d231a42031231cc82700161cf431c80f901de359e10d8d388c73229c4138045001600b439e86390106014c0288d671b22522c6f54639914e209c0238045002200b439e935b107a35dc6cf80530c71367e9ad883d0e964a341e9814f1bbe241c6b3863d0c3a283c9af8df90c0217dc6fe86a70bb135de6e08db91ab31784688c6050c51209e016873d07a6229c0cd819d0b72209c22a8d111ab235dc041874b0e924a344188d2325ce37046ef81e9105e009c0378d3e9aef066c0ce804d00a6009c0f48db89ab31cf41e985b900f207c41234d11832e067407c80bf1a424a1c6914827a642229a016c73d07a6229c03c814f005200c4017802d0b7237046b985f904fe082c17c824a8e7b229c0a793cd1a221cf40148031005a) (ReplayFast.packedGroup 6 0x159c2ba8dc51b72041603081048d0b00f44e845b59b76381c01e89f8845b283c171916683bb0774104c1b5088107760ee8085000907760a7803f038506d60a785790ade06d434b8490836b00b4104843b19a6335c6658405029e17c43428cc703ba18f40da823d198600f47bf878d0fb20be411693fc836b184c0a7863d005a10ec66980ad080a065c0ce85b5036a09fc02380be8b6b02b42f8824303d209fc023820b0cea16d4a374685805a082421d8cd3015a10140a785f10af215bc11982370d0a06d424886a70c7a4c442dac37106f216d20dacccf198600f42f783870af2066c1b8856f06fe15d41818cf127f61e543ef83e3141e12f40da8cbe8d0b08dc21d802d19ea1bf466742098412053c2f88d29279918e672680f11a7d0f7e00380f11a650be601e85ef25d508260a786972799077666b8cdd19da334c66384072299070e0cb819d017e00de33480c0805b053c0168037080a17c448c93cd07a6070c2dc81dd00de086a0eec14f07a6070c2dc802d019f185c1c18379055e20a43c840378af215bc1048491041200dc01680cf07be08cc6e182f90386392473380f91a8607721efc2f9006e082473380f9019e070c0a7802d0be20dc40cb8379033a378c02983df03d209fc724823d018e00c4715845501061d2c3a4928d10624bcc3ed931b0bd639dc73f8e7b0c7a1a5c30986a70bb216d61e4896e87bf082401b8de300a60be473380f9019e070c6e18e4903bb00bc041874b251a065c0ce81dd114e4ff2104c1c307a616e42da821b07a6070c2dc820900a6013c69a420986f20f4c0e185b907060abc17c83df033a066c2da802703d24ce4067802d029e082434b86391a7e377c14989228c7307a41e981c30b720be401880830e961d2494688310c721a1422a93fd25e6222c9b5468583860f4c2dc802d029e07a431c803101061d24418861705f217c40cb819d018e098c31b81dd07ee222c10b82130c1e0c343758dd68c73065c0ce8db90c72229c0ee45b5819e00b40a783d3038616e417c8197033a0134039806f07be1d6496e820904fe08f406384550f3a00c4041874b0e924a34418884525e616cc10b8df70b6a1a123cecd9b02ea389a3acc6170be21a5c1fd863684130f7c3ac82091c9a266c01894948eb3065c0ce8dd31cba00bc0ee808304c61d2c063928d27fd08260cb819d0412098c06384550c721f6c99e879c8c7336e46ef802f260e4ff2104c9771b7207746ef40cf829e00b42bc856f000a4bb4104806f019e4c4c403420985f200dc00285dd009a053c0168d150056020c3a48831225e01b46f187db0c7239da067c1c305f200dc00285dd019e4bb4026801b005a0e0c1bc85b900e601bc157941701061d2c11e8d0306fe0de419f81990412377c6c88d350796117c046888713da504c51742098eb205d46cd82091a5d1d667138d3b0413117c50840cf809a006c73385b900e601bc6d180cf02ea38ba01bc037282e00dc01780311b82053c0e181b3832e067408cc27f017d00de01b811907ce0be40a7802d0be215bc31e8697120a19cc33a845504c609fc0d986d30dda082407c8de70eb23932104c05503ba0822376c19d03320ab403680e487bf03e437641b380aa01e40d98dc101f20f7a482c1c30232053c0cb819d018219c405f48c380364c6208cc3e7029e00b400281190c7318f434b86130c71046602a85dd01061d24418800505f200b4461890500e24bf42d986091a4e36c4a0e8175023124161f38d0d25ba507a461c5dd000a01b49d892fd0c1237da31cc5790ade230c34a42f9805a053c17c8e0b0c72383c4828a4f127e387450f8005124a241a50fca4f03860be470586391c0e27e60a78197033a030405f845504c609fc6dd85ef13a124fe0a78a4f1c1e070c17c8e0b0c7201540cb819d0c124fd497e83f11a1603bc3f280bf1a724a3495e8e0704fe4cc46dd49258c2a520a482ce0f03860be47058639005a381c01889050c2a241c9f24905920a00b4703803105f2382c31c85790ade249449f84910032006c0a785f106e2159c31e86970bb204f435386730cea387c22a826304fe17ac6dd89d1a5e64a1c975493f924a2414703803103860be4705863900aa15e42b79339127e020c3a4883125de45ac6ec849305f2382c31c893f13a238743048cb893a306740cc8d8e927f383c70580550af215bc0cc80ef1a724ca4248828d055a04146ec492585f215e42b7849105f2382c02a86391c1e381c0188907124a388c306890525fa06640778d39055a4ca2492ce230c1a066c0cc8dd9105636546c184e707e6058c3f6830d271e454a483ce23120e03bc69c806d00d637644158d94920f4e4c7114905805a241470380311c1e053c17c8e0b0c7201542f8857907060dc42b380050bba342c23c801b0032020ca52845f0e961d2470e928d106218f430993e325e6176414085eb047a08cc70f8e031bb21a9c98d8e22920b0be403c843e9187038424946398826383a17cc2f91d6a381a17cc2f900de34e41e981c30b723764016814f0c72384c21a891b1c3a293c9ef8e0e8c730be403988c285f30f4c0e185b9005a066c0ce8027149e381c75a82f91c2618e4461c1771b29229e22a8d068c73384c70381e91b7617bc00286391c0645b48968d6a8c73384ca53948885f337641bc837f25aa4dec21a8e230692)) (q (ReplayFast.packedGroup 6 0x348e38f825b071132fe2cf8cbe999f02f466740ff81fe1e1a67ac0df19e934861b3829d0639207e1d881c081bb038440f40d781ba035a68ec24500ce093268ac7a90ef5343654e82c117a1342e994800b264d2f6e5ed915b176d3416092812b004d340e2c6847699ff13149c44cf581b2009a678c14d030d26f61be836f0605035e06b8026937326e44de85d88c9311443244ced859e009a66bccd70ee9338606580fa99af1e040e04ccf8b2a06da665c21f01ba0aca23ec571092107de2b3857903ee11f212fd27104be0e22663c047267d330e09f820d038533061688388997f03340e046eb8b8216f437540af87aa02ba65ed26b263932e635685d897d312c42714bd3812e0982527c12f036d287e25884da94230e8405e8286866303341984a0f83e209124fcc3bf071127460fe83df0601266e0a8859d037d25be344869a927f1a1c34585d8924b0b347e049238b4e125a48dc257050524661fb85208d131a2434685d89223168c2b741dd88160772173c38d05cd241e30193d2920b10449cb41bd8b3a06f2453c38f2435226e1cd9426913301ac9cc488b807a4e52193c10f064d0f8602c83e0811f06540474731832a1cc2443c3910f2121e62d192a690ef168c52d485b807a4ff2422c061283d20a601d8a0e904f019499b40338a2600ca2dcc5ab0b7108262fc820883670bd40d94807873251523dac59728bd1e7603a929a8f23160ca3f47598446018c12346ed825a06da342c21d267518e62c094668583160c16045b98782038c0e745b582be0a5a2bad2db037d04060e08f03020115be24b85630b61130e2ce8149037d12fe1de8f2087bf0df41b681fd05050dfe55e80a718ad0cc60a381ba864701b4992422d845a125a190c6710e510b7e40b8c608583029c0d4422da65201bc248421b83fa0932104c04704fe082a0eec6030062178429b8533262e0f8a0e1c32306ca0c820d9c10b2815068602993768233163422592d281ab019496140cf8a7214cc64840ad8336067441340a38bee4eba026d381042d00b601680a30342335c06a814f009a033c08c802d0146338466e80d5015a068466b8cd308360f4c2dc8233008a330c65f916d046e333a0d0c04d097d0356051802d19ba013465e811919c2339421381a119ae016c30183f101aa334a0d0c119005a028c6708cdd19ca109c665804d197a0f4c0d085b9198e457466941a199c233746728427199602b42b38575001601146698447197e13748ae82c10986331c64693890c0217fc67a8ced0d1e0ccc992404d805a028c0d0806f19ae0464670806b198201b466386110ade15d428e804d19963374207914d26a220ac67687ed19ea4e3c30d9153061a4aec3838cf08343046401680a319c202b40cc9329051a33740d08cc70436335c207810483431bb4051802d023233840568579032e15bc66e849107a616e40148045008e334c65f8cc30836130c2f7939507c6098c3ee80c51012115424f40a39a0a066c0ce87b5000a06840f5802707a608e405141a19a0a06740cb87b5000a02fc131814f264211540d981a1080a06640e1932904360a343ac816d0f21070e3da80051a0a053c0d981a1080a4c842da819d032e02fc13184550706066c1bc82af0412070c445887710f2009a0e1c1a1080a053c68287b5000a06cc9908455033a065c05f82630b6a08240e1819b03ba0f4c44c8026841318e40b683de83bb06740cb80bf04c64c8422a814f036616d40b6879c834334143da808881474c840a7819d032e02fc13184550366070c08c80a30b6a0cc46e78e5502db17bc342411982da04640348437034105b608c83d3005a053c0cb80ad03ba101421a8cdd19ca334c2f0816d0b7200a40228047197e330c1168cf10bee082441c875b0c5233b4300863d26221a9c67a4209a51a4af497382f908aa098c062416d99a610d467285e119961014663860522ba4d7c65e8837106212340378cc70c0a1014665819b033233b442d829500ba08541fb8cc1061a05b20eec1dd005a053c08c820912223392104c0ad0be2185c10481c30c6d0826056800b1236011465f937b198215e42b78497043608dc0b88cce83bb00b4056811907a6053c1b8837f03ba33949bd8cc1041201bc96a821b19ea16e411b8233008a333c5e98cc3197e0c0416f42098af215bc48d849683bb00b40568cd30232189c0ee85e10016082441c875b0c5233b4300935d0a1e33d20eec02d015a0f4c0a785b903b90b0605681b5808e093208cc119005a06d468e8cd30bc2335c30185790ade33749e9883725de124424991270dda331a104d2bd251a17840148045008e0f8c65f8d53198507760d98246836b06d40168ce5023304642bc856f100e06863b38004823306d42bc856f080a07741048d050232385c73781a11bde124c2bc856f0dda12420d0c829033a066403081a11a9e0b04072482980ce018c6f781a11a9d0466414814f032e067408c8cfe905333fc20285790ade16d4198880780c6124a3cece491bbe068469f4331832e06740608455017e098c2bc819b0ade159c2ba81990f3a009c40385e10d0a3714003860327a620dc44d83df26523dfc1988490900f15e42b781991c92370430185e30c52226c41b86391efe4ca46ef82ad09211e760cc81eb225e4ca414687590bc61a143c8ce49020a377a3acc5790ade) (q (ReplayFast.packedGroup 6 0x6bc1dc812b073e3a961ad83c89d4318ac1fc8440991714e429b8c8a9d3f1a3c953475da57a1d7274dc5f70cf504ae0958c7c9cb3038c34782b282570d6c095422b8bee19d2095ce5918f9035e74d812b024a035ca3a82b30456009a74dc1ed03d60ac274bc45125a53a4e8cf913104da3f2a747c22105653a2e36f872e8d231a4434985d89d07171c33a4e7b82b605540134e59835e38de1c98e029bab37547f4870d201d375637b86f31fc5330638e8cc09ba71b6455b4ca79ce62a440538b928c8b025c32240e79ba6375407380ef1fa1073629b8ca6835f39ec0ef8e591c6e165c0cb839f0e3606bc52594410f6a17dc36082fd05e206dc8aa8389039a49ac63d896528e218b449f86a09cf70d6c0d74e77823a3e42739c0a52665396671b8e591cdf074463e4e6b8c6a1a8272cc1af06b6077a71bc1af06b60782719c6dd22b538be25784e29c4f12dc2bd4e1f841a0cfa6f9c7851b9f1dbc0c343058d6a045c93442f5892e12542289422859f0c042fd8304835f06bc6e741c9839240b20d7c1af18f606bc5e18a4b16fa25944b48e330f6a1b04a20864b11ce0e7469a947118ce02a46f98b2f0f6a1b04a2085f712d225941ce893f28e2194c40b8c6f0b2e1c6c0cb85371c4e18b471784951c3e072c0e280df059a0b3c17982f51bae30bc0db803f0db2092422093250a9247ba717d3670c4247b439691ee9c3f16ac24a84910396387a713c5ab06a230bc16683bf044a45941a08de704c218840e28453093537ce12883b3019a32fc3c187870f4a1d8c3d7827101f60a840f88079041a18b41244dcf835e31f26e5c4510cf5365603981689b1f114c0614d6188963652507c3bf1b1d251e16689f891cf39645e141af9c6607440d78b53149637cc0d78e271c660e741e480cd076e373c62841af9c660e740e88df3035e1ed43608a4b1a6a35841e482bb28820edc4a388e711d62d0459086d928e202a41a88fcb1a16469481e92732342469414f862322f5251e1db825105760ecca2080cd197e1e0c3c387a50f5e0a8410680cd0576192c6e7894b128e30fca3880a90c5a283c1384d6187662bec6b087850f121f2443388050b3e03345b881470db20d4439781c3052a372a6f9c1af1c661ed435a8817073a07445828bd70a6e0f241db8bb7028e35e436c83510f0a1dbc3e4873f0312070c38c8079041a35be313824a866316742968df2835f32d471981d116aa0cc43258e371c6635bc1ce8e2f07920dd41d48303060a07c40d681af17c632fc3c187a504e202a49598ca29ccf1e143b781829b8b219c3974d6f9c6607445aa8e33073a07445f18a4b0662192c71b825105760ecc0668e67013e02a452783c9076e32fc3c387af054208346518595036e4d340958245048618d46b785490112018c6e24e67819a094415d83b3197e1e0c3c387a50ec61ebc13880fb054207c41068d7e9cc714d41ec84c70aae11a26b9c245049a019c95743319c660cc404f81d11c6e02a47318d731681398e5f180cd1c6e094471783b3197e1e1c3d782a31cbf19fc34f4e2f97c6292c15d8ba0866338cc5f1839d03a20f241ba83b707662d5462983311c5e051c3c286d906a20d8493e4e2f9496397c1d98ba104a20aec719839d1c5e1e8c13781f1060206b423d4e5f97420aec5aa8c53019a0d447e58d0b207939761e483bb03b539562c98e549cb30aec5be4e558cca1caa68ac30306ea0f22108cd1504e5083e108820f2879394603581629c9309441d587ca9c7f18649574e339c66078271dc581023a14dc2674e3794962e82719c1db07764ab2717c781197d38ae31186e69c4f0aec5cf4e239a2a09ba70fc5770132114478d4e1d974202945764d95892e1a2c32a84769a3b02c468e80269497292c63d8d951a7e292c0f045758b3a15d270dd0730315384e2c08e129c2f4ca40059322997b07240ad81551979384e08e81a694970e6c1ad83c903fa0d6c1cd837506ee0eec5254e0ba39e0f22286c71b0736165c3da944105fa0bc428681b69c0f04749344e0387720f226fec0a7034937e6058809c9bb337643c24df787f21252324c6570c9217626f9c4a90ae937be36b8c4a9bd7102c7ab4de7859a0cfa6f1c0810a7206226efc785010214e46ecc76f031100de01b82809baf33d48924dd59dc63e0407a903e9ba73b8c76880eb1e6135be6b78dd180ca058a6e7c14706a2372e81e884d21bd37262d384909b8b40f480f8179208135ee0fe839b008200fc6bd447d8b4e11f26e1c6150dcd370600680e49b7f12ec2bd4db98f8a1dd26d8c81124d136b603281689b2b31f41ad8d949b531b543974da380d64b7a6cfc3bb0791366e93488110ed9365663e839b07920eec0fe8c7d07360f241ba837714970c04525926c9b23019c8a24d8f82b650ca6c4c7c50ed535761e08d5c9b0f02dc1404d83828e0c7a6bfc0790102091c31a8c949af749b41be8300949f16445274d798b3e153a6b9c59527050cc65f18b550662314a6b7c2cf02120c026b3c37d061135963d487869ac32bec65f8b589abb1a3c9524d53873e34d26a7c6d50cfe1cba6a5c1fd0509351e0fe8d438cd20a1223ec47d0a3934fe33394409a770fdc21f4d39a4d604f269ac6650e5134ce1fb849488db12741ec846c9a5f16ac34780e3254d34b60f78cec9a57119c8e94d298abe50d2693c3750601) (ReplayFast.packedGroup 6 0x1fe03f81e089371c7416b838885d7007400780c0851f0074060407f83b60a3c1ca807f0772095c06b819905d62bb438d83890d722baa175c07f051e0e540cc83b904ae035c4db871b07121ae461080d7051e01fc4db839503320ee412b871b07121ae4175838f09360b04650449b81ae0a3c03f89b7072a06641dc82570e360e2435c849b058a1d0235cc3950cce1ae23a0c77506a60e3c0c783b918a20ebc88c46b992361c9494782010d5644b2175c39503320ee412b871b07120b1493892770ce21d04937891b0d6a1aac04f81f10da20bac49a86b885d70e3c17590350f810bae1c7811b05d526de12b8d5d19691ae62c681990b56038c22592a10d221c7477146b7869a0b9224dc25701c612fa190c59b1d1501fe03f81da8537047c56f42598cd21a8a12ac3a3064101fe03f81e084a707a40f5824480ff0a3c5cf807f239e035c5f786d915520e54610866728a21c942c78c15026e51b408e825280ff0a3c5cf80d7243601fc6e9839515d6199ca2887250b1e2b7c09b946d023e094e29b8cf9041f42f4897854880ff0a3c90d8b9f06a6035c1ca9287071e063c8a583bb00fe34345db87750ef21d0c16386d902361f143de836917b60ba4172824f0d6a1aec0f88bd70502163c92d8e2e80ff035c1ca9287071e01fc33394510e4a15f42c786b528da046c45387790f7a204c17482ed058e07c461f8c45050a096471d800b007e0f6495782470c6a30da0a1c121093501fe1c7914b00fe314465082c70db20b04053877522921f14a10407fa296046c1c789b71376314465082c70db20b0405387750ef61de48a487c50ec61ef41298255063e0c74174814305361ae435b80fb00fe083a943c395064149f60ff80bb0509496e9b180450d9e44925cfc0d7173e308a90dc28f239f0e548b24d7f807e030265bc2d306852e7e576828f072a45941dd83c9069632d41c7914b17c6314c08d82c7173e1dd43dc82c103460b94651809f03e2350a5cfc7c510c20b1c08d838f031e1b643e5831d1a420834397854b114e1de43b787bd05d20b9438381f11afe062a147c28f03c119163328722851f076c65b8645051e47b406b8b6316e22a441c7818f0db2035c5b1834d075e0b1c8e78b9ea3db0e648b24fb3879a3eca897c6350d450ade12282b7049532de0f0828f077219141cc80d7225e2aa48b281db071a0f2455b834b058e2bac69a8dd3194e03141d78cb723d933e635386e6996f0d2c0718e59239e33e411a80ed196d47b655b83af1ba62aa41638d09239f3574661824f288d44be0ed8645051e44bc8d0c3991c061a3c72c82370d41330e2dc8cc31cb145be2c78726a25f035c6108645051e0e640529165072231441d7818f077245941e4834b18a216e407182c7027e44bc3e287cb0636093c10682aea2d74a0c0d1516787321c9a8b2c3b722550a3e14781da8b771adc35c85baa2bb04848adc6bb05d13f5e30b85d897c3164c332938296b3164ca34428f851e07823c8c1371f310a761cc83c8851f19141cc83bb03321c6c06b879115222d8c5ac818f071e0ecc5cf8d350792329c5c980c506960d641608b710eea0b1c36c87c50f960c74127829d051e0e247eb8fdb0d5e49ca3c8c64507320eec06b8be11a6a39cc062879115522a741c682bb04a20ecc1e48d0906b22adc6e982c71fb650443259155a8a21c942c78d9f8d4e51b437347918c8a0e645f08d35018a035c1c88d9f06961e445d48d0d06b21de408d8bb70f7a0b1c17486b50d761c9c2c78bd68f230e44739839901ae0aec128915b22ba303c08e8791182a45543bd515d81ae0e6473982bb04a2046c8adc39103463e443bd813722ab1ea42c7945b04e544b62c786d09b3f19141cc8d9e97c32f8457547558f7a1d525f0d12d17c2452c05280d7184209441c89148a2970ecc1d78bb6a293063c628811b058e45163be81a2a25b19141cc83bb22570d641e442b9843a0ae27d9c0611f6621126a7c3b50b3e0ee410e835922561e2443383c906da0dbc1a08d4f056144ae1ac83b50b3e2ecc0df80cb027e387670e84be9c930eb43e28781063606ec10680cb055d38761be86849b9f1a3ca3146458c8a076a670cdcf0ef1191667081e0854f0a9c3224ce19c3a2bb48958c53196a035c611834f058e0e3c0c78ba10776046c0d187750ef61de43e287630f7a0b940f88e4917c61b641d7831d0f9608341278265055e35fc6704e4981ae308c1638e49174144ae1ac8cb5225644b45f1512b81ae308c5d08aed1c3a0aec895512f8eea1cf2896c21d1cb144ae08d835320650ade02182b6a2331f143e5824f0b72038c09f82af041a0c6a869c26506d143361278d5ca0e717d414250358e861cf2819cfcb10ba42027e0c38f0b0204840d3499b875a266a754c041002e04ca6f7c5f30d99292e12787ca89374a0c17441af803e0044060412b8db237ba06bca4b035e04ac7548fc103be035c0cb839f0e360f0493887b52882165c40b86c10d8e038c2d5926b0d22126c33b863f092d035e3da86c70d820e7ca208d3512d2065c1cf871b078249c42cb94710d12088431680d7056606dc9ac9327204f080c1234fc19d520782790c00b02693b8e258857a9d83005400580c2893716e42d5844b093615ec28a902c9d7b008400980be9d6b167c1da81be9d5b0e7c364858f0e552ece1da8bb29d53)))) (q (q (ReplayFast.packedGroup 6 0x4bbc1c2837b1c120ac403280430112186c6f2805b1a6e1c7495d92738a261b92704cde500b634dc9398834831b08c411d87d90a464bbc418818d1c1238546f2805b1a6d38563cc80611a8938267048e15051a4c04030821506223a02980c38106f60d046f281c502ce49ce27383ec9c2b0e041bd83411099382671680611bb9376e6f480611cd10636118823b0fb2148c418818d29421e646af87011a7906361c0837b046208ec1a08385031a2132291c8310a46376a38bc7011c49148e70285231b2e1c0471287171c2a21042898e0d26021ba23ecc23b047e1c6c3ec92731c3238143868e210bf61c0471287171c2a382494b85e1097a0f8c26c803b1ad949ce41b87d9047608c411f875b1c7237c4a558e7126fa08fc118823b106e1d6c6f887d9295639c4082823f1d6652ac73882311be21c7414a8eab25920c3493943dd8bca130422e83dca95708fc38f8577070e15b42b281e907a6395ca558eb3250621042ed85f90bf63a747538eaf09820f7422e8e88a95708fc118823b07a638e438f871d06f60e040f486d5068235642ec85fb0dee3abaa52c293091a35426accdf106220e141bd861d05623aac14a8bb107fa10dc5da8e9d09da05fc6d580d51b011d6ea52875b1bba3564714475b87a61c7c2bb871d070e15b42b281e929564a0c2ec861d0eb61c04732475b8eb61c0476154ab8bf217eca5486050e1a37eaa54c077294f1c3475b54a58e2638b471485e1120e38c2a51c6030c0a3792a50cddd293f1c046ff549d9ce2395c2068ce68bbf17842ef8e60a93718441f09265a4ca0be2a4cc26925d53efe1348fbea92b017c27b83f48bcf101c22e85e707e20004979404d8c0a0132a49c11d19c2384aa48c1470a9e0d346f94d578896355a42ac5ef10a94c061869152857b4c0415e548f805e020a98ac611262952361719090a9170dac1b6875f0f3a0cfaa44c5690b6134561c98d1490ab21541f24f21802e3c82705c3951c1552161cc8724a907162c0db44df8b0a14ec26f547f873234d29f6c65927d9069e1c781a6a8ef1b5c2804923924612526fec5831bf9077602a81dc8d730b5c35c5475870600b43258371050d51860178006a8bf169ca30543f871a50faa27c073289d34b61ce8d051a5a0c2224dc19b0935516e288941ca8ab3d2c20e8f70a893007409a5447872206a2a1ec36b068550d61ea9498a8670e445c0542fa3523cc420691b4a84f01c499b481f819a207aa11c0e701da03a40788ed8a84315b42bb8496a83f169c28e4ec781f203dc763541d80e6100aa0cc015001602fa776c6250bb12bfea0c91bc9247248c201464995fe506407c8eec84b7176412d8648a8332bfc82954178722069aa09c39f0e5550261ba836b06054ffe0ad9124a7fb3ef42da879ca7f7007400780c2a7f3043409a53e183d24f829fac5970e554fbe2b685770921293e1ce8a4ea72b02040c442d185a24e529f2c4252401251e0cc8946a7c307b414153df8bf219ea9edc64b00594f5e134826720054dbe2fb936f0cf54f4e07b8edaa7a30edc1dc8fbca79b1b6455a53c99da63cac07b8f3aa76b3b649d9cf6908ce3d229a8c55f26a14ebe2c98476a74f1704a5853a38b2a11da9c4c1e927114e7e0538a6ea737080c02553998b8a174c33d53978b7a4ed29cac6c3226d45e6006800b01c9135626a91789a5734ac8f3539383fa19ea9c4c1eb04854e0690e923708323d929bfd485029d47c61cd91f0a6ab0e6c9aa4a778152029453b5377814e2a1a9b5c2bb178133b69388ced07112bfe07680f11ec92bce5798aff057627a29b2c5c90b7a1b2a9a8c56309213f4e7e9826d22714d3e9a68f3302f64222872d0e51e6605bc844534da33a3cac0be9080a67b0fdca4b4a2b86a228aa99dc5d50b861b4299cc58f08e61c9a65accb5058e360c3e34cf199e232d2999c533266305246f984c282871aec0a15325875e496a98cc7750f720e3c08d88a705d215f435a8726a62f01fc5345257a4ae0e22983c197260d4c4e0a48dd8a2570e5c89553078b2e34e290dc3ad24354c161a88188a60717ec3664cad995a308a771c35906b60b62461cee3118617626e0c0631b82022297bc5f904154bb69618e509b0f07fc6c352e1880a4b2296ec33506b94ac619c92b0a5b73b647ff817d1f314b0e00e801701c932e69358cb90af5230e461802101c94aee246843ca05f40bc89c52b1821e4ab635782d8a1870e3c2c090c2999f0e846674e49828e3922376c591074202dc37652ab80e24aaa65fc3b3197d0a6e08d829a9ccf051c73381bea2330f0488c52a582be16e22f6c5ed25d54a8625a857aa537164496952879d821d9a941c62125ed49de24e8102a4b735e436c921b8f0a1f2465a514b8a72062a6c1c251071a1d4a65ac2c7069a360a63dc07903112d4e2de85f91ae501fe65a8c7b03be01fc1d2916501ae30841a980d718422d4c6288d79058e0ed436c8147285d45263dd82e8a25b0d341744c7b80fe074463d50db87460e2285ec201050940d6036932882870e3c0a18fc09dc7007c00c80e49c3f0d9c1628e1f05413a2e226857a9ba70d3418f4d0d8d7649a2678c7c70eee229a656c6bb19592f6e1d590da97af14cc6784b9f871e063c3aa4aeba506229a4dbc2c70ef9219602281328e8308741de927a8d7312e43594321875e0c8436f814d10c9) (q (ReplayFast.packedGroup 6 0x1c6c291805301aa0abc39a87db0f32181410c830d03420a343ad87691d7e356c2468e7d109a0fcc6da47698e0a0aba3adc5df1a211cd62b687051c4115b638e871b0a470bec98142af8a46035411e805d19ce37c40298e191d1203e415794b71d56123473893b10062395a157c0d5047a38646f88e890e3e0e142bb871d0ada0dec2b2871b03d20abc6a89421092650d4149861d0bb2395c2fc8ea7108e11745ea452381aa08f402e8ce71cae063620f8e88820b05ec6c040d5820a148c3ad80d50e3e1c740f48735031a0f4c2ec85fb1d5e1da428c86e48ed31bdc759418d820a148c39a8df100ba39c4a4e895703191cd60c686210c364fba37fc05d293a020a1eec4131d11063629181050eb61bf475941058eb60174082862d0c2a18bc0c6837306f60f2462f418d83d217d44a286fd0e6904160f485f5128a0f743ad80d500ba1c7c38e85d9020a392c01886ff031a1da437e8e808ed31c7493946ff9c1a1c7437f86e50a261da237fcde500a63a049de879f26b6020c07c8e68820b1bfc20687d90dfa38946ff89830c6a04148a68ec293071c6c4c647d98dfe103438e86e50dce139c289830d0fb2373498a46ff8e3a378430886fd1cca1b9437384e70a260c340c6915327ce1bfa1eec5230eb6035402e81e919ce17d44a28cd9130633243088061199a0e141bd83810c2a184c1a08cf7056233bc98d8311052a1e7c1ee87eb278d260e4a28cd919921c7437e8cf712ae49cc0c649578c22018438e86e522e61b9a4a6c3c912ad251638f871d07a63f5a4a0c42b1c9d24f60c0817b1af920fe3868e9490571c3467947d9830237b23b4c1811cd91d6e714805d04960174668875b1c5a10346ee81e90bea38143b486130fb11da67028ddd0e3e1c742ec87690fb3453472047698e36041431a898c820b1c7c34a828d02091d6e38f871d03d20f4c2918e390bea3f5a291c05d1add0fce3028053106e20c49778dc722a50e1e20e8cde842f05d46d540d587020dec19f805d070a15b438d85730496035410b85fd0c5a184c30b82b10a4a0e1c7238dff1c4a36dc761830f052a2eea1c3cebb06f60e0419f838707e60e141bd82b11c1a379473c8311052a0f721f9c38506f60ac41f98d93062613dc62643f3a6360c443cf87eb292a36cc1ee82951b2d0f7636b8bb4870f0e141bd82b107020cfc7028ddd1b3238b4720831909ee0e1a10bc1e907020dec19f805d049617d406a871f0e3a1764125856d0ae60f4c292838106f60cfc1ee821707e6148c39accf71d02103473245238a460c4418c8d9887e733246f2840d1bc10f761e9838106f60cfc1b984050c6a0f741e483f31b2637fc189893c87e715b42b983d30a4a0fcc18885238dae25121f9cdb7061e25321eecddd1b3238b44158e46842f15b42b983d30a4a0e041bd833f1282260c36f8e471bfe0c3c6db418d831a338c736840d1ca506360c68cd5082e392a0c6c4090846336206ac71d1b8501760c6805d01aa085a1c3c2951769085e10b8411083a392a10bce690816393a0c6c05d031a101402192e8831b08fc1188df1047638e46d5830f06f60e14021805d080a0e0419f9177055e38646a8829306e60f245d740d580d20174202939c80bb08ec118823f06f60e043ec883101aa38e46f88e1900ba36ac10b8e71031a210421b8eb306823564a2d421781aa08fc3ec82311efe37c20c6c0d5047e1f64418823b1c7208c46f88e1900ba36ac38e818d1aa20a4c02c83e104264c6c2fe830d1a8a3aca0c6c23f046208ec06a8e1907a61f644188e391be21c7c1c28577070e15b41bd856503d212341588eab0c160a5410a818d06224a0c759418d9cae3a742b285730bf217ec75784db09821a745ec405d80ba1cd418787db1ce2084ca528eaa81ab1f649778831047608c41bd83810a461d6c41c928d01aa0cfc0c686050f32085c1ee805d278a1f6c69e8e411c6a20fc2468e2c87bb1c742b685731b3234c46d383f31b6e0f746d0851d00c21bbc3ed861b1b650f7638f8577070e15b42b281e907a64a0c2fc85fb1b3a36bc6da83dd1b490fce6d3831127161da210bc7990c0a085c6cc8d3107e636dc18891530ed308546d08295091a36ca1f9c841224e368210bc605278a1da47238841224e38b20c6c23101aa1f649778d931a6e528c6f2805f07e10356118823b0eb620e4946818d0bfa181406a94a2831b08c411d87d90a4620c438e818d1a821e6410b8219051a0c346a683f30c42351628c86ee87e74bbc41887db04320c3410b828d0f3215dc38e856d0aca15cc1f986ef0c3621346aa43f389ce0fcc4268d449a9b0c3411d8d4d109a34f26a6c7d910624c6c4268d5e9a83063411887d925de34dc1f88de49a6f08c411d8ddd0eb620e49468d37293d03561c0837b046208ec69b834107a6010c38f871d0aca15cc0f485d91bc217ec1028dfb105235a406a81090a2240aa69bc3d30e3e15dc1c3856d0aca07a442092831bda17e42fd8de11bd237d41ee8dfa831b08c411d87d90a461d6c41c928d10621c7c2bb871d070e15b42b281e90002063469b83d30c42210428c92830dde17ec1868d411bda37849b68dfa9a831e6410a828d106a35346a0936d1ab534de000823104761f64291875b10724a344188d3700c238547258cfb1bb6115481182911cea345c13f93589a6f08c40c6823f0fb2) (ReplayFast.packedGroup 6 0x20a631a80889017047ca484805829a524a3eec11b030d1f6e26c81b68e031e0440f46ef8d2a12522efc3c507110fbe69383c887bb08d415943d78b023432012c3ef05b627142ef870107a60094009802107ae1c5c2cb83a528821ed42cc8d350cce030c0db813909b20f741a9898712d2074431a916511d6110c4a580790ddd1c961d186670e491e661d1940687af231c1eb89688eb73f04a1484ca87af4c5c3ad819f004a004c09987990eb624d41ac894b058e0f5a3aac58f0bab199ca2843d78f320d2c3ad8935071e1c042ea83d705d11d3e1278b9e8bab1f043a1875b126a175445389c50afa51422eac5d50cce27122eac79906961754490875b126a0e3c0cf818f0e020094009890904a20d64099894b058e0eac1eb875505d10f5e1eb86b50d7627143a789a68fb31d541724799938a0e643ad8799262e199c39294510b1e4cea3ccc909262e17544908251138a0e643ad8935071e063ca3f83c9132e0ea41db8887136e252a2eac9c507721d6c49a838f033e063c38085cb004a175438d839922ca0f244a582d90dce0d2c3cc82c7075e1b646c5838914964c623cfc66712351e6601280130265138609984e08eb70b6c1f74701822e1e64463870102361d6c49a4799912e045c2e185d507ae0fbc06b811f134e164427186cd074a06dc4b4807f00260084a3f8d3f01851e5e1d281b68eb71d6c4e2476986aa20123aec62708811d6e1eb86c90e9f163c27147498b1e137238bc71b032e165c93543df87be226a385c2cd06aa0edc19f4701823a269a23bc70b08ee1c02386c58927b11c2e9ec83dd0b122632380c5a30b6216244e546ff8036004c99080048de7168428e46ef875a399a34ed1b9226a09b47e746518bd25262327c5890c4b16842d8462384d2526a069c75d01a50f760098405003602241ee460184ce402a2dbc79b0fb50f761ee85b68bcf00f442a45df8ba2172c2e185d5137116de1e985b71e963d642038f648b6f0f4c2db8413083e47d22dbc3d32402103490e456d8b0e51ca057c5a3015d0f761ee83d30ad916ce2128dea8adb15b47a3840f1e9115b620d84091ead0f7621183dc8a470e6c0fe8d6724d9128e166839b287111de1e983f38c6a10f21f7c89701ae24d21eec3d30852105c8f94387898a0f92199c03f088d0c961958324842f16f42e38676840f0f842db8650840b013c077842b010507962c4916683bb15042d8418d80a625da082ce950de61c2c74c85df1d09016e02d874e81ab408c940860326bd01de254882324d101d638e862306661b9a02ec6f90de23aba028c1e51f6500ce02e80d5046600cc0288075031a339a03ac425070d014666a89411cad00ce02880331cd207a406a83ef0bf6014411782331d1220fc7184051806603540f480510bf60fbc72581e901aa01442fd83ef006601d473a82331ce238340ee80f90e3e1c6c03b845508be19ec13f8d1680ef1784018901c80eb0354119803303d201442fd83ef00ba1c7c2bb871d0aca192c23b84411c9611744bd8c8726221a72028c1dd01aa08bc11981e9042e0f742b683ef0bb6081c102807500a218a441c928d0a4638a40ba8d9c80a3386472b8dab01f200c422e8051290d01d603a85b30bce0fcc03b8e391c52390c67f8d7080ef180407c84a3101620f403b81048c031c5c70c44a3894611740bd8d748bcf01d42d9893d1c72390c3858e348b670f4c2b285730212009c81583850aee144499b86cf01b24bfa2b6c3dd0c96085c0ee803301aa08bc1198e2d1ce252a441c928d1c96148e018902287bb0f7410b81dd01aa08bc2b685f9040e081471e8e5b1d6e52a441c928d0a4620a40ba84bd1b0a4cbc6d7456d87ba00cc06a822f03d20fbc716870d1cf90fbe38f871d07a63bb21eec03301aa08cc38f871d03d239c475383d30c4a0fba10bc1dd0066035411782330e3e1c740f485fd042e0f747388ea707a60fbe2fc85d887bb0354119822f006607742fe805d03d2085c38f871d06e60dec1ee85f90bb20f4c220894c87bb529c71e4217842e38a472b8e4b0c0239940ba8d9d0a3215b210bc5b30b6e00c422e92f30fba210c32741dd80660354117823300ba1c7c38e81e919ce334466c83d30c4a17642fd882a806701740198cd519be0354119805d0066339c2f082170c06241c4c98839106e32ec94692ef0bce07742fc8cea83bb180c38f871b0e9e179c0008ceb19f609fc0ee421781aa08cc02e803319ce0f9c97c8cde80670354119803307ba03541198033045e38e402a83e71cae00c4377874925de01541f883ef0c1a139c759856d042d1bbe06a82331c321bfc07c8e8883bb115433d40338832180c02a80d5045e1c140198e051c52390c3ad820303fa4d7c0188839107a4a349ad8cfb0106115407980ed1a1e4c9c69e40338e0a035437781dd00663a8c0ba8db50e023b141f9c51307e500ce06a875b05fe07740bd81751afa358c01987011b191d6e38e871b26051bbe3828e61030205ec0ba8e531aea367426c87968adb1c74311833d0ddd0fce38e82af8c461b9206ac0d5055e0fcc2b687051bf5177e38e85de87e7017406a83f3055e15b439ac70519e5177e310850f0dc9148e2f0842527750fce06a856d07e620c441b82af0bbe344421584251c9d0fce02982af07e610ac20c8e110f321f6c7488e69091a35221f9c0d50e3a))) (q (ReplayFast.packedGroup 6 0x2e7c873458da7120b9c6a287290b9a0ee41dd85d30022006400f80e5011218d421c86ee85cf1ca41dd82e70772234c468858d11aa0edc011801902c61f4c15d886c8fa70eec1db88d7069a07ac1e2917b0b9a437c8d1831919f24692173c58d0e520ee417380230e520edc00c83bb02c60ee400f80e5075217342eb86e70fa623e4494887f057603341a983c520791f4e0f587d3019a21c415d925b11ed21c681c90450632407a3e9c19110f621c436c8cb485cf23cc1db83b9122a244c0c883bb0032008c0b1814705ce1e0c75a42e7876e0ee448a834d058e0e341d487bb0ea60b9c1e290de8b1b163439486b503ca0dac35a89310d7645bc4d1458d8d6a1ca41dc83b707760ea448689ab0fa64e6449b88ef129e249c16381911b061f1c67a89c11366163426d47d3938e0eec1db83b907521f4a44fc54127b11f4e49b88ef129e249c1c681910b3e0b1c36c82510fa621a472f872e8e531ca444f871b1381227e6ac8d510e52004400f8d3103ae02fc38d8937113e232c680c0a5023634026acc7290e3624326aac3730791354639483731d4935161ad82528e5300440f6801903de007c6a283991a2e0e2401680050c961ca40634d459a8a07b400c81ef078e35526a2c90d1a8a35426aac389032e35640024d45872e0e4c6a28d590b8a175c0f486cd1aaa356c6af82690e123eda6afc64b03d21c247494d5b83d209b41358709226135566aa826d04d645026acc011003e02fa6aacfc504d23f626a8c1ed03de35041c449ab926e1aec4d54d459a8a227a6a6c41d278535268a7919f04ce3f926a2c02d24e235146a64cd781e2335a6a2cd45078e094a6a2cd45072e0e4c0f48d4901ee001c133890c9a930904008801f017e174c2e28019004607a40448133080a18d421d86751fe23f0c7f2900b22da3e7a6a2cd451a9235361e393889a930f1c2e985c50cea004400c882904a535161c985c50bae0f1c8cf86cd0e1247326a0c0110032007c0cb80bf000934fe0f681ef072a4f849ed83889a7b174c2e281ed03d206bc3398288806f0e5400881ed03d2007c01b93e09177046c45d4d378ce64f82698c0110046075c0994d2d83720762693c6df1a1d349635a82e8900b14b440246258b0a1892455c11d023e22aa68ecd1d1a4a42ac20f909a9a4b1034209909c9a3b3be477b84071df522d6008801f285a34d406148a5914a02a445a4d1b8a6a20fa68cc011003e02fc12a81ae9a2f065c38d83a524e1344e040914a9a230dac19f4d0f858e374a686c21d2595039e07394231d8e3bac0798f849a0b1b6451a4cff99fe3c34876817b20cd33fe67f8efb02ea424267fc17102de3cea67dc0d7149933de00a800b018133d60a8834f0dba0eb49334a118ce22842679c583023a21241ec877b0ef21ffc409846b0aae1322677cd6504e5046638d811899db0f642bf84ce99c715fc7314c5198a230c266cc57f07b211c2668c5f3252d31460eb8c50999b50fc3c14cc98d76132a65dcdad001e4ba21b1c3a50b2e04b41b1427da4d209f42614bd587ee507a06dc2570162036ca264bb59be606fa505c39f0e4d1d6e2c081210eb50cc60a4833084fb204c3c2402f805e014c505821884f309e413e8388975f185435785d8973f0c4c18791808623439c18890d69497186c947863d027900e601c8d768ec318f430e85d8835303ec3b081a8851716841454013802634b212dc01304b5272e0098cec938b004c99c49b9802634124dbc0131cf51a460098690934f004c6b042f580260bd249fc013127d267e0098dd6932f004c68e40dd802603724c6c01319e9097e009825e8caf004c32b468980261a224b7c01312dd261e009947c9307004ca384655802619524bdc01328dd25d600992a292d3004c98e4473802611ca09ec0130279176600985d8804f004c01343ef87260fba4abc0ef25f925360229404929707146e049418e3e1c6c2f88672927b014ca474935811201040db49218c064efa010c0211d1923ae01f884a8e9b03a43a648cf80824ba244bc5bd0dc921d6a2b8c0a89b712bc29d84da909304740d2476986fa0dbc180474d84ce1d32056c013015a001238bc00f10911a5634a87171ffe11747f7471788c2119c9004695a472402c22f920e8ba3204c3fe45c389b21ed21eac3b707a915b61aa92ca804b0ee493d40138026009223bc3911c250f561aa93e887a70ed426140af84da099c8e040218066001c1348e10803710442158f46802702bc012801303ae0094009847712ea16b438b4013804a004c2c383d30ada19a41ea889680271da44cf88cf0ed2009423b85d10b86004c01085af0b5a030400d867b26fe49ac34a80ab014e21d234ac6951a4a117468948cf8ed2233a00dc01b000a49ac463c373070a00cc1404769804a11dc2d685af07a6006c00980210e3650b493580c700091bfe21d85448d2b11dc68c8d1b0b5e16b493545cb87261da2247c4f71e190f4e37f83d507a6123c34a8492891f172c2e885c307aa123c46393a30e2e19d237fc5cb04aa272a2e5c9cb0b961a562d180248b97172c2e886950e361bfc93585890e2e23ac0ed4909823a37f2483c033070a0dcc14148eb87a60f542d580e3092503fe07f81c0918f17442e183d51d7a11e423d85930ce9225e75e847890ab05ec834484388323d2241fce13023a386a415c1492205) (q (ReplayFast.packedGroup 6 0x20843c583d292bb075c45e492f8b3a06444974953934226d44ae895292af150429f8527103a255c2a5894f134225762c088bf03ae258a4abc5410a7e167c4ab495983ae22fa4abc81d0a4e06441e883cf129e26844da882312a7149c1e583d1098e132435a811d0f6a22fa4a7c3d1079a052427d4945913e257a267c5a928491336266854d099d0c6618c802e927f035c521493d81ae29aa49dc25706da0b4c141926f008e009a49bc591027a138a498c8a71b72343a497c3cf07a21f32285c3bd0a15196632c8036925701bc92f4927a812379a057d3d7015d234630a833519f104d6022828f0269232e1de83590a1513b6334928489d313b427490ea918733ec60348bb8b4645a2449d0eb21ea13a487748839106046c08f8acc91072a9408e8c0484270a4c02c82128ec317dc31f8036802300443b046918022292a344c0111289004e008801284b7004412d4673802232e232bc0111389195600889b88c4b004445d45d9802226da2ebc0110d21174e00889a685eb004417a45cd802224fa2e2c011133d159600888d081bb004406e44e180222632239c01111950b9e00886568513004434441ed802225ba0f5c011130d07a60088982835f004432a416d802225ea09ec01112e904ee0088472817b004409e403780221762013c011004d008e9e58726803f162c9ec401982e605f47824011912618940f681e9002204ec1d182811106075c68c40118c4a00444b881d7006d004631282630b9a17140f580110046175c0f482e7003e006412182470c6e101405e86cd026625ac1ca83c51a7a0a242b2845502d902f60f581e9003202f412140198c4a0b9c00f81af003202f61ad896a803f174c2e283a1017a34da00cc5c50bae1b341738019080a06bc31282630022008c00f80c1026611542c3896b078a0a240b6c57309c605b20d7c5cd0b8a07ac0f482450c6e10ec21c81af05cf0b9c4b541af8b9a17140f581e9048a18dc20286250ba607b446184e1035e19cc9dc44e18b8a175c366862504c600440118455017a13840b648c38b9a17142e985d712d6075471b88c3124d224e4e0813b11251ca6269854482db17142eb86cd0022008c09981e90e5226ac83c816d214d0b9e0f681e926ae0b9a494c39f0da1249e2e985cd0ddd00d604680348acf14ec43b45658aca159c93841dd8b0a0772100c201123524862c293d89233087c07082b2922f1a8431e86a2922b092c021824486770cec19b838892270b4ca29441988322482161c65104d20b0a486c41312ad240607c893d261e23d247dc5810242132a47cc4b11aad23de1d293f491e717cc2f8872282d3003c005816891df424c0b78f3c815f02bc7e848498b3651da13cc03304f10f5e2c08848870f04841eb403b80760e1a2d9c41d0b6523660659422913f161444f41ef83de2eba145c53b0515235e1ca8e028adb0edc2b644db8b0a136a02dc41100b523566288ab891a700cc6de48d1816e265a465c71b1a7122ee38d9306916b0d9470f48ad870632f217ac5a705e9096e49f825a915717c45a948a586a238ca43fc35117ad14360cb850c90f70eac6904871876e44aa436c2d50d651f4e257853d17a91e7e38d90da806b00d497292ea851334fc17341e787461e7a09dc1e7074604ec0f681e900fe199c14494411a311e5e1c782c08d9714fc48c464585fa0d7209dc13b03ae04ec1d2887102760e940f681e90502079a09dc13b12d63464365413b9a321b2ca168d190f2e2f8432285c50022008c2eb88ad12561f4c368813b12ba048435d8fa28fa734645f08959285a19142c485cd0bae227c26f86e512a6258436b849d200d1e5ea168d190b121c6c1cf88171a6a19143cb86cb12ba23ec45681e903de0c041a585cd03d607b42eb83910b4616c429381d9128e524c08e893b0dce3e3c18c8fa48f2f004401181348c8b1914452473d814a1cf2365c1ed03d20e6414082e68c8b029405389008c730d5c686462583ce0b9c44145938b26191226fc5a10a7616c21d4c53b0c490c5e29b9492853f0a7c14c917e862b02940d142a3887e090421e40198b9a17140f58011003207a40448637048d094e1ce948283cf094c1d482a305ce259418a85270a6e14cc4ae896103ce21b426f41e7895e16140f3431585ce24ec4b288fb0022008c00f8315062e23640e980bf115a1e5c09a4317822e0d2c0a381870ed61e046bc431585ce24ec4b288fb069607ac00881e9003e1f4c4ae86cb03a602fc456818f0722029408e94930c723e347c78f91062e0c543a190d28d970b9c2e285d703de07a496781d9073a06dc18486cb10e322d44b547d385ce07bc0f487d303b20e74184886d8d9225c23e9c2e712ca23ec008801f03a602fc4568797814a24ec2e680110032175c37386d9201a3f6c2a0900701123b721d4c2a304a60b9c1ae42a384a60d5c3cb82e711f6006400f87d307520efc19783bd11b2039448b80cd197e0aec12890450f0e1ebc39682a28fa70b9c68b89708f2f0b9c49588fb1a8207ac00881ed004607bc0f4801f017e22b40ec8133014a046c68083bf1f1a3e441c4826912d60aec1d38f9f122e1c841588fa30d2e1c147ce4729915622ec497425384a60b9c39489530c6a25aa394d389002200648ba458d8b2e1e5a173c2e706b61632188c7290fa60c4486f47d386322e7c8bd4729a34a) (ReplayFast.packedGroup 6 0x3f023dbc63f251d1cf6163834f028517464538932898f0fdc2258dc8823310bc4628119098e23a208cc42f138610bc44a842f023214dc4d28817126623143da86bf288214cc4d784af0a722614293807f03d24c944a486e302d514c60e28494816702cc05c8026899b17cc2f888f6879b12bc2984119899a0f342178119135d11ae1128036823310bc4b3842f0ba223a408c89a508d6047c49980d71129046621785d111d2225406b893302324c944a44119885e1cf42e888e9085e164444a84af032e51ec2718985023212bc21789951386127438d897b0b4e4b4c22887ef02761e0437183ff1d6a04fc292478b8dc604ea39ec42f022e1744474859f08d626940978933292225242c8819713861c6c2d392d308a604f40b084010b86509208cc119138511ae21783cb138611ac2cf842f101e1e042a78949112a32fc6a7891e8ba310bc263455d89161492298c53d02d513e62cb8e2e899b10bc46244c99aae12cc27043cd885e23142cd842f07a20f3436b84f912ce20840e8878b07a623a2235c46b0999131e0e8896688d71ad43da4469823e267a217c42f08d211ac0eb84c9098e25944a988be899311a425e842f1046261c4c644c788d216040c784c707960f441e787cf101e255a263c59f08d60754217859b11c511ae234842f12c6208c4aa852907960f4423588af031e160408e84c9101e0f441e7859b0f9d11ae234842f12c6074c4a988da88d311a4217882307a20f34235895512c622bc2cd81d311b60ed40a4853109f6130a235c46912ca0ed4263846908d610bc4118149037e1e14944894f03ae265a263c469085e2562235c42f0b36167c45f81d111c511a641183d1079a11a4235859b0dae131c4aa895f12b614bc27c8973103a1ddc4b68d35285a205c442838b11fa1cf449644c788d611a441181d50aba14cc36b859b07a20f3427c88210f162584478947f098d157636b83d112f2237c29783b5029215d2263c3d311d911ae234842f132210bc4b189b528fe26c2234c18f0b0611ac234818f0b060754263446b8a6611aa263c42f104625544b1852f08d70f441e683cf0b361b5c3db4469885e208c4c088e30aba2242217c46b0ba2160c0c78469085e14ec29383cb07a20f3c44684c7023a21bc26488ff101d17462358469085e14ec29383cb07a222244468581023a132440c877f08ee228412a8872898f07543e8446b88d221f443544698fa210bc29d85271166131c2e88469131e25ec3f8881111462322234c5d1098e1f44217853b0a4e11a44bd87f10ff625741e583cf014e160c2354469898e1f4423487f5102a075c45188cc8feb1744263842f0a4e1fd22e8c4c7116610bc29d882312f225f44c584698afe1f44217852707960f441e7880703ca192c35a8468898f22cc41184c7131212744cc44c7904610bc29d88b3117a1f44263849d133a075ca1688b71206228ca148476898f22cc3e8842f0a4e208c1e583d1079e25e44c585d10afe201c0f280a90c961ad426384709193075c45b48bd92e2263a459c42f0a7622cc4d4842f0a7622cc3e8947f135922ce45988a310321dfc45e8fc108ee0f5c4e48939121e027c6a348bd90321dfc45987d128fe095423b890a914716042178527114522ce43e87d1119251fc466487d83ae1f464b987d1110a208c4aa849d12b62d644b647d190fa002c217853b12be208c4aa8527079625cc3e888af110a02047a488818ece4de42c6487d904625541e583cd110a02048f98f490ff3100404447d187960f442c0811d099220643bf847711fa50b44b6442f885e21dc4ad87d1104614e44aa455d893a167c2ae47d1904625544c1849d110915762c187d0885f250c2d0882303ae10bc2d88589114212744c5442f92860f441e7842f03aa21ac437818f0b06167c1da87cf0aba1dd40a388a71102172c43e442f928616840ea842e8fa30f2c1e883cf031e029c3e8442f928a11544d083cb07a20f3c217818f014e11ac3fc87cf0b3e23c2217c82307960f441e683cf12ca22cc0c8859f01021f3c3f7842f124214d445e49438b42250c2b085b0928721dc0ea88df1346051c4a1813f0b42147c28e86210dc226644ce81e9100d268e43b81d511be16842cf83b50aba15f42d849a1919a160c4ce499f8d7613324cbc8bf0a6222ca27dd2d909f51fde33293ae8ee71dcc3fb47f58fea25ea4c6c52d1301261e29a85311341260e1e5920092f70f2c1e68081085d25c624e897c91ff167c3e745d1904626244c5942d11fd11a623484c78ba2131a4a2c5890b611d6e35d875a925f1ffc23848e1a852384a451c3cb07a2255a411c92f1046228c0ea88f0914725cc411c8a3125e236c2d2858907a20f3c2d889450a7e074c4b188af0b36063c2c0882307960f442c0853712ad228e2c481e503aa1ad449783cb07a20f349ec889f0a4e14fc0eb88e111c6228c2c084c70dae166c27c896b9036203a4b2c1d503ae228a497c92f0b1225924a9c59f076a130c296896a8fa31f44235455d83220f441e7855d0f1606fa497c953125e26d42d085b10752161c2c589ad133a23344b888a092eb167c3974971823a15f41e583d11bfa25be3bc88130a6e1322497c95327b216742be8585135a14b44a7892f103925ae3c29289129d25964a993d892af047426449538a7e15044ab881112a6149c4b0c59d129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb44c2947493431c7c74b499f899a18da18cc60f063126769f38844933341040778f32932f19a48974995810e11024b9c60907ea4f9c47a452192e614824c8c631006d1f5e31e86130fad263e2fb8308931b42740b790f89317029c7f6498987ee14922e8c2e12919089e11385d1015a0e220aec257072a05724c3c02d0bba2616325878e8ba30b5411485d093071aec5a549818e36163c9694749895e1d224bec5f120e525ee82380e91fc125e62e09274861f411c8cd80ed1e750af6149830f057a084a4b9c4b50dcd1da60fe876924d9244e2578973122602224b9c04109b9244e0328069284921b625a886c82b30564489486d8dc221b24b8d30b05010a3e9a58cf7051d25be211888a82bb4a140ae828292db3d947ff80f323790a3e147816292cf01b4031824a92cb4d3c9a6818102fe3bca4b1c5bd225125860e281da92bf038c0ed495d83364ae24add05d0509256667b876692af06b467f4955a1663d940b7910892a7158433794030a35253e9619179027125262dd865c813b009c451809c8ff32f543fc941e92870b1c08d912c927710b42108f48927330ac61483d9184d24ce2e683ff22d11ede1cd89d088e71edc239415d808e4c8a05ac15d016924be2419150816b138405a492d8336389a227c6d10d52146a05ac44f016a009a48fc82f13b6046c511490fa63e1492485c2d728a523fe1a888fe82c305840ac8026920718c434d48ff86a62f9a47ed349180119be2b093ac8cbb19bc32e8036889f113c0134843a8ca16cc42191f2889f25a422748e384ae238a478c0410b1923b609c802701621632474c4b50d6502de05b81ff0509238e1d08d86914702c445148df8cda1b4246dc2d30f3d233612b828084b70b9c100825a91930a0414285f1202123161ad8e5c917f088412348bd8c2a02f245bc3c506b65032442c017001604e2080c1a501fe075c08083990532459406b8c1b169a4c94625410b803a042c78d410183a203fe0d28c750b1231dca3480ff03b231d42d181a50b1231dc2d8942d053204044428e5901c61a3c24a86a1086a1e72080cc7518ee069414c942d01fe031408047f18d1e12543ce8e588c57173431586a0857340147f684c51f3104062d185890b62149ca1681bb18ca2dec561888707221dec3bc87630f52204c3f88c5b03ba31b408e810117f604dc1a984691f32050c22e836704e504061cf8727251e1b1c360864b03d217341398df704a2038c5e040ff8532069463a8c772882194c1d2942d0b12168c2d880ff110a1a3c350862d0c6a195c2a240ff98ea31dc0d281d3165a168c2c485b105323194a168b7b0152510432983a50b3e0ed415c81dd102e195c62d8bfb0d1612740409325020203fc6168bc10196518a15cc52718ca2dec05487b50d6a5104329865f0c960e946368545116e2feca368353264a047c3128c2d287e1db43c18187176632fc09f80cb17821a3c15c48b78d8205b42e68ea11bee0fe49ac806309221634459c4530ca922be3998836915b2d640d245d388964b8c2e948a3816e009a39cc1f303ea1ce2450c11f030d1ab6356811109752256336865b006d223636c8c2c91130ef4a224885a6d62dea412c6d91899208e2e09162903b15ec35884ba8adf032c2b7433386664c8a39cc739104906ee0dd80a9014e2a3a0ddcb91014a2b5a0d2c2991962069440e8cb30376208c5ef41bb99660aec63c8b9d03aa0e54334916516a21a8c62783b1019a18d40a38c9303760d446ef481d996220740d28823196520765ef81a519620a6463c881d16a2033465f87830f0e1ddc3b18cb30b0e168c0eb8ae9110a0f5c07d8cab010207746494885813e02949c186691739069663c8c9f0532221440e8b5111122ba40538583034a22345ef41a58762033415d8b9d072a4594627814703761e0c3bb81a5114e045c60f835b112307f41f74885993e32c414c881d16a222145ef888915d2160c446c88d173a519c3ba87811af2353c627488d996621ae347886b0d4122260eb8cb0910b32fc3c187870eee1d8c0eb8ae9014e0f5c3f88cab113e324a2ddc71d25990026004878c823304642dd473b82321cea004c1190011209608c88248e670464399473982321ce239bc1190e6d208e411887d8d1e21dc96288ba90e74dc40b248238b46208a437c587108d21ae46b82370049208e3478e9f0d4224ac45d482184a20aec139481d83aa32c2407c0a7093a1fd629a8cf28fe3020493b47ef97663c0c07e4101876203342cf81008aef0efc89287ef0bb215dc1c28df88fdf176445684531bf11f3e1ad821a8adb0f54a13856c8ba30b9c49d453d8b2e175214cca6714c60a64a168a648533281c5208a6714c60e6440381d50c9627c41da859f14ca51fc52a85d113ba0e4405588870eea1dec3c088610f522ecc14c8a150a9e353c519429984a209cc14c91650a7a1cba2e8c1d714c5166690d854e8a7b1b64519442f84ae28421e8c3990cad0f3e2c7813b0e450f2e055892f0ef504662178967085e046444a83cb1386160c4ca947f13750f2e1e783d10232063c1e587cf0eea046421780d70ba10f2e21783cb134a04642cc859f0b3623a44d784af01ae24cc453811b0ef21dbc1a98d13130a14f41fb816b284a1b5409f815f12920ebc49843cb885e04641e583d10b02047444a80d7126625bc7e047d18efe) (ReplayFast.packedGroup 6 0x1d1a6d0c3770685367629b8a4a8a5b1e242cf8dc484fb16740a4852d066209f437b8bb48353160c05381a88f4317c43d04d998e3a1c7c01b4d978cd249f26a4c069080533d66a4826904d63eda4c7c48522a10486a1481209307260c58a493b99ea24ec6cb898f083e48326cbc42b27c9364e5fe86bb18dd3636795919b01ea3f2a6c5c0ef207936267959197083e466a6c3c30f01e203e47724d85874225a445182809b03165c6b849198d1e24626bec70524a135de2d1857a9ae31e6403f4d6f8d5212ea6b4c085048d359e09d90288b77112c9d4422986b23872113c3a1032e036c3478257077a16ec93d8229044e0b9c1414d6586a6344a508ca110201358608681389abf2c5c07f494984ae0e5494294751291186630c83449ab74ddc5bc4d598dae4f326abd4190ecd3546a3f81e09a9b01940b247e196da1f82693c6311a4d351e34f85f10d4133b61b6943c97cf1afc0f444bf9c060dbc25f49b5936a2b0608d811f1581048609086bb19d928ce1c88be68ad70e0c51944738ad611ca264c5ab099135162c08e069a83166ca2c493b8a4e24ea0acc3bf02b1254e1cc8e0291b7066c46d42d982260b6245bc3c7116d15762d3855c8ac7157c4a944738ac611ca085c19b021513260cc84c880471c740114ab3815e001a3f0c7e1156518063008fd304d63efa300d1710c024722366c5f70d9934fe332869e9a7b02ac4fe4d3ba3ce09a48cd4a778b2e510432989c0942b285453b8af69a731e0475a4d37a3ba13dc8f545778aee28f25b6c0a716d908461c88211288d2bfe1c894929333104c91446498c92266457f48bf8c5a22fa698c62f0c6600da0e4c19903911486290851c94cf0e4c533485590aa3c3a693c6610d45348615d9342855f0abc6f342d98d620b6268cce3f0485345e125891525d13446122891525ed2e7e5cf8e12911b1b5c4464d03a2d223e6345844b11f206bc6814481807e4cfa1d5c2c70756360c2404d0d835e11ea3ecc2c707561f62411c823097522d606588b499eb24ec67a4d0186da432a49dcd011276263a680c41b084e10a47a64cfb9ece4e0420a8f5699eb51547b24cf380e60592670c16f216d0066872801920c205dc7794cbd8c3600da65cc00b02652e462cd8b90909f194c34f4733876a1b5c19846bd8e66213c35e4cb585fa1632659c36d1a2129061c88a40914327240a6852d11411d1e08d81870e8e1952655c5490a3d1d1e3a3876a935b153c2cc94910f061bd44d64c9f8df6450a63dc14706a20c5a0e6c533039926b63dd894280ef047c03b4801874a165c40089ac98eb0e3c8ae4387a18650a41c3452b895214ac3ad4c6d86ae0c0a628c613133d313e4958496985b4eac40f4c2b8cc61a8a4e1c59f1385303636081e8980b07a49474be78156388c4434be1a2321dd2459c1e5100e17dc1cc85890e360ee412b8985004622542eb8221004904963608125032e1c6c45984bb08a215ea5efc53f1a752f5e112816c8cdb0e8c33685f30e55263e901923708463d9a459c1970e3605b4360812507f218bc25d84410af6021445948db84ae0ef446d495ba32e466c22f8fca86fb256c1be898e8c7318e447180dc97ab50ac01346558caa229a3a3c54d0e8d2c6e0a6814916352f069fd8ec102c92a9e5d78aa7023e2b525d7c11b023a30325cfcb9f0ee92db651780a516d92e7e40d84fc8cab046c67041b78caa06da58bc14d02922c5a5cec62d0d412e460a686df09f922866c488a096f7088472c4b538976007400b93fb135d18ae1cc858f28a21c9c32f86530d7e18ac09d4b5186de0f225a6c3d9213d2cb61ab8de695d30d5486849e7829a05244f34ad786a62872182c2cd06ae07f41808305113515de4ff888713a9036637685910aee071406f80d909c204f4a154acd869631ea450c34d11412b0e1a8838d058e047c8ad4ab9914e27ea542c049048d299e1ad8e0294cb1a347474a6380c64d6412e813d0b1921c643881da939b273405589e48fc3274c0548a84844f00cc113473b8c6a4e120f3c3991c06079c333823d0d45023e047873b0fc12956348890e9497051c1a88bb49483221c05582108efb063c3be9466854f0a9c92e8bd29467163c4c089a1138d22be4578628942b02a49cf429f942a0a7c81f8295207505660af81590b8913e638d8a1108a6163c0cb89a107fe100409d84f88fbb0d4c3ee4a15a386464c1499058937714d44dd497380aa25ca04ec969013900e62f7803893a315c44e849a7a6ea269a481c663120528460cb929a92870e3c4a14a07873650ea234c53708d123e638e88f893930ebc4e44337866e4aaa31cc257097d17ae1de8638807717ac01d49f186b619f24eec5e11a9927462b184dc8acb09fc2b249c9829a349a06ac40701a918961d286248f171c6c0cc929b08a6169c0af85b501be1e2a4e3c09b04c1271609f87d293870ed44e1490f8b4e243a4e1c3f70b4e1e0443081c1037e032c09f8d33263e19fc6d4852493830e7c0b6872689f304f427c49bb87b211a24dcc6c70d82173417a478b8b2e1c6c257813d134215743c584f8936f02ac4ff49b5823a2fe24d9c09f07ad26c615d8b7e909723c442549af8caa16324d6c20b0092011c2c648f1807e23c24d5c5a7130248ca4d4cfbd255e1a2c24a49a7a66a00424d2c245273a092a113c257044d268e36c89d2930b)) (q (ReplayFast.packedGroup 6 0xb042c187790ede1ef415a81a9063611540d580c5071e0b043bc876f0ef61d8c2c180a705963f4408d81ab071e0f742dc81e112a622c409f834b0306020461b83af15210f760d581e107760e6472e834b07ba04fc4b0818300f2039a1eec1ab127e449406580fd01021a6c3e98790859706ac1c782c10ef21dbc08d85a9093a115c0f082cb073203e472e834b0306062c09f85270d360fdc1ee469b97120aec5e54457a3420782165c1ab071e0b043bc876f023607841dd83990596032c0779125027e060c1a58e5c85971c6c22a81ab018a029c49f819907760e647c88f81026e2134257858f0ad6495c2ae41a983560ad410792a50b6a078406591ed071e0b043ba87ad0ef6160c053811b137e2f8c5d083b3057609445ff8d210352217c3be8a3305421934305807b08ae0b2c16487310e710ad615a8559a39e078215ac1e10356083c1c782c10ef21ef43b78583127e16a415a831b98a6250c1d7834d023632b468986d9192a271449842b5872a0e3c16087790f7a1d542ea87251cba158435a8d9f0696250c622880f062e30dc09f8988841f24fc5628aed07320ad43aa86670e4a0a6c56f81370a6e459455b8d9f0db2083a15ac39922ca06ac4e780a9071a11540628399077624fc55b82c7069a0ebc2ac8a9d1cba16e407188b10d1e396415a813f159e083411b824f093a0c6c34d87c70c961fec3a9855b0aa211ba2acc3af058e0e341cc82bb04a23424a0886d90c9645547ed41ab94d6290c49f8a25152a277c08d838f07324c5ca3f8a570b0615643aa858f14121c9c05586b503561de43de894322ca28d22acca9513be51fc52b8583127e28941a9811b071e04dc52e85370d762b6c45883f7142e0ecc3e8886910b2206447d84a70aa61b5451a8d05058e250c39785590f721f1443d46d58a6e16a40af8525107e1b5403c875d0e312b6e52e853728fe295c526854916992a560e88a42927f24fc1c981d11189196633586589527035c5fe437d87360a141be828089470d5c2514a91831e0d341638be1114d29a64cc84111ee126662168843084e103c7ad4843885610a44cc442d99f64e042168417243d13a627491e28b671624336401b94d2210c2d9801a87f710041fd8544951f3bdc77d841d1dfd2a368ec91e708be3f92544cb1b028e2cfa541d1eb1fd2117c8ed4a69908629a420f84071eb529a67a6841323ed297e6b380368f7732946508c690f76075440b8b4303ae326c1da859f15b614dc08e8a4b0b9631023ddcc6919421eec09f81d5168605240a38c9d18820edc652858903ca51442fb8a5f0a761b4435386ab1515297e6508c690f7607545a18149193a193c65247bb944e31a465081d503ae2d0c4fa8adb076a3ad408d838f0f061e1465287770f761dbc2c481e528a2384c0d186b5193602944a186bf172a310444a83531a264ccc6438c9d07fa1b8c145496b86a64cca27ec96b09f92916513811f15c10eae72283aa860b0e6c18249f594d227844fa81d514891d1e3a3854b0ca927864f08a6c946f12bc25b813893c329145448a690b3e28dc14c814906a61b5c29981d70e8e278251bca6915062a245349325146e2a341d48a5e951b0edc1a9838f14d207942c4839905b612f40a183170b7e51b4162813f017a2a2e1ac8342951329a4513859f076a29145448a3714da07943648a8b14be278408e8d9c951729a40eb8a4495132914543c5cb144d282e2c48a0a9507075c4f04a818bb232dc0134a6f87a62e1a4e7ca87139e29bc0ea8a90939f2a1c4e78a92837f167c1da8dd9037d273e0dc89cf15220ea460b8a80939f273c5378a8f02922a4429981d91516227c54483d30f0a1dbc54a9395102e0d4c5414a8b951e2a44608873315192a0654a8a8115222a340f2880728fe162435a864b15161ccc54789cf197e1e0c3fd881127b214fc544849d19c5305e60b8a9515220ea45468a8b0b4216244a989cf0b6214fc544808107b212747a482412709305ea3f8a94982307545374bff8722510c13946b7823645ac35b49a78896168c96389a7092d2fc62de8e8290ab215483590f102f63c4a42ac855212e05bc7a0485582ea05c47804383870621540c0817f1de10e0e78390ef02fa418a0fdc19b03f60372180c149029a2c8a0fdc00b015b0014056838306e200b432581fa80670e040198300975707444f98a35144a167c2cccd050b312d960cf81e08d6f0b1c08d86b696270d4c49f8bfc95574914807845f2431191e24686a08b8f1c6c1cf8947077e16940cc8589059a173c2e386410c8e1b94a098ead205a0d5c1a14a9981020e4468d4a279842289c58981d517fd289e5ff84dd944e2a645558c2116ca047460b84dd0f0a1dbc612889f18122eac0408539183a30440a483b703120d445f84c1196ca13743c2876f15322aac08e8c1718420e6444f8c0901022eac60e8149253a06225d5c3a9184113766108a991556047460b8585022e0f4c60e853b095e13725b2c59f15322aac5b287750f0235e440f8bf11a9e2eaa5b2cdfd184a304412a8b651b530e4418a4a9995323082557c49500c6220254cc1d717fd0f76290868b08f9070655d88d50f0a2abc55b942d28fe07544e980c514e60ed42cf8cbf03822a6406589530d1e0f74073407380e601942204baf975e2afa331c6632179369e07181d89aff02446bf4da586a6) (q (ReplayFast.packedGroup 6 0x51fc2cc846d0eaa163ca28864b0a9e30fc5db8bef16e232fc12882bb01520e34677454f86a2153a2ccca350b322892236c1e7038611b41a5947f0d1a153e2cf854f0f12219c3c2876f028e0ed499286d91bc61f1a346cc3f176e2fbc6228cbf023e14dc39987830f0a312c408876f1376062c61b8079267911b60e181e728fe0e6472e853d28821ed45d5864b0d6a11b461f8bb716e22fbc6228cbf057602a41a9811f1999070e0f383b50b3e205c06b8a5d146a285c0a3854f0f0a1e243e488671a0a14dc1a881c30e5e19fc14a835b1cd615248ce41e792a60d6c0f381b903b620045d594410cbe194c32587b512a60d2c1dc947f07321f4432b868d14ca088431682b114c6091a3e8c6d11b3e1aa41da859f08da2fbc622811f0a6e1ccc5da8c4b027e1a3c2d38e6b195511b61da859f0a9e4c9436c87830f12303c5b18c150ff6219c054846d0f8f1cbc461867f1cd51eb66298a6b01ae4c94611479f8e5e19fc3504799875a06443e5824f1c911e462f088ae8f170214043813d0bb22f52216c42d1332210c5348f588efb0934a1b82428ebb2a2458d8c3c8ea71aec57147398236047c57145c18b82225a398c6bb195d097e6cc825e8dab1b5c60f469199ea3a4a304c8e90d7205922bbc587089635da2b5c10b01fd14c67398a570156277a194c263065222a40528aca88fb11f40be81731d9511f67c581771d91115e38d8c7e86ff182c9684121892a072c090430ba30e47cc4b98f488243042c0e981d50a62037c45d8199092a071423e853f02420c2c1bf84568ab30ad46ad80a5157d0dfe1b7836d073e1e7c09b80c506fe3e641cdc9b515822a8a1bfc2b50ab20dfa185c36f06da28ec4ea8a3f147a291c3fa879f136d048624a81c501be0664085847d0a7e149c0e981d50a6222ec1858a4706de0db41cf879f1476275451f8a3d0aee048450e430b892a071406f8199021611f429f852703a60754298836f06da22ec0dc84e707360e7c3cf830b093a15665bc8bf718c62afc1a98a988617031409b888306fe3e2c7d08f9700be18241f687e906162af462c8bf50e7a1d6c25681528737042c24a81c508fa14fc0ea8c61092a071406f837326a206642d484910ae2157408588bb0a6207540e9925d08fa14fc1cd86e30dc200dc6a3831a873725e42ac839b0cf61a7c63f4559826e0d7447f855918c114c608585a90a7614c4a124385944e046c5224329856a22a206fc53101be0e1408588bb0b5206640ea912503a64d44248847d0ae21574194861508e60ea429f845798c22b245238c6b101e31ca194c6a1021611f429f83a903aa22ec62f89f518e21eec4078ac681bf4fbc06f41ab8c5a264206fc1ab03320e2408585a903aa115c2d78495092207142b8855d0d5e037c194856a81bf06641c4810b08ae12540e285af0b5212442b8855d0d5e14ec29f81d303aa06ac06f89470ad71b9c30a83238d4231fa06fc6af092a038c06f810b1176139c09b856b255a0c8c47f86e7001e0bac30a808919fe006c75d8883211e3e4c84a8905211915ae35785a924ba1b8c01b8d4718fd156624e8baf211e101c8464457892a071423e41efa3a647742068f3a835707bc0d5431b893a1eea0f7c10b03320e2466089470b1216a424a849124ba282c0e285710d8e0bc4179855d1c5607bc12241ab821616240cc83890b5206ac2488727251e008c3b042a7818a04dc47f835d21023f2c13bc91f056a2a9a0f5c727251e008c46f41ab8b52042c0ac858928da1c9a0acc53b05164ac4a12410b8216066422b898108a602d427c878b074a1c6c2c889a1063606ac49f85a900fe1ed43cc86570d7e1b1434582f501be038c15381cb027a0e242c693fb2815042e0d5807f08ae09dc085852111620fdc05a85970e3606640e285071a66114c0f588f108821f5ca20410b835601fc13b83f7292e15640d580b500fe115c13b88b10b2e0e9438d893f0b52066447884e1096e24b42ae8451090e1ed46cf86a7077e056436889030215156605a827707ee115c2cb83a5121e1a44699452187ee0fca13bc0b508ae165c0d581d100fe2c4c49f85a9033215246458c5d0f6a5104040946d0b7e197c31289ab04ee4fdc0af884b06ba3cf222bce6f01690c6e22580b503a206ac03f87f718f9060e1ac909882af198449981ae816b06ac05a8aed0306115c56c40b5830606ac49f831b03c202d46518c0f00fe15643aa8c3f0e7a326205ac31b03c206ac05a8d9700fd02d61ca83bb035616a40cc80b5224a01fc8b293eb132e1a2c24688f90a92148205ac15701690c6e0c181ab063602942b5431b830606ac18d856b97422e4c22bcd5100fd0f7608e8c14863706ac18d807f035624fc6978d5118462f8c15d8d2f0722063c08d81a30eea1eb40f083bb28fe2f8c12883b30f962f6c62985b502be0d6445a431b8722063c0c1893f1946303c08d81a30eea07841cc9165187e0b1c1a683af0f9644641288bd0830706ac0c1807e856b029c05489ce830706ac49f81831552308c15a8bfd0597199c3aa8c15101e44bc46142b5927e0ad45f791ed03c10ad649f8bfd07320eec49f83af155211540d58b63110e1dd43e28391018a1c6c053818f033239741a581a90f960b141c482b50db2330a15acb6315522ea42b582bb026e39dc60a41a9849e09446ae8ba8830706ac49f820f071e) (ReplayFast.packedGroup 6 0x4b6096859f02c2161418f8321102e0ca41a682cb06c2079c3cb87750f024f6429d8a6e86c305840eb831e85971154459942d179a207c3c1877705950d365ae942d09b90ca61908161025a2804a1689e08643294418f8161025a325c1908b8d10d62f3a190c5850b3e0ed440f87830f0a1ddc3e493d903ae14ec0f381a50f2e0b0460583610b9622940ed42cb8f2e0b2a18fc161025a0b766308b7704df50b462f4161825a2e2464a8a4d0b1e35c2096c59f025a1e0c0b08a4d103e31745e58d4f00990586096878302c20ea40c8c3d303490586096878307a635e40ed83a923da03fa096c4550eee221c0f3831f04c60c844618a4d015231741a9932503b604b42c68ec10372230c1c68a4d0f4a098c1da819106b2353c5e5869b265203341288d8304de0b7480a412d876a1ddc44381e7063e0c84461932503b60d4c08b9333192204b438d8a1109f2169c2298161284a13943da43218eee221c0f381d70eee221c0f3831f102e098c40087a517ea28ec1c693250152076c3da944118be1afc325865303d220845de8a6503561d644409478863f32540eb8c60863b300c7e08c808623075c44142cb83ae079a15bcd2503c90a6e2b09488851328544e689ec850f429439690a884eb2a3c13a909d0856428213ac425083e42d2139c2b515aa02945c7426588fa3e6a12ec311233646648cb840703b5093e14d83dd1551083e6c882b683eb5104a42870f03c1079e56881e714ea07d40ed8abd23da2b4a0facacf15a650b44e781f5076a1b6499283511af2051c55287830f0a2af46a987a50f92201c194831f0c960d9c1b0827283eb2b4c5678abd0732275c568942d139e0aec54d916514ce076c9928aa483cf2b3c0ea8abc83b7309c5168c371876076c55881d51632079c5b58c3928fe30d406288870eea1e0465f8bb31762032c34788d90d4208e415941e7986e30eca168c3883b7309c0eb8c36838701fc52641b39756052e0ed81e10296069e1ac804c82970eec14e8a6a82570e4c57440e38e62289a026c04d1486052c02681c30256069c0d985971ae22a4c16d8c2f069a2cbc5be835d03ce2f0c071903c83cf30bc36c82db06ba0d3408580ff0dd205341d541b3809a07820d3c14b009a070c98b81e11b02035c3da9441165e239c3298c2f10022ff42b582c7069a22841908c6f0cfe04ec665835d0442069a095c04d025506a604d83888257077c08580d7035203c4589812b0dd20d748f541a981ae04ac58986e906ba46920d3c243048a23c4414414b98fa01360e1804d18a62d545359317127a308c16381d115da0e3c08d818f075e052c5f181a706d21d0c0d18dfd013e029465184ed1741069e98b893d184629ac0a590cd17c5052e1d7834d058e0744576838f02364c5c0a58ba1072a069c12781a903461dd43e289c9021632c20d4cba1013e029c14392951945069e1c782c7075e052c5d0818f06d21f643a181f1034637f404f8d431945052e0c780a504a24512026c1c3009a035c4f981d107322312026d3170386013429e87250baa1ad42be814b034e29f40ca8b10834f1d5429e81a728fe06a40c98ad915be083c4508ae4835317542be87250d6a51fc0ca82cb181d0656575894282974c5c026853d0baa15f43aa87250d6a51fc0e181a7164230fc5f78ab7188a1e5c08d8779102649a40858c4a809b070c0d4814b009a2c840e88ab682972bec0e889ce809b070c0d48193262e069ca3f814b0099064e58881d11551052e29880a903a22d02026c1a9262e070c0d3947f009a0744062814b049e09446ae8a9c829707441c6834d058e052c325948528a21ad42c78137053633f417481950f71052e0e888c1071a0e640c9882104e609d454e81f30db2052c3dc8ac315be163ca2887270ca6197c35f865705122e720c9d47f03a22b643d187c5032506561d787ca8327074410789c915c901361c6834d262e069ca3f83990e3629f40cb94410f6a20043258653009a4feca058193160a024c12882bb10420e243d183c51c022f6a0c9ca7d0f6a1ad4a20864b032e51fc5a0838d069a0b1c1cc871b07720e24127825d075e030c01488f103261e8c3d387ab0f961ef43ea855b0aa20ba4237811f093a2d1c3158b38832729f4a2086530c9623941c6839904e61b640a587b915862d1c45f865682970ebc1a682c710c21f143e58d0f063a15540c9819502961cbc39b85b6809b29f43da86b52882192c0cb838d069a0b1c98b83990e36163408b81b305d21ee43df87c10f8a1ea43b88821160a0ee41c4824f075e359436c82750f962ce4687831d03ea18d40a5804d1a3d06a60cf81db262e069c0d48bef28fe30fc3cb877910261dbc08d8b6d033e03140858c4b03ce1ad46a28c450b1e1b1435f94510dd204ac0f485cd1fb635945bd8e6b0d35079e1cc87270b1e0e1c62241a9a62e069ca3f81a916c62e4c3cb87750f8a042c4e48b9a83534c5c0d381e728fe303c44387790ede0e64132811d182a163ca2887270c96194c09d8b7b03522ea415d8a4084cb21fc0858c1a83cf0e4498b947f033e14c4062818f07320b1c1a6811b0d6e068c3bc87430f7a0ba435a87270b1e04dc7c88265075e0da20d3d47f073228d452b8bab144a277c163834d02360e3c2c181a70ef21ef417486b50e4a1c9c504858f158629720e1d3170fc61eb40e181e70b3e)))) (q (q (ReplayFast.packedGroup 6 0x1ad405a8c5d011e161451d80fb03ce0e3c0a885270a76316c08d859b0dae3694630813f02922c9ca1887230746192c5bb80a51b521dec3d4882101bd054605a8c5d1242023a04bc0b518c23174047815102b2025c5fa41598d92136a04bc08f012e054405a8c5d0a760664630871b0b0a1694257857b02b2076c51d80fb03ce046c4a187c10e8636a416e415982be16d424284ce82a302d462e808f0b0a4f6405a8c5b016a023c2938c6101f6079c40b8bf502360d4c07d81e7016a023c630881717ea0e3c36b859b1476317416e8c5f1b521dd43bc88610f7a1cfc174871906ca189c3cf4097816a31840478c5d01f6079c593859f012e149c29d8c5b02921b5c6d28150812f02d40478b27063e315c43b8c5c811f02d463080b5011e316c62c80fb03ce025c0ed815916ee0e4497a880482b302d41378c5c812f02d462e82dd016a056459380fb03ce316462e808f18b614ac5fa871b073e251c16683bf0b4a160451d826328ce1dd440d8d41027e073c1ab8685012e171c13040df8b722ef2047c0b518ba060c2c4871b02b22c9c0cc8c5914760b7462f81f10a4e023c0f9839f141604b436386c1131e072c2e680de83e703ec13180c5016a315c0f38c59023a28ec2c094670ef2204c3de80a507222fd409b835308d23e6463a883f08ba03e41b38210811f03ec0f3811d0b02519c3bc88130f7a1dd40528391016a254422a8d530b262fd435a873d0eb611a41a981db0aae12b463a82ed107e16d41b381f310b601ec065808e83e302d43868c5c83474a4409b4183816a31820acc0b501f634b20a8c81717e904b64dc8a0a816b02d40ea8159025a51fc0d189f4825b068c15b812d016a05640a882b7030603ec0f3831d0b06221c453834c825b04b452441a3816a05640f2880702a20adc07d820d0d7e068c12a889503e2168429d83ff05165094371934b0d9e1d220d1c0fb03ce060c15b80b502b2201c32581a304f205445c58b5d28fe1e5c5c1427987220294a3388210a961c043d1420d816a05640a8818301f6079c1888dfd1b5209e418e41a3816a05640a8818301f6079c0d183111b52083413cc255170a3f045ae41a382b2054415b80fb03ce068c106811b025a300a106c183016a03ec0f38dfd1b522f244598b8283e303ec0f383b5025a300c64181c3823625aa0d1c15902a20adc0c180fb03ce51fc12a81c3076a068c08d8c08834703ec0f38da916ba25ac5c3415982a20adc0c180b501f6079c160838f114e3f0408d83530b06323c0d18c89013e29446d48b8d072a0c845e783b904ae4a142ee828103e209e416282e50f721f043cc877103b608344a485a1256e0562190c18301f6079c16088a70b0632247e08c8f06a6046c15b80b507624ccc2b38c928583302c0a8c151056e0b041da859f01f6079c1a7811d1b3a0c821a7c0b5030603ec0f3834f1902221c5c2942d19190d3ea3f8c8c8583054415b8c8f030603ec0f38e13023a172c0ed835f0b3e36720a8c5cb056e076c0e18167102e06940a881db0dbe1ba41a8835b21e90ade59d818301f6079c15b8b0b102e2cdc08e847715ea095459a8dfd13d50ade0c180fb03ce0e3c453811b0b06068c59a825515ea02944f54183816a060c1a781d5161602d415b834f03aa23740f286b507321de439f88130eea218407d81e7102e2cdc08e85810a6e132c71d85530956299c58092bf05821b641a8872f0e321a0c3408790869f0adc1cc87750f0235e4160432187260b068b281da856f0adc0c187750f02302c59d8a5114ce32fc5e742b783aa02d2150c1fd1a29083605a80fb03ce324c29987dd02920a820e1c3a90169060e10680b505b603ec0e18311026e47b433e835310ea060a0e1c20d23da02d43ba878103aa2cec05a858507a6070a150c1d5167508360ed82c701f6079c1c782db0ef21ef405a834f0e7a083418882b7191d08360ed80b50ef21ef43b780fb03ce161408d894310fe1ad40f281c389be324a05ac0fb0542301c0e1877505821e043e281db1af2272405a41c3949a03ec0f382a1180e0e3c10681c2858345941cc8c948543172c026427185d6219205acc91016a2ce2106c2c1192a51fc64240fb870e317407d81d3164e28ec1da820d177a033465f87870f5e09c433f8d2105b909c60e9844b0b46165411692b2841b317407d8197041a15dc38d8c60841b317407d887703a62c9c106868f18bd08362b984a70b3e149c22585a30b2a065c45d849707ce454406581011766052427d40fb870e0da462b80fb0b164f640e98545025a2c9a07dc38706420da462f927f14762ef462b858b18c20e94a16928f2862074c5bb864b0cbe2c9c05482bb04a232fc06687830f0e1e943b187af104209c407d8d2105420e340f880790cfe08345fa8a770d8218b417a82491a1632d2190c36903a60da41c38c5f06421a3c62b858b164e167c1da8c61074a4a3ca18812d27b2197c62c85270a8a0eac0ed92f5028e202c52581bf17ea045c03c8a770d82163411082f5264e18b481343ab98b20e94947865f0ca61c6c1da859f0d1e065c1d58bf528da1b441a9811f017a12d45da813f0aba518a1d5ca770dc617aa1c3c1d706d331741b0c397065345940264321a85a3182165c2cb0e0e1bc46be42cb8596496437d924e85971be4388925482c3058437887052181058685f86f92189) (ReplayFast.packedGroup 6 0xf8e20283e287e310141f843ed880a0fb2219c405093d023e219808e886310c404744238846023a212c425011d1086210808e88e71274047446d8a72023a20fc41f011d107620e808e87b70f6c047407d80fa023a214c429011d116e297808e888f14a40474417882e023a20ac415011d104e209808e88231044047440f881e023a206c40d011d102e205808e881310240474407880e023a1f5c3eb011d0fa61f4808e885710ac0474427884e023a222c3bf15010a861ad82a082af169c0ab442d883a40da20dc57908e50d8e2c7836286ff01641bf43dd8d2e1e821ecc2dd13810eee28b86ac80670dcc01943ad94160542092c2dd02490eae1ac88b6873b36643394397802e32e21c6c41b011d0e1e29a808e8707046c1d681470706152c4d6438386a6065432a86f512610da651383df16fd0d3694789290e450afe07f94510349081e13485e905260afc3d987b1093220c4103432d84ae0e541dc838886374404047841f1e290206040808e861712e42eb4173861605ca187cd87061e362c795431181e23b820dbc1b71b1908564b28215036f06dc9e44215842a03e407992da842b0c440bf821486233bec07b8ec886170c441c14215a7a625b2106c5af131d06ce323801a82db185c0adc98f080500e6309858911e616b42a086370d2e1c8c1e784d10c8500be2c488f30e36075c1d294410f6a192c35a8369005e10d430b884b0a8a06cc31b850f0cce29dc01c81ad131e05b421a808f010207ac9bd820d046e056c0b886fd1e2908361598215023e2e941068bf6842b0acc5df8c63041b127414f41eb9de63bec0788ede82db10d40478a1d147a28fc1ec811f050d00e621a854522a21124a418117131e039c21a808f0a4e189c56b89ff143a28f451f838d13760f6440a881910221ffc3a2885319b20bb438c82670e5a46c2017c3690f6a51042c488f30b5a1c6c0b684050a7e10ec31a862f005e19dca0a85cf0c7e2d4c2bd402f83ae03fca20864b0f6a074c1d285890cb622544e086250d521aac017825711c607ac1de835d11fe059c4fa8039035a0d3408a821f11d900e636b820c805f27d42c487b52882225497184490cb618944e081d3074a075c017830b0b121ed4a20889525c6196c31289c104c6074c1d281d7042a06b413d81eb0dde03fc2438835265201b41e1830d00720c6c964907f02de437218dd235244e46ec8c5890122c100e603d80390636183c10c879b257a0cb407c913505f2469a196c00705f247ca18dd17d01f2462201cd2c90c1a13dc86c905f07e2431c01c87e4805f098c07f87b528820e94017830b84fe0856a418077929e039a017c6b5005e08dc03b82151e761bf47b7421581ee0ba46c390351da501de1748f2a805f090c1ae830d0fae00bc03b8f1d25923cba017c0071ede3c8c7ab8f6b1e9217bc3038061005d01de3dd8a2700ee3c9c9648f5e80ef0e748a68f1f1e523c5c662888b08b613cc03b416da88206cc557816c83671a5c628416d8b5a075c1d281d306d2023c0b681b30a8a162492e88bd1b9212542b884530a4a01ac9a3850b11fe3944954934b135e281c061416d86d21ed42a284e7011e51040e983a503ae16b42c4871b048208dc18d93e3070e194c316816d035618941ae84b50d564b8c1868525065a0e2404d8261051a0854185841f082647ec39691fe861750bc185840d24461cb4913430b8616481a10ac39d072e3dbc7918f6b0c0e08521cecf5f0e5a3d8a1cbc4071e3e3d443058215842a0184a404387842e267a18dc237047a023c3da8263285a267ca3683570a1a0f0c4fa828d01020c6c7a48f231eae001c932884486d31ed4a2083a503ae162447985ad0e36136426a853b102e150435f94830c7e03fc04787610412185c30a8613092a06ac33b86ed22ee1df44fa835d01020c6c3a08f6f1eae20d42474367803a04ca0b9c38311de05cc0bb8ef486c71afc50f434f82ee25bc87c432192aa0c840b9817d1e190d36121827f10a90ca60d9808e864342cc83381771df50c7e49d8447011d0c76245898f09a235ba188c17102f205d477e42e986a6289a172c3b526610b7e2308d2a805f00bc10c92651e9109d6047827524be347216ec58902a1068ea2081a2858b16443ed41a7833e035c09b82b70236031465381e106a6069c7c942c18a661f7215bcb6501ae308c1cc8328854b1534a33428191f24a9a13ccea926f109be08d811d16c1084636b8298841b47ac7f480f51e89076e0ed91a483e712cc49b41f18cc206bc6cc92a083df1a740f78fbb04d23fe20f7c26704d6457a0f3c8a70236386a0edcfe901ee47aa0dbc0f901e63f820d9c1ef1e723cdc20991d0830725ec07880f71f05056e6c38d8882b31114216808e821b2a347ee845d1fc1024e02683bf0126005c005815b0b89006e220801b011d024e0ac844b0cca165c38d80930b5224b4059847e812705441d28e550b7e51b402693cf074a39541df859703321c6c0e48183039e15ec97184bb021a044c2c68ccf07120d241528092830715a40c180b3035a4e820c1c6651a510566332804d02b2056c0aa80b324c5056602683bf224a0d8c38d84c882a3035c05a414b87b2023a05aca43009a172c05a40fb8a02154c27f40b5816a290a06fc35d048902d60a5839722ca06ca04bc39d036d023e05a809717ea0b7c0474097812e)) (q (ReplayFast.packedGroup 6 0x38a009c6330aa2090411b85f5000e098c17c878d106216cc2f884550ab6119c2a9878f0be618c40098cf707420a0c0eb80b123e204bc26740b18aba157c48381a10b46038c1ae84db01b20c3415f845b0aaa3d5c90e8213090e368c269910302de42aa009c6330aa209042fa85b30be2156c23385530be606843188271016e3614058801303e6038a138c6330aa209042fa80070be211542ad84670aa617cc0d08631026209c429e8a2682630bac8f89261026a04c44b4455f8abe3d5c79193731ed5157e206836511ea46222aecf31081a46d229ec53d05c6103477d455ba44210347b44555881a454c7914213a09e46d410991888aa73b642068ff289db18c498b418d89da3d948c6826905860634149923b091a414a2a8c631262e17c4319886f0a9f1eec23989f48a9b153420384131e9d15368fc841f1eb90fd61fa86111e4610348c3454b891a006a29ed0ab05c6489229cc53d0a72107c20e8f3e8a7b474c79d842523c914e679b842b23ad14d6885841f21f90d96206841f24450b060a4859d0a66070c08d8353058236941b2876d0de24522298c40d220514be35a83ac834306849128f6d081a4822294d241083e3dda28ec41d084a3da228bc753155906a60d4857a8a1b107c214920e8a1717242de8217069914060039461007a3d220d0c1a123fa104c7a941a1883e068216fc6d71049043654682df021913fe08e811f14e113ee60c811d155909be13789ce89d748e4910945b221913a6804924d08c248da191c473148d0b762e584fb09d613a416e832308da16bc52381d901020efc0af8f4b04722cb2191c5cb09d616bc27482dd0abe15840ec815f0b6a1474246832289f7172c275858705ba31ac275858505ba052c639430786ae08fc18344f9a1a20dac11c92ca89db04648d591bd083e3cca275c5cb05ba31f2274c58b02a1139608d82b689bf116c26ec081031112ce2598ac4899347948e9840b23b912ce0268443a2ca0e64576424f8cfa093c09b8cad213107de9ed81f682db30b4a3340e18b46161c74f868f27b221f407081fb10de1a848b486610d1205b221ec53f10ed10ce1118d6887e304446e843ed8b421e042b78bb2861703742bb830b11750f8e4c7892a86ff0e1c1bf431186223c321bfc14b1e950cee7f6900108423ffa151cf55080e3d8a102d20b244e10347b741a19ec2101c7b64181981a0eb20bec5a30da64edc98641778d5e1b9208cc11908520e3479641199e62108c8d4410f83c6182c1bf863b0f364e3c08c92fa8003000489c846d000244e464f817d021e0004221810f1e32000489c8181226205dc86481a111a245020d0c0010e0e44e20bec0012272043c78c8177219205f48378109030244c40d091430a320cd46ca41a180021bec89c410f821e00040d08439205d0686000810f087a44d489c82a3047244c4428911e821f001c0009139071a44ca02fc29b0de501560d682708003000478c8433000e015489d805f204a03bc899803101ab11dc40687510409017e0008f19021e10cc06a853f000e015489d81a1223e0f8c7da805f226a456419d9133219200c4264845513b90f8e0008f19000e015489d80f5085a44ca0d0c00700aa44ec30281a11f6a264c89941a180023c6402a913b0c0a10cc06a853f000e44cc2f08031090a277441b8455106213240d090c9051a20d2148c3e70035000621980d50a7e001c02a913b086e000c899913500c617843018993090a3ed441c8837007e024494692ef0001043e89880550e2644ea06ac0d5226610cc02f9135086e3c64018805522761784003810f10724a3414892e707c63ed422a84bd086610dc78c84c9219214442a1433b8bfe123489f410f81aa017c89a8055227644cc2f08433091a44fc2ff848481ab44cc219805f226a10dc78c803100aa44ec2f08007204a08143a5928d07c612f49b3405fa266001c02a83e700360fb4001806300aa44ec3018433010e12cc26e8839251a0a447da80910003009c1f882911f6a234c6dd800100be018406a92e72192447c89e8455021e35fc9ac83a104f60cec1c481cb02cd137602a913b0c061784242843287db015489984332276139c26e860307d913762198055227612ce30185e10fd620f4242443380aa44ec003841d2265015602a8f19087612cc89a9133080e001a02ac007096644d420984dd0a7e015430686112286447c11b913102f605d483788332191015625991350826137429f913300620154486902507e21f9c3f68809271e1d4404180f51f6a10cc22a84c9219220d41469031108a447a26ed317096644d431a8412899f06b479044c9a6c61322259c007086a12cc034937b219210d4120913102e24de483744c982de41ba259cf19083e44ca257c893095e477c27b91ee895f13ac27444ad83ae02d2255c9e50e662812252c717283221ca1d7c1d7139d064e15b8192858f14fc1fb870280474b8c4e3802284a32d2c5a3825115f250b45a4425196960b1c12889ef05762cac5a388070c96075c53c8a41167a51fc5a442c796562d1c58183b9169616241cc81e5100e459435a864b0bee299c0eb8b1d005a1b445868a79075e0b1c4a1874f004512861ab89bc893f14fc327449d8c3a507224cc6a71979123e208840b2411101690b838d249d020e2028082890b1014314447f880a128223bc4050949) (q (ReplayFast.packedGroup 6 0x2de2141c2710c3218da13cc429081e0e347a34271802649e2136cdef0d9a1a8a05ac271144228f425689d904da27b405a8a5913ea205ca168a531406172c1c88c7b145d09c651e80b504da27b40eb89d914b20e641c19165145d09b605a81d51479093e790937883c327fc05a81d7016a28340ea89e5076a167c0e8829903ca1ad44e789f528fe127c50183a90b06281408e814b1b3a38ec4fe88190b961dfc55c41d193fe074405a81d5095507464ff81d113f6205c50641d1816a0ebc1c780b5058207544f241cd82de3eb20c9cd3d13a5054652c89e301562832087c14708da4c12085c5891809035e1358ecc819f4b6407d40938a7e4f6203fc19300fe4c5c049815103a202d406b8ca7018a042c89780b5021e151c04080cf1f3609e476d40d78126223c06b4093812601fc0c991ed1741064e03f81d106b20e5472e4093816a01fc0a881b903260d4c03f81d108860e4432580b5014a024c3bd87a91042043c0a8826306b2073498b81e100fe074405a824f23da2f8a127c35912be060a0f0c359016a031442e947f17c642444af80f12029073605282632065024e259810f062901fe0f080b500fe09b40e6846d18fa024c633847304e2093c7b24271877e23c48bb93ff0111093e0858546839b31f405a807f01ae093c478878b003a16ac27084530926125c1fc81cc849f02d403f863501ae0664127426d81ae02d403f819900f2020431a8c7d049f0c7c2d58ea103e71c6c3da94410d7e1d8426a41cd874a1a1c32b41a78ece24d206bd317016a073406b81a7239e2e820d3c1cd03a2110ca3f91cf034d035e0e681d10886098c06b947f034d035e0e680d703a2308c1a98359049d07360a88bfd03c2077c0f98c6f03be319c2bf810b02a2364c5898c6f023e03fc6cd80b5039a150c0c5807925160202109c06f003507ce0498c7c831b3f2c8cd80eb207904662a68270821f1394259410799ee0bac0b2405584720ac2009c0130aa217d42f885f30c62001c276870f10de041c8f48d3b0f762e8c08683df144e01542e841078c6217cc2f885f50aa2004c08384ed0232001c087826906a60da208cc70f1a2a0d4c612410f8e124922083c5510026466c2f985510e12471206cc467016f09b45bc40b182323daa047c1f31e4501862ae91a880771c5c974402180c21d5a009c10f046e09042a885f50be217cc31980070a02023c01080d9034209c4328878d10624bbc083803b1eae3c8c77d80b70aaa211431184c5061a0a3477580130a8e042c976403b8c6618c42a88241046e043c2fa8007011e008406c85f3034214042f882710ca21e3441892ef020e1e543ef840d2156131401d801300fe02c2083cf49230e47cc0299153061a0fd427386eb0dba081206cc08f00421544120937b01b226347a440d9811e4dec1f380210a4e15442f886330b7a02dc06c8ce109d503662a88237011e4dec05b80210bea09042808007021e17cc31985db0ca209a43ca87df010202c41f284bd0a8a143c08384c501b1041e83e9067063242e2058c0b1016902de04780210bea15441208501000e043c2f885f31ed23db477d8f0d0ca209a417184c5020e1e4c2f387650162048c15b80b4811f17d42a882410a02001c08782370be217cc31886330bb6023c05b818d1ed23d9432884c10f2a1f7c1f280b1262d0636047807d0846463491c86510f1a20c447a923b091a19240c6408f80fa48049028f49230e1944134878d106223d4903848d209a0f84307838724161d7c1a7407d80fa48047a4841723e501f603e8423081a487203ecf5708123d92010c631262e023c109807d097a17d42a88007021e090428086330be209c4328878d106218c40108237002639347a4918723e623d44168119209a168c24384d2802717d42a88007021e090428086330be209c432887950fbe176c00983e480fb17d42a88007021e090428086330be209c4328878d25de152403e854484e3156c902407d89ce08dc12085510c6601f47ab8f2300c20fd203ec4e70c6618c42a88241046e01f41fa91f300261eea109c5f1111e17c4319886f0a9107ce8c3840d231104661b29206811f18cc9f885f1108e18cc0f986310be215440108119011d07ce28493dc80431c6c4838021174504662f885f30c620dc44c3872b14d9023e2fa855104821404003810f046e0d2c2f8863307c604c424b829f08a6046404792051e9202041614119a32240ec79180ed0585023e1f38527022e189c08c808f0ee6062a08cc0810586415c92388f50c161e6c97892bd20060be402281ad1a0d043e12085510c6646a408c8e0f237a3cc4708855d26f6438c0b7908727e2043c2448130821f15441208633023246f470791a90aba17d400085f3238a3cc49bd90e302de421c2ed85f1046e45fc9f88e1107c640fc8e08501021e470a098c483125e1ca2071c26d1da102c605885f10be61c3a058c0130c6202c463f40d982de443a05bcf6d084648f2058c2410aa217cc318863306b602c44be81d708aa33dc92f84db13ea02040718f6c816311542fa85f103ae031455993b501022832009c5f50aa2001c31983db08aa08dc12085f10c62156c23385530aba004c32880c50f1a13344188a6d01023d5c791884503ae26c2009c6330aa209042f8855b08ce154c2f981a10bea115431885b30026162c2c28cf70262) (ReplayFast.packedGroup 6 0x95c05e455d8c260f8214ac14d028e29ea028c29500a1123e247855d083a101c917455da3fa104490b455ba35246b420891a688b3116485a4555882243f22a9cfa71f56101c7d445519e1a3c2420e8f108a9b46d420591a8891f490c24792248a0314042f680068a93489c922840b2415151e901921f237e463ca4d905482b701bc0ad4459a156102c84e403588be00d219dc33b246e46f48298459231913169cb867b0c7e248a210c14b070e480220ac3bd05ae244a13cd3510139026620a809880fb01f413c807d08423d2c2038f58888f111c8fa90ad098a48aa210c07d0826107c8fa42b38566284a158c28505611056210842708291086210840f071a47da210c4212405150e5bf80a5158d1086204921e882b026420a842123e5028e26d80a2880b17dc94b42b7856e1014213841d24211506638814b0f75026604c920123ea104490640998132487420592368133101c20e9228809b0264026410b8216013229fd2930099024e049804c80bf017c02640e181c2013224fc49f009905f60be804c858f0b1c02643ed87da0132185c30b009910f621e804c8a7b1c34026412d825a0132106c20d009914ee437804c807300e4026402f805e0132068c0d10099147ea18804c8a371c0c026429b8536013228cc64f00991426986804c89db15dc02644e5934e013226dc9450099133e5ef804c899b22cc02644c19176013225bd2c7009907760ee804c84a7094c02644b38d9601321d4c3a9009912be44f804c83cb079402644ada9060132255c8790099125e488804c8913296c026446790ee0132227c8070099110ea16804c885f1f0c02643bd8b4201321a7c53b00990cde2a0804c863314fc02642d98b46013216bc58500990aae2d2804c83a7074c02641d583aa0132154c5b100990a2e2d7804c84b7162c02642578b120132121c587009908862d6804c843f185c1f042018402087c7b7841d1ef1087e212841f2489080690c8f550856482a0f6c04d22ee00fc95a4173809a161c335884682b31c6c33e873519cd045638f871b1d3503ce2bd84d31ac1036e23993b4813b4f64026401f803e0e8412b8197043a0274715871d0d5e0e2415582a901b64d1424a40db809a007c10f821d03a603cc04e83a11c56036c95484b511c6075c3fc9391063e08cc46640db809a0e8412b94831146135c24d851905560aa424a409d809a03cc04e942d003e087c10e88e303a604540ac80db04420e8412d40db809a0e84a4188a30e3a1ae406d89d10cf9056602685a12552056208ac04d01e60274a16801f043e238c1d0853b03da19f435c88a30272520a079c04d013a007c10e81d70742074c0b980f3119a08cc117823102ce03fc47f834f088503ce026801f013a05cc0e9821d02ce087c0eb83a11146080408a835d01e5045610e8167044208c448d82e709720b5c9c8811484030134a16824303db0884173891b046608040f6424389720b5c359811509b219f20b9c21d0dd103ce9c8817281b701342d083a10b16065c2bd892d146e228ca41409d809a007c10f821d11c6075c1d0825703a6065c47f835d01b603cc2b8857307120aa404e84b7051503ce02681d303ae007c10e8221043e238c1d0858b01e633e43938c7e81e701341ae88ff0486059c2d082d90a360fdc07942d9809a14fc974851107c2006a121c2430099036e026801f043a075c1ae88ff0442087c1d0825703a60dd41c082d9066e0ef44ae80db06310ef602688e30742074ca4188a305ae1b9c121c28b0b42147c29f80f381120f8429c401f809a03cc00f4159946e147a079c04d048605641de81d703a623fc1ae842f089e03cc29d867d148e020447e8f4281e7013466781d302ce33fc52380f308e61d72227c04d06ba23fc29f854101fe059c2278b1701e73c1c07990de889f19f40b3930913ce43ca217c04d077a075c1ae88ff048605640e99391036e291a160c1491e19090e02683f5077a075c0e982c10a7e03fc1ae88ff04850b0647182c101110d8e87c91030816442a160c15903ae246463f415982b20ef421782c103ae0d741b183f5803e01321b1c04d11e20e840cb853b0a7e022400b8885290600bc2b29440858301340eb835d11fe074c145c0ff04871ba40b3888d162e43d20acc42f07ea05640268197005e006a0acc04d07ea0ef40eb835d11fe074c2c5846702b219b447182430582113c145861506c61b9a227c04d0b420e84997948304fe23dc6cf844e858301342d082c102e6509409c446781fe059c37484ae87eb01342c583f527b1110e36b89e721e90fd61fa83bd03ae0d7421a824a87eb01341de81d706ba23fca1683f5133e14e21fac35d11fe185c29c43bd877a236c31c43bd877a0fd40eb8c7e87eb1a3c93d43e5a56a01321f0c0130c6d0c261c9830887bf18c461543afa74e1b9a1b8c44b0b4e07c20efd1c7080e46ca03fc2d10b99013603f81df10e201321b4c68f111106360c1818c86cb1a84008801a86c3101c78541df83be01fe03f804c85c3466c17091c4869f093418781b712ce09fc9c39328824f049c0d6889901cd03ce03c80f301f2255c7d540ed869e03b40779086869f406407c901283af075c1b0431186223c1218cc8e3043e009a04cc09901221f0a18ac6f10df24452161cc6f285a31c2160c4b70de50ade9219209084248f2158c6010d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x41c0eb849d0b660d642e5821d06d220d4961857d22f204ca2d9c1670b65041e05a81d5093a039c0eb80c5020e473c2d9c75d06c1127624e925f1256218c0eb85b3016912763ce86a10c3a12746a481d5049614341ac875c8b6f075c062886b1c2d16ce67b80e68b33004c20b4485a0aa4134205904e88ef1ba416f8f1488c317dc24c442b8b06079a20ccf49250e3fb220ad3f9008a0f921b3c1d502cd0c361868367209a103482743678826107c825430d9dd63ba42038ee6843b0ddc5a84219870e052c8ea817521f505460a88219056a029456e421982a20ad45cb420b896a12c42a240eb869e105206ac149029a2c9202dc28500b5031e5bc85990219016e348846080a70b642bd403d808a0d9c063402ba22200ac78a8627007a435411d8218807b014c88386030bc600ac78a9101007a2774242899308aa20e441b8fb1257a4bbc17c805b04c64d648104053886a10dc88b91111e2a00ae21580310056435402980eb204203bc06a402b80f200ac382911c806300c4880405390762024215805308ed03ae2f18419090a441c2ff848d2235014e07c90e680573c5421583370c4e17ec10e82fb0cfa00ac023820b0886439c07c89f480573c5421583371f6200ac07a805303ae04dc48f906c80a70d74186822f21ba014c30280ea843b445c215833721ea05ec83682ff26a604dc7d881d701ea2b5a10cd0f50e26445a075d40f043102f6145892e803f076418c8085010e10dc21d833711fe2b5c05e8713003e3fdc8978fd501e23e1c075821d0462253c41a92c307ca16342568d8508bf16b467640eb86a24b847e4401f866e10ec0ec80bd0e262b5c07580f711fe46b4897904308be007c10e894f0b65007e68885b3003e253a2d9c58d0b630f9463540bd863203fc96781d9086e10ec19b8713243e02f433e8709248502f6a2087b5074a194c2c6946d104e02f488584f7248916be0438a848b5b4e5c9d386e48b574b3c04945a99f3a1c147d1459986a22da22b2ceb5162914b668084ac88fb0ed429683d285df26dc4ea426585de04da0e6c47d04ca073476d445d8b9e04ec89b836d0cad103e1428598871b11742b2840f071a3faa2d3c4db0565169694781f5274a33b22d1c4730296262a0bed32302f9168616c8d028b3318040f041f983f24b04242459781ce291a2cac14b01690cfe374861b0dca1abc19f4591a74a08e4659851e8b1f0504384848e8b17006c19487090dfa004c0d09297040906060c0853e829f01a40a742e3891e0b8c20b458982de42d4212909c8b0f112c16c8c4f0981161674580368afb0ca41b0817502e233fc77c84071ded15de034935d03da12aa2b7c301189a051c5a7456b8a7214a40ba8cde8ab70e142a0909c8aa3042402480268a6b43b4875840721d10d8e1b185510a6a43da298c16902ce074c064436186c243e42988f0c86c30d84209841f21ed155603488630f3a26922a8c41d080e441227dc73909f514d62aa836288b30b642484417882e1162294c52919ce107466a45298856107c72b451d99e6059c169944e8a1b154429a8425085643e21b0c3611e1113aea3f85d50189070e4e78af716be0ed40e144c9859a1e74a278de688231a3c8bc414188221322030c14100c1046608c856888c304345bc41198ab6101c20e91b6816f13ac08c8461016d13ae7e684071f9d036627580d91fe63e14a4d8fc689d7488482b949b23210c8e034832288531a8c350864b005a23e2208c411080e10748f044239e3e104c8c24411a3ae10448e843e384ae23ca191c863029f4d7435041418282101c20f8f2e82833cb420991a6823346e420391ae81a701a4497935c80af015c08c405983ae291a02bc05700b21474294408d80160054a208255017d015e02c808d00ae034c7b4838d05163dca069c059011a015c211841f051648e2046cceb083e3a3202bc08d01a61e74792925f029e02741f18eef26f63c4c02b8f6905b2185c1f083fb1e6a1a7c0788293090615ec25886e512fe0502069c09d0c2e053c06942b3864631aa069c92f01a5023602c809d029e107c1f385270c2e13ac16c816f216e0f84098869e80b3396c046848300b2485430b80d38d3e0f82046cf4f240a143402c921526f643fc16c814f011a313c069816f0262428a069cf4f240a0a2c286408d829e0a2c8a840599e9e10ac902403580d202243b38043085200d4431823907ca081c80c907d213a3e64003808d01d20a4c02c80d31d71081e2a7856b1f2a3df47c78f8d071a03c410382931f3602d47cf834f02961a5c159456b81ee02d4230845f214641ec83890170d2e01641338977214900d683b90b5203642847ce80eb006910a68438d6d1ad6422c8418f9110c60e3422f83e5211202d4075820d2025105e20b8411083a426a20bd0af080e4282204d083080e4212151c2a30a92107420891fe854748c49228407243105fe151817f247e107c90942a39eea3d541c68f6e82ff10a4211920a82f30a8c0bc817f082e103c7b7417f9ec6108c8ff4179848215ac20491e302f205fc88388cf216115ae8ed817902fe440446790a8854748b49098407247d081610282a3083e104c8ff45698a9a46fa14ac295156900d62f78267006911767ff8fef080e3fd2103c45d040d159e84f8f4b02de43ea2b2cff308123fb22b0d203230e4134149874c8abf) (ReplayFast.packedGroup 6 0x1f343b686fd09bd00061f3807d0a8a0b5c16c8291002618b46cc857b08a2114c1f484e30002005c005800900a20e5c67b881703c619ec07382a109c20762028c08105b20f9c03e8545052218b40f993d5020e036c23986971e623d2476c80b1024e039c1ed80a106c201b40a28051011d0026005801708a206ac00481d7025e2b5c194835d20520cbc96e85c506c205244f44009834211440d586a5097a004c1cb8cf7102e002433d82a1148d002616d80b500ae352c2f281e10c9a227435e400187ce01f42a282d709c6045c16c8291002618b46cc857b08a6112409e80090182009c094810906c2052427a84f103a2097c56b8329047a000405a82d705b236642bd844907ce01f43258a47088627540f080d7031e160c055840724a5097e0ea81e513ed07461f381a100fa149c04081d108e63d2476c8cdb08ca1f343b687090315074609981e503a1078e04080db03ea041a004c3e700fa151416b84e303420b6414880130c5a36642bd845107d6003c0148049008a097c13380810012036c08340098102004c33d80e704c604cc44c847306c2001c76c8501028a078c050800884cf0f9c14880010d2e125444c83610292291c0ea89f684bf0f9c03e854505ae138c02282d90522004c3168d990af6114422181e5079e074405a81e113aa035c055840d04bd074604081d11daa097e2038ed883a3110c2ac40e381fe07940d240d78c9602d422481e11b96079401789d5110e160c1e5400180020a140e8400180ae2acc209800104d2038a000c0d7000108b682a900125e2463a115c40b0ac23fb2113c6fd054508562f88227005e372a0fdd00f1f5e13dc7fb415d86ca1a8a0acc02503b104461e385de81f70444089834281c311b426e40dd9802307c0a481b90a66289c36a8565076a11f43c285750cfe1dbc94484a70d3e1a8407d864b0be20f9c016862d0c6a3664040810f17e613b422c91cf1b9502460eb8c190122307c0ea87331629024655684fb18320ef40ea8a29162a02442448c131bfa1dd43c080dd197e2eb206ec68f07d902460ea8b150b02149c0488bad0b3e0ed45258d4f17e502460ea8b150762149c514859f02da292c5b391cf17e501d62b7847680df14440b340258122075c0ea806f018a0bac6bf80c126c6385c2db8395099a011c0ae89631ef6037401280e1063e0a2c46b891d045617dc0fd8573070201d4271830902b20c840b7816083f707ec10a422b83f60ee4771825e81c301bc13340dd87ba152a037c1d503ae14ec03780e100c61204994869301b90386037848d0a76006c3098697055a0f8203ec43f00f901be29d844b048607540eb82d9098208b407081fb00de4cfc240800f04f608ac2f8868909160b3c14d422b848614ec26081d703aa0b64225822d01c207ec0378481267e003c13d894d198e0c7c167857307021c6c38f822b09c60c2418e84c70a2214a4286858902b10c7638d81d503ae12940d2831d06430e146b1431d8e3605245ab42cf841a122c0ad831d095e0794411427b97e2185c38d81e5063a0c7a037c3b900de09ec95b80dd877207541ca80bb25be197424d80dc855b0b6413382430912112c21a80d126d2124432585f11a621a5c016871d25c615ec0f286b10cea0cb43eb426783aa075c06282eb1c2e16dc4c284cd02ba235c4a08f7b042b3b8c196405f8632017a0e6c395119104ce3dd8c6b039a08540998267049504ce63581cd0d461a8410a8133045e0934133c35b06b2304c62181d5264a2d12117c4410bf208bc9e892992655073631a81328033006419080f7039907ae07681ea842b04cc10a8267087610e428d4267842a04cc13382c70dae0692133cc6b042a0754350867f168a04cc23e82c7034900ae0159116842b04cc2578c6b042a07540eb813719d2299c961421598d6075c6bf8063015a04cc31a912f0d4207bc553867d042a0d6411d8267265625e40b04267872a07544b84215826619f463581d7154e18d43508487122e44bc103866305b21a2c95d828b073a0582103c1d5090e4e9c688941b055a459496182d925760dcc14583191b7d07be1ad876903dd04ce6358133040e45dc02a86a103aa104202ac24103aa0152103c13318d6041c1d481d712b202f41ad821d24da093c0f7c39307920dd41f782cf047e4cb435040bd83ae256405a8137154e077c05e8627047e08e401a8207081102f60eb895903be261c3508417006a109c20e8d75017a427a0efcf99203203a48434133820e0ea463581d702660d6c09b8aa703be02d404081ea83bf31ac08381d7075204cc1ad8aa7026e070e05a80811df63bcc07b8ec903aa16da099c1330c5a004c6cc8c6b020e0ea40eb81d5016a02040e185b70b16261c10e81d50752075c1de848d0d3e08341548215026e172c93683af0ac5070e05a80e7026a03140f58891154d04ce63581070752075c35086a300360c7c30e864b28b6143c016850d026615ac05e413398d60d6c4f88137154e0582083cc6b093a041c00d8c6b020e1a8c24e81d500760d8c3ae91cf06b2117c8b24055843a0152083c107047e31ac0ea8241043a015400181d712b208e405a849d092a00ec34b8e0b02660edc3ae85350aa60d443f0413398d6382c0eb81a5093a0f241a3833f07261d740e185350aa607bc13386fd03bd01566e083b90d1e0152083cc6b03aa)) (q (ReplayFast.packedGroup 6 0xd44389812311fe30cc618849f1aa6205c0c08939185218b490184731455048e1de83530e2a1bf4389834b0246289c63f871b04ae14fc1cf864b024e1b8c20d802d28ba0aa2093c3ad0d8214fc2fb82570e360ef42f58bc50766024c093819703a62cc44fa8cbf0f12219c4ba867f05520bd46e0820d0409049e12b8093102e0eb429f85f704ae1c6c09392511d620a8c90c85030b761502093c28302be0762091c3530e2a1bf4389834b0752049c5fc8c010a32127c2218129024604bc325866527c62fdc016814b005e0e6c09b8286825f095ca20928f15460e2c6768e13027e057c3ba8d39161104a624f851904ae0ea437086e30a1e07a4a20834d03460e6c2cc412787520ef438a87090e260d2c09386e3030204bc0948319012612242d5924f04b631ac2da8405066613a2094c1270dc606041a58709025e04f2093c7150dfa1c4c09383190c6a4942093c3a9077a1c5437e871306960b741548123002618b40948d99030231cc0938204827b0ea41de82dd0552143c24784050d4504be1d483bd0c6a334416e82a90a1e144c2c5823f0472249a094c239047e13e44678344824f0d2c9bd8503068a4fa411c837909da04cc0a58f5502ea4402091d2511d623acc14583190546041e49786a081b70efc1578924813313f46a240418c7a1182003c0990a8a006c020800700760d8c06d800100ca076405882b3243e357c38986f90e0a0504151848f06ae1a9c35186a104da186c0f440db8036001c01d836301b603fc0a48b3081b7036c00380990a8a006c01d835906c605040b8841709b2163a06dc007003632ec2b78362816f121c1ce4009856a064a003c1d5003601040e98959016e0004004800701b3156417780b4800f001c00d40b783aa006c0e989590a9e01b4057c7bb13ea029c563406d80da0022046ca2702362b1a02bc5c30b19014612a871b0ece02346ab8475032e13543da404180a2006a014c7bb0856289a003c6a1055602642a2800100a2074c4ac80090332019425e805704c6110c09980af005201040218417148e11cc05380b723e639a4003904f05f2121c0e2879309aa0d8c3b282e3028a048a05bc473016d02be0e98959001245dc05782b3148e02de07491b4815f4144827841d2095029647f835d02810196032825903ae023e6ab83e480cf05240a689e715e20294539406580ae075401d8363000201940eb895880cb05240a689170d461a840eb80650266002414491cf13ce029c539406583ae110c0f2865f0512126436b8ffc80af000408081a5053222b44ac8443037600267f98ff7083a3faa000c3e70002015c032810101fe069414c895908860e640ea81bb22ca0e3437481670a8a154c004875d0c5a11cc15186f92001019602b800107ce116c0328545013208fc28d80630ece02749a8869700aa0ac2032c3e705b2015c00082d700ca4da404e8067048208e434b81ab092a082c031917700aa1d9c9bc800f09c6226435386c3068a23fc29a84f7029a2a0c614406785ae015c04e800107ce02bc04781d300760d8c03380b188861ed41d292870589019e16b805700ca0f9c05782b30002023c0e982d926d20fa427b82a30b8216b437686a122ee022424c931f00ce138c24793910e0a08b48df40af80ae01941f382d926d200040ea803b0d420d8c34584f707a20a8c37491cf0b59023e0ec808f1b4e1fc2047c05703b202bc0cc800112b20f9c20b8001011e08ec11881411a2e05c41b1408f8d421a2c1f384170002023c11a8067255e05040b883632682089a057c05703b20f9c0009379119e0e5c0318363052e205c27b86e905661522047c0650d421a2c16b809d07ce0b649b4808f027607a410584e2811f015c03286a10d160b5c1f382d926d200041598007011e252c243836309ee1524050c5c10739023e1f382d926d20b5c98f84e30bee19ec131854704561532032c05705ae00040328959013a0f9c3518241047e08e4009862d050a1a7c2e68d990d0e082c1e7808f00aa075401d8003014204cc23982b5015e3f447e38f850aa60af40c140a1850a0f9c0f089f715660524203855321c209ac87f408f8d3e000402b8959050a0f9c16c81d9033215ec2438003148e156415980af1fa203647f6406da002102c7f6406580020f9c0e981d700ca293ca20806d011e00ec1b1408f80ae000411f82850d3e1a3c6e08003056602bc5c0406d87ce015c000813f02921a8c120823f047218b402d82850d3e23fc34783451b822bcc9e78003016e0b84584406583ae00040e982d707ce015c3b38063263e12543458065279e4e44271406583ae074c9c883e70ece018c0328067250e075c1f486a304821edc1a288ff04ba14d427b81491a6e460c9e0904880af00041f3805185b207b4369400187ce0a4400082d922d21a5c29d400185220f9c03e8545002618b400480010ae2082c2e6845880130b5c0d282bf17ce038a000c29107ce00040cb8579015a116467b869726fe177405a400185b20a441f3807d002618b46cc854505ae15ec22881ab000204ec353820504220f9c148820509ee0d8403084ef09e61124040805100120f9c148807d090e074c41a869f042a059a028c3e7040a13dc1b0844900a2121c0e2883503b2232c0b3405181020f9c14884f700c213bc2798009861a12540788697020e3d2466d805708c6) (q (ReplayFast.packedGroup 6 0x654587404f8dd200c40eb814d029214cc4f38a73007a03542b7844328fe07b4033875d03b6401c7ed858306b603e40f38b068063059c37490e7042602bc10a8f1502fa115488890210062107c8804031809e11fc40687510062020a10ac6e902ce439c10980af05b2085495384b70c3a01a4201843709110856374816721ce084c057817d804a0f92057c1670dd2439c888817d222e27d435081d70d1e44040578fb1004a33dc81089a925ae4372109d11101ee03c4109417d8dd2059c88882210a9e27d410a808710c6439c0eb80f702fa3ec2110d1110c6a000488388630635085678a80ef01ea084e81080251f6108068f586f923c9028612d8197014107e60f089a315fe07d636c8a30812f096c04b41f1a6aa19f20f6c25709d5078e1bd8d5483a3021c0428026837716740a48533023a160413e835f007e524c37b8b9e83473ef49e88a8a83271c7425c84ec80432674010418f805a07c20bfcf37211a05bc874417b85f60eb20bcccd319ba107467241758e36095c069416d8d1606020a2c5e303f104a6094857a827b185c121853b08961a5c1b88c4e825f1304276855d0253082c2e64123866e0a6c94f4045808a512405f40dd80c6084a057c0f70859023698981bc80a30b6463f82570e360aa40468051015e15140cc81d3049e0374281915107fe13b422883d90a9e156a06ec2d918fe095c15480af03a606640288545011a27d438d81210aba037403184870ece15ec1f285050a9e0a8c37c85412405037616c86d30a9e2564067c48500da03a42b440af98fe095c028808d0a7a15140ec83a5109623c48bb92e914aa1252028cc7f04ae02740468c7f015e153c16c805107c902be1d480ff011a31fc06780af1082001a057c45704ae0ea407f80dd0546212c03485770ece02bc80340dd875200f437c86db0de247947439243046a13448df800700d2122c3b3822c819f00f412082710dae47aa046c9f501020234067812301ba3d9a091c3a90df21c147b7812f1ed9033e4fa808108da02347b28545019e03762ae82711ed61cb47b740cf9ece006c37c850f0401023645c8c7f04ae115c2a782550896033c16c84670a8a205c26a84d308f21ed4a0c808d04e9033e12b8457077a0aa48a88dc90aba006a048c13d17e500f601e80cf07521bf41a580dd03ae075410e809106a20d4c0948bf3024604f65338bba8253075c1d48257093e51fc275812914362fb455085a317d504a6227865f0ca607940c086c103561a8430d80110545048e5f98b2514722aec624859f197e16040b6878316ea1ddc4d9926c81230d2c1db85cb07920e641a98090819f00f40678123008327d41a8835311aa315451381d5102e299c5918c471772167c08e8581197e05b43c1804116e50376091803c819f00f40918353150d010612a87771bfa1eea01ec0cf008200f406dc3511861033e01e804118fe1c2437e834b05d231dc2cd8817075a31c436080cf0e662cc2067cc7703a6036c09e8ac6808300f438486fd06a20d4c543804081332b845a483b507a605248e787830aea2e643bb82a48083289c62688d50b3631540ea881706020264623403f91c2351201ec7130e121c5401f803d0dfa0d2c37485c100820d4c63c8c0101ba04a459980cf0e6600042578c7282530b3463c82ab077e074c564812903ba4a5c639889b1a8a04742c08b8110321dfca0b41298992001a06ec2cd148e31e49d286350002020406783bf141e13247b09379060d033e5998149019e0f4a020c03f0dd21c4c384803d03aa0d4c2e58b1501ba28a201ec03d089e079402093a50d4100f612b834b02520d4c01e8635013a0cdc0a286a724961a820a2c7b5075a04dc1cd90be807b095c04e80010dd2110c12b8545102e2fdc5ad812f0f6a07d428f8aa30ca6522c055922f1ff606ac01e8be8825f4f3c9d28621000d04a63328593024f1a9c92593a50d3100fe38986fd0e2a04a4097870906a2049c47f8d53030230a4316803e825f110c1a581d528fe0e641a881d7079203141db8367025e0a64517819313ce3ec2097c7e1200e40348078fb11fb61d7476e843b08e504a6094812f034a0d441a981d50122172c5928733189104be09487090dfa0d2c1a883531866300463c8c730bd6166c5e383b3025e074c4928ac9027b04fc04c412f86622cca094c13d025e31ac38a86fd0e2604a45238001010211cc922922710c63dba09ec7150dfa1c4c1a581d5027a0edc1e4836d19da04a4a27803b040904f61a881a503aa1c5438486fd0e260d9c59281492226445c88e833709b20004836910702f6218c78a412f86a60d4438a86fd0e260d2c6198a47180204a4040812f0c5a0a8c2bb8f78825f00041688d0d025e0d14965941d077e00ec7b1412f84461e743b38204825318d419b9250824f0d4c1a581271aa6164ca358d3517f62a8c1b6836b06de33b42cd8341027e089404c8bf90d8a297c34393ec824f0d4c1a58127007e2fdc63288170302318c112873325960efc5944127869618d409383e304ae05fc2a2862d14be194c2d2941d0409049e43181270dfe18d40bc412790c60f8c31a862d000205e452f8e7f0072213a01fc44304ae1c6c9289259044200fc0ee80070646080201fc03f222e05c48608aab035a04d201fc2211d6240b401f8f7902f643049c68aaa807f2aac01f8d8e8247) (ReplayFast.packedGroup 6 0x149479092970342148c28b85a3261102b60ea85b70c5a18c434b8487089e085c9bf813280fb22e403e40a98012001408c862d00661254186868f0d2e02a40ec85b5015a06041ae88ff065102b60998a470566052c0408f488153113c099814b0152020405840a9800a04cc0a58119097a28642c58293046e108c8c34063803200240028119006612f403c824f048208fc4ac8063092a1a5c05483ef017a00f408640a9850a002408c862d0066076402d85b5018e28ac47f81810151018e1458009000a046431686310066018c056805500fb07640908487042d006600281190066119c03e823f12b20e1c28d80551b4e09e43eb821280130b6400281190c6200cc25e85450002136c233807d034a093c120823f12b2111c1c681f102a1001608c862d006612f4002854508063c8423381a6800b00cc25e811f000a04d40d3811f0066001406289850886027c1c383e7023218b43188d990c4e0a2c8a8892f08921a7c099864b0afe052c23887fd10061fcc3bf843107ae02044f140058232002401984bd049e047c20080050c5a18c46cc8019041a069a00cc009006612f4127811f034e047c0048033097a093c08c8627006a090420080050c5a18c46cc828b22a224bc34f8019105e012e01e818c803318b431881810ed2372a004c2d9023e100400281190c5a18c46cc8033097a002409b8181009604f40738019051604c434f8a47098a0d6c10e926c8033039c05a8387023200641bf823d043104f602581190c5a12f40198009026e100400286311b321234106809d023218b40c0811f0c6212f416e866f0d3e4a5c3738133274e108415082148097046431684bd0066002409b8181023e100400283870c62366428a8511019204240248019038a394416e848a8033039c20783dd092d002608f80090a22069a004c11f0802001408c862d0c623664019801925aa0834073813d016a012c9cd814b047a08cc0ff882f068a05fc83290a91f2a0c4c0044019870e00642ca8566827b047c2008005070e046431686311b32039c05a814b0ace0a2ca2f892f08a60bd44858026823f0b6408c8401015a04f208cc157006604641f2853b0cd2355a08cc14f097a055c019824f12b2088420b811f023a089c35081190d1e1a2c1158443030209bc41782bb152d08ae0f784fa844f0764090868b0d0e0e6c1ec8ac8844300cc0ab89590442089c03486a1000a05d2113c15700d208840a7850f051600cc4ac84bd049e04cc0a582270d4207bc002892f0cfa393c73084732611089e159920b0df2480a110c03302ae12f412781a6842f0b646cc92a10b99069e16c84db070e00cc099814b0842427c239811d13c5053e0ab814f000d055e3508157097a069c351421585b212242d341a78c9600b418f801b0a520a2c497854482af0c7c14584bd0a8a041c00d84830d41041e00d831f020e3a247439150820f041c8a88cdd084a3932083ccdf084a393a019c2d9097a096c0cb80330e3651ac26d8545005e041c02c40b188e63d2202cc2d909b651ac017854508860e9412d801b11e2069c8bb92870b1a04b4442403385b20164040838703ae065c12d84bd016200f41548545037e051c6198217176608543c282b30ede062c08b811f18020d5c0198156842f032c0668dcf178d08565d987850fde1dbc04f818b022e047c1298c00815331ac15980a902961062063c47b018d084e23d82b08417095c28540d3886e034a0bac43702e900be0cb802e83e7172422e416b863205aa0cdc10115cd064e0cd819283db0954266416f889e192c01682d909b6079435f85f70ca606ac1b283370d420d3c0ba80068163075c0e98b3280af0b640b783f5032e015c0f99441016200bc2e485bd06c9015e0b783f5069e0004080805703ae074c0f6820b00760acc7ab420b856620ac59941ed82de0fd41a7810100ae075c0e981ed28b60acc5998d49058107b6316861d0d41076e495864682df0b641fa834f032e23e42c386a080af0ea416c825b0552075c04081db148e01e40e9819728d61ed42218057005e13649fd8ec104ea33cc0b7850c83b701e40cb81db28d600bc00d41db810201620abc3190b7614ec1058156835b2bbc65782db09f619f409b86bb1f821de4409838f007e06943dd853708d242ec18c814a833b01cc99b4195833a06a207ec39f0e3612844a340f9873616a205cc03d042e19e432580c50a4e1eec15a80b90a9e020407c819517322b841c8888700521dec1ec87630f5218f432080fd1042032c5ec919518e10656a00854f042e0d3c76c8d49000d03e60a58fec81731eec33c864b018a0c6419b80b915c22b9c3998ac703aa29fa05cc33706320ad401e80b919522e6444387750f020f4c63881d5169102e62c183370632149c08e83d70eea1de43c0876f1026062c05c80ef01c612a407f81d517662d3a071ccc9099614bc51340b987ae1de4409877b0ffe160c23785570a4e047426586b5075a04dc15c40af8b8a009c27083772899020e00d844b01a20f9422582d90926009426086130be2366404187d70172369a041c4c108960b64249864b0fae00b41854067835a1052027c6e90062013c0eb82950532069403381470b3e0ed42b7844328fe07b43f08b6f0eba401c7ed8cd7110d019e01e80e30d6a075c14a8299034a2c7c2b7947f03da1d740ed858306b6)))) (q (q (ReplayFast.packedGroup 6 0x349c00086350d4218746cc8005091a002421b912f0cca265c325802d122e0a2c0ee803508960fec27683e500ce00bc0598055048e092c02392f706b6291c5648c73023a07aa02ac1a3228e0762026c001132e18d4025801b00aa074402684b680ab00740008635132a015405f83e480ab074c96184b680971cec000403585b2186c225839c8057000431a802a80671b5c07f402f85b20e0440e4021822e00661728b328013000400280210dd2002431a912f0d42006400885f70595008616c80090552096c00280010c6a1a849258019091a0a5c0ec916506b233b200cc3f30001002616c800909b600042448635225e1a849d391cf01164aec14b400985b2001426d81a5001200560ea86d7009d002616c84db000218d4350800525761ba40d28a470a661b5c91f91cb01e2416a002c00107ee017a000c2d90012005400c82430912349c00083a9000a473c8b28359076e172c0fb836d06e619f44368021196633b411285050b09008612185130a0e0d04226846a800b0b640028015001200041d4801914c2075412884890a4e020401e8033037d000600c8001064600bc25b400185b2002400c84890a8a00048e7916506b20edc0fb836d0042513c2d0402185b200240008019239e07dc1ac84890a8a215c3ce85a080030b6400480190912151400a81a5000207540b3803901aa02041888f0b125610a200cc00903ae075400c80c5239e00d401083a9007100d600a800903ae006406291cf03aa0bac67b81630266256404084731e1a00d406a81a4806b00240eb8019018a473c0ea8015000a0ea41288033828e312200cc01500320ea40008033006a039c0998473064646d47f980e9209d00d600480190752075401a879d00720d641db851d10ad00d600480190752075401a80398422013a01ac00903ae005405a8019075200048e7835903c2278c01e80ab1fbd00ce16c800900320b5c1548527002a0ea40d2800103aa032c0ed802f00b227dc0a481bd0f0a4a24424402f801201540324019801207540108019005e01548bb84110d4100be00480210102001400a81d7026611cc76c80a715c5008600a800514c10066004801503ae261c0738133049e11cc0f7867d0032008411a80cf005e0a2c236833a805f0b6415486a108e6034c0828e888043002435080150cfa039c0f1818d0e120adc247828b01a5006607382410095005616c800902de51fc002844303ae008413980150c5a060409b8627089e192c016839922ca136c2a2825709d61c6c0ea801900de263c0738241017a00d40c6847302e23eaa010c0150c5a0604004839922ca00140ea816f04a251fc0eb80b513b628c4511858303ea0ed4678401985b20024227864b005a079412b8653002a06ac971845309b605bc2a284b5073218b42af869709ce4594293947f03ae13ac22181d5000a149424a813f00aa01ac0728205051a254c1a5823703f2020402c827300423b3a00ac2d90012113c325802d0732459432984db02de151432f81e508861c6c12b86a1125e1734347801b0d82008c1e2820e80130b6445c80330516005435086a3005e1c6c32f805b002a00240038019005e07642da812d014900be00a8009000a001c1d48c72802b002401988b90c6218b46cc812f005e018400a83a9000200240998a47010211cc7ab402f80c200541d48001001200cc00c88b9088600e403180c50d3e0164017813f00ad01860308015001200cc45c807d0072125203ec015075200040048019117216845238ac90566256409980a71fe5018631686311b32002401988b9025e0182031c0391a7d018616c801903b2071431686311b3200cc14588b9005e1a7c02dc487025100be00a83a90002002400c802f1592291c09982b3014e02047f989591ead00be16c8019002a0ea4000862d0c6236640048033051622e4221865303d2031409d84b103e615ec017824100b2078405a89d501ae02ac7f9841f1dad01660408f571e5e03dc76b402f802a0ea437480090b2200f419440158c5a18c40048033051600642a2807d000a31cc5ac80090c5a001400c81d90066151463981810b6a0d7447f84950d2e110c0628329047e016a004c2d900660a2c00c81d91172001402c86310c5a4dec344815b039e0dac1df800918e6110c0c08d35018a0d7447f82a7030628fa004c033051601643188689117218b40ad801903b20ea492f8863002a002c0048a47005e0304073405985b200cc145801903b222e435086a30c3a1234a2d81cf06f60efc1e080d3268a4ff4123824b125e17e41ae807f0a8900ce16c84db05520b5c019405785b2136c2938019069e205c07f8a1d13aa2b5c36b8746805f0b64140401985b2074c45c808b00ae51ac01780190d41015e02b8033800a31ca00cc0570a8a096c38d892f00b1002616c84db0a8a1c6c12b941d02b6073c14b836b0dd207cc08540058012046431680190516001422582d901a2192c0c7400585b2006414585270012001408c862d0c6200cc25e806300c202a403e80ad08b2497434f84490ae206ac32580b1088606040f28399026e1a9c8b282050a4a04fc4268953069607e404081890eda1fec0638aa70385031e2bf814b056a11c2058c2d9000a046400480190516018c03080a9006618c4316807d015a11642b8869f03aa16dc25e81331b96473c435884d268e) (q (ReplayFast.packedGroup 6 0x1c6c12b81dd0c6a3f8c38286f91fce3fa437483bb024e0ce42ec8721035100260008003093e001441a8b590886031416c8001010e002c006800303ba18d4073824d0aa2080c48f8ad71f250016000912f05b2000c0ec81c70002127c45c8b59106a110c062871b03ba18d43298005001a002c0b4808704c20c9c19a835704ca0e2439080e70099001616c81d9000a000c000849f106a2d6422180c503ba18d4039802700125132007c2d90002077431a827702c1002638d825706de026c0e4851e800b000c0e388b908861c6c00e800f002e05541ae853f073e194c13089ca80070b6400c8003002e003c00e8035000244bc325802d0c6a245c3508009051600140ee873b0d16008400a8023005600bc2e581d8805f0b6422282970b8202da015c0010c6a22ac9c98d7280470b6400a8005000207748978003003218d4350868b00420d6c1ab802a802b0b6400081dd225e000c00c86350d421a2c010873b002e003c00e864b005a245c00281370cfa008c92585cd05ce17e413080150ae6044c0178d7301f611149f9402f822207641d389f906b9005616c8001225e18d4350800303ba006409b868b004219f401185cd000a069439d93a1115600541ae402389ae1ae2010c18103d204dc25c8fb880330b6401a800103ba000c0078017003a44bc325802d0c6a1a84004828b0a4e00140eb81d30202006438d84430f6a0e949fd86b5095a025c08b80f3090e120c39d801b00f200841a582e5031609443b684a91022132c2bf8b288043045c0e981d70a4e007c02a80b505ca2bcc4ad401983a6075c0018017003a002400080190e7600840728097148e007e0e981d70002039c00f818c80330064010c03500064fec1ef81d703a64e4400086350d42173402384b9274100660eb80010c6a00640d9859680330b640eb8003002e007404b835d0696001408080350002002429381dd00f208d400c81d3074212b408b82e5031609444c18b450eda15fc6d84019800a04040e981d7006a000489780090a4e16b4680802080070b6401a80010c6a245c350912f001200140ee80030032015c02d802f00ba008c2d68039010e016201cc02300ba016c02b81d70b2d008e16c80010c6a1a840ee912f122e00d4025801900ae000c002800900b600bc1ab868b00ba192c016828b0b1a1ed41d281e900720cac011405d800218d4350805d0906114c0e8801a80bb0b6400086350d421a2c897800303ba00140048917006a006402b805b005e0d5c10481b10096455c08081d303ae192c0168509014210dc12383250e3604545998149062a36da017c0010c6a1a2c017805d001a02542848437049a4f7c53b92f680bb000431a81d1036a030a017c2d90c9600b414580010c6a00bc0e8824d27be20042c681250f6900be16c8453289a00bc0508da080b70b6402b81d30032000c0258035000244bc325802d0c6a245c3508009051600140ee84871a1645e4017868b0366028402c8343068a33b41bd8231095a15ec4a784bb0d520c0a02cc357046a04e429640578032000c01a8001018a015c043808500b20d6402d4059800200d400c80c500ae0214043805900b702bc0ec405985b2000c01a8019018a000402b81d100b20774897864b005a18d435091650b960e641034059852e07641ac821d2899015e0018035000218d4350912f00ae0a5c0ec835922ca215c1268399045d015e00086350365013648f816080330b640018001225e192c01686350d420024145800503ba473c00c81d9052e0efc243802f009a231c2bd944b06860d2411a81b2809b00d400086351afe06ca00cc003000244bc31a8019114609fc219401985b20e841ef8003000218d448b86a1225e00140ee84ad0032013401c84990c3605dc0fe8c6c80330e84256811703a6001422181a50006473c00485270446015c1a5801880af0b641d084ad03a6000c8e784430096002400081dd00ae253c02a818d148d015e0008635043635ec0fe8d8480ab000400f807715ad01361d080010c6a0d141ab8039095a08246b488a28073000431a85af0271008601084ac800700140018443007200ae0198005034a1ba4015814d1865011e00286e9008e357c015c02b0011011e00280328073001422180150349000e16c804b006a0004897864b005a18d448b86a100120a2c293800503ba000c0d2939727be4e9c9b78d7309760d2c01c824700f2021c21b81d108a614242bd80cb09c20234599805d009d00e600086350071000e02580010c6a1a8400180399f7a364400d4003806a000431a86a1009644bc32f80050dd200e41b5851f008e03fc1e181d303960314026835d0c8a0b6c0c086c102f617f430e815d0006433c0a280d903f5013601a80390002012c02383c303a6031431a824b122a02140574047800244bc31a86a1078a05b4688403985b20004897865f0e36012c325802d0c6a1a84004828b000a07740239125009a075c01c84eb03ca0e6407383c903a20eac1ad809b2465013616c871b0c9600b4000863503b21ed41d2804d1a22091412586c105e6074425d8194809b0e943da871b06ba0bc4322838922461632023c2d90002077431a86a1009644bc32f871b0c9600b448b8009051600145e98487036600bc043838920ea0e7c1cc80de806b349c00086350d4244bc026801103260004026873b05b2) (ReplayFast.packedGroup 6 0x2b2401481a50292005c000802d239e3564018402d895e00f41f28159008a12dc21b807b01360d6c0424001802e12bc00d800d00062b2401e800100420d6c016802f00f2009403b402f801a000c00d8ac9002e12bc0008021007a0d6c016807900f500b600d8015005206940a48527007a06fa00bc01b002a00a40d28149001a000c5648527007a0204054808d0ed61dbc06580610f02266c0e08359097e005a014c015063200a4043853a805300541a78319001a000c00d8ac900020084014835b063202ac01e82010a1e0502014c0010042020405580ad019e299c03980cc8037095c00a8527001a00f40018029089e006c01781490e6606fc01c84af0101006e0068003002a149c01e8093010206fc0a3804d239e006c05c4029801a34b200ac00d0006027412b8014801b00340eb8050801b096c049810103ae12bc3998046801302040c540038006067c0dc8009001a0762008c4b709564d74a0c83e4801b00340cf81b9003614ec008808107ca50643b3802500ea08a403f401b88ce023c04180b7003614ea008c4a507c90036035808108da02ac0cf800b0052003422781e5102e02e4051400d85b6017c040807d110e1dec3bc87630ede0174087800d0b960242004c19f00060024008806b04ae113c05c809c80230024035844f0c9607940b9844b04ae05f425b84ab002200b4031400980d6002423384af087a149c04c81a4801304cc03e88870eea1e0402181908007002400180330266000c01f8043034900fe0dd803e8087270c3ba80c9007f12bc01f4033801200cc0354029814200a2019c08108da02ac0018033007a04cc79d858303ce0d6c0104033833e25640258043239e00ca025c23f0181010e055806d00be04ca019c19f12b201a49bc80890086022c0254003833e06e412b8033015601ac22781ed0cb6027403289591b82013c8e780cf000603ac037817507fe3ef412783d9053e030c08e811b174d0196040846d015600f479d835b0051013e0dc91cf006b0294027403384ae02742938337063202bc0f68099006a0474005803300ce4eac03240998376067c0dc86d70132013a057c2c3037603fa035c19f1a5900260cf81b903b2002412a91cf14ce012e02583830041002612a80090b3e01ac3c2876f0f061ddc12a91cf0176012c02083d7028e00fc05780be8177027c1f240af866e119a043c01b00e302dc05784c08037112c121864b06320f94038802d003501c604380250a1223ac294810680370f9422582430632517c8a8807101ba006c05d808881671c6c33880718896090c18c83e500e2355c00d9151010205e2038c3e50896090c038819701660374a2f40cf816e02bc24a40cd83aa00946e0847b1db24ecc0994003819e000a000c0010359032648480028173000405c8002818f00040714029800200a204cc0010132000a061c1df0005030600081cc8083000402040bf81c2000a05ec00101b50146000805080eb000403a40b78002087a05ac0010add02c60008543000502be000855c8147000416c80a2815b00041f040ab8002153a054c4df0005029e000820a814b000416f40a180020ba204dc1eb000502060408002812f0004138409580021df2045c00106f9021e0008456810b00041c2407f8002139203ec001174501ee187800280ef06dc00140738002258a038c2d9125901be4c3800280d7207c00140679bfa000a032ccbf0005018e16c92e280c30334001405f814e000a02ec1030005016e000867480b301ec001405781de000a02ac0f50005013600088d48097000462a4049800230c2023c00118e100fe0008cae807300045704035800232a2019c00117b900be000819a805700045ab402780022c8a011c001166100860008a26803f00045bf401d80022bf200cc001158d005e0008a9e802b0004577400f800229fa006c2bb0005002e00087ba801300045f24005800231fa001c9f50003012c0018001000a096c049883500120b6400281d7000200340e98b33076a096c04980ff09861e143b78a470552000c41a813f001e002c1298527003e2b34073400b85b2003c002800d0002074c12d80930006059c0ee86350015003e16c800503ae000400681d31666096c1548527012603fc08b803d05c90036000825b0126074c0018635088651ac1d28bc1033a12b2005cbc1094644bc350867d041201cc9a081650d720f7c2e6400985b2074c0cb825b0002112c95386d30ba60fe434380a119e61ae40d7853a800b0014004800b013e291c56480a70b61002e16c800500160694001800903b2071409f800103ba00349c68a47159214cc639811d07ae1de43b780ed0309003616c80050016069400180090002077431a800d0a6204240648ce9026e01241ab824904360cf46ea8ac9286600fc639400d85b200040ee8005001a4d9400593cf000600240ec81c5148e00cc7c4900701e23f6a006c009001a148c16c800103ba18d407c400d85b200140048003027e00040ee803d159250cc18b8c728017000c00481d9038a0b1c00040098002002418c852080130b64000912f0c6a1a840ea8005000607741b3871706b2172c8e79165224219f468884a506da0cf4038861f0c1206bc0078dd5007a3f9a002c0030002127c002839922ca0d9a002c44316b20364004800503b222e4062803d05b2000c0e38001093e))) (q (ReplayFast.packedGroup 5 0x2e006800b000500460008243013a000c0ea80170022151401580b3089d00261ad8008802f000c0ea800d002b0ea401a40118022001c09180708023000400181d504a2003e00880010006075400381d7000a026c08e800e80230094001400d801a473c001400d801a0b5c00181d703aa02741d48337002a0f940128010802b0004040800303ae001406280ab05123b62009c03d00ed003600181d50006172c01e800306b200041288009000e00140018ef52122015402b8f93004a4052004c0010006075c27f4007800607540008007001204dc16b8003013a13640f2802a8013075c00140078006075c004800700060d54005c1d50069001e004800b095e001c17f800303aa00247908017002600340538035279e15b2009c00705fe3c8400b8045000607540049337002a004a00bc00314ce00143e791cf1a31005622786c10cb200d4112870a802700141268013085e11ec226805a801b0004015400b8006075400580970ada00d2005c00306b60032004c00705fa002417f800b069e001400a86c7012900569b280ad0019001e000800700050036002803d0a71002e040846d000a000c01e835b1e79002626780058002000c002800783ca0022002c001000a00ac003849f000e12bc001800d0dd20edc00a946d001500360028003001a00d41db80170032353441382d306b20d04118812b053a19f200cc017000600140068035076e0f542df867d28da113c2fb803705aa2a2a00bc4af000d003600383cd001a001c2598005000e0fc40b5400d80060edc006867d002b0e4c1aa83c8801b127c003400b8cfa16fc1cc855e800f0014001800b01d600d4002800b01d600ec00183590aaa215c11c80068017000c0eb8001000a094423680790006093c005839922ca003401380410e7a20fc010839106b60fbc0fe801c801b0004007400b80020026015800583aa000e000802303a600640028003001a011c004876d0eee032412a800a80130034001804704ae00243bc80c907ae002c04f8671270500260008003008e047429b800d004616044099289002a006c07f801f017a00240c3813f002d007e0fe819907460efc166815f165a03f46918bd680372e441828048802f000400680230006011c08e85370b0206641d180170d6a147a00bc31910261c6c12b84cb094e014c9b0941f07fa106a00ac00110261ef40018047023a14dc0068263014200840c58187071e050c295873d0d7611a402c82c905da054c17b82f8801b095c001819f007a011c058801f0b0214dc08e83d7072220fc3bc80811026031c254809301fd00262368008800712bc0284001800606e400680150036) (q (ReplayFast.packedGroup 2 0x3400a800f0022000400583190156021c23d40018002000c0ea82510022003400383190069001e00181d5000e001404080091df50046000800303aa027412b802a801f000400181d5001e094416b809d0002000c0ea800f04a2075c008800d051e001419b834f010202ac05a8f0c8023090c04e80110632) (ReplayFast.packedGroup 0 0x28001001e004a000c00303aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37229 : (runProg 6 (evenMask 217) (s37229,get4 s37229 0) p37229).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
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
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h60 h63 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u63 (R u60 Z3265 60) 63) 64)
  have u56 := (R u64 (R u63 (R u60 Z3269 60) 63) 64)
  have u48 := (R u64 (R u63 (R u60 Z3270 60) 63) 64)
  have u32 := (R u64 (R u63 (R u60 Z3271 60) 63) 64)
  have good : Claims4 f s37229 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R Z7010 u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z922 84),(R Z4803 u72 72),(R (R Z7741 u98 98) u104 104),(R u84 Z922 84)⟩,⟨(R u103 Z1809 103),(R (R Z5606 u32 32) u62 62),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),(R Z6449 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4003 u72 72),(R Z7227 u88 88),(R u12 Z159 12)⟩,⟨(R Z1142 u88 88),Z5088,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5754,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u63 Z2802 63),Z6596,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R Z378 u16 16),Z4334,(R Z7360 u98 98),(R Z378 u16 16)⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨Z2214,Z6036,Z2214,Z2214⟩,⟨(R u60 Z3061 60),Z6759,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4567,(R Z7576 u88 88),(R u12 Z585 12)⟩,⟨(R u93 Z1495 93),(R (R Z5462 u32 32) u62 62),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6212,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R Z6889 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,Z7066,(R u65 Z30 65)⟩,⟨(R u84 Z969 84),(R Z4829 u72 72),(R Z7771 u104 104),(R u84 Z969 84)⟩,⟨Z1832,(R (R Z5643 u48 48) u56 56),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R Z6484 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z251,(R (R Z4043 u62 62) u72 72),(R Z7251 u98 98),Z251⟩,⟨Z1169,Z5115,Z1169,Z1169⟩,⟨(R (R Z2052 u39 39) u48 48),(R (R Z5807 u48 48) u56 56),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6638,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z478,(R Z4404 u48 48),Z7490,Z478⟩,⟨Z1384,(R Z5253 u48 48),Z1384,Z1384⟩,⟨Z2239,Z6078,Z2239,Z2239⟩,⟨Z3202,Z6809,Z3202,Z3202⟩⟩,⟨⟨Z688,Z4651,(R Z7639 u88 88),Z688⟩,⟨(R u93 Z1534 93),(R (R Z5501 u48 48) u62 62),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z6260,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,Z6913,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3811,(R Z7111 u88 88),(R u65 Z63 65)⟩,⟨(R u84 Z1035 84),(R (R Z4853 u32 32) u72 72),(R Z7803 u104 104),(R u84 Z1035 84)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5676 u56 56),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2714 113),Z6520,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4169 u48 48),Z7281,(R Z295 u72 72)⟩,⟨(R (R (R Z1226 u20 20) u32 32) u56 56),(R Z5141 u32 32),(R (R (R Z1226 u20 20) u32 32) u56 56),(R (R (R Z1226 u20 20) u32 32) u56 56)⟩,⟨Z2150,Z5966,Z2150,Z2150⟩,⟨Z2979,Z6694,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z513 12),Z4476,(R Z7509 u88 88),(R u12 Z513 12)⟩,⟨Z1408,(R Z5280 u48 48),Z1408,Z1408⟩,⟨Z2279,(R Z6132 u98 98),Z2279,Z2279⟩,⟨Z3335,Z6834,Z3335,Z3335⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4702 u48 48) u62 62),(R (R Z7662 u88 88) u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5536 u32 32),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6362 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,Z6953,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7176 u88 88),(R u1 Z104 1)⟩,⟨Z1091,(R (R Z4887 u62 62) u72 72),Z1091,Z1091⟩,⟨Z1940,(R (R Z5715 u32 32) u62 62),Z1940,Z1940⟩,⟨Z2772,(R Z6560 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u103 Z345 103),Z4227,(R (R Z7333 u88 88) u98 98),(R u103 Z345 103)⟩,⟨Z1322,(R Z5174 u56 56),Z1322,Z1322⟩,⟨(R Z2186 u98 98),Z6002,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3041,Z6732,Z3041,Z3041⟩⟩,⟨⟨Z558,(R Z4530 u32 32),Z7537,Z558⟩,⟨(R u29 Z1469 29),Z5436,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6170,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,Z6853,Z3393,Z3393⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4764 u56 56) u72 72),Z7699,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1735,(R (R Z5577 u48 48) u56 56),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z6412 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3641,(R Z6984 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7016,(R u1 Z18 1)⟩,⟨Z926,(R (R Z4808 u48 48) u72 72),(R (R Z7745 u98 98) u104 104),Z926⟩,⟨Z1820,(R Z5613 u56 56),Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z6456 u88 88) u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4015 u72 72),(R Z7231 u88 88),(R (R Z189 u72 72) u76 76)⟩,⟨Z1146,Z5092,Z1146,Z1146⟩,⟨(R u103 Z2020 103),(R Z5759 u62 62),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2817,(R Z6608 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),(R Z4352 u48 48),(R Z7370 u104 104),(R u65 Z434 65)⟩,⟨Z1358,(R Z5236 u32 32),Z1358,Z1358⟩,⟨Z2220,(R Z6053 u88 88),Z2220,Z2220⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6769 u98 98),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4575 u56 56),(R Z7597 u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1499 93),(R Z5468 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),Z6222,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3465,Z6899,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3738,(R Z7085 u98 98),Z35⟩,⟨Z980,(R (R Z4836 u62 62) u72 72),Z7776,Z980⟩,⟨Z1836,(R Z5654 u32 32),Z1836,Z1836⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6496 u98 98),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z263,Z4136,(R Z7255 u98 98),Z263⟩,⟨Z1191,(R Z5122 u48 48),Z1191,Z1191⟩,⟨(R u45 Z2084 45),(R Z5839 u56 56),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z6658,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,Z4422,Z7494,Z495⟩,⟨Z1390,(R Z5259 u32 32),Z1390,Z1390⟩,⟨Z2244,Z6090,Z2244,Z2244⟩,⟨(R Z3208 u128 128),Z6816,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4659 u56 56),(R (R (R Z7644 u88 88) u98 98) u104 104),(R Z695 u16 16)⟩,⟨Z1553,(R Z5516 u48 48),Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6270,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3531,Z6923,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7126,(R u65 Z69 65)⟩,⟨(R u84 Z1039 84),(R Z4859 u72 72),(R Z7809 u104 104),(R u84 Z1039 84)⟩,⟨Z1871,(R Z5691 u62 62),Z1871,Z1871⟩,⟨Z2731,(R Z6534 u98 98),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),(R Z4175 u56 56),(R Z7308 u88 88),(R Z299 u72 72)⟩,⟨(R u29 Z1260 29),(R (R Z5146 u32 32) u62 62),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2158,Z5980,Z2158,Z2158⟩,⟨Z2991,Z6714,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z519 12),(R Z4495 u48 48),(R Z7514 u104 104),(R u12 Z519 12)⟩,⟨Z1412,(R Z5294 u56 56),Z1412,Z1412⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3351,(R (R Z6840 u98 98) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4715 u56 56) u62 62),(R Z7668 u88 88),(R u80 Z757 80)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5542,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6372 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,Z7181,(R u65 Z118 65)⟩,⟨Z1108,(R (R (R Z4894 u48 48) u56 56) u72 72),Z1108,Z1108⟩,⟨Z1945,(R (R Z5721 u32 32) u56 56),Z1945,Z1945⟩,⟨Z2776,(R Z6572 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z356,(R Z4235 u48 48),(R Z7343 u98 98),Z356⟩,⟨Z1330,(R Z5181 u62 62),Z1330,Z1330⟩,⟨Z2197,Z6010,Z2197,Z2197⟩,⟨(R (R Z3048 u124 124) u127 127),Z6739,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4536 u32 32) u48 48),(R Z7542 u104 104),(R Z562 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5443 u32 32),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R Z6858 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4773 u32 32) u72 72),(R Z7709 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1773,Z5588,Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R Z6420 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3647,Z6990,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7029,(R u65 Z22 65)⟩,⟨Z954,(R Z4817 u72 72),(R Z7751 u98 98),Z954⟩,⟨Z1824,(R Z5621 u56 56),Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4027 u72 72),(R Z7240 u104 104),(R u65 Z221 65)⟩,⟨Z1151,(R Z5097 u48 48),Z1151,Z1151⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5774 u48 48),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),(R Z6616 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4364 u62 62),(R Z7375 u104 104),(R u65 Z447 65)⟩,⟨Z1369,(R Z5242 u48 48),Z1369,Z1369⟩,⟨Z2224,(R Z6062 u98 98),Z2224,Z2224⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6773,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R Z7607 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),Z6242,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3491,(R Z6905 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,Z7089,(R u1 Z39 1)⟩,⟨(R u84 Z1018 84),(R Z4842 u72 72),Z7785,(R u84 Z1018 84)⟩,⟨Z1842,(R (R Z5659 u32 32) u56 56),Z1842,Z1842⟩,⟨(R u84 Z2667 84),(R Z6504 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z281,Z4149,Z7263,Z281⟩,⟨(R Z1196 u88 88),Z5128,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z5855 u48 48) u62 62),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),Z6666,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R Z4450 u48 48),(R Z7501 u88 88),Z505⟩,⟨Z1394,(R (R Z5264 u32 32) u56 56),Z1394,Z1394⟩,⟨(R u12 Z2251 12),Z6108,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,(R (R Z6821 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z711 80),(R Z4679 u56 56),(R (R Z7648 u88 88) u98 98),(R u80 Z711 80)⟩,⟨(R u29 Z1567 29),Z5522,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6278,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3545,Z6930,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,Z7139,(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R (R Z4866 u62 62) u72 72),Z7821,(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5698 u48 48) u56 56),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2757 u56 56),(R Z6542 u98 98),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z322 u39 39),Z4194,Z7314,(R Z322 u39 39)⟩,⟨(R u93 Z1287 93),(R Z5153 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,Z5988,Z2165,Z2165⟩,⟨(R Z2996 u124 124),(R Z6719 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z531,(R Z4513 u32 32),(R Z7522 u98 98),Z531⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5301 u62 62),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2301 45),Z6148,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z6844 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z806 80),(R Z4755 u72 72),(R Z7688 u98 98),(R u80 Z806 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5554 u48 48),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,(R (R Z6974 u88 88) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3990 u72 72),(R Z7205 u98 98),(R u65 Z128 65)⟩,⟨Z1118,Z5060,Z1118,Z1118⟩,⟨Z1949,(R (R Z5734 u32 32) u56 56),Z1949,Z1949⟩,⟨Z2780,Z6580,Z2780,Z2780⟩⟩,⟨⟨Z363,(R Z4247 u62 62),Z7348,Z363⟩,⟨Z1337,Z5210,Z1337,Z1337⟩,⟨Z2204,Z6018,Z2204,Z2204⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6748,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4546 u32 32) u62 62),Z7547,(R u12 Z568 12)⟩,⟨(R u93 Z1487 93),(R Z5449 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,Z6863,Z3437,Z3437⟩⟩,⟨⟨Z883,(R Z4778 u72 72),Z7725,Z883⟩,⟨(R Z1788 u39 39),(R Z5594 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2549 113),Z6428,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3653,(R Z6996 u98 98),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R Z7045 u104 104),(R u65 Z26 65)⟩,⟨(R Z960 u20 20),(R (R Z4824 u62 62) u72 72),(R Z7757 u98 98),(R Z960 u20 20)⟩,⟨Z1828,(R Z5636 u62 62),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6472 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4034 u56 56) u72 72),Z7245,(R u65 Z233 65)⟩,⟨Z1158,Z5103,Z1158,Z1158⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5797 u48 48),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6624 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z466,Z4384,Z7390,Z466⟩,⟨Z1380,Z5248,Z1380,Z1380⟩,⟨Z2235,(R Z6070 u104 104),Z2235,Z2235⟩,⟨(R u60 Z3076 60),(R Z6794 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4607 u56 56),(R Z7634 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5490 u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6252,Z2382,Z2382⟩,⟨Z3498,(R Z6909 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R Z7095 u88 88),(R u1 Z43 1)⟩,⟨(R u84 Z1025 84),(R (R Z4847 u62 62) u72 72),(R Z7798 u104 104),(R u84 Z1025 84)⟩,⟨Z1854,(R Z5668 u56 56),Z1854,Z1854⟩,⟨Z2681,Z6512,Z2681,Z2681⟩⟩,⟨⟨Z291,Z4156,(R Z7270 u104 104),Z291⟩,⟨Z1200,(R Z5134 u56 56),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5954,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2961 60),Z6682,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4463 u62 62),(R Z7505 u88 88),(R Z509 u76 76)⟩,⟨Z1402,(R Z5272 u48 48),Z1402,Z1402⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6122 u88 88),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3325,Z6830,Z3325,Z3325⟩⟩,⟨⟨Z724,(R (R Z4694 u48 48) u56 56),(R Z7655 u88 88),Z724⟩,⟨(R u93 Z1581 93),(R Z5528 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6350,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3563,(R Z6949 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R Z7148 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R (R Z4874 u62 62) u72 72),Z7840,(R u93 Z1076 93)⟩,⟨Z1931,(R Z5710 u32 32),Z1931,Z1931⟩,⟨Z2768,(R Z6550 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u103 Z341 103),(R Z4210 u32 32),(R Z7322 u98 98),(R u103 Z341 103)⟩,⟨Z1304,(R Z5160 u48 48),Z1304,Z1304⟩,⟨Z2178,Z5996,Z2178,Z2178⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6723 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z554,(R Z4518 u32 32),(R Z7531 u104 104),Z554⟩,⟨(R u84 Z1444 84),(R Z5426 u48 48),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2308 45),Z6158,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3375,Z6849,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4759 u72 72),(R Z7692 u98 98),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1723,(R Z5568 u56 56),Z1723,Z1723⟩,⟨(R u113 Z2521 113),(R Z6402 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z6979 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(R Z3996 u72 72),Z7212,Z141⟩,⟨Z1128,Z5066,Z1128,Z1128⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5741 u32 32) u62 62),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2784,Z6588,Z2784,Z2784⟩⟩,⟨⟨Z372,Z4322,(R (R Z7354 u98 98) u104 104),Z372⟩,⟨Z1347,Z5215,Z1347,Z1347⟩,⟨Z2210,Z6029,Z2210,Z2210⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6755,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4555,Z7559,(R u12 Z575 12)⟩,⟨(R u93 Z1491 93),(R Z5455 u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),(R Z6202 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,Z6872,Z3454,Z3454⟩⟩,⟨⟨(R Z907 u20 20),(R Z4799 u72 72),(R Z7736 u98 98),(R Z907 u20 20)⟩,⟨(R u103 Z1797 103),(R Z5601 u32 32),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),Z6438,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,Z7004,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,(R Z7011 u104 104),(R u1 Z4 1)⟩,⟨(R u84 Z923 84),(R Z4804 u72 72),(R (R Z7742 u98 98) u104 104),(R u84 Z923 84)⟩,⟨Z1815,Z5608,Z1815,Z1815⟩,⟨(R u49 Z2578 49),(R Z6450 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4006 u32 32) u72 72),(R (R Z7228 u88 88) u98 98),(R Z164 u20 20)⟩,⟨(R Z1143 u88 88),Z5089,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),Z5755,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u63 Z2805 63),(R Z6602 u104 104),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z379 u16 16),Z4335,(R Z7362 u104 104),(R Z379 u16 16)⟩,⟨Z1355,Z5228,Z1355,Z1355⟩,⟨Z2217,Z6038,Z2217,Z2217⟩,⟨(R u60 Z3062 60),Z6766,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4568,Z7586,(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6214,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,Z6890,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7082,(R u65 Z31 65)⟩,⟨(R u84 Z970 84),(R Z4831 u72 72),(R Z7772 u104 104),(R u84 Z970 84)⟩,⟨Z1833,(R (R Z5645 u48 48) u62 62),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z6486 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z255,Z4123,(R Z7252 u98 98),Z255⟩,⟨Z1172,(R Z5116 u32 32),Z1172,Z1172⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5809 u48 48) u62 62),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6644,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z484,(R Z4406 u56 56),(R Z7491 u98 98),Z484⟩,⟨Z1385,(R Z5254 u56 56),Z1385,Z1385⟩,⟨Z2240,Z6082,Z2240,Z2240⟩,⟨(R Z3205 u128 128),(R Z6810 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4654 u48 48),(R Z7640 u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5504 u56 56) u62 62),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6262 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3527,Z6914,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3813,(R Z7112 u88 88),(R u65 Z64 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4854 u32 32) u48 48) u72 72),(R Z7805 u104 104),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1868 u98 98),(R Z5678 u62 62),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4170 u48 48),Z7285,(R Z296 u72 72)⟩,⟨(R (R (R Z1227 u20 20) u32 32) u56 56),(R Z5142 u32 32),(R (R (R Z1227 u20 20) u32 32) u56 56),(R (R (R Z1227 u20 20) u32 32) u56 56)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨Z2982,Z6696,Z2982,Z2982⟩⟩,⟨⟨(R u12 Z515 12),Z4479,(R Z7510 u88 88),(R u12 Z515 12)⟩,⟨Z1409,(R Z5281 u56 56),Z1409,Z1409⟩,⟨(R (R Z2291 u76 76) u124 124),Z6134,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3337,Z6836,Z3337,Z3337⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4703 u48 48) u62 62),(R (R Z7663 u88 88) u104 104),(R Z749 u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5537 u32 32) u48 48),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),Z6366,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3570,Z6954,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7177,(R u65 Z115 65)⟩,⟨Z1095,(R (R Z4889 u48 48) u72 72),Z1095,Z1095⟩,⟨Z1941,(R Z5718 u32 32),Z1941,Z1941⟩,⟨Z2773,(R Z6562 u98 98),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z346 103),Z4231,(R (R Z7335 u88 88) u104 104),(R u103 Z346 103)⟩,⟨Z1327,(R Z5176 u62 62),Z1327,Z1327⟩,⟨(R Z2187 u98 98),Z6004,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3045,(R Z6736 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R Z559 u76 76),(R Z4531 u32 32),(R Z7539 u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1470 29),(R Z5438 u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,Z6854,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4766 u62 62) u72 72),Z7703,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R (R Z5579 u48 48) u62 62),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,Z6986,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,Z7017,(R u65 Z19 65)⟩,⟨Z934,(R (R Z4809 u56 56) u72 72),(R (R Z7746 u98 98) u104 104),Z934⟩,⟨Z1821,(R Z5615 u62 62),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z6458 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,(R Z4016 u72 72),(R Z7232 u88 88),Z194⟩,⟨(R Z1147 u88 88),Z5093,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5769 u48 48),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2819 103),(R Z6610 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4355 u56 56),(R Z7371 u104 104),(R u65 Z440 65)⟩,⟨Z1359,Z5237,Z1359,Z1359⟩,⟨Z2221,(R Z6054 u88 88),Z2221,Z2221⟩,⟨(R u60 Z3066 60),Z6770,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4583 u62 62),Z7603,(R (R u12 Z591 12) u16 16)⟩,⟨Z1500,(R Z5469 u56 56),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6226,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,Z6901,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z7086,(R u1 Z36 1)⟩,⟨Z981,(R (R Z4838 u32 32) u72 72),Z7779,Z981⟩,⟨Z1837,(R Z5656 u32 32),Z1837,Z1837⟩,⟨Z2660,Z6498,Z2660,Z2660⟩⟩,⟨⟨Z267,Z4138,(R Z7257 u104 104),Z267⟩,⟨Z1192,(R Z5123 u56 56),Z1192,Z1192⟩,⟨(R u45 Z2089 45),(R Z5841 u62 62),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2928 113),Z6660,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,(R Z4426 u32 32),Z7495,Z502⟩,⟨Z1391,(R Z5261 u32 32),Z1391,Z1391⟩,⟨(R u60 Z2245 60),Z6094,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3209,(R Z6818 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z696,(R Z4666 u62 62),(R (R Z7645 u88 88) u98 98),Z696⟩,⟨(R u29 Z1564 29),(R Z5517 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6272,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3533,(R Z6924 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3825,(R Z7128 u98 98),(R Z87 u98 98)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z4862 u72 72),(R Z7810 u104 104),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5693 u48 48),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z6536 u98 98),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4182 u62 62),(R Z7310 u98 98),Z300⟩,⟨(R u29 Z1261 29),Z5148,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2159,(R Z5982 u88 88),Z2159,Z2159⟩,⟨(R Z2993 u124 124),Z6715,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z520 12),(R Z4496 u48 48),Z7515,(R u12 Z520 12)⟩,⟨Z1413,(R Z5296 u62 62),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6142,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,(R Z6841 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4716 u56 56) u62 62),(R Z7671 u88 88),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5546 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6374,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,(R Z6971 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3979 u72 72),Z7183,(R u65 Z125 65)⟩,⟨Z1111,(R (R (R Z4896 u48 48) u62 62) u72 72),Z1111,Z1111⟩,⟨Z1946,(R (R Z5723 u32 32) u62 62),Z1946,Z1946⟩,⟨Z2777,Z6574,Z2777,Z2777⟩⟩,⟨⟨Z357,(R Z4236 u48 48),Z7344,Z357⟩,⟨Z1332,(R (R Z5183 u48 48) u56 56),Z1332,Z1332⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R Z3049 u124 124),(R Z6740 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4538 u32 32) u56 56),(R Z7543 u104 104),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),Z5444,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),(R Z6186 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3432,(R Z6859 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u72 72),(R Z7710 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,Z5589,Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z6422,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3649,(R Z6992 u98 98),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R Z7041 u88 88),(R u65 Z23 65)⟩,⟨(R Z957 u20 20),(R Z4819 u72 72),(R Z7752 u98 98),(R Z957 u20 20)⟩,⟨Z1825,(R Z5623 u62 62),Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R Z6466 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4030 u48 48) u72 72),Z7241,(R u65 Z226 65)⟩,⟨Z1154,(R Z5098 u56 56),Z1154,Z1154⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5777 u62 62),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6618 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z452 65),Z4370,Z7381,(R u65 Z452 65)⟩,⟨Z1370,(R Z5243 u56 56),Z1370,Z1370⟩,⟨Z2225,(R Z6064 u98 98),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6774,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4602 u48 48),(R Z7608 u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5476 u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z6244,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3493,Z6906,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z7091,(R u1 Z40 1)⟩,⟨(R u84 Z1019 84),(R Z4843 u72 72),Z7789,(R u84 Z1019 84)⟩,⟨Z1843,(R (R Z5661 u32 32) u62 62),Z1843,Z1843⟩,⟨(R u84 Z2670 84),Z6506,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z282,Z4151,(R Z7265 u104 104),Z282⟩,⟨(R Z1197 u88 88),Z5129,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z5858 u56 56) u62 62),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R Z506 u76 76),(R Z4451 u48 48),(R (R Z7502 u88 88) u98 98),(R Z506 u76 76)⟩,⟨Z1395,(R (R Z5266 u32 32) u62 62),Z1395,Z1395⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6114,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3318,(R Z6822 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z712 80),(R Z4686 u62 62),(R (R Z7650 u88 88) u98 98),(R u80 Z712 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5523,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2490 49),Z6280,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,Z6946,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R Z7145 u104 104),(R u1 Z91 1)⟩,⟨(R u29 Z1056 29),(R Z4869 u72 72),Z7825,(R u29 Z1056 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5700 u48 48) u62 62),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,(R Z6544 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R Z323 u39 39),Z4198,Z7316,(R Z323 u39 39)⟩,⟨(R u93 Z1292 93),(R Z5155 u62 62),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2166,(R Z5990 u98 98),Z2166,Z2166⟩,⟨(R Z2998 u124 124),Z6720,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z538,(R Z4514 u32 32),(R (R Z7523 u98 98) u104 104),Z538⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5303 u48 48) u56 56),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2302 45),Z6150,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3361,(R Z6845 u98 98),Z3361,Z3361⟩⟩,⟨⟨(R u80 Z807 80),(R Z4756 u72 72),(R (R Z7689 u98 98) u104 104),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5555 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6386,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3596,(R Z6975 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3991 u72 72),Z7206,(R u65 Z129 65)⟩,⟨Z1119,Z5061,Z1119,Z1119⟩,⟨Z1950,(R (R Z5736 u32 32) u62 62),Z1950,Z1950⟩,⟨Z2781,Z6582,Z2781,Z2781⟩⟩,⟨⟨Z365,Z4314,Z7350,Z365⟩,⟨Z1342,(R Z5211 u32 32),Z1342,Z1342⟩,⟨Z2206,Z6020,Z2206,Z2206⟩,⟨(R u60 Z3054 60),(R Z6752 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4547 u32 32) u62 62),Z7553,(R u12 Z569 12)⟩,⟨(R u93 Z1488 93),(R Z5450 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),(R Z6194 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3439,Z6864,Z3439,Z3439⟩⟩,⟨⟨Z900,(R (R Z4779 u48 48) u72 72),(R (R Z7733 u98 98) u104 104),Z900⟩,⟨Z1789,(R Z5596 u62 62),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z6430,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3654,(R Z7001 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7047,(R u65 Z27 65)⟩,⟨Z962,(R Z4826 u72 72),(R Z7761 u98 98),Z962⟩,⟨Z1829,(R Z5638 u48 48),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R Z6474 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4036 u56 56) u72 72),(R Z7248 u98 98),(R u65 Z239 65)⟩,⟨Z1160,Z5105,Z1160,Z1160⟩,⟨(R u103 Z2029 103),(R Z5798 u56 56),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6630,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z471 12),Z4386,Z7393,(R u12 Z471 12)⟩,⟨Z1381,Z5249,Z1381,Z1381⟩,⟨Z2236,(R Z6072 u104 104),Z2236,Z2236⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6798 u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4608 u56 56),(R (R Z7635 u88 88) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5494 u48 48),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6254 u98 98),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3500,Z6910,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R Z7099 u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z1029 84),(R (R Z4849 u32 32) u72 72),(R Z7799 u104 104),(R u84 Z1029 84)⟩,⟨Z1864,(R Z5670 u62 62),Z1864,Z1864⟩,⟨(R u49 Z2682 49),Z6514,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z292,Z4162,Z7275,Z292⟩,⟨Z1204,(R Z5136 u62 62),Z1204,Z1204⟩,⟨Z2133,Z5956,Z2133,Z2133⟩,⟨(R u60 Z2962 60),Z6684,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z510,(R Z4470 u32 32),(R Z7506 u88 88),Z510⟩,⟨Z1403,(R Z5275 u62 62),Z1403,Z1403⟩,⟨Z2269,Z6126,Z2269,Z2269⟩,⟨Z3327,(R Z6831 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4695 u48 48) u56 56),(R Z7658 u88 88),(R Z745 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5530 u62 62),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z6354 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6950,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,Z7156,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z4883 u72 72),Z7844,(R u93 Z1077 93)⟩,⟨Z1935,(R Z5711 u32 32),Z1935,Z1935⟩,⟨Z2769,(R Z6552 u98 98),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z342 103),(R Z4211 u32 32),Z7323,(R u103 Z342 103)⟩,⟨Z1307,(R Z5161 u56 56),Z1307,Z1307⟩,⟨(R Z2183 u98 98),(R Z5997 u104 104),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u60 Z3007 60),Z6724,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z555,(R Z4519 u32 32),Z7532,Z555⟩,⟨(R u84 Z1450 84),(R Z5432 u32 32),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2310 45),Z6160,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3382,Z6850,Z3382,Z3382⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4761 u72 72),(R Z7695 u98 98),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1725,(R Z5572 u48 48),Z1725,Z1725⟩,⟨Z2522,(R Z6404 u88 88),Z2522,Z2522⟩,⟨Z3633,(R Z6980 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z3998 u72 72),(R Z7217 u98 98),(R u12 Z146 12)⟩,⟨Z1131,Z5067,Z1131,Z1131⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R (R Z5743 u32 32) u48 48) u56 56),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2785,Z6590,Z2785,Z2785⟩⟩,⟨⟨(R Z374 u16 16),(R Z4326 u32 32),(R Z7355 u98 98),(R Z374 u16 16)⟩,⟨Z1348,(R Z5217 u48 48),Z1348,Z1348⟩,⟨Z2211,Z6030,Z2211,Z2211⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6756 u104 104),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z579 12),Z4556,(R Z7567 u88 88),(R u12 Z579 12)⟩,⟨(R u93 Z1492 93),(R Z5458 u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3455,Z6876,Z3455,Z3455⟩⟩,⟨⟨Z908,(R Z4800 u72 72),(R Z7737 u98 98),Z908⟩,⟨(R u103 Z1798 103),(R Z5602 u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6440,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3672,Z7006,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R Z7013 u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z924 84),(R Z4806 u72 72),(R (R Z7743 u98 98) u104 104),(R u84 Z924 84)⟩,⟨Z1818,Z5610,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z6452 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4007 u32 32) u72 72),(R Z7229 u88 88),(R u84 Z177 84)⟩,⟨(R Z1144 u88 88),Z5090,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),(R Z5756 u48 48),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6604 u104 104),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z406,Z4336,Z7364,Z406⟩,⟨Z1356,(R Z5230 u48 48),Z1356,Z1356⟩,⟨Z2218,Z6046,Z2218,Z2218⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6767 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4571 u48 48),(R Z7588 u98 98),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3463,(R Z6893 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7083 u88 88),(R u65 Z32 65)⟩,⟨(R u84 Z971 84),(R (R Z4833 u48 48) u72 72),(R Z7773 u104 104),(R u84 Z971 84)⟩,⟨Z1834,(R (R Z5648 u56 56) u62 62),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z6488 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4130,(R Z7253 u98 98),Z261⟩,⟨Z1186,Z5117,Z1186,Z1186⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R Z5812 u56 56) u62 62),(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,⟨Z2893,Z6654,Z2893,Z2893⟩⟩,⟨⟨Z491,(R Z4408 u56 56),Z7492,Z491⟩,⟨Z1388,(R Z5256 u62 62),Z1388,Z1388⟩,⟨Z2241,Z6084,Z2241,Z2241⟩,⟨(R Z3206 u128 128),Z6813,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4655 u48 48),(R Z7641 u88 88),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),(R Z5510 u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2412 109),(R Z6264 u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,Z6915,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,(R Z7116 u88 88),(R u65 Z66 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4855 u32 32) u56 56) u72 72),(R Z7806 u104 104),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1869 u104 104),(R Z5688 u48 48),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),Z6525,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4171 u48 48),Z7290,(R Z297 u72 72)⟩,⟨Z1254,(R (R Z5143 u32 32) u48 48),Z1254,Z1254⟩,⟨Z2156,Z5977,Z2156,Z2156⟩,⟨Z2989,Z6704,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z516 12),Z4492,(R Z7512 u98 98),(R u12 Z516 12)⟩,⟨Z1410,(R Z5283 u62 62),Z1410,Z1410⟩,⟨(R (R Z2292 u76 76) u124 124),Z6136,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3339,Z6837,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4704 u48 48) u62 62),(R (R Z7664 u88 88) u104 104),(R u80 Z755 80)⟩,⟨(R u80 Z1638 80),(R (R Z5538 u32 32) u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z6368,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3572,Z6956,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R Z7178 u98 98),(R u65 Z116 65)⟩,⟨Z1096,(R (R Z4890 u56 56) u72 72),Z1096,Z1096⟩,⟨Z1942,(R Z5719 u32 32),Z1942,Z1942⟩,⟨Z2774,(R Z6564 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z347 u72 72),(R Z4233 u48 48),(R Z7336 u88 88),(R Z347 u72 72)⟩,⟨Z1328,(R Z5178 u48 48),Z1328,Z1328⟩,⟨(R Z2188 u98 98),Z6006,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6737,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4534 u32 32) u48 48),(R Z7540 u104 104),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5439 u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6178,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z6856 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4769 u72 72),(R Z7706 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z5582 u56 56) u62 62),Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6416,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,Z6987,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7020,(R u65 Z20 65)⟩,⟨Z936,(R (R Z4811 u62 62) u72 72),(R Z7748 u98 98),Z936⟩,⟨Z1822,Z5618,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z6460 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4023 u72 72),(R Z7238 u98 98),(R u1 Z195 1)⟩,⟨Z1148,Z5095,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z5770 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2820,(R Z6612 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),(R Z4362 u62 62),(R Z7372 u104 104),(R u65 Z441 65)⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨Z2222,Z6058,Z2222,Z2222⟩,⟨(R u60 Z3067 60),(R Z6771 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z618,(R Z4584 u62 62),(R Z7605 u104 104),Z618⟩,⟨(R u29 Z1505 29),(R Z5471 u62 62),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z6228,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3488,Z6903,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R Z7087 u104 104),(R u1 Z37 1)⟩,⟨Z988,(R Z4839 u72 72),Z7780,Z988⟩,⟨Z1838,(R Z5657 u32 32),Z1838,Z1838⟩,⟨(R u84 Z2661 84),Z6500,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z269,(R Z4146 u32 32),Z7258,Z269⟩,⟨Z1193,(R Z5125 u62 62),Z1193,Z1193⟩,⟨(R u45 Z2090 45),(R (R Z5845 u48 48) u62 62),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2933 113),Z6662,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,(R Z4427 u32 32),Z7498,Z503⟩,⟨Z1392,(R Z5262 u32 32),Z1392,Z1392⟩,⟨(R u12 Z2246 12),Z6102,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (R Z6819 u88 88) u98 98),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4667 u62 62),(R (R Z7646 u88 88) u98 98),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R Z5519 u62 62),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2468 80),Z6274,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3536,Z6925,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R (R Z7129 u98 98) u104 104),Z88⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z4863 u48 48) u72 72),Z7818,(R (R u84 Z1041 84) u88 88)⟩,⟨(R u109 Z1905 109),(R Z5694 u56 56),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2744,(R (R Z6538 u98 98) u104 104),Z2744,Z2744⟩⟩,⟨⟨Z308,(R Z4183 u62 62),Z7311,Z308⟩,⟨(R u93 Z1281 93),Z5150,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2160,(R Z5984 u88 88),Z2160,Z2160⟩,⟨(R Z2994 u124 124),Z6717,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4500 u56 56),Z7516,(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),(R Z5298 u48 48),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z6144,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3353,(R Z6842 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z760 80),(R Z4751 u72 72),(R Z7679 u88 88),(R u80 Z760 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5547 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6377,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,(R (R Z6972 u88 88) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u72 72),Z7186,(R u65 Z126 65)⟩,⟨Z1114,(R (R (R Z4899 u56 56) u62 62) u72 72),Z1114,Z1114⟩,⟨Z1947,(R Z5732 u32 32),Z1947,Z1947⟩,⟨Z2778,Z6576,Z2778,Z2778⟩⟩,⟨⟨Z359,(R Z4239 u56 56),(R Z7345 u104 104),Z359⟩,⟨Z1333,(R (R Z5185 u48 48) u62 62),Z1333,Z1333⟩,⟨Z2199,Z6014,Z2199,Z2199⟩,⟨(R (R Z3050 u124 124) u127 127),Z6741,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z564,(R (R Z4539 u32 32) u56 56),(R Z7544 u104 104),Z564⟩,⟨(R u93 Z1485 93),Z5445,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6188 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R Z6860 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4775 u72 72),Z7714,(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1786 u39 39),Z5591,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2531 49),Z6424,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3651,(R (R Z6993 u98 98) u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,Z7042,(R u65 Z24 65)⟩,⟨(R Z958 u20 20),(R Z4820 u72 72),(R Z7754 u98 98),(R Z958 u20 20)⟩,⟨Z1826,(R Z5633 u48 48),Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R Z6468 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4031 u48 48) u72 72),Z7242,(R u65 Z227 65)⟩,⟨Z1155,(R Z5100 u62 62),Z1155,Z1155⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5781 u48 48) u62 62),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2835 u127 127),(R Z6620 u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z455,Z4374,Z7385,Z455⟩,⟨Z1374,(R Z5245 u62 62),Z1374,Z1374⟩,⟨Z2230,Z6066,Z2230,Z2230⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6777,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4603 u48 48),Z7625,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R Z5477 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),(R Z6246 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3495,(R Z6907 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7092,(R u1 Z41 1)⟩,⟨(R u84 Z1023 84),(R (R Z4844 u48 48) u72 72),Z7792,(R u84 Z1023 84)⟩,⟨Z1852,Z5663,Z1852,Z1852⟩,⟨(R u84 Z2673 84),Z6508,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z283,Z4154,(R Z7266 u104 104),Z283⟩,⟨(R Z1198 u88 88),Z5132,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R (R (R Z5864 u48 48) u56 56) u62 62),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,Z6674,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u76 76),(R Z4452 u48 48),(R Z7503 u88 88),(R Z507 u76 76)⟩,⟨Z1396,Z5268,Z1396,Z1396⟩,⟨(R u12 Z2257 12),Z6118,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3319,(R Z6824 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z715,(R Z4687 u62 62),(R (R Z7652 u88 88) u104 104),Z715⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5526,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2491 49),Z6284,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,(R Z6947 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R Z7146 u104 104),(R u1 Z92 1)⟩,⟨(R u29 Z1057 29),(R Z4870 u72 72),Z7830,(R u29 Z1057 29)⟩,⟨Z1924,(R (R Z5703 u56 56) u62 62),Z1924,Z1924⟩,⟨Z2763,(R Z6546 u98 98),Z2763,Z2763⟩⟩,⟨⟨(R Z325 u39 39),Z4202,Z7318,(R Z325 u39 39)⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2174,(R Z5992 u98 98),Z2174,Z2174⟩,⟨Z2999,(R Z6721 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z550,(R Z4515 u32 32),(R Z7524 u98 98),Z550⟩,⟨Z1440,(R (R Z5305 u48 48) u62 62),Z1440,Z1440⟩,⟨(R u45 Z2305 45),Z6154,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3366,(R Z6846 u98 98),Z3366,Z3366⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4757 u32 32) u72 72),(R Z7690 u98 98),(R u80 Z813 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5557 u62 62),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6390,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3613,(R Z6976 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3992 u72 72),(R Z7207 u104 104),(R u65 Z130 65)⟩,⟨Z1120,Z5063,Z1120,Z1120⟩,⟨Z1960,(R (R Z5738 u32 32) u48 48),Z1960,Z1960⟩,⟨Z2782,Z6584,Z2782,Z2782⟩⟩,⟨⟨Z366,Z4316,Z7351,Z366⟩,⟨Z1343,Z5212,Z1343,Z1343⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R u60 Z3055 60),Z6753,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4548 u32 32) u62 62),Z7554,(R u12 Z573 12)⟩,⟨(R u93 Z1489 93),(R Z5452 u62 62),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),(R Z6196 u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,Z6867,Z3451,Z3451⟩⟩,⟨⟨Z901,(R (R Z4780 u56 56) u72 72),(R Z7734 u98 98),Z901⟩,⟨(R Z1791 u39 39),(R Z5598 u32 32),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2552 113),Z6432,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3656,Z7002,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7054,(R u65 Z28 65)⟩,⟨(R u84 Z967 84),(R (R Z4827 u32 32) u72 72),(R Z7769 u104 104),(R u84 Z967 84)⟩,⟨Z1830,(R Z5639 u56 56),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R Z6478 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R (R Z4041 u62 62) u72 72),(R (R Z7249 u98 98) u104 104),Z244⟩,⟨Z1161,(R Z5110 u48 48),Z1161,Z1161⟩,⟨Z2043,(R Z5803 u56 56),Z2043,Z2043⟩,⟨(R (R Z2889 u88 88) u104 104),Z6632,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z472 12),Z4388,Z7395,(R u12 Z472 12)⟩,⟨Z1382,Z5251,Z1382,Z1382⟩,⟨Z2237,Z6074,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6806 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4615 u62 62),(R Z7636 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5497 u62 62),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z6256 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R Z7107 u88 88),(R u1 Z45 1)⟩,⟨(R u84 Z1030 84),(R (R Z4850 u32 32) u72 72),(R Z7800 u104 104),(R u84 Z1030 84)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5674,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2708 113),Z6516,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z293,Z4163,Z7276,Z293⟩,⟨(R (R (R Z1223 u20 20) u32 32) u56 56),(R Z5138 u32 32),(R (R (R Z1223 u20 20) u32 32) u56 56),(R (R (R Z1223 u20 20) u32 32) u56 56)⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R Z2971 u62 62),Z6690,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4472 u32 32),(R Z7507 u88 88),(R Z511 u76 76)⟩,⟨Z1406,Z5278,Z1406,Z1406⟩,⟨Z2270,Z6128,Z2270,Z2270⟩,⟨Z3328,Z6832,Z3328,Z3328⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4696 u48 48) u56 56),(R (R Z7660 u88 88) u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R Z5532 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z6356 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z6951 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,Z7165,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R (R Z4884 u48 48) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,(R (R Z5712 u32 32) u48 48),Z1936,Z1936⟩,⟨Z2770,(R Z6554 u98 98),Z2770,Z2770⟩⟩,⟨⟨Z343,Z4213,Z7330,Z343⟩,⟨Z1315,(R Z5163 u62 62),Z1315,Z1315⟩,⟨(R Z2184 u98 98),(R Z5998 u104 104),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z3009 60),Z6729,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z556,(R Z4526 u32 32),Z7533,Z556⟩,⟨(R (R Z1462 u76 76) u124 124),Z5433,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6162,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3384,Z6851,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4762 u72 72),(R Z7697 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1733,(R Z5573 u56 56),Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6408,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R Z6982 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z3999 u72 72),(R Z7219 u104 104),(R u12 Z150 12)⟩,⟨Z1139,(R Z5068 u48 48),Z1139,Z1139⟩,⟨(R Z1974 u104 104),(R (R (R Z5745 u32 32) u48 48) u62 62),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,Z6592,Z2786,Z2786⟩⟩,⟨⟨(R Z375 u16 16),(R Z4327 u32 32),(R Z7356 u98 98),(R Z375 u16 16)⟩,⟨Z1349,(R Z5218 u56 56),Z1349,Z1349⟩,⟨Z2212,Z6033,Z2212,Z2212⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6757,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u12 Z580 12),Z4563,(R Z7569 u88 88),(R u12 Z580 12)⟩,⟨(R u93 Z1493 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6208,Z2329,Z2329⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z920 84),(R Z4801 u72 72),(R Z7738 u98 98),(R u84 Z920 84)⟩,⟨Z1799,(R (R Z5603 u32 32) u48 48),Z1799,Z1799⟩,⟨Z2575,Z6442,Z2575,Z2575⟩,⟨Z3674,Z7007,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R Z7014 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z925 84),(R Z4807 u72 72),(R (R Z7744 u98 98) u104 104),(R u84 Z925 84)⟩,⟨Z1819,(R Z5612 u48 48),Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z6454 u88 88) u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4013 u72 72),(R (R Z7230 u88 88) u104 104),(R u84 Z183 84)⟩,⟨(R Z1145 u88 88),(R Z5091 u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),(R Z5757 u56 56),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2816 103),(R Z6606 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4350 u48 48),Z7368,(R u1 Z408 1)⟩,⟨Z1357,Z5235,Z1357,Z1357⟩,⟨Z2219,Z6050,Z2219,Z2219⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6768,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4572 u48 48),(R (R Z7589 u98 98) u104 104),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),Z6218,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3464,Z6895,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7084,(R u65 Z34 65)⟩,⟨Z979,(R (R Z4834 u56 56) u72 72),(R Z7774 u104 104),Z979⟩,⟨Z1835,(R Z5653 u32 32),Z1835,Z1835⟩,⟨Z2628,(R Z6494 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z262,Z4134,(R Z7254 u98 98),Z262⟩,⟨Z1190,Z5118,Z1190,Z1190⟩,⟨Z2083,(R Z5838 u48 48),Z2083,Z2083⟩,⟨(R u113 Z2921 113),Z6656,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,(R Z4414 u62 62),(R Z7493 u104 104),Z492⟩,⟨Z1389,(R Z5258 u32 32),Z1389,Z1389⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨(R Z3207 u128 128),Z6814,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4656 u48 48),(R (R Z7643 u88 88) u98 98),(R Z694 u16 16)⟩,⟨Z1552,Z5514,Z1552,Z1552⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6268,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3530,(R Z6922 u98 98),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7120 u104 104),(R u65 Z67 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4857 u32 32) u62 62) u72 72),(R Z7808 u104 104),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5689 u56 56),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u113 Z2726 113),Z6528,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z298,(R Z4172 u48 48),Z7307,Z298⟩,⟨(R u29 Z1255 29),(R (R Z5144 u32 32) u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5978,Z2157,Z2157⟩,⟨Z2990,Z6713,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z518 12),(R Z4494 u48 48),Z7513,(R u12 Z518 12)⟩,⟨Z1411,(R Z5293 u48 48),Z1411,Z1411⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6138 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3341,(R Z6839 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4714 u56 56) u62 62),(R (R Z7665 u88 88) u104 104),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),(R (R Z5540 u32 32) u62 62),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R Z6370 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3574,(R Z6963 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R Z7180 u104 104),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z4892 u62 62) u72 72),Z1107,Z1107⟩,⟨Z1943,(R (R Z5720 u32 32) u48 48),Z1943,Z1943⟩,⟨Z2775,(R Z6570 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z354,(R Z4234 u48 48),(R Z7341 u88 88),Z354⟩,⟨Z1329,(R Z5179 u56 56),Z1329,Z1329⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6738 u98 98),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4535 u32 32) u48 48),(R Z7541 u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5441 u62 62),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3422,(R Z6857 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4772 u72 72),(R Z7707 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z5587 u32 32),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R Z6418 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,Z6989,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,Z7025,(R u65 Z21 65)⟩,⟨Z953,(R Z4816 u72 72),(R Z7749 u98 98),Z953⟩,⟨Z1823,(R Z5620 u48 48),Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,(R Z4026 u72 72),Z7239,Z218⟩,⟨Z1149,Z5096,Z1149,Z1149⟩,⟨(R u103 Z2023 103),(R Z5772 u62 62),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2823 103),(R Z6614 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4363 u62 62),(R Z7374 u104 104),(R u65 Z446 65)⟩,⟨Z1368,Z5241,Z1368,Z1368⟩,⟨Z2223,Z6060,Z2223,Z2223⟩,⟨(R u60 Z3068 60),Z6772,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4595,(R Z7606 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5474,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z6238,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3489,Z6904,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7088,(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R Z4840 u72 72),Z7784,(R u84 Z1017 84)⟩,⟨Z1840,(R (R Z5658 u32 32) u48 48),Z1840,Z1840⟩,⟨(R u84 Z2664 84),(R Z6502 u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z270,(R Z4147 u32 32),Z7259,Z270⟩,⟨(R Z1195 u88 88),(R Z5127 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5848 u56 56) u62 62),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2934 113),Z6664,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,Z4442,Z7499,Z504⟩,⟨Z1393,(R (R Z5263 u32 32) u48 48),Z1393,Z1393⟩,⟨(R u60 Z2250 60),Z6106,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6820 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4675 u48 48),(R (R Z7647 u88 88) u98 98),(R u80 Z710 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5521 u32 32),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u80 Z2474 80),Z6276,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3540,Z6926,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R Z7137 u104 104),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z4864 u56 56) u72 72),Z7820,Z1042⟩,⟨(R u109 Z1906 109),(R Z5696 u62 62),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z6540 u98 98) u104 104),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z321,(R Z4184 u62 62),(R Z7312 u104 104),Z321⟩,⟨(R u93 Z1286 93),(R Z5152 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2162,Z5986,Z2162,Z2162⟩,⟨(R Z2995 u124 124),Z6718,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z524,(R Z4506 u62 62),Z7517,Z524⟩,⟨(R u60 Z1417 60),(R Z5299 u56 56),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2299 45),Z6146,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R Z6843 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z776,(R Z4753 u72 72),(R Z7680 u88 88),Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5549 u62 62),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,(R Z6973 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3983 u72 72),(R Z7203 u88 88),(R u65 Z127 65)⟩,⟨Z1116,Z5058,Z1116,Z1116⟩,⟨Z1948,(R (R Z5733 u32 32) u48 48),Z1948,Z1948⟩,⟨Z2779,Z6578,Z2779,Z2779⟩⟩,⟨⟨Z360,(R Z4246 u62 62),Z7346,Z360⟩,⟨Z1336,(R (R Z5188 u56 56) u62 62),Z1336,Z1336⟩,⟨Z2203,Z6016,Z2203,Z2203⟩,⟨(R Z3051 u127 127),Z6743,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4540 u32 32) u56 56),Z7546,(R u12 Z567 12)⟩,⟨(R u93 Z1486 93),Z5448,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),Z6190,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z6861 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4777 u72 72),Z7716,(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1787 u39 39),(R Z5593 u48 48),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2532 49),Z6426,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3652,(R Z6994 u98 98),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7043 u98 98),(R u65 Z25 65)⟩,⟨(R Z959 u20 20),(R (R Z4821 u48 48) u72 72),(R Z7756 u98 98),(R Z959 u20 20)⟩,⟨Z1827,(R Z5634 u56 56),Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z6470 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4032 u48 48) u72 72),Z7243,(R u65 Z232 65)⟩,⟨Z1156,Z5102,Z1156,Z1156⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5784 u56 56) u62 62),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2867,(R Z6622 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4378 u32 32),Z7386,Z459⟩,⟨Z1377,(R Z5247 u32 32),Z1377,Z1377⟩,⟨Z2231,Z6068,Z2231,Z2231⟩,⟨(R u60 Z3072 60),Z6793,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4604 u48 48),(R (R Z7633 u88 88) u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5479 u62 62),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z6248 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3496,Z6908,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,Z7093,(R u1 Z42 1)⟩,⟨(R u84 Z1024 84),(R (R Z4845 u56 56) u72 72),(R Z7797 u104 104),(R u84 Z1024 84)⟩,⟨Z1853,(R Z5667 u48 48),Z1853,Z1853⟩,⟨(R Z2675 u124 124),Z6510,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z290,Z4155,(R Z7267 u104 104),Z290⟩,⟨(R Z1199 u88 88),(R Z5133 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z5953,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),Z6680,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4462 u62 62),(R (R Z7504 u88 88) u104 104),(R Z508 u76 76)⟩,⟨Z1400,Z5270,Z1400,Z1400⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6120,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3320,(R Z6829 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z722,(R (R Z4693 u48 48) u56 56),(R Z7654 u88 88),Z722⟩,⟨(R u93 Z1580 93),(R Z5527 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2495 49),Z6288,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3550,Z6948,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R Z7147 u104 104),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),(R (R Z4871 u48 48) u72 72),Z7835,(R u93 Z1070 93)⟩,⟨Z1927,(R Z5708 u32 32),Z1927,Z1927⟩,⟨Z2764,(R Z6548 u98 98),Z2764,Z2764⟩⟩,⟨⟨Z340,Z4206,(R Z7320 u88 88),Z340⟩,⟨(R u93 Z1299 93),Z5159,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2175,Z5994,Z2175,Z2175⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6722,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z551,(R Z4516 u32 32),(R Z7525 u98 98),Z551⟩,⟨(R u84 Z1441 84),(R (R Z5308 u56 56) u62 62),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2306 45),Z6156,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,(R Z6848 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z819 80),(R Z4758 u72 72),(R Z7691 u98 98),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5567 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6394,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z6978 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R Z3994 u72 72),Z7209,Z139⟩,⟨Z1121,Z5064,Z1121,Z1121⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5739 u32 32) u56 56),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2783,Z6586,Z2783,Z2783⟩⟩,⟨⟨Z369,Z4318,(R Z7353 u98 98),Z369⟩,⟨Z1345,Z5213,Z1345,Z1345⟩,⟨Z2209,Z6024,Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R Z6754 u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4553,Z7555,(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),(R Z5454 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6198,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,Z6869,Z3452,Z3452⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4782 u62 62) u72 72),(R Z7735 u98 98),(R Z906 u20 20)⟩,⟨(R u103 Z1796 103),(R Z5599 u32 32),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),Z6434,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3660,Z7003,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7056 u88 88),(R u65 Z29 65)⟩,⟨(R u84 Z968 84),(R Z4828 u72 72),(R Z7770 u104 104),(R u84 Z968 84)⟩,⟨Z1831,(R Z5641 u62 62),Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R Z6482 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,(R (R Z4042 u62 62) u72 72),(R Z7250 u98 98),Z247⟩,⟨Z1167,(R Z5111 u56 56),Z1167,Z1167⟩,⟨(R (R (R Z2051 u39 39) u48 48) u56 56),(R Z5805 u62 62),(R (R (R Z2051 u39 39) u48 48) u56 56),(R (R (R Z2051 u39 39) u48 48) u56 56)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6634,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4403 u48 48),(R Z7489 u88 88),(R u12 Z475 12)⟩,⟨Z1383,Z5252,Z1383,Z1383⟩,⟨Z2238,Z6077,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6808 u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z671,(R Z4616 u62 62),(R Z7638 u88 88),Z671⟩,⟨(R u93 Z1533 93),(R (R Z5499 u48 48) u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6258,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,Z6912,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R (R Z7110 u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R u84 Z1031 84),(R (R Z4852 u32 32) u72 72),(R Z7801 u104 104),(R u84 Z1031 84)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5675 u48 48),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2713 113),Z6518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4167,Z7280,(R Z294 u72 72)⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5139 u32 32),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2138,Z5962,Z2138,Z2138⟩,⟨Z2978,Z6692,Z2978,Z2978⟩⟩,⟨⟨Z512,Z4474,(R Z7508 u88 88),Z512⟩,⟨Z1407,Z5279,Z1407,Z1407⟩,⟨Z2273,(R Z6130 u98 98),Z2273,Z2273⟩,⟨Z3333,Z6833,Z3333,Z3333⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4701 u48 48) u62 62),(R (R Z7661 u88 88) u104 104),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R Z5535 u32 32),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),Z6358,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3568,Z6952,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,Z7175,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R (R Z4885 u56 56) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,(R (R Z5713 u32 32) u56 56),Z1937,Z1937⟩,⟨Z2771,(R Z6558 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u103 Z344 103),Z4219,(R Z7332 u88 88),(R u103 Z344 103)⟩,⟨Z1321,(R Z5173 u48 48),Z1321,Z1321⟩,⟨Z2185,(R Z6000 u104 104),Z2185,Z2185⟩,⟨(R u63 Z3018 63),Z6731,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z557,(R Z4527 u32 32),Z7534,Z557⟩,⟨(R u29 Z1468 29),Z5434,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6164,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z6852,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4763 u48 48) u72 72),Z7698,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1734,(R Z5575 u62 62),Z1734,Z1734⟩,⟨(R u49 Z2524 49),(R Z6410 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,Z6983,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4002 u72 72),Z7225,(R u12 Z152 12)⟩,⟨Z1140,(R Z5069 u56 56),Z1140,Z1140⟩,⟨(R Z1975 u98 98),(R (R (R Z5748 u32 32) u56 56) u62 62),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2787,Z6594,Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),Z4331,(R Z7357 u98 98),(R Z377 u16 16)⟩,⟨Z1353,(R Z5224 u32 32),Z1353,Z1353⟩,⟨Z2213,Z6034,Z2213,Z2213⟩,⟨(R u60 Z3060 60),Z6758,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4565,(R (R Z7570 u88 88) u104 104),(R u12 Z581 12)⟩,⟨(R u93 Z1494 93),(R (R Z5460 u32 32) u56 56),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,Z6887,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4802 u32 32) u72 72),(R Z7739 u98 98),(R u84 Z921 84)⟩,⟨(R u103 Z1808 103),(R (R Z5604 u32 32) u56 56),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3675,(R Z7009 u104 104),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37229 ok37229)
