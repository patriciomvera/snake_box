import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29680 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309923) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 139651667968076) (lf 92919941079177) (lf 92919941079177)) (node (lf 1827025) (lf 1130485979371716622) (lf 1827025) (lf 1827025)) (node (lf 17114718443) (lf 6789077440436839301140) (lf 17114718443) (lf 17114718443))) (node (node (lf 900812293645844612) (lf 16912769148) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 1080950779504394270) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1827037) (lf 1071941933532561430) (lf 1827037) (lf 1827037)) (node (lf 17114783975) (lf 8560226089090658467876) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966516703364) (lf 95668451049518) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416639145) (lf 7527091331768779194412) (lf 12416639145) (lf 12416639145)) (node (lf 876647) (lf 118760410406980) (lf 876647) (lf 876647)) (lf 9445881521099197104318)) (node (node (lf 1368227) (lf 138549069316126) (lf 1368227) (lf 1368227)) (node (lf 1761481) (lf 17181925403) (lf 1761481) (lf 1761481)) (node (lf 15638257833) (lf 7674512142180183867400) (lf 15638257833) (lf 15638257833)) (lf 3309861))) (node (node (node (lf 729663413244969092) (lf 3285391) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154485291) (lf 7526983236581629083676) (lf 3154485291) (lf 3154485291)) (node (lf 15101206733) (lf 1071941932995690510) (lf 15101206733) (lf 15101206733)) (node (lf 7584194641) (lf 7674674278363839266836) (lf 7584194641) (lf 7584194641))) (node (node (lf 112711552835723) (lf 1008892084880957468) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 7527055300772736909352) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321741) (lf 1130533259848810532) (lf 6510321741) (lf 6510321741)) (node (lf 17249001689) (lf 9076861025044543668262) (lf 17249001689) (lf 17249001689))) (node (node (lf 819742003734659206) (lf 100061195821110) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466523) (lf 9297978763947629002798) (lf 1466523) (lf 1466523)) (node (lf 7852597349) (lf 118761215713360) (lf 7852597349) (lf 7852597349)) (lf 17249050849)) (node (node (lf 125906229502117) (lf 100067101294636) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490495625) (lf 882790748243132424) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 8560036922513145774088) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158341) (lf 936833944576983060) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 9076861015148939018260) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938911371) (lf 1080950779504255006) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508531) (lf 7896026211044618059816) (lf 65424767508531) (lf 65424767508531)) (node (lf 1826911) (lf 1130531060959739942) (lf 1826911) (lf 1826911)) (node (lf 1153056760913395896) (lf 1153051260133146692) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 253979) (lf 1135024762163740739) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 918833285667848244) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 129756868862060) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 100617059377319) (lf 131953073193006) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679563) (lf 1130538755527983112) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 8707908112678497615880) (lf 139104127639725) (lf 139104127639725)) (lf 3342667))) (node (node (node (lf 11208302727) (lf 11543273516) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 9371720695450234617886) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 140754333892628) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664576181) (lf 140751985098774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1134999473396285480) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 138003206307896) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 1153052362060709992) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399830) (lf 117658213859356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17181425848) (lf 1144024264971288648) (lf 17181425848) (lf 17181425848)) (node (lf 1958119) (lf 140754334580840) (lf 1958119) (lf 1958119)) (lf 3424537)) (node (node (lf 2751782921) (lf 123157516910646) (lf 2751782921) (lf 2751782921)) (node (lf 100344827939109294114947084) (lf 1130517865075179532) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 1153012773467504652) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3440987)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 128104447402121) (lf 16912449620) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663119) (lf 828747553117241358) (lf 1663119) (lf 1663119)) (node (lf 140203773452463) (lf 9002686729286012026900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5033271307) (lf 734173611149213724) (lf 5033271307) (lf 5033271307)) (node (lf 12282388627) (lf 9372026940224896368670) (lf 12282388627) (lf 12282388627)) (node (lf 1810587) (lf 140747554906134) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 140751985213476) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691241495) (lf 1144009973803499566) (lf 3691241495) (lf 3691241495)) (node (lf 1515689) (lf 7527172396562072010796) (lf 1515689) (lf 1515689)) (node (lf 1925349) (lf 1062957274601717828) (lf 1925349) (lf 1925349)) (lf 17249067261)) (node (node (lf 29140078370853) (lf 98967321215016) (lf 29140078370853) (lf 29140078370853)) (node (lf 1892567) (lf 1130481580922486792) (lf 1892567) (lf 1892567)) (node (lf 16175145161) (lf 972859992011096072) (lf 16175145161) (lf 16175145161)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3309941) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 6641584557038233780252) (lf 11745452171) (lf 11745452171)) (node (lf 16175079633) (lf 1130538755930636302) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 7674728321559367811092) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112711552966797) (lf 783715955963707422) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 9297942731852075089960) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369941) (lf 1130538757407031332) (lf 8389369941) (lf 8389369941)) (node (lf 16577667257) (lf 140751985377336) (lf 16577667257) (lf 16577667257))) (node (node (lf 963870386419851398) (lf 1135007169977540662) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056347) (lf 7896125293534955274286) (lf 2056347) (lf 2056347)) (node (lf 7315693637) (lf 1062963871671484496) (lf 7315693637) (lf 7315693637)) (lf 17248952545)) (node (node (lf 8412526040113757855906) (lf 117659287601196) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638143177) (lf 118756382826504) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930637) (lf 972878683709046792) (lf 68727060930637) (lf 68727060930637)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 918820091528314908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879316) (lf 1044920335634071572) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880275) (lf 6789149499130388987926) (lf 16577880275) (lf 16577880275))) (node (node (lf 10671480967) (lf 774711497837576227) (lf 10671480967) (lf 10671480967)) (node (lf 65424633258007) (lf 9371765736944066543656) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604055) (lf 1130534359494672422) (lf 8523604055) (lf 8523604055)) (node (lf 2056315) (lf 140751985573968) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 1144037459110920259) (lf 1269899) (lf 1269899)) (node (lf 1564847) (lf 9371864822732938641460) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 138005085618292) (lf 1892455) (lf 1892455)) (lf 3211529)) (node (node (lf 100617059360903) (lf 109963242962996) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663115) (lf 698139315498287116) (lf 1663115) (lf 1663115)) (node (lf 132507057823917) (lf 5460875833932270125068) (lf 132507057823917) (lf 132507057823917)) (lf 3293521))) (node (node (node (lf 1171591) (lf 13423108168) (lf 1171591) (lf 1171591)) (node (lf 1071952929991475342) (lf 7527082316872943042590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16577650839) (lf 828747553654112278) (lf 16577650839) (lf 16577650839)) (node (lf 139104664461493) (lf 7674593222366639472676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557007381) (lf 94568939421740) (lf 3557007381) (lf 3557007381)) (node (lf 9076626847213796245654) (lf 6641611587432091074604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1585320401457348688) (lf 1130533261190987832) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1153060609606975708)) (node (node (lf 12819095695) (lf 139648446742556) (lf 12819095695) (lf 12819095695)) (node (lf 1613893) (lf 1144026463994544204) (lf 1613893) (lf 1613893)) (node (lf 1892519) (lf 1130537662727225452) (lf 1892519) (lf 1892519)) (lf 3473693)) (node (node (lf 57727112241161) (lf 112163608428616) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 1130531059214909452) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324271) (lf 972885281047347212) (lf 69826438324271) (lf 69826438324271)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 138552827412566) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 936833944174329870) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 7674584206371291693076) (lf 1974385) (lf 1974385))) (node (node (lf 7453250302387237781643) (lf 783715955829489692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 7379472340983537303592) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 140204310323383) (lf 7231952430489609371686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 47832447049751) (lf 963869282075697204) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 8855355984270085161004) (lf 1007679) (lf 1007679)) (node (lf 1990887) (lf 1098986071620747332) (lf 1990887) (lf 1990887)) (lf 141304358904033)) (node (node (lf 88255274414894044026257412) (lf 11274977320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 1130485978969063432) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 7674584199774221926408) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457325))) (node (node (node (lf 4630618117) (lf 3277175) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 6420241642551826022428) (lf 3020251173) (lf 3020251173)) (node (lf 132506252353737) (lf 738675560972320788) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 8781532965983954173972) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 918828892453707914) (lf 819741998096760862) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 7527082322370501181480) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 1130504672680280102) (lf 8389369885) (lf 8389369885)) (node (lf 16443580601) (lf 972891881875308612) (lf 16443580601) (lf 16443580601))) (node (node (lf 3825393673) (lf 112155823800355) (lf 3825393673) (lf 3825393673)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1098992668690514000) (lf 6778560549) (lf 6778560549)) (lf 3219847)) (node (node (lf 1368103) (lf 139649520484396) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1130531058946473992) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 972885280778911752) (lf 68726792233005) (lf 68726792233005)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 4228243495) (lf 1134992876326518812) (lf 4228243495) (lf 4228243495)) (node (lf 1540295950055694418) (lf 1071941933398343700) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 68727329415253) (lf 972878684648570902) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 819747502097350696) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855337967672552390696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 1130538757541249062) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 1153052360450097232) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 92369446043676) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 9298077847537477845046) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 17181925592) (lf 7986864231) (lf 7986864231)) (lf 3195149)) (node (node (lf 8486322021408760414342) (lf 123157382692916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928551710789) (lf 738675560435449868) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 6789068428839538032652) (lf 139104127590605) (lf 139104127590605)) (lf 3539285))) (node (node (node (lf 1122313) (lf 13690830915) (lf 1122313) (lf 1122313)) (node (lf 3154485289) (lf 9371765731446508404766) (lf 3154485289) (lf 3154485289)) (node (lf 15101272265) (lf 936833944711200790) (lf 15101272265) (lf 15101272265)) (node (lf 69826975260727) (lf 7674674287159932289060) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46732801187861) (lf 1144008874291871788) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772813353) (lf 783720898799976492) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709890961617) (lf 1130537659237564472) (lf 123709890961617) (lf 123709890961617)) (lf 69826975227967)) (node (node (lf 1843357) (lf 98966650126366) (lf 1843357) (lf 1843357)) (node (lf 97926681115941660810297348) (lf 9298239989218691383372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040680) (lf 1099009161364930670) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408159)) (node (node (lf 31338833158153) (lf 131954818023496) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 1130534357749841932) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 7231790287708884205582) (lf 16175194347) (lf 16175194347)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 8560118005452542083208) (lf 139653010145376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192777) (lf 1044920335231418382) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 7231871355800711905300) (lf 7584211049) (lf 7584211049))) (node (node (lf 42334217805837) (lf 819740898585133084) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 9297933724652820332584) (lf 64325255864341) (lf 64325255864341)) (node (lf 1663131) (lf 138003206144036) (lf 1663131) (lf 1663131)) (node (lf 17249001717) (lf 1153022670817132582) (lf 17249001717) (lf 17249001717))) (node (node (lf 100615985488007) (lf 1144013272338382900) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 9298239971626505338924) (lf 1564843) (lf 1564843)) (node (lf 1990819) (lf 140750642249755) (lf 1990819) (lf 1990819)) (lf 17249050849)) (node (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1477237857751474244) (lf 1130494775062216712) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16040960235) (lf 6789149491433807593480) (lf 16040960235) (lf 16040960235)) (lf 3277107))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 7315234829) (lf 6715398554930970476572) (lf 7315234829) (lf 7315234829)) (node (lf 16309215443) (lf 828747553519894548) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011731837136) (lf 8707800032884510294036) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 25840603750411) (lf 86867056287774) (lf 25840603750411) (lf 25840603750411)) (node (lf 1098977826827436180) (lf 9297969753449839362088) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353229) (lf 1130517866820010022) (lf 16980353229) (lf 16980353229)) (node (lf 17248755897) (lf 1062968272469459012) (lf 17248755897) (lf 17248755897))) (node (node (lf 153935386165256) (lf 117653516222531) (lf 153935386165256) (lf 153935386165256)) (node (lf 1564735) (lf 900818887158333492) (lf 1564735) (lf 1564735)) (node (lf 15638241445) (lf 140751448268880) (lf 15638241445) (lf 15638241445)) (lf 3326211)) (node (node (lf 88859811120685952419553314) (lf 112161863598126) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119311039013001) (lf 1130534357481406472) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104396091627) (lf 1153035862943596552) (lf 139104396091627) (lf 139104396091627)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 10940039198) (lf 2617368583) (lf 2617368583)) (node (lf 25841409253391) (lf 7895963155152276619294) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564384979) (lf 1107970730417373204) (lf 14564384979) (lf 14564384979)) (node (lf 13724936101522781798452) (lf 8560172038198548529174) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013707411) (lf 1080956277062172707) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 7896125290236420390952) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 1130511270958104632) (lf 14967038111) (lf 14967038111)) (node (lf 68727329366077) (lf 140753327816812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990878240020267148) (lf 100066027552796) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 9372080996614564446262) (lf 17114325151) (lf 17114325151)) (node (lf 16577798375) (lf 1130534363923857512) (lf 16577798375) (lf 16577798375)) (lf 3244303)) (node (node (lf 31338833174565) (lf 109963377180726) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 8707529812508821061644) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490135))) (node (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (node (lf 1369155862459154472) (lf 8855337962174994251806) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1007709) (lf 1044920335768289302) (lf 1007709) (lf 1007709)) (node (lf 13798700558169410289718) (lf 9076626836764408348708) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85771907383428) (lf 900815587817930787) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 17248821457) (lf 140754334187576) (lf 17248821457) (lf 17248821457)) (lf 141304358953199)) (node (node (lf 319523) (lf 10603888670) (lf 319523) (lf 319523)) (node (lf 112163609419908) (lf 9372081028500401651824) (lf 112163609419908) (lf 112163609419908)) (node (lf 13282160193960214593576) (lf 140754334629998) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3178789)) (node (node (lf 7046897705) (lf 117661435084876) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132620) (lf 140747891376140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 1153012773601722382) (lf 132507192058031) (lf 132507192058031)) (lf 3162467))))) (node (node (node (node (node (lf 90117) (lf 3342691) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 14362001492) (lf 128104447402149) (lf 128104447402149)) (node (lf 1958097) (lf 738675560569667598) (lf 1958097) (lf 1958097)) (node (lf 140203773485231) (lf 7231799298206673846292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 109962438189190) (lf 16912449603) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282405043) (lf 1134993975838146590) (lf 12282405043) (lf 12282405043)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 17114783959) (lf 8781587017975575740452) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 1008901984982138926) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 819749695819005996) (lf 12416622761) (lf 12416622761)) (node (lf 843843) (lf 138003206406212) (lf 843843) (lf 843843)) (lf 9408965512754617893054)) (node (node (lf 1400995) (lf 139648580960286) (lf 1400995) (lf 1400995)) (node (lf 1892553) (lf 698134917183275016) (lf 1892553) (lf 1892553)) (node (lf 16175145189) (lf 972858892499451912) (lf 16175145189) (lf 16175145189)) (lf 3326245))) (node (node (node (lf 1089541) (lf 3342703) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 8855148809891132719132) (lf 11745468587) (lf 11745468587)) (node (lf 16174948557) (lf 1130534357884059662) (lf 16174948557) (lf 16174948557)) (node (lf 7584161873) (lf 972878684514353172) (lf 7584161873) (lf 7584161873))) (node (node (lf 95118293049477) (lf 1144003926019784732) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 7895990182247599030312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402717) (lf 1071946881670430756) (lf 8389402717) (lf 8389402717)) (node (lf 17249001657) (lf 1153052357631524902) (lf 17249001657) (lf 17249001657))) (node (node (lf 963857191810515078) (lf 963870386754863158) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056371) (lf 7527172397661583638574) (lf 2056371) (lf 2056371)) (node (lf 7047258181) (lf 138003206504528) (lf 7047258181) (lf 7047258181)) (lf 17248952545)) (node (node (lf 125905692565637) (lf 109962706092076) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564335817) (lf 1130511267736879112) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 1153012773199069192) (lf 1941613) (lf 1941613)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 95119165653132) (lf 819740899725983772) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135043605) (lf 1130517865612050452) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 6789140491931134230550) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671480971) (lf 1134996726899245086) (lf 10671480971) (lf 10671480971)) (node (lf 31339772698647) (lf 8264961092519480180776) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338135) (lf 1062940781927301158) (lf 6510338135) (lf 6510338135)) (node (lf 1108019664322756792) (lf 1044953874765250640) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1286299) (lf 1144031961552699459) (lf 1286299) (lf 1286299)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 16443547813) (lf 138004548747372) (lf 16443547813) (lf 16443547813)) (lf 3547567)) (node (node (lf 127005338443943) (lf 138550143057966) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772262603) (lf 140747891343368) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1153049057083326472) (lf 130307900154029) (lf 130307900154029)) (lf 3457357))) (node (node (node (lf 1122439) (lf 11678277678) (lf 1122439) (lf 1122439)) (node (lf 131403384938639) (lf 6715398556030482104350) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650899) (lf 738675561106538518) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 8707908120375079010326) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 9298122875837170237480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 1044936279022436408) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224719085) (lf 9076870070726705397868) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399822) (lf 123155772080156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9372081006510169096264) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1071986464089030764) (lf 16040911015) (lf 16040911015)) (lf 3375389)) (node (node (lf 7046766631) (lf 131953610063926) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 118757658820620) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007367613317292) (lf 972878683977482252) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3473755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260777) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168319113) (lf 17046683732) (lf 101716168319113) (lf 101716168319113)) (node (lf 1826959) (lf 1130504671069667342) (lf 1826959) (lf 1826959)) (node (lf 16040911023) (lf 1153003977911222292) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033287691) (lf 711654507528044572) (lf 5033287691) (lf 5033287691)) (node (lf 16308953267) (lf 9372080983420424912926) (lf 16308953267) (lf 16308953267)) (node (lf 1827019) (lf 140754333909014) (lf 1827019) (lf 1827019)) (node (lf 16577650871) (lf 8781695104366632828964) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838725143) (lf 819754099167117364) (lf 5838725143) (lf 5838725143)) (node (lf 516157) (lf 8855337969871575646252) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (lf 17249067249)) (node (node (lf 88253503491431971867082756) (lf 100066832859176) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1761415) (lf 698139315229851656) (lf 1761415) (lf 1761415)) (node (lf 16175145129) (lf 8559964864919107715080) (lf 16175145129) (lf 16175145129)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3162487) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 7379454319987958022172) (lf 15772016811) (lf 15772016811)) (node (lf 123709085556937) (lf 140754333843470) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 972885281584218132) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 774704907278172292) (lf 810737553727979550) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322573461) (lf 9371729708147047514152) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241820701) (lf 140748495478820) (lf 6241820701) (lf 6241820701)) (node (lf 17248985321) (lf 8707908139066776682552) (lf 17248985321) (lf 17248985321))) (node (node (lf 7896026205551422750854) (lf 1144014371850010678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1126004372394033306) (lf 8855355985369596788782) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 7315693605) (lf 1130533262801600592) (lf 7315693605) (lf 7315693605)) (lf 3162371)) (node (node (lf 8412490009117514285188) (lf 123156845821996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270217) (lf 118757658787848) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930605) (lf 8560117987306438590472) (lf 68727060930605) (lf 68727060930605)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 129753983254668) (lf 7896125283639350624284) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308434414017740820) (lf 1130531059751780372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16309182643) (lf 1153012774138593302) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 774711505823563816) (lf 11745222791) (lf 11745222791)) (node (lf 65425170161703) (lf 7527172394363048755240) (lf 65425170161703) (lf 65425170161703)) (node (lf 6376054815) (lf 1098969578946330662) (lf 6376054815) (lf 6376054815)) (node (lf 1024123) (lf 1153049061915164752) (lf 1024123) (lf 1024123))) (node (node (lf 1286173) (lf 1144052854756982908) (lf 1286173) (lf 1286173)) (node (lf 1564831) (lf 918834385179476022) (lf 1564831) (lf 1564831)) (node (lf 7449944167) (lf 138005219836022) (lf 7449944167) (lf 7449944167)) (lf 3227913)) (node (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 666609718919331852) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091597) (lf 5534689831825006821388) (lf 139104396091597) (lf 139104396091597)) (lf 3375445))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664260750) (lf 7527091324072197799966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061571222) (lf 1130504671606538262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 972868789983297572) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5704491029) (lf 1008900885470511148) (lf 5704491029) (lf 5704491029)) (node (lf 9076653869361651826838) (lf 6715398563727063498796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 1071957876786708536) (lf 193520556818512) (lf 193520556818512)) (lf 1153060609606910172)) (node (node (lf 8191210140077751713934) (lf 92369580261406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 46734412161093) (lf 8855401037858544992332) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1108015261108060268) (lf 1908841) (lf 1908841)) (lf 3490077)) (node (node (lf 3825541157) (lf 13422461000) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 1062934733606715404) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291503) (lf 1153035863212032012) (lf 69826438291503) (lf 69826438291503)) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1335429) (lf 1335429)) (node (lf 828755251310133384) (lf 139652339056726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395977) (lf 1130517865209397262) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 8560027921910960783380) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 64324987412517) (lf 7527046293573482151976) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 140204310192311) (lf 7674674288259443916838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 1008905283517022260) (lf 100615985488019) (lf 100615985488019)) (node (lf 417835) (lf 9298077842039919706156) (lf 417835) (lf 417835)) (node (lf 1892515) (lf 1130537660042870852) (lf 1892515) (lf 1892515)) (lf 17249067249)) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 972867688592605192) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 6641602571436743295004) (lf 59926403964965) (lf 59926403964965)) (node (lf 1080987069898653896) (lf 1130493676355878932) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9445818464107210014928) (lf 1153029266679037972) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7527046286980775231620) (lf 918823944785068062) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 828761849185206420) (lf 810740297540993064) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101305037) (lf 882796796832153638) (lf 15101305037) (lf 15101305037)) (node (lf 16443449529) (lf 8707800059272789360708) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825377289) (lf 112161125466188) (lf 3825377289) (lf 3825377289)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1130537660848177232) (lf 15906709733) (lf 15906709733)) (lf 3227907)) (node (node (lf 30239724216359) (lf 98967723868206) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 1062934733338279944) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824881924623630630988) (lf 8707745983091911983112) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 100066497421366) (lf 1543577607) (lf 1543577607)) (node (lf 3154436111) (lf 1144000075715477532) (lf 3154436111) (lf 3154436111)) (node (lf 1540282755446358038) (lf 1130534358286712852) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 68727329415221) (lf 8707691947592964833302) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1543675923) (lf 918826688060915747) (lf 1543675923) (lf 1543675923)) (node (lf 93696104703966975552176150) (lf 9298059825442386935848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 17114603743) (lf 140748629696550) (lf 17114603743) (lf 17114603743)) (node (lf 2056435) (lf 1062977069904658536) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 94568469331996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 1062977065811017832) (lf 7449927719) (lf 7449927719)) (lf 3244301)) (node (node (lf 8486322024707295297670) (lf 131953475846196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 1130493675819008012) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 7231790286609372577804) (lf 139104127590573) (lf 139104127590573)) (lf 3359063))) (node (node (node (lf 4899020807) (lf 1335380) (lf 4899020807) (lf 4899020807)) (node (lf 7583686701) (lf 7527172388865490616350) (lf 7583686701) (lf 7583686701)) (node (lf 123159866687688) (lf 1130517865746268182) (lf 123159866687688) (lf 123159866687688)) (node (lf 69826975162455) (lf 972878685588095012) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 7379508371979579588652) (lf 3825655861) (lf 3825655861)) (node (lf 15101305049) (lf 1107986673805738040) (lf 15101305049) (lf 15101305049)) (lf 14093884496544902398014)) (node (node (lf 15033680028) (lf 100066161770526) (lf 15033680028) (lf 15033680028)) (node (lf 97926681115943859833552900) (lf 1135039055815114836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 1130537662861443182) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440927)) (node (node (lf 57728185999397) (lf 138551887888456) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898132676) (lf 1098963530625744908) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192090799) (lf 7674512145478718750734) (lf 132507192090799) (lf 132507192090799)) (lf 3490145)))) (node (node (node (node (lf 1204363) (lf 3162479) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468488) (lf 138554572243056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271052884082760) (lf 1130531059349127182) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584211025) (lf 7674593213570546450452) (lf 7584211025) (lf 7584211025))) (node (node (lf 9887797121270128132100) (lf 89620667334684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538661720085) (lf 6641611585233067819048) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956932425629850) (lf 1044925283906158628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896665) (lf 1153035864956862502) (lf 16577896665) (lf 16577896665))) (node (node (lf 118208171532423) (lf 1144013269854871604) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 9372080991117006307372) (lf 1564827) (lf 1564827)) (node (lf 1089999768121016482) (lf 140750642962500) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 2105597)) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399365) (lf 828747552714588168) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 7231871349203642138632) (lf 15906726091) (lf 15906726091)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 1130504671472320532) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804368) (lf 1153035863748902932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9961448981879698046982) (lf 963857187447791646) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1098979476296204436) (lf 9371756729744811786280) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832738461) (lf 118758397141030) (lf 14832738461) (lf 14832738461)) (node (lf 15638143161) (lf 140751985475652) (lf 15638143161) (lf 15638143161))) (node (node (lf 153935386148872) (lf 139648916504660) (lf 153935386148872) (lf 153935386148872)) (node (lf 4228309039) (lf 8855337974269622157364) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 140754334384208) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 11677630510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906121) (lf 1098963530357309448) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 1044953869933412360) (lf 132507057873101) (lf 132507057873101)) (lf 3342661))) (node (node (node (lf 2617434119) (lf 10603749406) (lf 2617434119) (lf 2617434119)) (node (lf 61026049777679) (lf 6715389548831227346974) (lf 61026049777679) (lf 61026049777679)) (node (lf 14967054551) (lf 1130538756333289492) (lf 14967054551) (lf 14967054551)) (node (lf 13724904574675183108148) (lf 8560226081394077073430) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161191059) (lf 1080956280485314600) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8855355982071061905448) (lf 135802102669479) (lf 135802102669479)) (node (lf 2089183) (lf 936849887965347896) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 140753462034542) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 918844280784126024) (lf 1564857) (lf 1564857)) (node (lf 1908967) (lf 1130537662458789992) (lf 1908967) (lf 1908967)) (lf 3326223)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 882790748511567884) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368016167084) (lf 1153002877862707212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539287))) (node (node (node (lf 92368171745412) (lf 15033172035) (lf 92368171745412) (lf 92368171745412)) (node (lf 167133283991592) (lf 9298059819944828796958) (lf 167133283991592) (lf 167133283991592)) (node (lf 778323) (lf 1130531059885998102) (lf 778323) (lf 778323)) (node (lf 17114783987) (lf 1153022670682914852) (lf 17114783987) (lf 17114783987))) (node (node (lf 98966516703378) (lf 900815593925050414) (lf 98966516703378) (lf 98966516703378)) (node (lf 12416639157) (lf 8855247897879028072492) (lf 12416639157) (lf 12416639157)) (node (lf 9445746397716005191888) (lf 936856485035114564) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 9445881521099734106334)) (node (node (lf 352291) (lf 117658348077086) (lf 352291) (lf 352291)) (node (lf 1026932878649892996) (lf 85221547401228) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16175145191) (lf 1130538762775740532) (lf 16175145191) (lf 16175145191)) (lf 3195173)) (node (node (lf 7046766601) (lf 123158993305676) (lf 7046766601) (lf 7046766601)) (node (lf 8707854107422429315212) (lf 140754333827084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 9076861011850404134926) (lf 17114734831) (lf 17114734831)) (lf 3195235))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 101716168335497) (lf 15033172052) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712271) (lf 747682759824424974) (lf 1712271) (lf 1712271)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791))) (node (node (lf 109962438189188) (lf 17046986878) (lf 109962438189188) (lf 109962438189188)) (node (lf 12148170899) (lf 1144001175227105310) (lf 12148170899) (lf 12148170899)) (node (lf 1810635) (lf 1130537656955863062) (lf 1810635) (lf 1810635)) (node (lf 17114783927) (lf 9076734923155465437220) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080563219) (lf 1135002774548742190) (lf 2080563219) (lf 2080563219)) (node (lf 1515701) (lf 9297978762848117375020) (lf 1515701) (lf 1515701)) (node (lf 106994141370981130044981282) (lf 1044942876092203076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249067261)) (node (node (lf 1466531) (lf 94569274638376) (lf 1466531) (lf 1466531)) (node (lf 1646727) (lf 1130480481410842632) (lf 1646727) (lf 1646727)) (node (lf 132506789388457) (lf 7231799291609604079624) (lf 132506789388457) (lf 132506789388457)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 9371657643955939688476) (lf 11611234443) (lf 11611234443)) (node (lf 15101206729) (lf 1098963530759962638) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 8707691946493453205524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 112710479093893) (lf 1144000075715338268) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025331) (lf 8264925063722461151272) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321693) (lf 1130537657895387172) (lf 6510321693) (lf 6510321693)) (node (lf 16577798361) (lf 1153029269094957112) (lf 16577798361) (lf 16577798361))) (node (node (lf 963870386419851410) (lf 1008906383028650038) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1400987) (lf 8855337970971087274030) (lf 1400987) (lf 1400987)) (node (lf 7047258149) (lf 1044949473161969744) (lf 7047258149) (lf 7047258149)) (lf 2105585)) (node (node (lf 125906229436549) (lf 112161729380396) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638077641) (lf 936833943771676680) (lf 15638077641) (lf 15638077641)) (node (lf 68726792478797) (lf 7231952413996934955016) (lf 68726792478797) (lf 68726792478797)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 129753983303844) (lf 9371765730346996776988) (lf 129753983303844) (lf 129753983303844)) (node (lf 12544308438262509879364) (lf 118757658886164) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662547) (lf 7674584207470803320854) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 1144003926154002462) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 8855256902879259574312) (lf 65424767508519) (lf 65424767508519)) (node (lf 8523620447) (lf 1130533259983028262) (lf 8523620447) (lf 8523620447)) (node (lf 1153056760108089528) (lf 1062968273274765392) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1302683) (lf 1135030259721961539) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 8855355988668131672116) (lf 8523341855) (lf 8523341855)) (node (lf 15369543845) (lf 130856380489838) (lf 15369543845) (lf 15369543845)) (lf 3383707)) (node (node (lf 100616656707719) (lf 139649654702126) (lf 100616656707719) (lf 100616656707719)) (node (lf 13758980235) (lf 140754333794312) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091621) (lf 9076861008551869251592) (lf 139104396091621) (lf 139104396091621)) (lf 3490125))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 10134610055) (lf 10134610055)) (node (lf 855780147877691534) (lf 7379481342685233922078) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430134423) (lf 747682760361295894) (lf 14430134423) (lf 14430134423)) (node (lf 16980549813) (lf 9076861016248450646038) (lf 16980549813) (lf 16980549813))) (node (node (lf 1946329107) (lf 810742495423397932) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 9298167911833444024360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457348688) (lf 1130531062167699512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131228) (lf 9076897092324469669996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10671546511) (lf 131951865233436) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 963882476215369804) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 1130534364192292972) (lf 2023655) (lf 2023655)) (lf 3391773)) (node (node (lf 31338833174537) (lf 138550679928886) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 138003205947404) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 8707691942095406694412) (lf 1957999) (lf 1957999)) (lf 3490139)))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 128105521160357) (lf 123159664394326) (lf 128105521160357) (lf 128105521160357)) (node (lf 1958031) (lf 882790748645785614) (lf 1958031) (lf 1958031)) (node (lf 17114718383) (lf 6789140490831622602772) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 756694358065217564) (lf 9597722763) (lf 9597722763)) (node (lf 16308920467) (lf 6420241649148895789096) (lf 16308920467) (lf 16308920467)) (node (lf 2056415) (lf 747687708499165220) (lf 2056415) (lf 2056415)) (node (lf 140204310421687) (lf 1153049058962374692) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5838921751) (lf 918833290969448500) (lf 5838921751) (lf 5838921751)) (node (lf 1007677) (lf 918828887621337132) (lf 1007677) (lf 1007677)) (node (lf 1876131) (lf 1071964473856475204) (lf 1876131) (lf 1876131)) (lf 17249067233)) (node (node (lf 88255274378863047984037892) (lf 109962437656616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200129670) (lf 1130484879457419272) (lf 126458200129670) (lf 126458200129670)) (node (lf 132506789159081) (lf 6125057697579801018376) (lf 132506789159081) (lf 132506789159081)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3211639) (lf 1409392645) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 756690504942682140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579145) (lf 698140415546802196) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 8560172037099036901396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 918820095354028164) (lf 810734798842003486) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973625493) (lf 6715425583125804515368) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369933) (lf 140754334023716) (lf 8389369933) (lf 8389369933)) (node (lf 17248985305) (lf 1153049060304551992) (lf 17248985305) (lf 17248985305))) (node (node (lf 1543675913) (lf 1144014369366499382) (lf 1543675913) (lf 1543675913)) (node (lf 4094074925) (lf 9371864819434403758126) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1071971070926241872) (lf 7852564549) (lf 7852564549)) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 131952938975276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012041) (lf 138003205914632) (lf 15638012041) (lf 15638012041)) (node (lf 62129722466349) (lf 8707691939896383438856) (lf 62129722466349) (lf 62129722466349)) (lf 3522875))) (node (node (node (lf 7231862348606289805445) (lf 3441023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 9298077833243826683932) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 1062934734143586324) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9224480056519836713138) (lf 7231952421693516349462) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745353871) (lf 783718705078321192) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 900812290088566824) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 1130537658029604902) (lf 8523603999) (lf 8523603999)) (node (lf 1040507) (lf 9076861048134287851600) (lf 1040507) (lf 1040507))) (node (node (lf 10478020865789331144716) (lf 1144052852273938499) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2089151) (lf 7896125297933001785398) (lf 2089151) (lf 2089151)) (node (lf 7986815079) (lf 17181638811) (lf 7986815079) (lf 7986815079)) (lf 3293449)) (node (node (lf 8486322024707362447522) (lf 12080283700) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 698140415009931276) (lf 1679437) (lf 1679437)) (node (lf 139104396091565) (lf 6051198665889813790732) (lf 139104396091565) (lf 139104396091565)) (lf 3391829))) (node (node (node (lf 1237127) (lf 13690830883) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 8855256897381701435422) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101272279) (lf 882790749182656534) (lf 15101272279) (lf 15101272279)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 5704687637) (lf 1080958479508570156) (lf 5704687637) (lf 5704687637)) (node (lf 9076653868811560468630) (lf 7379481350381815316524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556802128) (lf 1130534360702631992) (lf 193520556802128) (lf 193520556802128)) (lf 1139548161054703836)) (node (node (lf 1302685) (lf 94568603549726) (lf 1302685) (lf 1302685)) (node (lf 97926681115943860034904130) (lf 9298122895628379537484) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 62129453998121) (lf 1130538762238869612) (lf 62129453998121) (lf 62129453998121)) (lf 3522845)) (node (node (lf 2751766537) (lf 117661166649416) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 1130533258238197772) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143666995246) (lf 140751985016844) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 131956428636256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843418185) (lf 118757658837006) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211053) (lf 1153011674492731412) (lf 7584211053) (lf 7584211053))) (node (node (lf 42333143932939) (lf 810733699330375708) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638464533) (lf 774711500521963560) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 135805189939383) (lf 972878685722312742) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 1135006073083625524) (lf 118208171532435) (lf 118208171532435)) (node (lf 94905178124558540946620442) (lf 1144008871808499756) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990891) (lf 1107993270875504708) (lf 1990891) (lf 1990891)) (lf 17249067233)) (node (node (lf 95119098552453) (lf 123156577386536) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 1130493675550572552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 8560027915313891016712) (lf 7449976939) (lf 7449976939)) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 3020201997) (lf 7527046286976412385308) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 747682760227078164) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 972891878654083092) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 918828892453707908) (lf 918821190502998046) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098979476296319140) (lf 8264952085320225423400) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16980386013) (lf 1130511269750145062) (lf 16980386013) (lf 16980386013)) (node (lf 17248887001) (lf 1153035866970128452) (lf 17248887001) (lf 17248887001))) (node (node (lf 1261038683465875464) (lf 1080976068271767587) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 8389107757) (lf 7379517383576880857140) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1107999867945271376) (lf 16443580645) (lf 16443580645)) (lf 3293443)) (node (node (lf 30239724199943) (lf 100067235512366) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107668906181) (lf 1130533257969762312) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016824881924623630630956) (lf 1153029265873731592) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (node (lf 7449468967) (lf 9372080982320913285148) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 1098963531162615828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329300533) (lf 1153022669743390742) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3422724115) (lf 92369916166184) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9371846801737359360040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 140754334040102) (lf 1827031) (lf 1827031)) (node (lf 2056427) (lf 140753059381352) (lf 2056427) (lf 2056427))) (node (node (lf 85837127663780156267462668) (lf 95667980976156) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 1080963973643927606) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 1130533264412213352) (lf 7986798631) (lf 7986798631)) (lf 3162383)) (node (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 747682759690207244) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 7674512144379207122956) (lf 130307497500845) (lf 130307497500845)) (lf 3408215))) (node (node (node (lf 4899282953) (lf 688195) (lf 4899282953) (lf 4899282953)) (node (lf 7583686697) (lf 900806792530427934) (lf 7583686697) (lf 7583686697)) (node (lf 778333) (lf 118757658902550) (lf 778333) (lf 778333)) (node (lf 69826975031351) (lf 8560118002699601379364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655849) (lf 7527082324569524437036) (lf 3825655849) (lf 3825655849)) (node (lf 15101272273) (lf 1130538758749208632) (lf 15101272273) (lf 15101272273)) (lf 14093884496544365527102)) (node (node (lf 1335331) (lf 109961766567966) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 1144046255204073556) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282128667113555558440) (lf 1108016360619688046) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490079)) (node (node (lf 57727112224777) (lf 139651399532616) (lf 57727112224777) (lf 57727112224777)) (node (lf 8117504253868195217548) (lf 1130537656284774412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140203907735783) (lf 8559955861018387841038) (lf 140203907735783) (lf 140203907735783)) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3211631) (lf 1335435) (lf 1335435)) (node (lf 1044936279962452104) (lf 139654083887216) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1513271053890756680) (lf 1062934733740933134) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 1153012774004375572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293049483) (lf 85767544659996) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 6715398561528040243240) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 1130531060825522212) (lf 1810525) (lf 1810525)) (node (lf 16577896633) (lf 140751985229862) (lf 16577896633) (lf 16577896633))) (node (node (lf 118209782210711) (lf 918834390481076278) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 7379517380278345973806) (lf 2056383) (lf 2056383)) (node (lf 1876069) (lf 140750642700356) (lf 1876069) (lf 1876069)) (lf 141304224686305)) (node (node (lf 125905424130181) (lf 95669054717996) (lf 125905424130181) (lf 125905424130181)) (node (lf 14564270277) (lf 1130504670667014152) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 7674593206973476683784) (lf 15906726059) (lf 15906726059)) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238057828838834188) (lf 7527082315773431414812) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16309182611) (lf 882790749048438804) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011597586640) (lf 140751985082388) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1215988393071165446) (lf 1008895937332641822) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1499191) (lf 7379517376979811090472) (lf 1499191) (lf 1499191)) (node (lf 16980353181) (lf 138003206160422) (lf 16980353181) (lf 16980353181)) (node (lf 1153056760913527000) (lf 1153049061109858372) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1269787) (lf 139646433132611) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 9298059832039456702516) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 127557845606504) (lf 15906676933) (lf 15906676933)) (lf 3416479)) (node (node (lf 88859811120682653817520134) (lf 117659421818926) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 1130537656016338952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057873069) (lf 1062968268442927112) (lf 132507057873069) (lf 132507057873069)) (lf 3457353))) (node (node (node (lf 9597689991) (lf 11275624488) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 7527046288075924013086) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577667287) (lf 140747420688404) (lf 16577667287) (lf 16577667287)) (node (lf 16980549875) (lf 8707800033984021921814) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 1134999476013858856) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9298077839840896450600) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826975) (lf 1130517868027969592) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675216444) (lf 9076861061328427384936) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551816850382935736334) (lf 112160655638556) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2105535) (lf 8855355999663247949896) (lf 2105535) (lf 2105535)) (node (lf 15638257831) (lf 1130538761970434152) (lf 15638257831) (lf 15638257831)) (lf 3375385)) (node (node (lf 57727112241189) (lf 12214501430) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1130511268005314572) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 6789140486433576091660) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3359067))) (node (node (node (lf 109960357789828) (lf 16107462768) (lf 109960357789828) (lf 109960357789828)) (node (lf 167133283975208) (lf 7896125284738862252062) (lf 167133283975208) (lf 167133283975208)) (node (lf 778315) (lf 1062934734277804054) (lf 778315) (lf 778315)) (node (lf 16577880279) (lf 7674728330355460833316) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 900815587818102830) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639145) (lf 9297969755648862617644) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 1130517868833275972) (lf 843877) (lf 843877)) (lf 9445881521099734106302)) (node (node (lf 417827) (lf 123155906297886) (lf 417827) (lf 417827)) (node (lf 125357748953220) (lf 138002668584987) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789404873) (lf 140754334679156) (lf 132506789404873) (lf 132506789404873)) (lf 3227941)) (node (node (lf 57728185999369) (lf 131955086458956) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898083468) (lf 698139315632504846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 1153052356020912142) (lf 140203907735727) (lf 140203907735727)) (lf 3228003))))) (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 128105521160359) (lf 16107044948) (lf 128105521160359) (lf 128105521160359)) (node (lf 1958091) (lf 1130494775464869902) (lf 1958091) (lf 1958091)) (node (lf 17114718439) (lf 972859992816402452) (lf 17114718439) (lf 17114718439))) (node (node (lf 1006739467) (lf 17046683715) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 9298239963929923944478) (lf 16308936883) (lf 16308936883)) (node (lf 2056413) (lf 1130538756467507222) (lf 2056413) (lf 2056413)) (node (lf 16577781975) (lf 1153035864822644772) (lf 16577781975) (lf 16577781975))) (node (node (lf 2080563207) (lf 1135002771931029550) (lf 2080563207) (lf 2080563207)) (node (lf 12416622761) (lf 9371765739143089799212) (lf 12416622761) (lf 12416622761)) (node (lf 1892581) (lf 1130531062973005892) (lf 1892581) (lf 1892581)) (lf 141304359002353)) (node (node (lf 1351717) (lf 95668786282536) (lf 1351717) (lf 1351717)) (node (lf 15503909065) (lf 698136016694919176) (lf 15503909065) (lf 15503909065)) (node (lf 15638241449) (lf 7674521149379438624776) (lf 15638241449) (lf 15638241449)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 6346436651858344083484) (lf 15772000427) (lf 15772000427)) (node (lf 16174948553) (lf 1107970730014720014) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 1153022669609173012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552835717) (lf 774708756708950046) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 8855220874082240544808) (lf 99517816152213) (lf 99517816152213)) (node (lf 6241820749) (lf 1107975678689460260) (lf 6241820749) (lf 6241820749)) (node (lf 16577798329) (lf 1153035866164822072) (lf 16577798329) (lf 16577798329))) (node (node (lf 963870385950048390) (lf 1135007172595253302) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056363) (lf 9371846805035894243374) (lf 2056363) (lf 2056363)) (node (lf 7852630117) (lf 1130531063778312272) (lf 7852630117) (lf 7852630117)) (lf 2105569)) (node (node (lf 6641602578041397330052) (lf 11543412780) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399305) (lf 1130517864806744072) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478765) (lf 7674674271766769500168) (lf 68726792478765) (lf 68726792478765)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 129753983303820) (lf 7527172387765978988572) (lf 129753983303820) (lf 129753983303820)) (node (lf 12544200348022960848916) (lf 138003206012948) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16443662515) (lf 1153011674626949142) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 1144001175226966046) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508503) (lf 9297978760649094119464) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338079) (lf 1071947981182058534) (lf 6510338079) (lf 6510338079)) (node (lf 1153055660596461752) (lf 1071975472529522768) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1269907) (lf 1144037461594194016) (lf 1269907) (lf 1269907)) (node (lf 1564855) (lf 9298077846437966217268) (lf 1564855) (lf 1564855)) (node (lf 9003074085041038983332) (lf 138004682965102) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178761)) (node (node (lf 127005875314855) (lf 100067638165556) (lf 127005875314855) (lf 127005875314855)) (node (lf 1925323) (lf 698136016963354636) (lf 1925323) (lf 1925323)) (node (lf 132507057823949) (lf 1153051256106614792) (lf 132507057823949) (lf 132507057823949)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 7379508364282998194206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577716439) (lf 1130494776001740822) (lf 16577716439) (lf 16577716439)) (node (lf 16443547829) (lf 6789149506826970382372) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004465171) (lf 819749701120606252) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 9372080988917983051816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818524) (lf 1062950677531951160) (lf 193520556818524) (lf 193520556818524)) (node (lf 1153060609606975724) (lf 1153056760375722092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966579351) (lf 138548935098396) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 1135019264605585484) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 1099008061853302892) (lf 16577781927) (lf 16577781927)) (lf 3440925)) (node (node (lf 57728185999399) (lf 139650191573046) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301381) (lf 1044920335097200652) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826572574767) (lf 1153022669072302092) (lf 69826572574767) (lf 69826572574767)) (lf 3539291)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065159822) (lf 1130511268139532302) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9372026984762366017710) (lf 7231862348601457147924) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11476787339) (lf 774708756574732316) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 6641602578033813061672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826971) (lf 1130494776941264932) (lf 1826971) (lf 1826971)) (node (lf 135805995245751) (lf 9076861023945032040484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30238650327059) (lf 98966985932852) (lf 30238650327059) (lf 30238650327059)) (node (lf 516147) (lf 7896125292435443646508) (lf 516147) (lf 516147)) (node (lf 1925351) (lf 1130534361507938372) (lf 1925351) (lf 1925351)) (lf 2105599)) (node (node (lf 88255274414891845003001860) (lf 112161460944936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 698140414741495816) (lf 1646665) (lf 1646665)) (node (lf 15638012073) (lf 6789140484234552836104) (lf 15638012073) (lf 15638012073)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 9371702679952213475356) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 1130485979774369812) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 8707745989688981749780) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 918828891447050372) (lf 819744752982736926) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241755165) (lf 828753601303609382) (lf 6241755165) (lf 6241755165)) (node (lf 16443580633) (lf 9076861034940148318264) (lf 16443580633) (lf 16443580633))) (node (node (lf 3825393685) (lf 1080973872671359048) (lf 3825393685) (lf 3825393685)) (node (lf 4094074909) (lf 1135002771931168814) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1130534362313244752) (lf 7852564517) (lf 7852564517)) (lf 3195139)) (node (node (lf 8412526040113556504708) (lf 138550008840236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013061) (lf 1044920334828765192) (lf 119311039013061) (lf 119311039013061)) (node (lf 68726792429613) (lf 1153022668803866632) (lf 68726792429613) (lf 68726792429613)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 3154468903) (lf 963856087936303132) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1130533258775068692) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 7674674279463350894614) (lf 2007157) (lf 2007157))) (node (node (lf 783713206178758790) (lf 810740302842593320) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93694038668630720082395158) (lf 8265042157312772997160) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15101321431) (lf 1107976778201088038) (lf 15101321431) (lf 15101321431)) (node (lf 2072827) (lf 1153051260938453072) (lf 2072827) (lf 2072827))) (node (node (lf 10478164980977407000588) (lf 86871887822876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 8855355989767643299894) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 17181638779) (lf 7047274535) (lf 7047274535)) (lf 3326217)) (node (node (lf 8486285992611741450374) (lf 117659824472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921925) (lf 1130485979237498892) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057627309) (lf 6124985642184786214924) (lf 132507057627309) (lf 132507057627309)) (lf 3424597))) (node (node (node (lf 1368199) (lf 13691543628) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 9297978755151535980574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384969) (lf 1130511268676403222) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260759) (lf 1153012775078117412) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004465157) (lf 1135001675037114412) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 15101321433) (lf 1098979474550980664) (lf 15101321433) (lf 15101321433)) (lf 69826975227999)) (node (node (lf 1843359) (lf 95668115193886) (lf 1843359) (lf 1843359)) (node (lf 97926681079912863791333380) (lf 9371909871923351961676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 140754334613612) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359007)) (node (node (lf 7046766629) (lf 123158724870216) (lf 7046766629) (lf 7046766629)) (node (lf 130306960629957) (lf 1071941932861472780) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203907735787) (lf 9076861010750892507148) (lf 140203907735787) (lf 140203907735787)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 1044928033423917192) (lf 138553498501216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192781) (lf 138003205963790) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 6789149498030877360148) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957888517) (lf 819744752848519196) (lf 24740957888517) (lf 24740957888517)) (node (lf 64325255864357) (lf 8855211866882985787432) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056395) (lf 118758262923300) (lf 2056395) (lf 2056395)) (node (lf 9372058511608756486326) (lf 8560118003799113007142) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 1135006070465912884) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564851) (lf 8855401020266358947884) (lf 1564851) (lf 1564851)) (node (lf 1925283) (lf 1130538759554515012) (lf 1925283) (lf 1925283)) (lf 17249050865)) (node (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 747682759421771784) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 1153011673687425032) (lf 7449960523) (lf 7449960523)) (lf 3244337))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 7315234853) (lf 9371720694350722990108) (lf 7315234853) (lf 7315234853)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 8560226080294565445652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 89620801552414) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 8855247895680004816936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101304989) (lf 936839992360697894) (lf 15101304989) (lf 15101304989)) (node (lf 17248886969) (lf 1044953873959944260) (lf 17248886969) (lf 17248886969))) (node (node (lf 153935386165268) (lf 1144026466477916236) (lf 153935386165268) (lf 153935386165268)) (node (lf 8389107741) (lf 7527091336166825705524) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 1130538760359821392) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 109962840309806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 1071941932593037320) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 972891877848776712) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227973))) (node (node (node (lf 1543626759) (lf 10469531676) (lf 1543626759) (lf 1543626759)) (node (lf 7449468943) (lf 6715371534432717832222) (lf 7449468943) (lf 7449468943)) (node (lf 12618104422856248672278) (lf 1130537656821645332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 7674728322658879438870) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 1008898686447255592) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 918826688598081576) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587351) (lf 882806692436803640) (lf 17114587351) (lf 17114587351)) (node (lf 2072701) (lf 1108015265201700972) (lf 2072701) (lf 2072701))) (node (node (lf 10537312397) (lf 98966515908636) (lf 10537312397) (lf 10537312397)) (node (lf 17114325167) (lf 9298239977124063477814) (lf 17114325167) (lf 17114325167)) (node (lf 16040927463) (lf 1071984265065775208) (lf 16040927463) (lf 16040927463)) (lf 3211535)) (node (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 8559955859918876213260) (lf 139104127393965) (lf 139104127393965)) (lf 3424599))) (node (node (node (lf 9740205152082650513412) (lf 14362001475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583670313) (lf 7896107270340352737310) (lf 7583670313) (lf 7583670313)) (node (lf 761939) (lf 138003206029334) (lf 761939) (lf 761939)) (node (lf 13798732086116386390070) (lf 8707691955289546227748) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 810733704834072708) (lf 819750794189783086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639465) (lf 810742496564248620) (lf 3825639465) (lf 3825639465)) (node (lf 17248821465) (lf 140749837656120) (lf 17248821465) (lf 17248821465)) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 112160789856286) (lf 303139) (lf 303139)) (node (lf 125358017413317) (lf 1144052852273938516) (lf 125358017413317) (lf 125358017413317)) (node (lf 13282160193960348811304) (lf 1130538762373087342) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3522847)) (node (node (lf 3825541129) (lf 13690896460) (lf 3825541129) (lf 3825541129)) (node (lf 8707800064226900869260) (lf 1107970729880502284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 7674584203072756809742) (lf 16175194343) (lf 16175194343)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (node (lf 14027432137) (lf 1130533258372415502) (lf 14027432137) (lf 14027432137)) (node (lf 7584194665) (lf 7231952420594004721684) (lf 7584194665) (lf 7584194665))) (node (node (lf 112710479093899) (lf 963856087936163868) (lf 112710479093899) (lf 112710479093899)) (node (lf 93089501971846011145191444) (lf 7379481348182792060968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749)) (node (lf 17249001705) (lf 1153049059096592422) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782145159) (lf 100066497560630) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 7527091332868290822190) (lf 1466539) (lf 1466539)) (node (lf 7315726437) (lf 140754334285892) (lf 7315726437) (lf 7315726437)) (lf 17249050865)) (node (node (lf 99517413499013) (lf 98967589650476) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638012101) (lf 882780298318929928) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 972868788104249352) (lf 16040943787) (lf 16040943787)) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 9371756723147742019612) (lf 130303739125925) (lf 130303739125925)) (node (lf 133055269986450) (lf 1130511268542185492) (lf 133055269986450) (lf 133055269986450)) (node (lf 1990771) (lf 8707908119275567382548) (lf 1990771) (lf 1990771))) (node (node (lf 1215997189164187654) (lf 1008893184392585246) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772796951) (lf 7527091329569755938856) (lf 31339772796951) (lf 31339772796951)) (node (lf 1135030266232406172) (lf 1044926383417786406) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153056760913526968) (lf 9076861041537218084932) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 237595) (lf 1008923970718318659) (lf 237595) (lf 237595)) (node (lf 8523341879) (lf 9371846808334429126708) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 138004280311912) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 123156980039726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328511995280900106) (lf 1107970729612066824) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639757) (lf 140751984984072) (lf 139104127639757) (lf 139104127639757)) (lf 3260747))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 774706002963824670) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564384919) (lf 140747421474836) (lf 14564384919) (lf 14564384919)) (node (lf 16443662517) (lf 1153035863883120662) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 1144006675268616232) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9371864816135868874792) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114587295) (lf 118759605100600) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050138345532) (lf 1153051262549065832) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960965571011592206) (lf 10469670940) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2105529) (lf 9298077857433082495048) (lf 2105529) (lf 2105529)) (node (lf 16577847527) (lf 140753058881640) (lf 16577847527) (lf 16577847527)) (lf 3408153)) (node (node (lf 3825541159) (lf 117659958689846) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939109294114947140) (lf 936833944040112140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298240007368015970476) (lf 7674584201973245181964) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3391835))) (node (node (node (lf 900812293645844612) (lf 16107044931) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3691421747) (lf 9371864810638310735902) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608356753915930) (lf 1130533258909286422) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577880247) (lf 972891879727824932) (lf 16577880247) (lf 16577880247))) (node (node (lf 810733704834072708) (lf 918829992434565166) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515703) (lf 9371756731943835041836) (lf 1515703) (lf 1515703)) (node (lf 876645) (lf 118760409694235) (lf 876645) (lf 876645)) (lf 9445881521099733975230)) (node (node (lf 1351843) (lf 131951999451166) (lf 1351843) (lf 1351843)) (node (lf 125358017388676) (lf 16846094363) (lf 125358017388676) (lf 125358017388676)) (node (lf 15638257865) (lf 140754334695542) (lf 15638257865) (lf 15638257865)) (lf 3260709)) (node (node (lf 101716168335525) (lf 138552156323916) (lf 101716168335525) (lf 101716168335525)) (node (lf 1712331) (lf 698140415144149006) (lf 1712331) (lf 1712331)) (node (lf 16175194287) (lf 6124994653782087483412) (lf 16175194287) (lf 16175194287)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p29680 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41363c785050f5e200a7f2c06d1fc9102e205849aa09701b4234838c9ef713147bd4813906e204a824c52d0886196a823c8350ea9207e417881ea04708e429483dd204541163c282789f5705e47d5504380760202411c5ed0f1e1ebc411504182ca048a3d2c8490f4a0c5281fc5870a3539f67d18e7ca01b05e40f0900ca07b134427d503b83aa020a81cc5330b3218942ee502fa05e01f281bc181001140d601d807ca0673f9c05f50318d160ba2817c03b025e3842816c211010540ae01d807a9f5706ec13d87859f561e12814c03900f9409e16181bca03f011480f50258782103a7e0c1791f81408e2ca85b689db16542764fe58ab60ea47f250218a6601141cf901f87e20dea231c46309353da626a849a8ab315641d48f68a03b055c02080aca03719ec28d50198c8e0caa740d0191d011fee1cf85908f7320dc3fd850483a306040e847378e6e1ee2415c8351055406673f86b51d0d0ed629b83b4a02f05e402a8fc18aaa3f0280ac2db03a1404e29b837ca0231d943b84fb584560caa3dacfb50f69403e0bc8555059a06f2801c45f20050ed602483b49ee315747b843b5876a0df2806c2530375402e0ab80411f19203e407878ea01300347795007801a401600b80f8a00704c47225001801a005c7fc4fff8d723a1a7fec48b07e53fee28a860e9ff3055c07c4ff784aa06ea7d0c3a11f413fd62a08fa29fe701040ab8fc69fbf0b347ef480f8f5e203c2b84ff1805200946ef474d8fd21d327f7c05f01013fb62b282eb80c60e32174c2e9062e0baa7c8c1771f213f7e0bc8fde9fd700f403180809fd3049c008807c9fcf1e243acc82f0eb13f9622f838c9fc7004400681209fc300340914fdf8a9e016c0de4fdd84220eec0414f6b8d061a14092400980de0022794c4d908d504a61ab8f28824b04a400b81248cef1a147b545e38a9a1484320856f100a20d441586768bbf05fc02181a68a13178c28485de8f2320943c84fdb8a8a06ba7ecc08d01553f5e1a782e29fab035c0914fd38a0e14243074ec79d8e3b0c3098ec49fa31ebc407418d82ee00bc11d818c9f9f035c07e4fcd811a033a7e5c18103a7159c0e94f2d86923cb2428c8510f5b0c543d887ac909b0b4442687a390661e8a7e4c54506fd3f1e04680ac9f8b05240a180ac9f87060c11280209f830b140de48279042209a7dfc28306553ef619282429f77012407c4fb98302158c28d4fb78ff21d1a3bdc0770ef63ed641b87489f6720243cbc82f0f2d3ec62b98faf83763eb63fc88048f931fa43e44fab906a1e4a7d4c8350e8d3e9e111826498af33c414a8c569f4b111441f87cf90661f3a7d1c3b71f4300fc1be483b8a361b4c324849a8e7b20ec39e8f9f8fda139a36dc4a30db50dbe1b1836e9f3b122424c83f49f3705dc0c64f9980be01f236dc6cb0db53e4e3698f929f2f0d8c291839106dd3e563a9877c9f27191424d4f91852a1494019818e9f1f088c04780ce9f1b035c07c40b589be0d6438040b18162003c05a4f8b8da2135c34986fe9f13050419e810902c13e1e1a686d10cf61c3c37f4f85866a16c436f46eb8da20d3426987150dfe157c25a86eb1f07166407d4f8189a61b4438a8f7f869a1c027bec4550e7e1dca080c4b90dd503ee36786e90dd6190c29d851a810b03ec00881008107021400680828e6301241bc472f80161cc43974f7b89d21bd47bcc7410fd51d8641987609eef0d5c3814f758a6e0dda7b9c539040616427b8c18105b2081c0e84f6f8c32152c2bb4f6d8a4a06327b5c3530df93da622e838c9ecf023c12e80ce9ecb0a2c1954f63874a3d862ad838c9ebf0a0c1724f5d82ca033c00d812282b3050c0ac47038da21c0a7adc17f009600827acc5071eaf0dfc20f837c9eab14f41f783769053088c121481b906a206a39bc737105110061ff840108ca126a7a9cc231842126a7a8cf49100d3d3e2a2804b06f53d363f487b89e970594090801b019d3d2641b877a9e8f117c1d1838c8f070364195473b8e761e0a048c14901213d1625983c108420fd279fc19500413cc62028f3e8edf3cc43b74f438bca09aa3a2c76f0e8a1fac2744f418a7e177279fc40304d53cf636881d30ac6159c3814f3b8ace074279cc18103a53cde06e81209e6b035c0904f33819a09aa798c8490fd53cbe0668f2d844609aa795cf1d09d13ca636884db0c1a1c02793c1810ad2074a40ac7b70ea720bc3a9479f905e20523a1c7430f3d3c9636786ea9e4720dc3da40098ad20742000c009000214a42db836f102a20bc3db4f218fd61f4e42487d29e3f1d943f64f1d9dda1fb23ecc7f50fb11cfe39f87d69e371ee43f487808f671e74419876689db141427687b29e330c242c786c48dfb1b4437e4f1780120004291836f0aea3c563da8837100d3c4e3ce8833107d3c4611182669e1f13ac4214f0d8126168c7834eff86663bfa785c74110713c260c1818506553c1e11182469e0b1b3c2eb86ec9deb1b2c77a4765907a1d92781c19304851e6e41e879a9e0310dc22a4eff896216ac36f4efd85063bee111832a9df304fc25881509def10d424d4ef589621b72779c54106f93bc63bc87f9906a1e12396c72d0ff21412777c07104353bb641e883a9dd721243b74847909e1dd63fa87748e83212442344ed906a1fe2275c7410ed511d6276847509d53ba62d083250935) (ReplayFast.packedGroup 6 0x201c2b950bb8f761cec0c750b980b2094c2a78faaa16f188c30c90a9a1523b32853c255214d42d601e807ca16715140d650b1820a1caa857c319048d42b61d68082a15700f40d350a988063b8a853c40d1dc541b62a7906ca14b0e3c1ce83a31d7e3b3430b8fae87fb153c0f481ba87ef0fdc24283fca147173c31b50a1830215a484f90a11e71098e13185631e713ba61318ee8a143008408980cea13f070406681249fb73f6c7c2509d86a20b9a84dc65d0a351ede1eb8f850f6e1f1c311841aa1330d1c1b0509789ce1ea43f644ff89fe422a84ac53d21270fc41bf50918ace073a405c6790fc6202a847c22b0a3542360708020a117095c2f650898a1e1762843c4dd02d542167c283d7204d420e78a856e902b14a404380310472026c40a836ea103153c0f18f3ca0ff018c03d507d87aa3e5a813d027083541ee1e083f2a0f30d4c195507789c205ca83ac05f00f541ce25a86e4a0e314f42ec506f8a3e18742b742d785ae049a6fbc05b1bed41b629186230ae620143fc8fb0a0d7055c04246498c9210fa834c5210ae93e160188f84a0cf188c2bc50658a5a0dc2831c5231065418626e835102d5417e12981ba8017002c05f505d8a6e0dea79ec2531e79416e10a8082a0af40cc0db5051807e412e031807ca0770a140704eff9dfe39d40f18e66a05f13f41b7400b8eb2002a813c7c70f6d15e62bc84fd0aed408e3118ad0a01b018c7b0500389be05aa7f4c3c501213f9e1eb836e9fb73c547d74fc99f5e148c01a88071e460dc27d8c05904a6153c0dd4faf8a4615ca7c8c56107193a2e311861b1d153e161eb8f969f031b1c32186c49edb14842bc4f5d8a7a0dea7a5c5870d4a1abc326851a9e7b02fc7f381ba9dff07e40ef8e6c9dd3158c0e748498ad20e3241ec4a509cd20de0328fe8906b010482b48338a9e3ec2233c51f08cd20c62a78fae905f153c801482580963f22410c0651e95200e0328f5c9003060479e47ff8daa3ba23fec05120a11fd630a90228fe7015480647e982ee3db23f3c6cb1f091bae3758f8082a304fc0a8415d828205720b1c14102c51b8636586e0832305dc0c8418b82ee062a0c7c177031d054e09f815282ab04fc0aa414d827e05320a7c13f029d0db61b1836c86e70d8c1b94161828205820afc14102bd06fe0bc81be836f05e40db41bb82f206ea0dcc17903711bde36686f68de71b3437947b18d963bfa36ec6cb0db91b7e36586de8deb1b3437a47778f621dda3b6c7b10ed91f163fa87f28f5f1fd43e247398f5e1ce23adc7af0eb51d3e3d7874e8e6b1fa439a47c3904a1f0a3dec8250f791e76419879c8f5320f43d44733907a1cca3d5c8490f551e8642487a08503208414047e3904220c23e3c82f0f8d1d4641b87508e5720d43954505900614123f0c8010a091f7e3ff85048fbb1ff4282447f8fce11fa3e0c7e108fd1efe3f1847e8f571f7423f47a98fbe11fa1dfc7c1077d1e9e3df83be862b1eac18a47998f520c52399c7a706290a063cc828080171ccc005472b8e56002a39ac73500151ce639c800a9f1705fc7ed418d8a560632080c6cf02013dfe0f98f909eef1b447bf4f4780da3d1a7b9c55d1ee53d9e0338f6681c3051c070464d8da61932116c18304591bee36886fa8dff1b4437f47018da21c020e7c181039d07360c081cc835f05fc0d741ad82fe06b20d4c17f035106ae0bf81aa8b431b542d046e98d9e1ba2373c6cf0dcd1b9636786e4851f061414741a782fe069a0b5c14502d51bb636786ec9deb0cdc77a4f3b80d63cea7b8c4db1eed3c9e2b2904a9e0b01ac7b84e8386a63e2a05ac6d101693a060378f269cff12e47824e7d87d60dea734c31f06320b92722c0bd1cd239f405e8e450ad2017c817838c8cb7190432d4e69817a39a473ec3ab1cfd39a673480bd20763a042a78179017a391402f8e7f1cfa117c1c68fe90ac20af48138e82a05f117c73f502784aa186440781b89fff13fc2f641bd8a9e05e47ff81bc9d0b12142074e459d0a3912743c6130add1f9623f8315204e1f92742c35f1d0d39c630c85709c8b3914742838f1ce240bc05e4e859d0a39fa82bc15701ee006c0554e859c8a3a1482b4fb183c63ec2742c0bd1fda3a141d58e7d1d02416c81d854d1ffe3f7a82dc0bd075639a482cc2050105415e7228e71017a0eac817c063205d3fb61d5845d1fd941560ea807aa03f14f480f4efd869e3bf23b5c76b062a409e3fa87aa8f1f1ebc3c7446783f2119a6fbc1e71bed39f605e8e810a3a148c73e4faf83c605e47b782551f5d402e1e083f89fdf017403e4fb182f2095430c8fb09f5b3eb42b943b7807e0edc7f7500383ce3f047ffcfad0ae93cee0c082e11e753ea60c08fa89fef1fb43e6c83d0f99037e7c9849b01be10fa1b8c36306e138460bc81bc9bef05e42a7902683a701ac0c082e103a5000e00180769bbf055c07b4009830200226c8c0c5004102f673f8fff01791d560bc8ff6817b39fc6c88e71200639c46c88e8103f604c40998e451c2201b47ea815b02ca37dc0289055071a0e3c8058ddf1fe2021c03b8755017941566fb8e810a9215a42b08e691d06094c30c8faaa0a711443ebc47f0fae20cc3f0400985b20022828c54f2019413e291854b202b18642b94fa98ace40523aacfa90ea93f467e8874e9eef18347bb44678c3e15ca231c46708c5)) (q (ReplayFast.packedGroup 6 0xb9241fd123107d44fe2f3913d868a133437a513b8792024289cc53f03554436071910ca26f1c847924ffb8a223fea89ac4ad0dbd3d0e05b8f42a26714fc0d451318d9a1b2c5b1512f8a8614fc376512d895a1f9a150c31304620a82895c6571e2544a62c5821ca24f1c64892c6650dd1448e3e784488fc31cd43f045bd8b9216f428d51218662195c36e44558fb2115288fc5e70de9447614182b68f5f14f41be43df8f5e0f7a789c3311e261b7288dc7a30ee51c7625a871ca233158c0e651178abe03ea884c7410de91c7638e9108a22b090c29f81aca2271b8c122511183260ad2887c3890a35443632782b6a217019c01051098b9a3c92883c093220b168c123510381d20542789cf130545440618f8244a1ff19d4379429385261e9287ec27f0f491efe149823c894f1efc1ef4155865a129c04c80f102a943ee3af81348fb31f6442747af8f5e210a87cc5430351210642087c307c11d7e3b2875ea1ef090c87ac2270bb13d760248f5ca1e7011c0d350f1820619b417350ef83820992875c539035143962988ff4a01b0eb480647fb8a6e1fea3f2c4370fc9433e3bd8ff4a17b13f40dd426380ce098a1ddc0290ef63b8a1dbc3b7081a0eea85bc54f0a4a42963118572a0cb110c83250a18a8a0ebc73e4ee980ce3ba284fc291031d414e04381b71dbb02ec766c10f0e5d3afe7e885749d5f010c0d54e8f852a062a1dbc3b71dba3abc1db90cf1db937ee323828e9b8b1d342bb4d6d808e150c15881ac876f0eec2018d6d076e37146fd805103f63a3c75f802b00ee1d3440690671d9940ce261843720a53a3e1db8dc51bf601447474ed7873a27c2747cd6d076e37140fd8e8f00ee1d3440690b70af13a3e1db8dc5004600a474785451dae3b9e1ce837c9adb0eec1db8d6d1b893b8e2928ff49d4308d44c24e658e9a20342bc4def8f2e09e22cfc59f045935b61cb84031d9920de292854b0c3242f47fa4577804a014403b43e380aa1d521ddd0e507761d3440683e31dc63b9c76e854b106e15da27fc1ff00110eee27f8e6507c60eec6f78ee31dce3b742a58837076e37146b6804f00aa01447508dfb080a3b3430b8fdb1d7e3b5c720c45f073a21226b6c3e3076e37141dd8def004a20dc03b44ff87c60edc6e283bb1bde009441b805300ee1d3440683e31dc63b9c76e854b106e43942bb43e78a8a012c1be43e387ce0f8c73243e7877637bc7738edd076e37141cb8ecd1dae3b8c7a38569080a3a846fd805504b6021c81990ec87c70e3c7738edd076e37141cb8ecd1dae0e5475f8d6d1ad604b472084f50e6211cc1f183e708b7116c22c849a87773b9c76e83b71b8a13fc1c78397072a3b3475f8045077540561e6836e89ff3b9c76e84ff1d1e1494771854b106e427c850874d101a405284fc3b71b8a013c029805500a239947508dfb1dce3b7441b8ee302ca3f3420286370c32265c4f88381213d42868758837076e01dc6e244ffa1d620dc1db8dc5214237ec0288077214237ec7718ee71dba152c41b87470e9a206c406861909fe15ca850c043011a43ac7718ee71dba1014766861700d2152c41b83b71b8a18dc4cb89f107023b5c852880d0e9a01dc02980551cca428475050ed84b60ff2875c3b71b8a00a40158e8f1d7e15148748ee31dce3b7476686170c6e27c41ce8ed6a1d30e6c73e50e7855a03da872cee71dba186477150e389ea11ca870c0491de539f60228e7c8f7f1f0c3df440b846a09e2204c40908151d562a98754a1bf055c7ec4eaf9d5e1aec76b50dd855a06b286dc5530fe5435614b90d4a19f0edc6e28131219d43661e690d78a620dba853c553004a429a86ac52f031d434e2988fe6a1a30f0c2d050cb85060b9a853c25b1e0b01dc7db81ba906f429c8658edd076e37140f081f703da3a847578e8f1e0a011c41b8e64a19f39947f28ed6a1970edc0fd8dc4a18f0e7c1bd50c38ad2073a853c3b71b8a429c0f68e8ea14f0edc6e290c31d5e429c0f08ea0a1870edc0fb8dc4a14f07541db8dc503f63b7429c8f05035a39941568837825a39021dbced7076e018c1d5902887770fac1bc43b78776075441b8eaf040a3a841db8e6500b6084476e854f04163a3c6f7802f046a1fa43bc87f920be430a3dbc3ab01010eee8638082876f37bc76b90a7076e3afc865838f07720eec76687b71db943363e3841aa19737bc8538082a15310441eb83f71525429e41b8eaf03aa082c10882051d1e3b747508525046a3fd43bc877d0ff21e5c7d88dfb080a3b3431190a704f13fd601782351f3520de41b8ee71db93b9602d82c31c2120de8548ea103be3b5c2a783ab216e3b942b888050ff23ec48658dfb00b610347328ee308be09540dc82bd106d3b9676b85230a423afc7fa8ee4a197153c7d890c38376429c6fd50a99dae0eac86182011d1e42a414a8e41218b018481a50a99dce3b740fc90a900c201f2861d0c300c2410c72090c505320a547728e8f007a43262a181aca18b01847738edd03f20204854c03f007a3afc8548e8e9dcf3b5c35a8ee6a1873b5c86290c30d5e3b72861ced7218a3fd475f829100c207e485490c31d1d42a62918037031e3d2485b88070af215c41c8854b2151431603082ef218a0aec81a90c787563b5a862c061218700f4100807aa1830a0c1a782e69f6709e47d98578a17f120423550bd9e92) (ReplayFast.packedGroup 6 0x2edc11c803f07f6465c6864001864a0c6c05c826704d609348bc8023000245cc31f852b1f361df43cb82790c2a18845774001864a0c6c05c826704d645e41238499028e12240a48f5b07f6011c0a481471eb6093401181450002208c30a8c3115d208e413c879510261fd461e812d026646766368cd722df0b647f14c318c2a05240a38f5b00ee1d243a58f230f2e09e411c8bdb179241945f18bf322de1abc5f34823849a2fbc686823907ba2a4c1018d570c3e0e547d940018292051c7ad882300a605240a38f5b028a30c4000812300a6000427f919d08be04cc62240018c2a16545e6800118d9467630a859517b2335c000c23907ba0002618c05318a2320409984ff19d5208e0038ae9104634341c98aef880a34b2574cbdb072610145ef48238c2a08e413c87950ea2026c3c2c405230118fe8b98bd11946185413c879510261fd464a8585809230c41f1c147028a04cc0968c9118c60b6409040b9a2f20c94123882322e602e430a8aef0b0a2e4c31f83e30f0a32321f1c82315de161431f83e317260c941239179017245cc4c285691e722ba4103917b1921457e263915ea2f704c464b8fe518c52ba60118b93043a326c16c8c6300a62ba403b8395025a32540248c3095d3147c30a85950e921d2c40987970b6e466c1ec8c03080a3912472cfd100ed18fe5c981d522fe07ec0e7855d1935161657788230b0a07548bf81ed03de073c2ae8bae8b0b0f8c192824722f2208c05c91730c2a063413ec77d0f2e09f21f1caef064a091c8bc8823017245cc244848f093212543ff802317a22e0c29581ed1f361de43fc917b0b0a0f8c5ea45858b2a18545e8852b004607b47cd8f49100e1de40bb8013064246745f3855d040e3ce45ec88e517b60d8c574872d0c7e146c29a858517e60ad414b8afa95d315445fb855917c523965ec8bd102ee004c19080490a6e2f24159851b052a18fc4728ae90e5a15442f58bf70d1a2bfa8cec54b0ae60e545ed8be3009239048c7cbc9231704b45e6517b864a091c0a4814523162a32577c325048e45e441180b922e62bbc5e8917b03aa07bc0eb8be722da2f528bdc52b0c2a008c7cd877d0f2e45ec8cd8bc695df122424c9179007e0fec1928247104602e430a9173029205148c78aef031a1df43cf87970fea466c0678c0ca337095c13c4aef807e05240a28c9507ba2bbc12b80cf1805463e01f918f232e32528c7c1d5007e07bc0eb89a507ba34148b68cb2817345cc24c848917de328c05c919b176e00fc1fd8d0d07ba2a4c0f781d7231d466e05c81ed130929761ee8a92817314ac5f781d5031a1df43c087531e9a02e401f8049176e2974628519187b2269252ec147028a04cc0968ceb19020bf409040b997de008c24c8143091205141fd8d0d07ba2bbc51a8a5d06de0dcc05c8bb7007603ac62840b98932123c24484950726026c69680b9080a3d4a411d179064a091c24c8147028612240a48f5b007a011c1fd88231a1a2fbc5db8c5107ba08e451a9191033246660748af4a3232a4c0f081fb231f331c6ab916d8aba073a411c489093205240a38f5b07f645e401e8325048e165430a918f23222e0c4118bd5039e15242ae8be703f645b2411c1e11045464611c9191232f0f744d2519184722e848c88cb3039e157468281fb1309464612a81e11519463e30a8047007a05240a38f5b004607540cc918f047246445d08c3d232e32cc3c2c2550aa6015413c87850375465e0a481471eb607fc0998cd6a32b0c6c190838f072e33ec6808e81109215a47a3919388ba0b9a8c8c23902860f7429487f515de28d457a881704aa3d341b7837301e230d45c58203072a31228c7c1d50c2a165401e8b8310462f541018be70a9645b2411c2550aa6015441181baa2f3461c8bc8325048e051c18d8149231e45dc133518fa2e645d48bd8147029245dc8c4518b84ae033c5e35173a31645cc5f5518b846a08e464f5189a312095c1298cc6a31312642478489092a301412a8f52a2f705240a280cea2f3461c18d8325048e45e4206826522f6051c0a4918b231200828c6ccb304a630328c5cbd5178e2f44129823722e94626192824722f608e442f5187828e05248c151859f6e01da8c1c17f004146068c083d907aa2f6a8c0cbdf07ba33ea8bfd17f03ae07b45cb517f991a07845c9517da2fa07bc0f18c8ca2fb326c0eb8cbea2f70c941238147029200845f5817f193e08d442f5179828e05248bbc181004145d60a3814911c200828b9c23717a145be0c08147029245bc0fd8b8322e300f4010516f8292051c2a58181004245b60a481471eb62f6c01e804717062f241ca8fc908862fcc2a1813317b207fc0d4c2af0351171e04c81528b7716ec2e3851aa2d71c5c79251698e2e12f43748f250cba16e28b3c4a52205459608a811b0041453626286cd027e12943d445c5856245322dcc5c50b72146a8b1c6610cd2146a3b7c76f08e94586052815889171244245846aa2bf058c8aec76f09cd456e2119024a2b30f041fd515787260e446e151559d6a36d41cb8ebca2a710dc2245151897a3c928a7c5150cd545362a181aea297193c224426d8d06135c37f426984da0c6413447e789423cac3f3514983820ba2388c711228b17f48a251479cd2099a8a2c3570e0144de25a9136a287159c0e6514188760382891cf271092))) (q (q (ReplayFast.packedGroup 6 0x51c0a48ceb17c635142a58837192e3d6c6808faf101a1d342bb8405182933ae0008629194f10141d1832506360c84135898d136e46242b48f3910923d1c22e82fd05cd23b65d5862b11d9316612b89b691db31645db861911da2e845c19085174931660008bc30c4e23b45d08b83093212242018ba507ea188c1eb89fc98ab07bc77148ed97060004192814702923d6c1218b93046a07bc41b8bb70b3223b43138bc291db14f40a381490bba0fa45d28623161623b41ba802097f3100c67d4b1383f62fdc65383bb106e01446ba840d184d2c362cc8fb895ef14f41bd4af18a9a15d2574c3e906ed29760a3814301f10ebe29e83af06f70fa41bd43738d5e0dca523ca4701d62d6a40cc0130a660c8424a87ff8c4a16647a5859086e71ad43744073858a2ab2003c3d7134900060008325048e45e43ff8d09000e2ecc01e803b189a45cc244849907f62fac03984031a520f5c30a4073800245e40038bb3007a327c8b987ff1a122fac0118d6310324394039877d0f2e0dcc6a983910c3234a48cd840518390dce0009179000e2ecc01e8c9f064a091c3ff8d0917d62064872877d0ea6008c8b9803b189a358c039831b06e634a42028f31183a095c40a836b15e10dce244849907f60f5c1b990a8903307540f790ad1aa501ce87287811e9a3504869862b1a51001e00091790ffe34245f5802300e6327c02380b91aa607ec1ca8819081a358c30c854b1fb6001a40cc00122f21ffc684802317d601cc64f80470172354c1ca81fb183a15dc3a4874d1e4620347c28d29209e100c6b140b9989a04b405c8d4080e707b487287811e9a1d343bc904700e615dc8698007183901ce1c980731a52100c2028d63183a205e0438257017d1ffe01f8049176631346a0812d18fa1fa60a3814508be048a05ccfe518f9001e2028d28800345e419282470002001c3f487ff091200fc01d849907f602e411c881707ba2c34622814301d628d240bc03f1a011ffe192824722f2000400380b908061ffa40ac08701351ffe11c8325048e126424488148fd30c9412391790002001c05c8239093212243f487ff102b0fe48c88ba48fd302e424c8489007e0fec3f4862b8286051431547e9807e08e48c089a48c5713d40b94615828628d40758b0c86e7050c51a803b007a0c8410882b3233102e60118b83007e00f401d8bdb22e62f4405c8be706e61aac5fc437397922f445ed832106e502e60f787e90f023d3483e840317bd001e000800722f2008c0a3814908062f7c31080b91eb62f6c8c0852907260396813836e8173001c5ef862122f2008c8b98bd10a5607b413e91731f362f42003c0010806001a04ac3dd072a0dba003c007047200048bc8325048e126424483f90c560f648c08d25009607ec72281771dc61de42068c1100a20252003c00122f202e43ff849909120fe40f6852b1fea1df43a9877902ee08e40118325048e001c04ac023028626944a9886107b2460404a80490e5603946204007800e014404d83d90c291ffe20180008f0b1adc66f462b84720c94123849909120fe44d24615881a304205cc001047245e419282470932051c2448149017218543c28f5b008e066410683fb0c561ffc1ee8cd7026630f23ffc143146a2bd407486af188918ae244849907f6050c376862b15ea28d45898b0d0cae03c462a462b87ba460466b8d11187a18ac14c8afb0b522bf23c2c0710322084a39dc36f0c7f1ed403b4615817208e40388325048e18548bf89848c2b08e40009179064a091c24c8147091205247ad80470a7243ac1fd86150c7e06a4376873b03c232cc61a8ccb07ba110c586473b95262a648c085a90c562a5a31fc239195e335c0f08a5c8c2b08e419082ef03ee18fa05cc23922f20c941238499028e1224190814901720bbc0fb861522f63d6c02390eb07f618fe15b8a930d560f7468d4615840645ec05cc0b90406081c64840b98002155c8bc8325048e051c0a48ee9039e074430a8f5b21d602e42f98f7305f60e3c6048cd707ba205230acc9103231aec64b40b98642011c29c90eb1f7202e432f82b681730c8424a8fa90c7d00068bc8013064a091c24c848f0636122424a87ff0172099c00081d5032207b40fd81f70c2a0c8424a8bd117ce2f6429c855d1f521cea30ac489093245e4192831b0172099c000819103da18541fd826b048e1e1411c89a49023205c7a6836e8e77146c31fc1a90c9918560258584832300040ea8325063602e41338489091e126424a87ff22f2004c19081910c2a0da441181ef03d62ebc5cd855d0a6e3ea428d86b10c9918560c88b8304720c94123849909120fec8cb8ba0832345e401f80010c7e064441181ef03d6341466b8fdd1a010646192831b017245e401e91730912126401f83fb00760004133824d0046091c0c8919717a1064630a81d5064207bc0f5819107ba2f9c5e48bd90d620dce5f982b908860a7457b41918a5216540a18a350b6e204440b881910363d3439d85ed06e606442a4855101e2074461c82db18b118fe5db8ae903de07ac6ab8ceb1fba3512000c325017209348bc8247000218fa574cbb7007a328a31fc0230c7e18545748b83007e00f45ed917317a214a413c8f9b18633d243ca4ae98c2a08e413c879510263d243fa818d1047208c025803f1725208e5d0803d192918fe24c848917de) (ReplayFast.packedGroup 6 0x32dc1c98cb29ae334b41c98d0c961700042998325028e05242cc86250bba164412181952305205e02685c50ab600042998499064a12241908495102e0fd458585990c4a17742ec824302fe146c32e864d0d3e1ba2585c025028e0524585817f0042011c6ba805500ee1d243a38f230ff21d546868c5120ca35c43578d449aeb2c2c0a4814702fe00840238d35986a04b46328fe519752c2e0128b0b196e32cc64690e5164b3c6c8694b0b804a015403b87490e8e3d243fc8755194643946864817809a17140008325028e05247ad839f04861fcc40b80551615205e0a481471eb6205c585ccb7198e323430d8235161618b46694817804a01dc3a387f90292051c7ad8755194608d48678a910a5e084c3588d708fe7156c3acc6250ff60c2410945c5809a04f4192814702922f9c5d78d25197e07842e28d051eb6090c64d82171d4117163ac8d5700aa078401283d7072601dc3a487471e461fe41b784fd0fe617123acc05503c200940a381490c3609543aa87890f1a1e5c3a6827900ee08d41c98c9b1eb63412026c13d08062c945f38d57175e013469a8cbf03c201543aa87890eb2205a69acd57028e05240c080210092011c6828c9b03da43943bc9047102f205c2028c18902f014440b404d827a2c945f384031aae0c940a3831b029210141358c1904ae01347ad8243193634c611a899c809b04f45928baf064a100c18d840504d634c45f38c191aae31240a381491aea34d465f8181004201340ff8ed78266338a69ac08700a234d26bac13d164a2ebc1928403063610141358d3117ce30640438d5700a2430c65f8d358aa63cf2698c1d503c2430c65f4ceb828e050c02390e6994f45bc63c4b258ab60c945928243000218bc299817f028e05241d28021032a164260ac02500562f6a592cb25028605142108172964b0004317850909122c945bdc71b0dd12c96000862f0a120c6c37186b106c12c4e0f681f719212ba67ca809a925f051c0a4802091db0bec15b48618d762eaa40acef103751e1635b87538d621ba21b9c48906e51d2e014802517a118a60f690e48b8b103460c43cf808e171213ec1f70f0904f613e8403000209f409e838f028e05242c2853d1eb60f3c5c18b93046a00bc0f78ee30efa1d4c2068b87102a0f341bb43cf864a05240a3813d0b0a3d6c121827d071e05140fd83971a422f7c7f88e4502ee08d4771840d1f221de4608845f10c225b40438051216231c213ec13d028e05241e7827d1eb616162c28395072e33ea2c2cba507222e8213ec3cf027a16145c18bb71726186411a81ef04fa3b8a2c2c147029207ec1ca839719f634845ef8d2d1c8a186411a8ee30efa1e5c13c8255196e0604720802118e201240968c40879f04f41c78001079e18a41ca858517c62f6c1f48f5d1ae916163a585851a191d2e20281fb0b0a186464a8c0d046a3b8c618919a8c530f3c5c18bb71726186411a81ef1dc61df43cb919b080a2e1a2c2c53d15d10f3e09e832506360f3c5c18bb70c3210145c3826b04ae16140ea81e321862e5a2c2c9c10292051c0bf80210286108c4c389551372065420ec09913390f3e0a481471eb60c9418d81fb072a2f6c686854b080a09ac606808700a2095c79e8987196607fc8ca413d8b0a23b409e83cf083a05240a38f5b02fe18a4010804703f60c9418d84051e621d2c3a3874d0ff2203449783a3162630843fe8cc70ad23d1c5234b138c32413c59282571819291e628812d190124be6a2904f1a011f1e0288053182a3d1c5ff474b804a15dc03b8c1500a61fa45ff4585880604f21e7c13d11da07ec20e83cf2332325a20ecbe303f60f3e2018ca6827b18a447681fb027a16145bd8be317be188c7a58bd10a4a00a467587490e961d3479187c7101a15cc2a5854d17de2c4c22e8f91073a2f6c20e841b06e2127c1e79033141d161624c84890292051c2c28f5b07ea000429f817f11da009431481fb004224bc2cc85dd0bb2065452390a90e923c8c8bc89970c4633ec69c90650dc634c2523c56b1a420ef4811492f893212240a481470b0a3d6c1fa88ed0c5215ac4978623148e34041de83d716b9291e4768585125e188c8cb492f8292051c7ad8d211a5a33ec30c917a8b0b23b42c2917323311616476862903f615ac0a38149192e39143118a471946152c7ed8c95073a24bc56880210b0a085a523ce450c46325c476862903f642a43a48f231f0a3b5c64a462991da18a47fa856b0932051c0a18489029234d46909199192e05fc7ad80211a020fd41de804707ae291c622519983f60eec41b80511a8a103460a4d35800223b43148ff50ad645cc69a863b23321fa4631835f026232428ccc629000223b47fa8d350c22465e0a3814902fe3d6c010804722f6464661e91818fd204b4636517b83f645ec4038f2322f23e1409687e918e145ee82790851a5934d63089173004a07ec0a381490b32189c2b090a90e921d34791880d195605fc29f8f5b22f2146c68d8f851f5e41942a68d310c8634d28bcc147029205fc7ad8021008e31047c28c3ca15300942bb807700a61fa4854517383f60eec41b805100a61fa464090a9881a2ffa7fac1fb17c63d2c5e8802919d61d3440686111fbb07ec2bc4ceb80ee014c6754f4b828e05240bf8021008e35d65e4812d19d71fa45e64629800218a430888ed03f6)) (q (ReplayFast.packedGroup 6 0x5240a2802100f22bb420780cf049a102c003839116252c265ef8cfb1a5a349472290e50a9618642918f49100e15c2314c785001204f40c08147029218a45848bdf1a5a349430c90c30042093401e8e4503de30c662a8def0ef92c26004813d0302051c0a49171001204f43c28629093212240c08b2507ea0c94121892f004600ec861824d1612001c205cd05192a3434585840b18623152584cbe717b60e445844b0b9a0a07bc64a46298c521e040c08b250c5a2c2c1c88bcd97ce2c4e11a8c9a96170604592862d028e0524010802300762c2411a83d719363a2c8138f969613050c5e88be717de2f2429881ef0c46152c7e4904f100e2f8c7a483ab031e03c45154785801204f410490ac8f032f7c11a8e448c5b1e145ed413d8b260c943168243027a00240008b0b161246245898b2b046a2d7462a87811e9a2f347c2918c979b217c5924b5d9832094c65f4b2b991a094c6014b138a662c4c81c4b0996160c6c19282650c5a090c0048143161214344708891013223fc589cfa11f392c2609e8b0b06360c94132862d04860024000849909122c941fa8b091626267411a8c950722326a589c499091e2c4a592c147029200fc0104b0996160c9431682430012000424c81470286123c244814907ea0084584917d162740e42074b0b864a18b4121813d0012000424c8147091e12240a48bd5178e2f440eb840f1626008401f83f517b62c2c81c906d17cd2c4e18d832504ca2f545e3825310c52c4638286e89617126424483f517b640e41c88be696131fec576c9e912b602644d147fb80f225444c7809913091e1611a8c948c5b0024314c147029205fc8b8413d827a164e192831b029205140678375881a099a0c5c1470292232c010413d996e2f7c0048325028e0c6c0a482651822094c4318021007a090c6988e44809b12242c887850425002609e818b00122ebc0268149028e06040108049189204b463c8e411a79013609e804d001234945d78be70292051c0c581810042008c68283751936011c62485930b8b04b463c45938292051c0c0802100462f9c69283751936011c62484ff1dad0dd61c98b250c5100260a4814703160604010804d00020c9419084950a6600242cc86251f7209f410182430bba176c7ce8375109219f432e864c84fb14cc2cc8fb90c4a15a424c84890642125481b87fb0cfe0fd4326865d0bb100260c5804d0932123c24484950b260fd413e820700121aec7d4846b1ec234846808be31a8a0f5c30d858913f909f62c9804d04fa171435a858d175517162c9827d009a2f0c68d83931a71163668083931a4109f600085c5075209f43168d4c84fb0c6c1b085c507522f8c2e283a9009a3484026858d0b8a0ea424c84890b260fd40c58d01064a0f5c6a2827d0c362b6c1018243192e08d4588458d89320134244859307ea00045c18ba5176e2e8430d83d70b1a27f22e2c499009a12242c983f5000217145c18ba5176e2e8430d83d70b1a2d722e2c18b00020c6c2e28f730c5a0d822e2c04d093212242c983f5064a090c2e28fe517c6325c11a8b091a020f5c69045c593461714523cbcd02622f622e2c235192204c46314593809a00040c583250292051c7ad82430b8a060401080490b262f245f18fe52315164e0a4814703020084024859318823484518cfe5104704b4638481f840e17b462287f38266337a2f6c31b064215647f282e68b27164c0a481471eb6186c2f68235192e1ad465545ed935a18b42f68985032307b40c88b128bdb0c6c10383608b8b05240a38181004201247ad83690ad22e0c5d28bb71046186c11a85c50b1a1fea2e2cb8b0642081c5cd82b3052a2bec2c6c62d1785062e0268325028e0c6c0a485c503162e0c5d28b97103e16341338bb704aa154c30d85ed1eb62e4c017823504f21e543c98f4910363ffc7cd45ed972e2e945c184990636122419083f517420f5c5d585591fca2efc1768b8f059a2c7a2c6c58d071e01342e2855b161617b47ce458d809a062c2e2855b0932051c24481490b1a1fcc7ad83f516160ea45d547f3800217142c686250b3201342998499064a122412187f307ea17722c6c81f03162e5c0268ba5170617141928147063605241338bb704aa186c2c68f5b073e090c5c9823515d916365d28b83093212241fa8ba107ae2a84591858d1655207e0c58b970b8a077c40bc86117351d662998321092a166428d86b10d4e19320c5c5c503160dce0f081f7195e1aec65d418b809a17142ad84990912062c5ea805506e61d641fa8c1500ee1d1c3fc875517de2c2c1d48be28eb30dcc0c58bd500aa051c0a48f5b0bda1d2c5f780771f6e1d521b9c18b009a2f7c2e2839317b62f8c1da8fe5231d062e2e2855b102e0dcc0c58cbb076a3f9461a812d18c9062e40b85c50ab60dcc2f6818b0b2517b60a481471eb617142ad87590001164e6a283b51fca291a0c5c055064a05240a38f5b04860094026831b0bca09542a9875504ce1e1c7a4818b0c363eaa0c5c149028e3d6c0a18e45046a062c518917501d201246204373871e0134000849909120fd45858d711aea015412a87550f0e1e247a4879706e6102c1c986291c89102e67d8c950c36102a1b9c0550eaa1e2440f855304aa051c0a4817f00420dcc3088faa86e70e3c2998591032a1774284859306e617b430d8d209aeb) (ReplayFast.packedGroup 6 0x25c0bf832506360c8424a82e70f0a019c0e6826b0b32146c32f864c8f0b07843c2481780862eca0c8c10f03222e4c0f5881694bb012452e47378e6e41225d9c53f048206aa5c1c3ed1f89043e0878b3b8072003400343b5828e052428b8020821f018c82a40bb807603e2000c001021e34a41d18d408003000405d800100c62ecc000800d025a297462640bb80da31f205cc0250aee021c05d87468003000405c8d53021e34a459d8d090a46100c6b183b5004600e40218bb3193e0e540fa8b8306de0f345924b83821e34a459d8d091e46201c82743b58172354c0878d290806358c2a58b3b1a12148c0a38143029202ac5898021080a08bc661817f183a327c02c825b006e07741da4b3b808a0fac7e24b25864a050c0a480ad0162010c12240b9800202e45d98b2500fd02e600080b91676330c0f0810f1a520c940a3831b064205242028403183a358c137825b119a00846a0804300821abc64f8c4d1ace0ae414e8a9a967702e40878d29064a0c6c2ae8f31039d02e600080b9064a051c0a18041167609140c980f69677050c0a480aa80ff00e403f4b25864a050c0a4820f000e091401c80aa9627051c0a4818100de00823bdc531006e1dec7cd43b5902a3e6a087c3b5021e2fac20883250e57091424c81430912052405880ab008a0fca1dac10f17d6104424c8147091205240218b13009e0ed45c18cc300c601a40368bb3183a31f43958d090056094c0f0906d00ee354c3a387f9037606dc2aa82c31ad61a9c673472b80da01a460e80631766013c1da8b8319860c9418d872b04ca094c0f08a9f073a3502395cc1d18fa0ed45c18cc3021e2fac02181d50e56354c0988ce704a61ff431187890f1a1e5c3a6827900ee08bc0138f8b055a3132395cc7d183a330c192831b06420e7c106826519ce0b8c12982c316390ed65928bb3072e0e4c3958d531a12350463e83b516752c960318b249793010c8c34b8380de2c9259dc12d18992c960878beb0292010c20884890932051c589cf5b07e63f12087c10f183a024c0348000821f043c5d9809300c60002087c093021e2c2e0378006821f330c0f08093021e104424c848907f20e3c1cb83931aa63dd4684410f810e0144661810f18fa00942bb85038e8e094c05d410f99860094028810f0e5615dc3a487471e462c2c3fc8e11057a140a585c4fd0a9e15546a98d6b1e4e0e7c7f38d088e570e5c6a98fe51a81140e0a3814500da0482087c1e1198502ee0bc90470ff206ec0db80bb0a06043c3954b0984a626e2576c4cd02c52bae2b2838c952f147c0f48572952b34b43aa8cb694c712c419b86de947307846694989872a3402497c06f218523de0f081fb197d218624c848f081d1ffe00386270c4a18440a18951001a051c3ff898901ee03a45fe8c49217201bc61a47ff86361fee18283608f0b07dc65747818032155c3ac473584aa41143aa46298a66006419084950aae1ffa04bc007012e01a45c34105845e0c0c0d740979706001c027808700de2e5c04b9081175d025e003806f00da0c6c05b832504ca2e5c129809710c22e3c5cb831b06422e6c17181df05862a7204bc0970c520754003806f172e094c0368b8f063602dc19282651706021c027810517360834353830104862efc1668aea820b094c5c782c320ad025e31481d5000e01bc5cb825302f201b45c7831b016e0c941328b83010e013c0a18321028a08d45c9820d17360b8c16188f714c628e40db80970f1a041439a462983aa001c0378b971706021c0278baf0a9e3cf230ac3d30f55102e0a1814502e50ece299859086f7051c0a180270e96439c5e4427d806e14c43c290e4801310145fe4007800e00240a1831b028a05cc27c818b86120d8209ec0591e7901e629e803f07660dea004c009000e050c0a28173084a020a003c009000204f4205800700f23494104827c80f3002409e8181028e05248b8800717be04f403c800903022c9467d849909120fd4192814304861e0472281ef03162a4c3fd8a9106d62a5203cc009027a06040038325028e0524102820104861e040108e4519b60c8401d8c4105660a544cf400789321224004813d03022c941fa8325028e050c19081490c52185410482050402090c010803b00f20acc5768007072218b461e895301d2267a003cd05193608d400347859e360dba30ac6150c46000409e8499091200240c08b2507ea102c2b1827d039e18a419281470292008401e82430f0a421401e81430c5a2c2c3fd8a908f0b188c1c885ff0c5a2c2c54b4615800204f424c84890012060459283f5081609f43148325028e052468283d7004200f401d82431936312411a86148c5304f420580010c521e1413e8be68f0b04f431480090302051c0a4917103022c945ed83910c46051c0a4802117a207bc0c08b2517b600ec5e487851f522fdc2a68fc908862fcc3598be28f0b00ec5e48bd106422f641598295131118a6004813d03022c945ed840b00020c6c1908209040a08045f38bd917a2188c1c8892f007601e45e482b3052a2cec31383608817002409e8181164a051c0a187850c52075410282011612102c5e88be717de2f6c5ec80370a4a0e4482788071e92063c7bf8291179200ec07f440b801204f40c08b250f0a18a40ea820116120c94121849909120fd41008181164a12640a38143091e)))) (q (q (q (ReplayFast.packedGroup 6 0xe3c1dd83e31aea32ec31783b30a071aec10943e3813600341c7855b000e01040228001064a0c6c1f1862f1e620ecc40f8e8087c70e4c2c68a3118810eee00680070082011405ecc3d2302340204dc0710002026c05e838f203e0eec1ca858513121f1c006804123210eee05e809b00020e3c80f8d05072634945c18d3d001a0104624812d0fd231e205ec0bd07c632fc02a809b07763414015810f0002050c0a4874b001a01a42818c1900ee326c3a4874704823c8c3fc80b320be0f34817474b817a026c0a381490e96326c0bf804300411d2e04d83e3017a32fc08780550776341401580770e923d2479185310a060dc40c7804101da31221f1c0bd013605145898041189204cc1f18ce300a6329a1f1c0bd01360eec6828b130086326c2988041189201bc015810f00ee1d247918f4907c60dc2281c3bb1a0a14c4015810f0286052403b877b0e9208bc791901501650eee00083858a7a011484940bd813601c4000814302920eec1c28023005600a40138b130a061d2c05987fd048202f21c2c3bb01361d3c1c287ff162601145fc438581361d3c08783851626011402080431a1a18643dd438581360eec3a78751021e00040a38149070a3d6c3fe8e451a5a32dc2928784870b32cc2c98055070a01da3fec53d21d10e168c483848ea30004281800d1f891d3e1dd809b021e00043a8874f001a013c0348b830ffa32da3a7c75107761d3c3ffc403196e01540878403081a1ff660891850ff91d3e3a8852306d20eec087874e8f8f2e0c000474f8b2646243a7805100ee0e163a3874d0ff220341fe83848e9f30143a7878580aa20ca3a8c09b1626010c02085230776043c3ff87511882413c2018c508ea3043c04d852307761d443a48f231e920dc40378b130086148c1f147519626010402185230ffe15a403b80510ea21034827874e8ea301443e38c108e9f12642478489092a2bbc7a943bb8136043c3a883bb008a010402187850c461d3c20687bb0a4615e43ffc00d100e20347918f490e9a0dc403b805307c630b43f48c4487c718b41f147bb828a325461e85251a1a152c2b988071e923dfc096919c8e9f188c02280430082043c000874f192a30f4606852500a201dc3a4874d1e9220340c78573053a15342a58d111a2a1ffc686474f8c46010c020810f11ee05143dd8f230e9e201c03b8faf00a2014c2a68bff184e0b847f148f78c46043c47b88070af123de2918371021e3d2447b880d0e9a01dc0288c030c5a2ff247bc10f0af11ffe2cc86430a763ee23c2c3bb001a1d44087878500ee01540298c650fd232ea3c2c09b0776010c020804500261d44087874d101a1e143ff874d101a1d24791810f000232cc1c28c350c4616642b090651f5e332c2a6853b199e190c28d47ff821e1d3440690b68f0b325464685230c46153c2b943bb8ea2026c0878001028e05245898785079a0fc43ff88f700ee1d243a38f230ff23e5c64a8cb302fe1ff40108069077523de0a38149009e0154010817f19191ffe04d87510f0a2c4c038810f030e085c47b87ff00ed23de00083f1079a043c3a4874d1e4620347cb90b719651ffe0a38149009e217401047859f8a026a3a8c09b00e20004011802b0052009c58990950e97325461e853f102e09040d782ad043518b6076818e8aef08bc059450387da0fc467d43bb828605246068c0307e203ee12080b281730eec05c80fa8777123c18d8321092a193437186fe86f70f340c8c52306dd02e62cc86f90c4e183a04dc00700e2043c0008325063601bc034826501363ef410b80b910c2261c3ff898504e6265a05cc071000e01bc04d8217063601a41928265009e003408780010806073405c8cbf191a2f540c88cb2839b0e6c57b40b9800e013c05c8d5719462fbc6868191872a0eea05cc74b1f7a001c02787550f1a1d3403b81cd04b62a3431683951799026e003806900de01b4027800d00e200040c8821b0136100c1b9810f01720dec6108c19180a418c606437b86f61d1c3a687f9101a0e143fe90db1aad0e1665f8cc7209e32ca1b9c39b06e502e6000838f06e602e41ca8c6d19d604b461e41cd98320e54606409b80e2001c0378191043601b4006809b071e01c400080b90f5e161205ccc7919d6073204dc06900da01bc027810f01362f9c63c8c19197e2d7405c409b821e0034027806f00da01a40828499091e026c2074105982231c45ef8cb706f6009404385028137006400085990a7e158428d806900da01bc027810f0c46026c6028bff178e153c01280770e8e1d343fc880d1fbe15cc61385210c86309204dc06f009e0034087837b0e921d1c79187510ff23ec45ea8025010e3e1465980010a7e0034082809b079a0e147a7437b80ee15dc1bd47819e561b7a1b9c3e91e9d0646003806900de043c0c88b5d06e60e144c64373a3120e5c2018cb704a630420c8c31b000e01a4192806f04ca261a087c00103aa064408788f706e6205c585437383f607b464d410f8322043c0ea8097175e205c0f78b92839b04b4624419183aa064440b810f012e0dcc0e686a503ee337a1b9c6a7039b07340ea8191102e01b400341cd839a06440ea8817021e025c2ae8372839b06440ea8817000e003429981ad021e025c3c286b70f020bec51c83250636019c13581cc8f0b07542998191102e001c00681ad021e) (ReplayFast.packedGroup 6 0x23488545778326440488845598962054a281c6070d021bea24cc3c108420fe2247c1530eda211436f43fd885213ea1d8c3b1081d0fbe02487ae87c7175c08043bb8c02146a1dac42320150ec60348fcc875b1a0480d43a986b2137c05a86ff0bea406a1d2c19304390b561ac900285a7010c12081ae840f0f941f7849a837b0b5418782d2829303646fd412b80aa0ff203fc3a700fd043e024837e820b147c74340fb853a063a05ec443053a2aca05cc06d0fd1025e7d681ba809b0b0c0de40098012025c5d58b3b028e0524031917700c6164c0318007167600041038149064a051c18d8265009a2cac4318020809b043c05e838f00022cec031800717063f141e683f10292050c055822f009a051c05c83ad1a0a33ec010862310f902f659d904a817314c407d4097812e018c1d58104812f002408780010286025c05c838f07460ea41ce8ba5175e2e84311852302562c4c011804100862e2c5c980bd177614ec1d28807209e15cc5db854d0b323ee43218bbe874b3c8c7a48f9701360f3411780b082570e745d083a9175e148c1d18ba50c460e3c5cb854f20da3ebc5c388050ff210340348b970a9e0e3c0a38145176e20cc12a805b03720e045c782bd02550e7e1738e80817302e400480970002407c1cf8baf0c5616121cfc0970a66156c1cf8b13009a081c2818590873f025c0208b8b1fca2e3c35d812f173502e6004809700020c841cf8baf1fca2e3c05c80690ab2164c5df8b130d7615dc0208b9b0bda2e4c5c582b30e9d02e63158499091e0e9405c840e874b2e1c3158499064a051c247831b02922c4c5cb826504a623ec0108629081d0e7e0048001012e18ac5d2901f1742043c2b58623073e148c00683a5100e413c2b98bb70a9a3e4422e8bbe873f002404b810f00022c4c1cf43a59e923c8c29180230082010c1b88b8b0c5a2e4a1cfc04d040e085c5684105a052001a07dc037076102f6832829d2175026e01b85311f3501360a181490156173c05640098012026c0008499064a123c18d8b13017a001c03482650776103c04d804d017a001c03680010a66156c1c7862f0b2203ec1848c750262337a07dc31b0d6a1aec1b040bd80122c4c05e80690b2502f6026838f0002407c0048b130136156c192848f0636099405e85990c4a100c1dd860f0b1a1ad42ac86fe817b1264247840f000200245c1404d8012000404d810f064a051c18d8149009a03ec58983a5080a0994201918911f60084027806d17060c6c1928265231223e447e832100ee1d243a387f9208e02f43aa8bd5180a319466983e30d6e0b8c58e40bd8932123c244849517de331c7a99053190101360048b130e96164c0048b13009a01540288c04809b0c6c0048b13064a09940a481470e9600840bf83b5020a026c0009021021e0e7c312804d181a32cc129863f11f501360bf809b000240840048b13021e00ac03b87490e8e3c8c3fc80bd009a0f3486b836f165642f2026c10f00122c4c04d800102fe0c6c19282650ab614cc0388143029202cc2ec822f009a1dec595863f8b1e233205ec1430292323431f80bd0ef51d2e082809b000240840048b13021e0c940a1831b0292013c036806904ca0eec8c4839f102e090410680b3079a1d4401580770e921d1c79187f906de1d2c27e86ab0376334a3a8cc6d0262335a3a5c02b06de13f429681bb19950eee00c855b0a660eea1cfc74b073e33ec54a802b23091d2e0a1814919463434014877b00ee08bc3a480b31e4643621cfc1430292186c1cf822f01660f3431f8755219a1e2231fcc8d196600a431f90d6873f1cd4646877b196504160878009000e04141cf804f0002026c29983250636156c589806d00d2431c1328c1500ee1d243ac8a4706420c6c17181450e9632cc6328c0506c60f5c043886d12ee3b344ed474b8ea204c4636874b17fd1d66003801900021d64430475199ae30243a5c3d7161104160278b1300da01a463881050262336a1cfc00700320024000809b0a660c9418d839f0ab62c4c0348265136e46241ddc5990c4a183c1dd851a873f3e741cf809a840f050c0a48241015503ee014802b028605241038c15192a0fb407d45778406205a1f1c0871db90eee247831b0642125433d86ff0d5619321d8c36f1e363e6a103c3b115ed02f61e685768173155c40c4009801a001c04d807100021264247855b001206c41f180b9075220642c9840e8173156c0208045001a02f4022858d00aa010c011810f000201dc3a487471e461fe43aa80b906de325c6a283cd0ef608bc81c40b98086043c00084fd0a6206ec651824d002614cc24485990c4a146c30780b9029b176405385da8013026c2ad800d00020c9418d83bb0e96053431783a508063cc41d98e81040e17b43f9800d000e01040048c5918a10536000809b001a001c049804100860eec3a5814d0ea21eec3f947c781da03ac4ab47bb821e050c103899101d625423a8c09b001a001c1dd8001012601040218c45029b156c0068499091e0c6c19085590752206435d8703081e0acc05b814c8e9f0a541638b34829b05140a189f512b625d44e484cd068a0cbc0b187710eca03a40a6474b8136003400380411a690f8e2ad800d000e010c0a3848f092a051431783a51ec60ecc10986a706021aec090846a8777026c2ad800d000e010c02280710002)) (q (ReplayFast.packedGroup 6 0x74403582649f3b0ad40238f8c85930cfc266881f059205827cac3490e4a0d825efc6d317bd2c4602080430575074613582650ac607422cfc6651621023e047859e9f170d6426f870308d20b52720c4bd22a239042cc80b49eff199438288fc97b72f6c03e4c038976300a7bec43b0935066607a81989ef7163c03e4f638ee63d763b08136878f103c1e3910e994f0d446534eaf9e9a3abc1594f5390721b7a626c4cd068a3bac3a08c4c9e9b0acc2a182b682cf059c06f4bbf85062efa6a2c4cb1a893d2e1a683609e8712b42d486e0826b1dcc3b081349e7b085410e80611e7108b6116832a9e67162431940f9884618f206dc0db01f13cbe00d80f89a6304746984f2b80ca048278dc70f19753be60228fd89dcf13640b54ee382e63b761a583609daf1a141734ecd8b121b1a750c4dd22b534963b68d248bf70d342fd4d8d9b3236340f98da09d1f04fc3b545fb8e2617ea745c5670d7d18fe265863e9b2318046c8475f8ebe04ea743c4ab01d60542154c31f05520912720c5f5222e02d2412c0eb22a50dfe1bf8825008a090a6fdc10305a537be0cf8cd69b3740ac01d9004878b136c38086ff0c020f126c8c60722c519a633485d30dcd35d60fb81fb03c23a5a6b8c1df1b3535ae2f2913c9acf0cdc77c4d638af61b126abc5cf084618e26a9c4390cfa197c5f345a18b7a168428d4d45886e18fa628c345099a314489e4d418c1a3dc42b383c2908f0d144234d359b46078c6e14d3185060b8a5edc05f17b534b60968c609a533bac64f448f866e12c42474d25908a1b8268ac0c3210d34465ce81f9176134367c78fcd048d325664a8da29a1303e41594d05801e033a281c4db0a060eec380411189960d143f9811118a1340619b90fb1df10a9e153832a99f71e843b14ceb908613ac3ff4ce79d32368c0f88e6e99c706cc17a8d9899bf3aa473081311b7d336e02f8126983b0cdc60e4cd78072090a669c84f0eea327a423c22304ca3c4405b85e5108e2bb2667d11922861bf2665cf8d05a5331e10e821500c23f2a661d035057532fe01d82ba908f211c89e475d8f421d7265dc6850be932de2648b2a99673f8c83a4c75844631d25c7c5c9171d31d61aa8c749957028c1214ca78d1604741734ca382120b4264fc4cd1f11326e25683d90dbd325e05484bb201532566cb81dd1b8531b61418c151dfa1b4c63641d389be0d640e94c818d261c0a63ec66518f31c5c47e4c758bfe3cca638c5cd0e2e17b262cc5e518b131b61418efd069e1b545d74bd98abe1a5a1d4c0b50bde0ea2131c22b0b4106660cc82b283a7074c1318bd8980b1b8c15d45fb8bf63012632c7070251172e2e5810098b302dc8ad481580b620523acc317063e1d62628c84702c1313640f90f102c130f626e85ff18791246241849107f530f6066915a984f06145ea45fd8bfa02d2612d13d1e862bb25f1c60d17c5308618b82b2983b3bb43b284b11032156436f831f220d306636a8227065530560d08667056930462f280b7181b13548ad4c098d0a2fba348c0a90d21301626d8700818703240614bff81963642142c147050a3bea063c4b1066e2ffc0a840c1818e0302601c0f522c12ffe7878ef497fb067c7e341cf80d6073a5fcc0f301ea00825fbc31f04cd2fce2218fc890030c7c15382428187030c01041d383a6200403382d484c7098c400806b02d52fbe26d86fe97d70c7c15a40c1818200825f3c2870c991cde39b803497c70d5c79745a1878e16825eac28500411a4625d8158878b1a445ea43c384ce2f8c135422d87860f141164be59e12423c1954be380ce07425efc28706552f6e02e82d497b3137c1ac87028c13182428d4bd58d1a146a5e8c22721a12f360548246978f02a47834bbf86a20caa5ddc111099605825dbc5a922692ece0cd821c975f146c2fb81cb05c92e8632887b88bef19fc344851a8be317c42fb851a97370a0c84e4b97816e10445c9c4d5081d2e3e0d08b8b844609122f9c5f30bf2146a5c3c6cd1ef518be268862e97070d241b04a978a9e2a5a150c32d05412d761c88fda967701648534b2b8686447a589c4c31e0104162a581049617148457840fb8a5e03ea584c32f22052bde0198e8e906f07bc41b4aef80ca410216bc05521d9037606e82d6952b016482f428182fa0a021dfc365077d1e9e1b287a6951b0ccc2e3481f899a207a3f9c33f0fe51e2626887888e8f13443a34559866e1562281c4db0a051266259849880ff018c03f4a47897a45aa0d4c543035128e62549120806b00d48324a3180923b9a4c4c06d1c811dee0f18fb085a713743bd42ab8a7e0b4a0a4c2ab0291043e2a0810e91fb12f4374484980de212247dc04b1f1523e636781430dda17442df849b0872146a47bc3451dd61d04266881f02c219b4081846a919b128420b84e88b8f12bc2e3486184ae44f240fc3450de5206619b84b10eca3bb40a8910d1de91ffe25480eb066e05423fec1c11fad1fce26490fe8fd319fc34485ba8f77134c1a986fe8f130f04210840e8ef70d54066816a8eb30a142c24751898620f23a7c5fd0e1602d23a5cbe517c6126a3a4c11d20c11d1e259842109f518fe7be81608c5f10a4207848509f518b6265810b02c118ae2738f790de518a61a790ee8beb137c1ac86fe8bdb199437345938bf602d22c6c31f032609122c2c26704d6) (ReplayFast.packedGroup 6 0xad200dc01b002202ba8aec1d703da36728a3c17f228d2ff61228bfd048d453e25e86ec87870c7c14183c29d630e547584bbf828a2efa688cd1103ee07ec6725149808a0df28a3c1830489178629f85e0a2871f8c33c4edd9402104c4fa4bf997f2309c76e51358942127c4fb4eef9dde25b26d5cf4f06ee1cc42a082ba9b331294250849f149118ae262862a9aeb35d46d581e303f236626d5cd751b42077c6d55033a066367c0eb8d92a06707b40f08e6a8e8b05fc819415f898e1d140af512b936a2eec4de4a4d894612942508a4c801f003c00680cea0f3128c252849f14a140ce0c082129ceb1d945464e6d8a7a0dda346c3530d1a42f26cac4c722ba05826c6c6d1050641e20facd951cea39b40ee81f51b1939d66ca81fd03ce3632736cd8f03d2399a6cacd951cda07640f88d8c9cdb3a5c0ed8daa9b2b39d473681e51b293eae2a585729e970e34288843e97ab3c245ea832a992f173c2118c969ddf44b44c04b678946128424f8b669dbb0564010848301c111462618450908f414c8088bba84b30d040a0825888f33bbc23c81291e9511e64e88a1908f23bbc84e8fab132a2784178827f20660d240b68edd12fa06c4423503393c209fc4ca82f1137e06cc76ec33f02da3b744be4fc98a7617727d5ceef132a26ac0c4832d08f205b44be909d13c209fc777899505e2327c3b8879b053e03b4502413585e204d223cc47902e504d613f80e91f923eac0ed81349f9309fc19780e9193e40cc14f4fab868a3b760848fc888f33bbc4ca89d105ee0d2c4b18eef132a274450c8edd1e960bfc4f08fab067e09fc10f822308f206244d54f4b942a26fc13a89949ddf3bbc1848f4a9ddf0c24777512196563c2c5db4fc99f92327a12cceeb0f421e940ae8259059d3bbe7ae8a1913a221e450a89e1067e09fc76e897d2242285c1b08349137e09cc4d58173097a23f48a8853b0b820bcc0848c9f0ee6434c3d18a050a360b3c076858103623bbc09a51219dba25f42668361069226fc595884b1dda447e51c8a04a23714ec8a785d8a1e30cf48784d0580ba341403e50c98a8619aa795d1191e5532ae0ca8caa9c830d640a186d11e1239020d6d0c9035a14fc37351198036005c06751178ba6198c373510f8312365a7dbc33f1f6d417e1a7905ea21b062417b8e7aa21743e489986e6826b0cfc2668109026a0582883c68b024542761a3909c909b0d544265103808e090a87fc11d05a541360bc904d037143f633e86870b7920ee2b2883aa1f703b48a950f18ee61e8c651424f849e1cca877c221065a1cca876c5cf1799328e13f82f31945439e19886e0a1b7141c29f8f3ca1b3406c5c950d785e60a8a853c347214d3c662378f189f273e4c33550c3832a430a869c65d0dd1434618082e4a19f14fc2ec502f865e40bc82942d185e60b42863c76516111e6619d90fc88f303a4197813f20720a7c23c87988f671ecc5845039865e03a481c8b08a187029c121418b869a1c3c0c5464b8c9610ec14750578692415a85ec28b05c93a162408e84a1770e9c03e443d887a19327bdcf7b042542e6369828d065542de00d8011015942ce00d80ac87330dac1cc4c259dd61d046124f138cae12a40768f129f6f13247db50b186622eda856d0531e1e28e207cc5cf01f142a60bf81810429429e38d909d85fe0d8284dc71b031540be078902ea12b0654053824aa1271c940c5508f8a0e183a077c10d01dd214608581368ba312e42e8423384662142842c349031517462e886630dc932061a98c80a10312e408086e90b7e174484d4f5d868e0bf41b0476b8ab6146a383c7070b25171e13f876b0b8d1e663ce87988c530704314826904bf0c7c12f4bf7869e070417e8bf70eea213c40f913d0cda17948a34bf785fa0d142668aed02c202dc0818f5d0c511ff638786fe8df3057c08191490ffa1be45fb4c0986a630227aec31f0ff92fbe1a986850e1e2fba65dcf5d0ecd09863858cba811f0984047507584621e92836c1c11fcd21363d087a5043e0b4c066810304ca06c416747398e1e04a2077c33f0cea21343f940e781ce03bc39c50658c9e1afa831c245008614e40d650618e2604a282fceeb0e82313418f8c24a0af088c786884b0ee2309282ac4b11611414e19784ab01e20542825c4b101e244aa786c33709621d947768f0c9a830d246a04c25868a30926a0c2231a812eee19e8bba9a8335043068f109e1b156478686dea093088c823c3551f5541163b28150a083012c85950398ece1e7414f50338f3a1dca817c7b30545349625883371a4a1562811c0432191408602180410565182664f90111519180e3018608a0370e0421950159f1a3f12802c2b7008e0ad2801c1571d5d3ffe266834502c12bb61a28aec9ee33f1401e82b29b473f8c03e475783ce368a20fcf490ead103e26f80cd05a60f043068f71081e107c7934ff58452027c7f44fe7819a3f9a7f8c5e5016e09a27f3c5ff04d13f9681b82689fb714ec2ed4fd981ea069415d4e8b8af63a2a12fc6f904bd3f5e0c1818104cd3f2688d82ce9f8b0acc7a681aa9f7b14fc2ed4fb78cea1bda7dac2830cce197c5d74fb18daa3ed212fc25f05c93eb6302860b0a3535ae28785da99971d046b586cd067a0504775874115da0b2405b87a5043e09aa08cc2b5008e332a089c119022600827d5c0cd05a6))) (q (q (ReplayFast.packedGroup 6 0x15d62ba8397214915d62b08e711a5d0abe70886b3004e1fe4402878d0e9a08340ea91a3055e0ebe1d78397072a33f21d7c54f0ae60ebc3118cfc875f01540158076855f384435980270ff22014106854f2346075415783950ae90abe8d181d5080639c4687402780aa083470881d5004e0e5c1ca82af060e1dec3aa83af0096100c687404b809623ea1d7cd2f081a304a025c04b064e0eba2aac51f0a4235a41b98d32855f1d543cb40279c220aac157805503aa083401387550ef6343c2068c0e855f083401382af101a1d340159186855f468c0ea919885571b4c36782af219104f6157866a804f0154106854f1c2207543aa813d0aaa34bc31182ab055e0ab46b98c530a42009c2a9c5731fa2461a155c0550eaa151436a849706521234243817f055620ec6bb42ab80aa1d543bd8c231fbe320c03482ab17e2399440842ab80aa0aac0468d651eb62a5c06b880d18a61d340138076827b1e2c0258f588007015420184051ab2306c2a987550f1a04f43a680029dcb04b4625420d9c22083477243afa1420ebc1234ee59ac21ae469f4e1180f2300410d4c87871e3c9a603c133189530060bf85390ed71b54369876a963b04cc6234095901e405a012c0250a3e0252410c3dd06dd200e0988c7e8fc7015441747979a06351c2aac5610f1509ee2018bb8809b015436a86d30da205fc3c5851b0a3a09ec1ba804d0d2e11742aa404d809a321a2aac055009a31da1bac13118f509ee36986d104f6357434b845d1a7d09ee36986d1072a345c681820f88ba1a5a105c3e7174506ee28f86130ae106de16282cd18d506d668183911a4501e60318079071e42d203cc20b0402083c0ea831d064615543fc807919ca33040da8c7b036e3fb41d58d5d05ca2c746dd41b7841e01e469f41b580b60b0c3aa81b70fc6356203cc5550ff2082c0ea8079036a153c3bd81bb18ee016c77287551816103467641bb8ef6153c0dd8c6b18023fb464382c5037209542068c828377153c7728fdf1fda33d20dac201007a32f4031837480f30754100820b00f2201c79181b50a92153c13d41b583aa15543fc86d30da206d43cb877b0376384412682bd10061594234869690070af410588031042302a401c1d50aaa1fe47e0882118511e5e100803d00be32f41bac3ab00f909ee100803d0daa1b4c0bf878b0a3632d42a1819b199a00d47e78c36836b075410085550ff21b4c36881b50aca3fb42348697057a32f43bd81b9049a200c60b41b586460c74100820b05ca0c9c1ba8f6f03aa0804105855500f220243cb87f9007a06d413d877b18520b14605427b84f632e41d38f9884f70754311827a836b06d46034f6f86460c74100820b05ca07542aa87f90daa0c9c369817f1ede09944da8c070ef6095461185610f16146c607853f08063c5c60f83d51825301e36a86d302fe301c12b8cc90ac21e2c28d8cb50a7e100c78b8cc507aa32e27b7c323063a080410582e5064e0dd61ba88208aab2014105820103aa01e42aa478b8daa1b4c0bf85450a35155610785551aba3fb469f4555841e08041058f6f1a0e0d8c6608ce503aa1b54369831d064605fc3368555058a0b9458e851b0a3a14fc2a18d551ab619048268d590f161f8e129840d18351e2e66082c50aaa018c0ea81b90f161f8c33c844f234a3e42826c2550b2a413258eccc1058a0c9c18e856104ce356412a8b1d234b0eac69f4f6f9982339436a8327092e1b4c194848d063a121c191817f0a8a0e8441d851b1aba0b942b082c504ce356412a8b1c80f300f436a84970da60ca4246848702fe3db42a2883b0a3615242b0807908ce15e47b786231aca07346974f6d8daa0c9c18e86d11eda32c466c854f209e3ebc67686110c4615843078f3119b93db636a86d302fe3db428d85490ac246947b78d0ea34b148c2ba50699aca413c6854f6d8a7e150c578854f198a333430f8f6c95e3119c8348d6880f333d4578851f0af2188c674807919b9468e29185211a2546861058082812f01640f18253012d13c6278845aa33f1c941828b82a33b105c2d48780a337466c50d85b113f9466e2d685ab13fd46662a78574812f153c04b519781d632ec74351958bce2e1a8c8c3350b561e02893c4b5224d463e0758d67231b3c7c3a847fd869a1ff28c5c1091f120bcc7b15023855e408a6cbcdbf026638f2673cce703ca07646cb4811804a20428c4c69f0d4e1a94754518780aa20460f080768feb0f7401888110fe946164f8841313f902be057836093d310644f4518386320d828c0c14f1e3e13927fec4b31ffa13ea8bec109067a36528bdc7210dd140466b3901102c11d6658490110c5903be13f80ee850f0a1c7d68758a2cf129424f895e8b971c7c2e546fd86ae1bf2882c46d02e520fe51c8657107d1816197815081f70d0c3154033806603ea21ec32f22cd0a36146843c84c718141314fd7864a441400448f9897a23e22c2cfd70b091e062518780a24701b489150b9828e42e28b0c4c522c2139a6ddc45f22e136c66d883911b7545e615a90e105653a4619a86dc9b4b0ccc0a94d719ae23a440f08da49ae307dc6b85177898a131c4c151759e1e44b27eac06b1fa944ae895896ea2e74074159517180da0e328b7c015001a02aa8b5c5690a35151e33381a10a8d168628d82270b41458e283838ca2c344243f540af862e) (ReplayFast.packedGroup 6 0x11bc5d38ae515c22b8c262813108821f5c22942ed9a760bb43508d3685db2c2c320854d100a0bb454988c90b4a1cb2176c5a70b62234c39642d78d4234ea157cf23100e187c2b7426f83f2337212dc543004a06ac0d4803d19ba07f45d3420f8daa1b3c867420d8d4218f2105cd43102e1d2a0d2c0311041039e5698acd0cae2aba072c04721b903460128497090e0fd440b83f280f30e3c03c80d101c901e603c8c01071e039c1f38d0681cf01e41c78397034a07ec1f380e6837f165430985b681cf009467e8d0301ce344c0df8cb5206e212415e8403089e11746878d170a9639c4320880a837f153c2018d0f1ce220143fc82d70835069603c838f07ce340c8d180e78d5a347a072c079071e082a03cc17f0da61b5403c851b0ac2152423080e507220e54291838f01a22e9c5cc8bb9080a2e2430c81e3101e1dea070cbb917320c9c18e826703c609ba068c0251fd501e60728391072a0e3c012804f1fd62e9a027c5430a7e148c1b1831d06461014068804f00da01bc0318b9117322eb45da8bbd1712153c2018bb90b2a096c0708bc10d520b8c03c40e182f2190416685050f1e06fa068c507080a150c29f852306c60da424b8487071a100c068803d008e010c0d28bad176a2ef45c48bb9171a05645c283fb1b7611742a5859508860f740438b91178229245a0893100ae1904073850481a3141c1c68403080a150c29f852306d200941938497091a0c74243817f01022eb45da8bbd17122ee46dd845d0c26152c2ca8b9102d62f0402b864101c202441fd80d1085205cc5fc8247034d03862838405071a36ec18e848d02d605fc1068429004a0c8c249817f02e6055c0708021013a069c1828eae841b13d421991050646124c0ab809f211903465c48363064e125c5c2809100620f740438021126a03443f04081804a0202072c025180203945d8838f1fd503961c9838f004a349c69f80e5033a0834107426f84aa2a72107cc7b0d52357481b8cc1059a0c9c18e8403080a35641378c1b04b601d454e420d8d520094193831d06460bb40ffcf31125d067622f90e281cb0e3c0128327063a0c8c67282af190e01b47a3845f1aba3e442b49123080a3564660826f18360794162825b153901e636986d10aca083a013d03723262122012c327063a0c8c03c8027040607fc012838f0ad221243c5819d041a2ec41c98d2701ca34fa106c38f109215a4193831d06460e541c88bad01ca2e9a0cec38f109215a4193831d06462e8c683839719fa340c072cf311b7611741cf402582fe009c230819b033a150c29f8569041a03941b681ff0406075427e85750b66159c01245b383aa009c10181ff06da03940bf84610a7e150c1068569033a066c27e82af86ea3392012c2af004a200a157cc6b00a60abc827840319d900960128131190900962bc88071e4600d40128131185e41ac5e7457599ba04c463944fd89fa349c6998d2b1f9e187c62185791e2a00d227ecf4709f9159e30f86190806359227ecce11f9e2c72106c20d01ca0db401381ff19fa33642b4813118de3d1c681441b880a303a106c02702fe13f2072c02702fe03942a1846081cb0db401381ff040607540bf80e5041a15a4230878b0a3a06740cd841b0ace18742b988071e46151466c813118dd159e6838c7b00560f54029873a88cf18742b988071e46151461f812d18dd106e0ea8fcf0836339466c8cf1187618745f9441b8c42106c3e4880d08ce301a20dc41b07aa04cc61f4545805641f2106c02702fe083427ec54508c1083610680e506da009c0ff81d509fa14fc0ce819b19d2342c6b48af1100e3c8c01a8131189e3f3c63f44fd804e05fc230c6d50da645aa106c02704061b54369817f1aaa15a423040e586da009c0ff82030daa1b4c0bf85490f16039410684611aa90836013820303fe0db42a4878b02fe039436a86d30a9a0834230c53f0a35083667483b70262350c1d78c7e81cb18840728cd91a0e153468b813118de11a410640e589fa00ac1ea80e486db009c101807903aa1b5424b86d3090e05fc5d885690f16146c5d1851d0a7e150c0cb819b06c62ed45de861f0af2201c4028f2310362eb42308bb908062e9c1f9907d07aa00141b685670aaa15345e286a11781159e18e86cf0ace424c5b845678cae169c57a455590262e842d9446197622ed430f8ba3092e121c36785e50a9616542308ba70c6e0fcc1ea8b4516e2195c1b64461880a422c5c441918daa1b3c7de85d904820f345c2803103210ebe230820c855f00ac472420d8da61b442b382e10d2d009e03c81d51c2208340138b99055e32d41cdc395197a1acc66686a919a22c2c403880d1e461d340158035186e011c15680fd01ae319c1b9c05300ed0abe03c80271732384410681d5064e15141578cb906e643a4123830711f50abe3c5856119921864246817f0a8a121c36a8497065220ec6688397197a1acc1ce8ccd1e9e2c2c1e6804ba19a2022013c02700f238445d686b91789009e01387f9100a1e343a6820d0a9e38440ea86d30d9e012c157839b0a8a04f43c585750aaa0e5c833439b855e0aac8d183ae855f0abc15591a30a9e46642b883950c321e5a157c39b07cd012e01387f9100a1e343a6820d0a9e38440ea86b3055e1e2c3aa8575060e012a3aac0550a3e14842aa8d69072e20441ce901f17e9)) (q (ReplayFast.packedGroup 6 0x11842a485611982356412a8104806b001401580711802000c2088035077a034403c85231f2e3c8c403802300fe083c04086111f5501fe291802300f201fc8cc8cc480ff008c002807902fe11842a18d691616012e1db86a9075e200c6744035800610440688079004a2b2c011cc01000a000c20880d10da605fc0fd81e11aaa3304107838f0ad216f2002cc0100061044068802502fe00140118035176a2e8c40b853f041e02045c284610c22152c03f8b98806b012c02780351a860206001841101a2009436a86d302fe205c29f820f08c2146c30885490ac22fc4664807f83c62d72027c6d50da605fc6858d0f0a7e01362b0851a8097000c20880d100f205fc30b804b1a1614fc1c78461045e32d40f182551f65012e2a580030c2e01e429180350ade201c7918f85004a125c24684870926082a01ac063007a00943db4023800a000c20880d100f2009436a83270da60c740bf8d551a0e2ec440b853f17d2118428d83d7198215846ac826704aa46945914005804a00142d180030822034403c802517622e8c30e83d50046012c83740239762153c2a68b99178201bc7d48d1115962b6c10683bc800b00f483f4003800a008c0018c01009e2ec2001cc010046001403c8025064e0c7401a81ff0006330201acc0103c205e46604023806a0014011804f04f5008e01a80050046100c1af8d78804700d400280230a3e020420183a30ad601e4012831d064633b40fe807f1e8e009c1718c8319922af4163804c810300d400284031a8d01fe2b4856519921f8c6bb4035800a00d4027c03d00c60e9c0404035800a152c01186130a3e01e40128327063a00d45d181fb0ae620143fc804f03fe32d2027c255025500d6002854b0046184c28f8079004a1fd40c8807f170a408c5de908300f2009401a8b8d01ca2eb41d1804e80ff01e4309802503f601fa0d1c2ad21e506462b58d11004a01e400280230c2601fe4cb8427131900c63da9186804701e401286d50da605fc60080231a0e355440b853f17d2118428d8031198215242b08d5904aa041403f8bb0820b078402a8f048047100c0128327063a008c0ff802503c607ec5cc807f874e3faa011c191020a01e401286d50d9e008c6b28fbd071e10b44c6402380f2009482788071e46008c0d1802b00622ed403f8bec8347008c2918079004a0dc40d181ab034e141c2a18d69006a313c6a182ad07463d1c6748803009d068e03c8025090e011c0218d43189e05641d180eb1455008e03c802522720e3c011837a832301e40128327063a05fc6858d0f0a7e118465a826704aa20c454f8055074e2e8a082c0790daa125c194848d090e05fc0829069209e14fc230883b1eda35dc1558b0b1ae5041640287f902fe04146b2853f08c233243bd8405184504164038f230a4601e40128619020a2b441d183a71a8614fc1078191079a00ac1b74105900a1fe40828179804a04f6193831d03fd04160128327063a099c0828631048e331403f825502562ed2082c079004a335412a812b153e0e9c5e2400580f2009436a8327092e1b4c194848d063a121c36786d102fe034467e8c011a4e06a40028d2b0a7e17642de8461107615242b08cb904ce34dc69781e304aa413c5558a9f100a0e1c3fc8aa30cea06e2002c1a9045e33f46008d270a460d8c03c80250daa125c194848d090e05fc2d1813d1a66001466e81791a5e1654309854b020a201c40288130b6a18dc0fc88d90e5a19043298d37156e068441d41799802349c30f81a902fe1b4c36a85610a36068c0d08c011a4e001466e81f9027a34cc67e8079004a15e440388051e4600d462181790a9e153465c8d3700de3cec639813120562e9a0bccd3319fa3c8c01a8c4302f20b5c691417999ba349c6998cfd0a460d8c3678d370c82069481b8cb902f220bc162872d1e2e169456341a5863a0c8c7e782e6800b3004693813d1a6606a41178cfd0a462df403c80250d92069465c903700de13fc15e82db18e634dc320854d000a34bc7748c130c3e015c2b78805101a20ac3a68679089e3e4469183ab174e00ac0fd8076800b1534320852306c6165430981050bc6201c40286f10dde204c79187b9105606fc2da817b000a05f433c83d107b61b643f28370834b04f469981a919fa034412d81a304de3004693852300f2009415788071e4606945f0861f012e3fcc60942afa33207a483f8ba684df3004693854f0a4601e462182af0069096e6008d270a9e05e4291836300f2009436a84970da60ca4246848702fe20ec072851b1a6e310c2b08641006a13b4697413d9802349c67e8079004a1b5424b86d30652123424386cf02fe150c230883b0a3615242b08d2f0c2604f469b8cb90a460c741918cdd05ca079c1628095157a2e9c1d58d22835333f46008d270a46034403c80250d9e0c8c0bf826f17c20e3c69583dd034a3c8c40382ed1a66150c6b6825b035243e42308add15263dc465c85ab152e2e9a176ccfd0a460f741b1836d19ba0e7c0fc82ed1a450e7e3678add16be348c0fe83ab174d0e3e36a86cf0bc10db669d86b91a4509be67e8079004a010c2ef81ab0522150c699826f055a310c39b86411a6e1a8c69d426f9802349c01280430356150c69988171a5633f4291836316fa034403c86c90d9e1b4466e826f1a460bb45698ae715ba0eac23883d107b6) (ReplayFast.packedGroup 6 0xae63568d3e83c733947938374837f2fa480f8d5483770d7c025419d8c32351a0c6c00303de078c6474177975a0e5c69140bd83de075c6604053800602f40298ca0817b08dc11a8bec80ef000c1938243203e1102029c23917a5013e0eb81ed1731012e0018cad00960ae40f78d6080971cb46a8804b0d763582025cd510e6e35fc3968003195a14942a6804f18c201dc7a48807009634ec311857080971cb46a8804b009e318403b8f49100e1df43cf87371afe100c6bc80bd07d6014c5fd40bd8a9a000c65685250daa1b3c2b881bb0c2241c46b74053800632b429283cd07d235bc11d81be809f000c65685250096354424b8487146214f43988d6f079a013c5fd83f9047606343be879f037e100c6bc404f80961cc402783eb1a760e5c5e280632051013e0018cad0a4a012c6a887371afe1cb424b8487009e014c64580bd00ee3184518853d0e620fe4800902902ae2f140428029213d02f63bc8f490ff2201c7ef8b0b19aa35f403fc1810a82118203bc003195a00cc3598d7c80a7354402587371afe1cb40018cad1b76141c3598a311afa31845858f510065013e0bb8bc5009e322c696804b0e6e35fc8708d7d0e622c2c20283eb101a30ac6e28bfa809f012c6a88dbb1312100c2838cd5080a35e473e8c2b16762fea025cd510e6e35fc3968d1f00fe013c5e2804b0d763584029819d1915014e0298003195a00dc1b940538a9a000c65685311d7d012e02582b91ac1012e0278bc51a7601fc0018cad1a3e14c401b8d510e6e35fc2a6804b0c463ebc66a880d10921d3422f807700a6322a027c07f1a3e018c05e8d6102ee34ec0018cad009e40a45fd417780c6000c6568403205235e441b8bfa80ff347c0018cad057235841ca8391178a34ec03184031af240a45fd81770ad2335430c825500fd05de0318d510e5a40a45fd87371afe000c656803706c605dc6dd8405191630ac02b903518c2034c043872f0f0e3f7c82c8cd48573354435d872c817b347c6a8872d000632b419180630422410c3578c61057202f46be47378e5a1aa46a8472d863a0d820a7c0eb029d02361238245011a3cfa378c31f056501fe0f78235186101e603f80788ddf14fc58646a39792001a34bc0111fc119661418c4c8ca719b458945dd89be177231bc3450ede18b2318c3470b4d18a617c8f5e8c3b131459545e3868646522f0c3491e21148e64a852303f63a322eec7091eed16d61998e868b671c6c2f645a785f2432a2d2c3450c5915e618491288aeb128c748457386be08722b7ceff03d607bc0eb8e968acf1c942c486c48acb162431d45538e4a18e22a4c73d0dbd15168ae8e448a5312a421b80ed107d148e0f681d703de368228fce6703c2363a28ec3091dc514166e583d71c05140674681e31cdd13fe19f8b8689fb0b4421e44ed8e120f8a233c34522c1110e8ab915482a70ccc11c81528883000c1938244885b04cc70343db894a0f6a213c4a322f9107e8c2841713d1106e74380eb0ebd0fee0858d9487e739d43f643df86b209b21eec0ed23150f6e2728f1f08790f4617a818904fe40e21dbcc2106c10e9e33283a38e3623f21cfc5cd148d0e6e2e686e6871f01d409d43878b9a2e2a1bdc2f921310dc633282b686df0a0c1a98ed686db0a0c476432985060be4176c34705c50b5e2c4863c85a33c7c23a42af86864582156c0eb23010aae7bc84e284fb19ac363427b84fe412a137c3491f4d02fe3ad80be84cf107c05f425b86a618a2107c8270cb1083626d87fc841733ac531412b8256359a0ffd175151907e60bd817d0e6506e63f687650ffd06ae25883df14c506a614182f91031069632780c6834709fc1684191866e05e63b28eed19361562095cf0f14c5041632780e3018d03862cc859d04d50346283850f0bb9025e54a85010b6d0206797901c80ff03b40748a2c80f32acc0758a2880a30cd42d584a30dbd013e1eb827c806b0fa429d83768063166484785d8805712d48bd4025846e07ac7cd402383c607e4658400597820b14070400380061e2c1c183e7000705fc01884610a3a008c6008005000601e40128d0700560f541b78621204d00960118005000601e401285451e46201c30e8fdc804b000c011861d00620094497824d000a01e419181fb006a33647d9822f04722f7409880430bbe3abc0ab901518dd00d6001800503f6008c30e817f0062118428e8025125e093481b807909fe0b6c68b854d1f66119c11781a28063008c6008005000601e4018861d0a3e00d465a809700aa303c419840d1a1d00d6001802300f2001460080310c3a15147918807152e07ec1cd8f6c8063341c660802b0a520f54018836e80473004002800300f200d46858d550056148c0118cc5009707a42a786230aa5008e01a817f0da61b540278d650ac2146c2a18d69000a342c0158c011aaa01e40128ee90046307c02880770e9a2034585804b1a85013e01a8c011aaa000c20880250bca185c0118637132d00d601a8c01000a000c20880d100f20094369817f102e14fc107838f0b7a11842b0804f07ae2fa45f88bd70a461e12027c17f0a7e1184600800500f2341c0278cb500aa20c201ac003082203440128327063a05fc01a8d0b009e14fc2f284610046099c65a8255154100d660080050006104406880790da605fc01580351aaa14fc107838f0b7a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fc784828506c21c7c3948b8f0be63cb42c280a3014e2c445fe8a1712c6193c2d18d24818b01fc77e83491df6088c7818243033e03d461380c503a103d61118243069201fc783853f17be3c247d68f2d00ce1782056c22300fe0d2405688011fae0caa037c06900de0992056c34900fe01041428ff880ff0d241b083230d9e0c9c36a8003000a0ad4159807f0882090c29d8157070a467c35686ab0bb20eec1f680ac80ff0c8c00182b3056a1b5419386d3069203d403f826b04ca199c7dc40f58646000c15a864f05661b54367834906c23e543558fdb0cce014c1dd83af01ea03cc1f4818106e90fa619383e917fe09921f4c6d50da60c9c7dc8bff04d50eee00186d50da6085485481c30a350ebe07186cf075e366c68843af9532031c51343a3842a0dd62b788ca815b366c1de4015802a003405643738bae2f32165c6cb09521ea2163c4c300e50afe2eb8bc68573193c1d14297898a127c39e8a3884671a0c32e81b5046509267fb8448847f088c1328f070dde090a11dc4d30e2a0d3437f423389ae1bea0f6c4bd22a223f409e8fc883d7109481e41bf9ec605820ddc36b1c55039e37f80e70e0106de0858d44836b181c1dd419d847e0caa0c7c6e90902122437f8f09075905de28782fb050614442838bae827b434c88b8f250b82146a073c55f1f063c9204ac6850f7501362cc804c80e7127c27340558e46162c31d404b8ec620e42ac8a630126168c24c4035886e130c229402786461b3c00182b30cd500960db81bf1961008e0018cf519520a5c6bd4005804a0014350804a800b01cc01a81bb00aa009c2b58003042a039c09e80830a9e008c001840d000a0e5c66e8e451a5e34dc292861901290016001856b042a0c8c18e82e5000a2e7209eccb9072e020c5cc40e7880a01ce01a81bb00aa009c012804b0d421ab4193831d04ca000c2b5821506460ad417280230e4e1c94073813d1962323c6668297156e2ad420c8072827b000c19182b50d9e1b4409e8cf518160b2c1298aab15522a9455384a30c32458209ec003058a32a46bd8c29052e094c54d40e780060c8c15a86cf0da22ab45638ac9158a2b0c198861f013500d601380550ad606ec0018215037601540138023004a012c07386d103760154013802315aa1b3c56980250096000c19184a3098a139c3f68eed0d5a0ad401a40e789ee2b3a04dc4a3098a152203fc04121bd01de0b28d0480e71b3c3688a9b156e2ae455d8ab50686128c8ca4037895220fa013c025037601542b4884900de0c8c18e8dbb004e11741738e811b760b4c2b58003090e11b410e903500fa00e40ac81728053035c6ef402580aa000c64c81bb19c22dfc01b8025005206042b586c90d9e1b441918461109214f42a08d43056a35240f58b3f167a1b64361868b0cda3c9c7408b3518ee0b4c5c5833f057e299c5798233103d00de0128029030201540dd80031932338468181f308c200dc403904f1a8e100c8338d22806f000c64c803719c207cc2928f490136063c0f5853b075d00d65578a39159900960148055037600d40da840319c2009429080031932340c6a381f3006e152c86a8f49100e06742b84035837601540148ce1004a193c0018323056a060418e8c9903e607ac230853d1a8601dc11b861f151e424c57d402599c206040018c991a92149403f81b51a0611842018037080a14ec6a38c171a86152c3098595211620747a48024805301542b581bb0006008c0f6821901ce05dc65e8ce100522eb40018327092e1234243832309260e5464c8d491a06150487080351cfa0acc6238d4304921d2c14a823b151d00a600183230c9e0ad42b5821900460c740148b95052e04f479382e317220b0c556402980060c8c32782b50046326401481eb21aa01cc3bc8f270ff237dc63b40e780aa15ac0dd800303da086401186cf06460ae415a80e71a910ae6025872500aa15ac0dd800303da0864368802315aa0c8c18e804b0d320b9455e833f0c9e2b443688ad50d9e2b4c02a804b0e4e2b3c25182b900a21b6c54885a308810ae6262883910861d043e286f50c2e13a20f6c1bb000601542b5905a83d707b467041bf858e319a039c323063a0b946708cbd00e6352a09ecbc100062e545ce831d06462e64172807383b201ca02ac05500960ae435a86d3009606ec09e86ab00061b5419381bf06e614cc122800303d6338464c8375075f08dc6a14375951e07b614b8d4883d7000c0f68b9d03d62e521b9c6d30daa06fc3b585130e4a16420f6c00303da07dc64941bf8e8a06fa14cc00306e6324c652829918650dce62b8297053a30ea15cc05505723e64009876b0b0e020a15cc04b0d6a012c34f8493091a11ac80641e383d6075c65841bf8b0240fa09ec0030646018635582b480ab06ec02580030646339402a813d042a01840df81e3056640a46258003193a07ac19384870d9e1b445f4824302b208d457b8afd15fe28cc3bf812f01d612c44138d3f18f613dc1d78af91aba131427387ed1dda3bd4297865a83c70154001813d218a08520dfc055000604f410a8061193a339414a9035189504f604180558006327467281eb06462ec410e802905720ad46ad829721aa2abc3bc87f900aa06fc6838393027a349a0dfc003193a01dc5478237046a06fa02acbb10006327467281eb198201547e081e31ab9) (ReplayFast.packedGroup 6 0x8e00f8305030205fc2b7885c803f008c1a58859003e008c1a68884803f007c0118349004a013c42f827110b9013e184829c804b23841a3834911ea23cc366814102120094014c7711ffd00961a3834911ea0bcc13f832d06721e6c1508732803f008c1a48347069a0d2c19c8025003e23bc4a589151186249c0298904803f00a40118349068e0d3419c86cb00c20504263801f123223c449589090662088413f87330ee23e2200fc061009e008c1a480ab11e60d1c1a488f50696006400f812102120bcc1ad8e54815700a403084c7009e128c011834706960ce40ba8019003e02ac379913d0c8215442f488650caa048405e88530fbe0fec8a140bd830209540848e4a8167095c12a8df881570184011834719a6219a030c023069622ac32b88b6809f0d740114029809e008c1a48347069a0d2c19c88eb128e22f4492890300a6244a012c64f0e3623f4009801d00461ba425c80b3093a007c07f8349068e0d341a583390052009448c892b118a242449b88a312760cb413f81410442055404c80f10ec62f2c3d24025803e004c07f80611156242c4868893013200946d240618d9a0cb403088b3116e22bc454888902aa09fc1108e8e80c30cb4366814100c2226c480891f126608842e3406182820cb4366817f00c223d448e88970442055404c80f10ec60a4c6e6406182820cb4366817f04fe014c44888ff20a603c404c876320ea3732029c27f02821b348778771193d00a60118347069a0d2c47888e3114e239c474888f20a600966948762804702ac0118309004a00a402988ca805302ac0128061009e008c18482ff0052014e0c0817f050d00a636486cf0da205fc46788dd11be235c4688331094609fc19f8b81195a08c411b87a51ea500961af802380c2013c05586cf0da2145c28683610e4a176c01180bd215209ec46e88df11ae236c26285ab2322188c6aa40238a2e143436785db000a060400981850d561a7c2c782e5031a014c0f188cf11a20a6401180290049078e13b887c831b06040bf88e31196239c17881e3192501860c2817f031a0c140308360850f33540eb8cac831b02ac05e885d060642a205ec18102fe063405e8c9c84f706040bf83a28157060c0c280ab065509060c0817f2065068673b82351bc902ae0098019003a050c0558006818b0bfc06240f589a20902062c1810032007c0c28347018a0a1a027c865003e004c0b880f701ea00640d082ef06b60c2417f807b10aa03a402788dd11aa09ec468404f8302060c0c2817f22fe0cac0278c328343007c00980f700320a7403d82c3113622340d082a88587004c00c829d00f603a442e82a9830205fc17b851f03ae385a14ec181002600640bf8f7b21510a6e2588758852b10c42b242878302061417641a581d20692142c6750345093e26883fc84831c8c1fe41bb84fe3c4a0d0c0eb01da224a07ac0f508e20064289846d071903d607a871922a2219425a8013003e03f40ac838510e61c6425a903d07da07ac076886f037621a207ac8650026007c07b81a110e61b3c0c1818501e23114195834706b603d443341a1803e004c07b8865113603b43678183030a3114195834706b603d444b419f885613ea093c1031ffd03d60cf81a11126049c00f801301ee03d40c18019030a0904195834b024222ac084835d1ca909061428c3a8343049c00f8013033e03dc07a81a10482093c67c8f08849f09fc0c08019003e05fc19c834b06920d3409088891122228c0a08109193e1b347008e491c861dc414d824e848303a400f8013033e03dc0938e270343007c009819f01ee03d40c1818503420d7419541a18a1a14640138298824f007c0cf80f500320904090812706963c2414382f303410a1e00f801301ee060461b82c508d2316a120c01f0026067c07b80f50302060c0c28241050e0cac19c82f306920d2c1a688f31156246408484cd193e37fc3ba82c5109e095437b4287986e0b0c617424185e6067c0d0c285112503d60098019003e05140a1819f01ee03d409081a1048222ac4498109185a0a16075890e8483007c00c814501ea04840c0817f048232bc6488c6918720b3414e8cf319de1a6467b4241830205fc120829518c60b0c6464241986a0b0c61641a1803e00640a280f50242004c0a1819f01ee22bc44b890b01d230b40858c45220a248a07ac31b028a060400c801f030a03d20cfc013003e06140bf8d08829b3e6417440f585c6031688382e4815b0d3c111826b02860cac144828b047e0274051802080ff466c4d289ad0b5226ba037c07f1fae0d241118321015a0acc0378bc880ff01fc1a482231e123bec06280f5034104ce0a68d871c9e04cc702414d829a36040988e20829b04bc0968da681eb0d241b080ad018a090415d822317be14ec03f80f509c2067c0a682850b0a028c0669076829b090415d853b0dc63c2414285990c4e05342ec80c1015205ca0cfc26b161a099207ac0c5015a0d241b080f5033e0904602419f869203d4062807f1dfa3bec11182450b1a0aa437680431cfe12f40cf40f5818a0d2403f8efb1e12088c07a81a1848a06840218286833f3f1c00a81d081eb03141a4822300fe03d405080a700de2f5207ac0ad018a090415d853b01ea0d2403f8efb04460a141b085d90a1e16641e185851bde1aac1d240f5818a024c1a4822317be)) (q (ReplayFast.packedGroup 6 0x11442698ba88927078c226849f0992124c269c4e706c60d9c3f587ed0fa61f34229812d088d124e1ce83a11751114603191631f41113624f84c90d9a0d9c1b29096888b06ac45f84170bf623020f1c44d03560d8c1b381e31142130c24f82c70fd61fb43e987cd08a6111c222810d01c603b4327889906da22520f1c49309a6078c46381ab1292130c25483670a3e1144163891b0cda1fac3e984530206043449683510b4d078e25481ab06ce05b445f84c30a3e0b1c45687eb0fa6114c081810d03c622c2228c36708a23c8416344d383560d8c1b38945129a130c24f80730fd61fb43e987cd08a6111c081810d01da24a40f18916893b06cc0de449388ae221c24f84c306c60d9c38288fd22a23904327853b088a1f2c3e98453021a03fc4584457835621ea226c1ab06ce0d940a084cb0216124c3ed873f0eee058418887c1093e21ea0d5c1ab02e2115c226850f113e134c452444d88ae05bc24e844d118d127624e84ab027e14441b1836706ca1b343d587cb0a05113628884570356250c085844c8a23115c0d58511099a132c4a1451188ae05bc0d588bb0992231a22bc17108ad113624e84ab027e0d8c1b384530a221f5436587cd129a1134222449d893a05c4443845782de216c11d866d0e2a0c6c0d5836708ae2504085863f068204a44834457835621dc11d866d09961b2c0a0836706ca042c22b87d50f5212c442b44a782da22ea24ec1ab1272134c0b788b8835711b40d542cb871601f20d5c171059606ac393887f08523b220d5c16f0596149442b813f095e06ac1e6836306ce0d94441849d10b644dc36684cd0b46129a165c8570a4a12bc16585190822133c1b1836710fe1ca427d85fb090605bc43a888710b603ac47b87cb088d1496393874710e11276165887110ae127428c81ab110514461b3851081eb12d407a4521800a126a28fc36306ce28e432b8fa486f30de41bb800d22c5146e21f80170719146620a886a83570d8c1b281aa8a2f12d438c84fa8a270a0c65342cb82de0b2a288c4810faa114a165c2cb10b5143e0b781711115127618d888688ff11c40f542cb859612d4238871903d50b2e1c0849d110605c443b86cb02820d9c1b284cb02160b2c49e889d09621eac23f8763067a025428842cb899605041b383650596143a24ec3810e4e11c444186cb02820d9c1b284cd093a042c49c84a90f561d8c3ff889f096e07aa24ec4cd068a1c9c23888830d96127423f451191321ffc490447f82820d9c1b2847f0eee0582287c7d50925127624e81ea833f12cc0cf450d8b52298a0d5c5a90355140e075844689a7132c24987db0eee1692249c3670216114a226c64f0055112e2258477089912360ab910301f907967568dc303ca3a7a16dc6c305b20b6c24540cf9dd61d0406744898326331a243cb0919f6068a240c36506ce1ea2230c3370f0100de51c8037108611ec3e28072810301a47b0404180820202168c2d10ffd02ce1a684b90165110e182808483b307646d481db1ce507660ec81e51b2507c673581f11d2910ae29d859b05e10b0e29281ef0ae1004e00982c28167004c05940c580260312026c013009906d600981b4827b004c09e41ed802607b2119c013046502b600980ac82ef004c0bb408d802602321fec0130ed5060600981808227004c08943ed802643f21f5c01321010616009818487d3004c7d643c78026180a1e2c0131b21060e00981828787004c2f843bb8026140a1d7c0131a2903fe00980fe875b004c5ff40c38026030a060c0130181039e00980e682eb004c0ba43a980260eb21d2c0130fd10e8e00985bc871f004c47c4385802617ca1bac0130bed0dbe009916486b7004c8b44323802616e2190c0130b750c6e00986ea85e3004c28d40218026008202dc05b201d006680c86e88027004c117801885db06cc725402f810e00ba171d15508863b2c1ca8db885bf339c74c8e7b03b636ba16ec1d91d3d07767568e9903ba39ea166c5e522110b1603a8ce285871c6c84042a989721bb2150c71920e50a7610d803d0429015e16f82dd0655002e02b808700150a661449140852b19fc14582e685270bd41c742878a6a14cc372427ba31a10f2136c24b20820fda12fce23025a36a212bc35304bd061617d818484831c8c14a40278da6009a0cec0030339053e255814e81df0bcc0774231868e18a20f1c2fb06dd0256386809483af170c5e8418d80062e520c2c34f1f69060e26a83c6830317c42d0417f8a66436a0bac2fb18d905a619e8ca281ff0d4c1e240e78e160ea2062c34d01671c24073401d869a1c3c136401990be145c28981810306061407f91470b4600240ba801d0b9a0554307835d10c600640598dfd04a63a8a00ed14702d200740bf816d018905fe0b8816d10c6219c44088590b46042419d88790946131c0b0877110ca3bb419886de803b060c0bf824302d202a40c2817f003a0c148b9417583060614368834d065505a6440818302fe090c04991470b46123c42a41558d9e0caa07fc85f03021784206826e819f2184576402f805e2ba47cd40bd83ae07bc74f4019803200740b480ce8157128c1fd407b86a234c2030c3810009014e2698710809f131c7c4402595da3fc489e40239b7e39840968e3c803f12f40ac4013809e007c182818502fe0ad4009801900f6008c357824110b9) (ReplayFast.packedGroup 6 0x37625c8e7f0782175c24d86450922402c2a08f57002210fa025c6ff0cf60eea014c04b005225ec0f1816f141a13145098709025203720f1c02912f605bc014897b03c605b44b041e3809628342628a13142200a44bd81e317c6103c4d481ff13f1078e50680dd937a012c2628a130bf6283c0c582751325012e014897b00960d8a034c5b10135012e025802902da25ea025c0690e36012a034c0690e1e012a034c0691352284450980dd141e12044de8365088a273a06fc457214501a6508896100d20376392804b92c200a44bd804b01be284436783e313f203745098359016a280c0f18a0f119a1fb43b29053139e19a41e28601031d078e014897b03c6037602580df14220f8c4fc802912f605141c28a0f119a1fac3a08b2b137a088c1aa815505a603345c1826f00d603721c2c04b01be28441f1802912f605142e6839b092626f41118355070e3c1c0aa854300863f1c323838504d5124e06f8a110096280c2e683e313f225841a184930822104c4f684a7139e414c3b187410dea179479944a7873617343348661078606042be86328927037c508804b140617348b3896109d21fb43b290530bda273a240c9610c3a1d0424040df805225ec1a5836106ca0c144e7404b9352124c0258a110b96283c25c86e9005225ec367814504e626f426e83c101be0b4a249c9a922ce25844fc8a8d059b1d947cf404b92c201a4014897b0096078e2c98a12809725840258069941e078c028404b805225ec26e896103fe27e40258423187a1d044de83430dea1794812806906860b3422bc5891ec10b362a482cd0c750d964b090ad140500a61b2870f00510d96014845706ca283c014834d04ea0d84184899289031fac41e4457825226f21b3c71502510d962fd802885930d1436681411dd61d0416487a480971fac025883d141904d6141881906c900a65098135137a0d143668141019e0d9c4e78481135209cc1388a0f1326129c508871f1eba277c13f90ef08ae00a2240c367139e04d44de8a13019e1d8c2568a110902173438f915109262582256c367139e04d44de8a13019e129e41c8a3914050d9e09a89bd1426033c3b184cd06ce26a41398a0f094e28442e589f9151a31f44b044a78fd615244b08171141a01cc5014367826a26f4509836718e2120650785e718a2115e853845686e7199438d80ae86cf04d44de8a1314220d9c50782750bce264c628810306e6115e08489de86e70c0c141837b0c621a64888436786ce258464b89f9095a284c09a89bd019e1fac266817109ce28321b3c135137a284c06788390ec615646b38a631dea024c07185a30c9e091c18f8305056d04d65098457026a26a41b38a0f04ee153c4c94367890204d44e789a902b61c7c2a789932216062485389df024a04247234135826a0e7c507837306cd12061d3813488af284c508845713520cd42408a0f04ee264c1a48bf713be332c41c908500a21462240c481139e1c9484e8b8313be0bbc13f8f131405120609a919f141e12041b344579422284c09a8445139e0cc422b8a0f04460d246128839176e27e426981710946283222bca11142611144e78135094e0d9a09ac9610a9a284422b8961139e153c4c9871b213a04d44ef454f8692426a22bc9610a9a28441a4830506c21c8422b8a0c8a9b0d2419b90571352152466589df05fe417a2a4c4b10ec620e428fc15314c514663938a0c86e70d24266822306e630944fc87eb1199134e1a48223179a30942d18f52894f128c1988349099a088c61287eb107213a436f84110b4617fc2a94493a0a6280a240c4451352014441c8eed1dd60d9464f89de87e70fcc466445782b641da222c30500dd0d9e0b88a0c86cb1dc4425881f1ffe19b4081863086c705bc50643118e4a42720f1c337108613ac7438a028357120422b81e3094a0d9c1b281ab11061b2c09f90970986129a0d5c4810622120438481e308ae129409f81ab06ce0d9484b84931a9e0e7400e84728623115c18884750fda1f3443a845706c6078a188c4c101660c4426984451169134e26080b308ae21c420b870710fd120628f88868623078c22b84a5098e146424084d309ce1b2c18887eb0fda365477587650206042c5848f891282245c494852f8d2618c2240c51908ae131c28f81e3094a04fc4a686cb09021fb441e45198a32115c263851f03c6129426984e7061a1fb43b2801d1d0e24f228cc1e308ae129426984c706220fec28f81e308ae12944a185190e0a167c2f684931a9e0e747aa45258d1618c228fc45703c612941b383650d9a04fc262909686c703ac1b145199272244422b81e320a603c43b387cf06c51446343867d05e1143e17c806e8a071c14720436f89b20dbc0b540a589162e4a04fc09f014a0082253c01d10ed11361c1832083c7078c22b885702da216c366844d09a50d8e1b18367093e111a226c49f10e908ce25e844c83c7215c0f181ab0466221c28184a7003a24fa253c6cb0946007426984a68a0700744a044d386ce0d940a084c7212d03ce21d811501e640ea119c2330e0a221a119c88711fa454429d823310ed124e1b1836706ca347468c909683c7078c43a445189b602ca226c4db01890eae35986b90dd1078e22b81e30992113c0d58363093e11342288cff08e60eac2698b9e88a3078c226849f0992113c0d5849308e6))) (q (q (ReplayFast.packedGroup 6 0xc7c1e586e30ade0b842d3403189c210cc19382e505fa0d1c0488f73003a1a7c38d86b50a66055c10180310149024600284e1064e0b940e281c705fa0d1c0618573032e065435186810796072419582f1051202440b9443b92e2414c4a742e5864e0bf4109821b032a0d1c270869f05ca39a4174828902ae047c2d042ab92de0aac4bb432787020c9c1c5871100f90c9e1af80c31d020d7426a82130436065c0c9869f07161a8c2dd416b943a105c50040c389c20c240b580c3194e0c7c144834b061205942708381075e10cc20f819509121b92061c4e1064e05ac0b6871b028a1c440618fc70876090c00184be864f0c9c0b5816d0e36051438880c3087612fe25f840882d705b438d801d0e921c44377834b09b205ac08d81151f861d240a283c921b200c47fd8441048a064c2cd47118e360c2474081950426189c01c85870dd91a8634880a90d411bfe3679151097a1bfa386c61f1d9d1c1e181918307091c067688e5f1bd63b2c74d8e4518aa152c12a88148dff00642b745578b32155c312860e8dfb3e3c7e6824283930d1c2a940ad84de0724056427d844609f211fc34904463cb414c816b023608fc0e846d98b462c92325c1c904dd18d621986d8855b1294156460789ae32022aeca7f22fa2d4a244c19519ad02362fb808c82af047c0ab42dd8cee0b721e5c31f044e0b9c34782f085bb0ba41738289038a16f214cc0a70531080e17482e70406440214cc0a101521bba0abc74902e6028c0ab8117053102367e1808c82433f8c00a812084fb3c1c31a824483fb15742c841f7957613f451741f3a0c6091a0efc60703ee077a0f8c58f0d8a122436286c704fa150c6634121a16604820ecc3cb03b207c20f3c4950c9507760ee82dd03ce07cc73741e583ca07f46d781e91d311bee6cb8ea885bb0b7474646f9a1fe412237bd10508be0b4a37ac06700ba086a313c1950429175611191151e0d170e28390888b370d2c8438115051e166a206c16502e508fe1118829047e3fa40ca90b9004100fe02e8d0500fa1364053803f212a170c2ea81650819175e12582430bee0c7c2d3440d8712144431341d78bae1a7c2c385810dea0bc420681d68deb10e40b981651e51175e184821b02e605942eb8e810d16120a0a3c1470f051bbe0b9835d06dd1bb687b824a8dd7064c5f58f028dcb090c7f981328baf05140028573032a175a13ecf8104f91b866df81e11d39077e0ef8d9c879707646cf431d8782135434884bb06120d8418c831d195618a407e4091844e00841e580908db7055c09945158a7e091c01885d90a2a060a36cc41f02651b2628886c48d43090c29f80e48d0f446400780fc8a7f091c29f82428d0b3a6c0f08db88d07072408f90308123008405180908c9710e43258c1905e11a0608b8fc300ad16ee35a86ab0b021a0460c85ba8d03192c235838b1e6d19ee13f80e921ad0d661838358853f03b4272829f0e861fda0dcc1b900e50dc63328f9d06e119de08f81170b7919a633385830d8d19867f18f8c86d30da41fb43df94a2294c38283de8c6b010c7e341818b9a445c1cd865d03020f0c2bd86348c9b1934505426d814e4254136465b9dd61d045768c592279180e2708602880f101c22d465592b627ac82989c88c9b25a44eb90ad143d191e4ad89eb139242b44f946419416281c2f189ba8c7f26dc4fa85e313e118a60a38f7c8c4f120c2359159087217da2dec5bd0142008230bc7c712be03a44e646018c021a42303cda703c23a4a301c433083e3b22300c4bb01520f041f745b7897a1a1c2db813c8a270bec28945f992f228e44b84483890642fa01bca0b13ae03b450f8a0b006e275a2fbc5d50b860bc22dec5bd004117ce0398a068be3128c24f8a0887f3116420441fd83fa07921fac6651cfd0fbe1fa83ef07f1176e71d8e5f025e3a9a153c003054d175e061843b081116de33e86990b6d174e21c846a8b8f03b401b45bd9f863fa22ddc5a705e116e601d801e813b03f4010809d003d16de2b7914e8b4f10e432645a1a2760082051c09d0145151e6a98389074606042c185468b3f018c85d42ab894225fc20b82ab0c39166e7e1832a8a67090c125853321e906ee17981ba8b2b0c0c77142bb8de2444c15d459383263c0c12586e317d5161647e835b0d6217e431d457d825e398206cc1430446123406c8154803712f400d43c79df241ea1abd117075105260398b648147028c010401b8b0a0d5c0a186cf1efe1c142be88fd22a2197433180d1078e2f9433b8149051e006c00f457d8e0a23f42e883eb0cba15f22c2c705222e04f4869857d878e1a0437e413781da04da2b8c4a50942292a2b7c5d30b820bc22b2c713228907f60fe875683eb020c0fa45538da63d920d5c5b70f3e154a005c1ab001515560d585548aa706ac3ee455183561f7a2a7c225022507fe31e85a3074a07fa2a6c4990f5e3d122a4c4711d991466254865721cd10c6002840885af10c416b44d38cbe199c1e144ad867a0424253c0eb2021124e27c84f51d75124619d81a287730ee45ed4481866246721e2c70f07770d2c3fd438786960a2e39287fa84b70a0c40c413585f204d20e0c1c104b50676145819c84b7096c05b86f8870b064c7818157076d0d9633683638c623f5411843598b16122436241ffa0ca1b820f1d0f11f11012e38291170095) (ReplayFast.packedGroup 6 0x268a125c7131d050676250819c8303092c01881b3003a0602125c24b03660952142c16d146d095612a8031003a084a137c16d1ddd095601884a1098a178c27487ed1dda094650d912d135906060c089c2849706cc125816d0062007423a87ed1dda07dc2628251043b11d43f68765043909464d789a705a2254a125c1b30062007423a87ed1dda1fac775872522ee3bbc7c4909d048f26843f389e4843b2a343f3896683ef287c89689b0839f158c0e741b3843a0e0400e81b308263b744f584c500e6080c3f68765030619520d9c21d0306092c00e821d006211d43f687650e3e02c412882151bda44141a590930062085484e87fb048e3a040fb81b31bc1094610e824b094241dc1a5871f06864584270909d1dc61fec740844304aa185c70e424b843a00c423a87ed0eca060c0ab421d8702107c38d8381003a138423a87ed0eca00c421986031a72034425080b1043a37ac11f85e30429034636784bd22a223f4068865d0856116a10ec0b1043a37aa123ca45151a2c1a11fc965151a26b2118c2731361055e0ab8954843b10744aa421592d202644d84213936209cc50e42038e2e034a100c32f0cf507c638283568037319400d41ed860a0dca025c4db0095079e391854883c30d1c7df41c9867e07220efc031005107661d0905082ef0d3c0bb418f8e0a063a0ebc5270aa907260868284838b00c44d241af898e3e7a0d6c0e9202105e619b81790fd9034e6a985ed07120c8a005c0d3001506064ce89b9030227120cec7e7225a16c423e8840832f0f7c0768a3e832b1d84149418387120d6a047c08f177d060626287e682cb024c0a74157951a2672094cd530cce0bc2021c1af008e010c00f4067807216e202bc65d0cc6060a01bc215216a086a018c4e10062015c01b834906c2088c84286a10df205ca01bc057213a00c402b8157019a421401b90370bc100de89a80310692015c1b0830509c205cc09491770816088c30586ff00ce00da0abc057006209bc8429036829b2794786895880af1c9402b40e5887625e2067c0090db23f5a02bc031088a0074018834904461c6c2f88037098a015c033c4e70fd61fb46128eed0299015e26a803109c205b406690ff047e1bdc30b80850702138420f8056806300c4033409d867e0272018c0e5006213841458305062e0c647718c1521da0dfc2a3406789c205940b98031073e17c40339177006e055c27387eb0fda3bb4067814c82cb05b404280e5006242740b680671d02060430b91670c9a38740ab825104aa45820afc05d1305055e4e189bb0b8e26ca0a6c5f913010396392803080cf17ec018c0311d02019c84e40c38bce4582048c9e322fa25fa018c03100ce024406183e3222e0e042708083083e10cc2a281df060a03940d68043003e185c70d81e11b01030e01880c30702020a061c4e108160e04048806709c2001437080c30782053477184bb08b50536033801d01861b842f883050d76148c69a83e7029a104403a863e829b180417186468187138420f84330d09024600e80311322127c04840678702019a04ec343136902464cb8987133602362f382ae80cf00c400e871b0be2019c041835f125e35d435a81d90a720e242c84067931a265c4c3899b0832178a02ed17d13cd015e2198e3480631384018851d0062138402e831d0612015c018816d2232003c270805d00ce12f404e813d0b021bd2033c05709c200c402e868706123d74033846f03e1019e79584e11a0a18d202bc05700623d7427083091e32147423785b703e10176383859480af015c018830906c20c64270851d070a0c7202bc03106120d8418c805709120b2a02bc03106120d8418c84e10a3a00741a591770672107c219913509ca1fac775803f02c2040c36d83890a2a091c2e081ec807f25fc4b785e3130500c61c080570062138401f834705fa017488c808d00ce071c6868fcd0dfa17dc7eb819c811b1a2c8188e6904621034246869080bb1a2c0b28ca705d20a5418f828900ce071c861808c807f024402b835f00623a0402e803f00fa1ad431340919d020d7c02b803109c2084c10d819703261ad40eb869f06ba050c0b684d50b75015e1c0803109c2015c0488749038a030c03e817300761a42061c2fd068e071c34582dd014e065410e86ab0bad024674080578062015c17e80c30d160242061c2130436065434f867705d1019650d8981227e287a02bc4e100620d7c1ae805700ca00f416540778832281a032c21507121aac34f82990bad015e1c4821b0426065c34f8193032a13540f386b508d601b42de86a3022a16ea018c381018600c419382fd068e1384219841f000a01940338f670dfa1a8c02b8fbf04021a1c099406580620c9c17e806500ee40c2032c41f018600c488c800f016e0c9c17e84e10426086c0cb81930d3e07241749177020601942069135013a00dc0af82aa80630e0401840919cd20ba42448f98806300c419382fd068e13840a681c7038a0804104801d02ae40a404886ec82af0d1c2858fd321b240a4121824b063e10ac34582e708be0b6a0a6c4e1086600c419382fd068e055c0cb803d05c2060c101869502990b8634790bc84070c9c17e84e102ae065c0e480310c1e16641138247071640a20e4c4d519021a340da415785fa085434f8e6905d2055c1214031870200c2048c2430496)) (q (ReplayFast.packedGroup 6 0x5e683b82e3013a05e40a641b3850606ca0bcc4c50942138c3f587410fe605e411190a712b20f6c4e3806f0606411a0bcc4c509c61fac3a087f30fda1d94173831d07b601ac2f189b305f20a0c0bc830b038a1bca0bcce870c8101ae367834b1382274c07d82f9177e19b4734871b213619945cd86bf00d645b20a6c09d05c6053420b8a1b02f225920a6c2e3098a128427187eb0e821fcc3f6809d04b6053425082e793c6178c4da425b813a131425084e30fda096c28782e712ca259c240895684b7131425084e30fda0c741ed82ff04b6286c2f189c284b73bb4286825b13a50c764b285e312a9027683b84a1063a1044191871f0b9a0c4431c85e522c231d404e4323863a0b8c26284a109ce1fac3f687410fe60c444f2819112b10c76171907706960c4426284a109c61fac3a087f3098a25641ed828b138d0b9e1ed8f0d13a90b8e012802882270bec3328c15200a0dd408990ca8597193c8a94299868a0fea0e2c66d03670dc45cd417982f21d420bbc34107f5029620c847480d31a2c1a7814305f605dc1418d53063a1a0c7d882f1022e06147a68fd900420ad411482a6804b00740128a0100d206cc012816d098a0a6405240d18e364492052cd99038a257419984e90fda1d9474389f680d301a400e8025140101a6012897700d200940d989fd20ee050c1a284c5006213840e2913513ee01cc233862b22fa457c6ca87eb0bca19b44ed80b70206406c14c8323014a464406889fe852b3c7402841b3836605b414a80690596009453f919f06220b9c5a44295836605b40d982e3082201a40128725210a0c445c1858512ee0d145b389770bfe3f9405b915e83670b8c03482cb03661314012829485cf2d4c17e8b6885b70b6c52442e380d20b2c0128a010e4a0b8c0b6909d004a44d426284e90fd63bac4bb8f8913b50b8e0348025059628048cf8d99098a13a4160c7ed0eca0aae4ae8b0913950a1659b843d148109765108b0914d1095658485b5168107861558a34830712840c141d788d2117c35e413785e604da069c2c10e650096012806901a618340668f8a833b14344d640d381a60a64012816d033a034c01284a100d2075c01884a100d21c6c84281e1042a060e4b481831415078601884a1098a13a43f68765047e2a3413b895083af1b3c01884e11362131427487ed0eca0c9c0eb89a10e36199427f86e90bca121406690d883af05143a4811d03c20974194419d804a05b4069803100fe075c12a84c5042a067450f42558fce286c1f9896683af254c4d789b1098a1182069c03100d200941aa80d304aa1c948cf816d0162075c84d80850c2e442c70a82351bb5075e03484130702467c32340d3804a05b4173803100d200941aa815b09c20a1438b832d03ae131410a82e301a5075e25084e90fda1d94546919f2136075a196c717006212841968215146e060c58a4285850a0d6c3f6847486b71d947768a8d06af44b44b3428580d200948cf803102b60cb414284fd15fd0cb68cf80310942131427487ed0eca0c9e4a98b09133d0b9e01290ff00d10b9629e85410dcd015e1818b82804b0074012805705ca105c4bf42e580ae00944c1803100d2065e25084c509d21fb4776897f12da3bbc09dc71b210a09dc4b54057804a0a6402b8031098e128427487eb1dd63e243f68eed03ee429c4f340578942131c27487eb0e8244f42f28eeb15da02dc270802520363e243f68eed006201a409d907705ce44b40cb89e50e36015c47e419780d200c426384a109d213843f5901b02763bac7c482e70fda3bb489681430e820d2440f866d227a179457680b71ffe040c17f82e517ee0c74341828921b20e0405283c9010600840998323008e03440cb42e78942131c27487f10f7a00c44d08bf7070226144d389a30ada0e6209dc7ed1dda1d9412882e7047e1c6c1d382ff17ee274c75382f7132d0096012813b22ee0bbe03989788277009483b803100d21fbc3b087ed1dda3bbc63e835b18f21c5c5c1897912e215ec359908505de03b476a896b03f604ea012c4a1098e139c03484c70fd63bac7c487410e4a421484e89e7206e0092191c35f20bd03664a7809912d9007e06c801e863b0bec86042fd898e0f72173c7eb1dd63e244f142e585fe31320d6c109067a06b2165c4d70ac90ab63148020832f27cc4ea899900ea443a0c1c0eb055a053c23e847b0ed21d9c3e187cf07c20b2c22440d381a61b5c0588a250a3a28fc0428197030628ba171c03109c2052c04c80b101a614744eb8617010a266c0c1d10b03050a16018828514c10b2e2d182ca85bb0cd42d886cb151a02643b187691a4a1e943c887be830311bc0c042db947a0f7452042d18eca16d214fc64f11f9075e4ab895912be2544196827f05e6062414f418383123732034c069137244d4034818303ad0b2e32786e683af071413989fc830701a42fd8a0103ae0b2c034818313fd075e16580690c22071419a886d0686131422780fb09ce458404d87eb0fda17a42f58eeb1dda27dc2ba865103ae20b433c816d193e25da165c5fb00d22804262829485572c2457a4295838a27dc4ae80731e3e16d20c0c68b052901a60c0806905330e0420f429382da25fa034c18100d217ec0d9c3811db901a61498181082606cc034838113e501a619a8068852b0bfc2b342938302095620980310702) (ReplayFast.packedGroup 6 0x7865f7803e838303a40758b4082eb17ec01fc01b007e28020abc4c5067e19d40ab84770c550526160808e807f07040b68025003605240ba81c1007e07846cc89fd011e1fac3f687410eca1fcc30e8a4116962c7c58485b5166e111458041e196d605b45a6833f098a15c4525871b16ca01cc8b087ed0bce1d9459485b5210a4124587403f85c607040ba814902da1b3c00d8d99011e1fb43b281e10226199401f85b283c3366415541c185c644d40e041b39e1601420bacb6702ea05b40f04175804a006c0a48029011e1fac3a087f30fda3bb43b2817514822d445a785590f62298c30e80931602168c7838b1e82eb006c0a4802503c200a44ff801b011e1fb477687eb0e8205144fe861d00a206cc0d48a3502ea28ea0f0cb6705c6070614c801b12ed052689a814882af1fcc0868156829307040a4816d0e4a009400d8b6f14fe15740bb82ff17062cb20e0c14900360094014808f05321fac3a087f302da070201ac08f0fd61f4c07d866d006a432a0e0c31114d5054e04d87ed0eca054a0a4cd9920ee0e1c0a440ad8d9a0d0c07d87ad0cde19cc05641498292023c3f681b38eca006c15541ad845200820a4d077003600945b780250036292c262872502922c241dd8b4282931d943f68148833b09540f04197821a3c020c8ca0b21f6275a025c34b0095063e0748cba82f3131c0d6415f821a19d478040a38eba04da04ec65721f502460a2835105f60a0c88e9005056a306460a82a706ea028a047c4c309cd007e08684908037024400d801f0da212840af82e30986139c3f587ed0fa61d943e681790a061c242ee85f50cda060c04e8b130206043416a808f12b1060e4af8a8d134d05e60b6801f05c6130c2fd84a109ce1fb47768765047e105c10e8953033a26ba0afc01f0122006c171815f1efe41da0b5c10d021625ca0afc4a10986139c3f68eed1dde007c2fd84a10986139c3f68eed0fd63bac1fd830b00fe09440b586df032226bc17c815f04ee26620afc34d03822e0a048c01b012205b400f8025005208cc25084c309ce1fb47768eef0bf61ce40b540918036007c2508025005202c426184e70fd61fb43b287cd1dda0c9c8968a8d12ce1c24042861712be317c6ed8c5d086e1854223401b82be024400d41398da21c1433285ed222e17040c74091803e0094048816d094200a426184e70fd63bac0928139225601bc1818d40827305dc4b9810d03161c3c182896b05ea3952048c01f069a012c012801f0bf641dc25080290986139c3f787610fda3bb43f587a109c20244086870f0b2a17d40bc866d05ea06f409c81e9060a462475641799332265c2868950812325644f2850d13c5006e0af801f02f20b8c0c1801b02da128483080910942130c27387ed1dda06444b890b11301064626184a107f645f4185919d13c9060e00f8be320ed05e60af801f004a05e401484a102da130c27387eb1dd60d34092912b02ee062c387897312d6333c08682ec82f3009400f815f005205e438490770bea021430b8e3d0d3607c42e086e682f3128426184e70fda3bb43b287eb0f4241dc26f85fb02f210f40c587fd12aa25644a8866d021a0bcc24e417993aa274c286895682d7130c25083fb02ee0c2c4e1919d1381057e5f7801e813b04fc21b8e87029e03ac04e411385060d440a28155044a30640894035820600d2056c2810aa1028e2a78b9a80d7038c428403f977e0bec2ce8f4117d5007e00f806b004a00fc01484c30942028c4eb83a70e7a07da051c06b004a00fc01484c30942139c3f687cd1dda057c0fb8a1d015a31e2035c4a1004a00fc01484c309ce1fb43e680a3143a01ac0afc4c30942120450f871b11fa02b6505864f21f5028e188816d02bd01ae4eb816d00d500fe250802512d200a409f875109861fac3f687650f9a3bb401f816b143a143450f871b1416060c21b80eb1d0e0276223830d0c2901ae4c1815f02ee143c4e2403f92d21d443f687651612275c1c39076803f01ac0b68025094200a414c809d003e131427380a312fe105c0cb803e814700a40b6871f11fa193c3f687cd18fa25c487d8978803f009401484c50942139c3f5874102da1fcc1cf86cf028612844bf8973082e0d1c01f82230a1e02b40aa80cb0512028c00f41578cea11520a6c9e30c3a26d204ec025013a105c01484a105320534149409d89421314012802909ce1fb4776829904de009401484a1098a139c3f587410fe60a6404e80250052128414c814d098a05b4250898112fe00fc240850f12e1053601484a1098a139c3f587410fe60c4404ec16d12e501ae04e806b05c641dc26284a109ce1fac3f687410eca1fcc0c88417047e1c7c0a6895902f2055c1698b8305b23f9a0c8c2e300d6128426284e70fd61d043f987ed029a25640c8831d0e360bfc5c141918942131427387eb0e821fcc4ac871f213905e626284e70fd61d043f989590e3e3d7407d866d05fe06cc4a8895312ae442c886414d8eca2a344d387cd0eca128421b80eb029e45341e98446813b01ac26284a109ce1fb4776809d029a0d5c4a9414d8eca064454689ae813b0b8c25084c509ce1fac3a087f300d6128427387ed0eca091c10e832712a606a44d7406b85c641dc250809d029a05e420b89650ea21fac3f687410eca1fcc58489e313a6143c03541c59e5a178413e81cb0add)))) (q (q (q (ReplayFast.packedGroup 6 0x1fb436584c30676055c0868a8514c23c046448e5504420cd4069420f94de055c545415982b206fc10742139502014452f415994da055c54440658d7e1b042c4847280370f3400d405d80520564027804b00ba01920a6c3c1084613541d8838900db0c841da405d804a172c0278341098e13842fd84d50782102c2f88d9509ce040c3f587ed0702196c3b280051416287c02e87ff0c6225a425d846280cb08b42f8801d09c205cc11680250976102c0188341098e139c6ca87eb02060e043a0800500ca01b4109805d04420cd4164814c845b037c0124213a2fa26820acc04f0096084c2708173004a12ec11680df037e0abc2f284d508460e041e083b107de0562116c01d1305084e01280df003a06fc109808d12fd084e544820f811a260a0f9ca87011a2a2a0eec4a3093e2dca0dfc4a3093e2a0a0dcc0e3037d05d62e58174809f013c4d9408997de278a027c04b037225bc0a4804f094645f404441c585322712044c4c70946139c3f58eeb138a0d143158fff0cda040c31889b4809f131c06f830516660224775804f16420d1c32c41b98372128c4b7917d17de26d20dcc14912de007406f8b31048e1fac775804f17de2c8206ad1611822457a044c7eb047d01b61a382830c620354231404b809626cc02583c5007e037c4e1816d12aa26ec12e89c480970224036804b02da255c0a484ed13aa077c26180b383722732025c06d09be02240b6899f22ce255c025801d016600a44ea87510fda1d94776851e80db0224036816d13ae459c04689d28367086c02f803680db02240d9834b0e4a0d84849803f0b9e108c6ab81c504da18f435383c30d6207cc1468fc300da0eba0d9c1b30b9600fa0d9c08903660c240b681dd041d06ce044872502da00fc21181b30b1618ec2f29079055e19320d9c0890e4a05b449781b3041f28a455d8ab9098a06e455941f988de1b220eec271133d06ce0d590ab010616240ee41ab85be43ac0f24089878a02220d4c96502cb1ffc5034153943625940dc8a06812341e4047810d0fd61fb43e98eed1626257c50389a70f622822044c0890122053e0a480df8972034201ac4a3006902460b6814f0122144c01883050696037c4ac83812126256c0418e81058a2542048c14f0686052418280910187459c1a180c312c9024639284e120f2458431585e50cda3a8406484570d8a1afc0488472829f05b44b440df92ca259c4a981b30c3903764b2896700a2254a06ac497045902b63b28eed015a2ddc2da8b1a815b129419b81b90dbe2c542d58b7481231624211865f09a611343194089807e02b406f8089012200a425287510fda1d9406a833302a203ac50540d581be1d443f6876509ba051436789b11416059406e409183f200a2044c3c109ba0f34252813f028a1b34262834301aa024436b86cf0972126c8b080fb09ce10d42f485e70fda425c3b287cd02a619bc0d480eb029e454c22380890a5a083c3d341a987ea269a0a9c1df162d02461a184c5094a00a48b080fb09ce179c33a87ed0f9a1d9404887ff03522d52048cb7316322d5c07582cb0121037e0188213006212941a180d522c2179c4d640d58686131425284e722c21fb42f387650b6a281a056c5cb02a602b401480df01aa108c2528b1b0ea2173c3f687650f9a2ddc21b80eb029e111c049836881bf0d0c3668611079a129409f802901be0cdc3a8916101f6026c3f685e90bd619bc0d540df80520d0c21184dd094a052c270916101f619b433a85e522b6032406f8b05060a10345cd40ad8b9600a405681f9943e03568c78a0a815b172c014819506861b341108333094a04fc3a8916101f6026c3f587ed0fee17a433a85af0f4a1d940fc80ad01aa05420cac0290ea21fb41688a0882a7054c01889b10702144c4f389f514160d2c2da80eb21261d9c0ca899a82a7131401885cb079a144c0a989af04de06e4581426f866e0d0c26286cd0c22129409f916101f6139c04d85e90bd619c43f681ab9dda07e436e85270355054e2e584c5070209bc19984a502a6139a137c51306960c148498e8113ca020c4f982c51331097626281b884b7127c4dd425580e626ea128c49f1415091e1638b2e847f01cc59742339b6236da114c06d024508960968e38843b035c7dd415f82be1f647db41f78abe0bc20f8c36b1c65057e264815e8147072408680a283d3042c6284043897a44bc02141cf86a63d7c86581cf0e0505f619b865720a63c3c7a1417b82f605f43d241e184420b720e2c5830b9218f2082c1931e061bac08286f082ab01041db4019805644dc29d8721096a1b3c1a482231706033c0aa801902e20a942b783e90bc207140e1828f002242dc2ea41c18c1615a42028268833b3a946f383d71d4d065e2c182f0831f0bcc0c78b08829300fc0a48179869a1c3c3fd4149807e012c119804b02da009401481e1007e006c09281f103d21c3c73089db05e63954354820c8097052401f817909be006c0f080251b321ff433680290986023c3f587ed0fa61d940cb804b0339065e52081971491052600d8025005229340a4417982f207840128125007e006c38281f7098607c40428e0b03820b6c51041f7969a29f45a182fd16c907c6086810b14d507a659b8a69084e2d1a0bcc1e1003600945268179011e1fb43b2825d22fa0a120bccb6d169a292c53e81791685) (ReplayFast.packedGroup 6 0x11d43f687cd00a200c450f82510e360a7c0c84003869e050c11185530d2202a4121853f0006011c0a38088804b00d42ff814300520094025c4d5181a032c0304035806a013c03984c50186012c4aa843d0eca1fb412a406189760f0403086290712126c04f843900d9030e03984c5006a012c061816d02ea459c06a80e1859a10f206ac9670b8e257a061c073098a00d4025816d018610f43b187650e821fb430e85f280e700d40258073015b171c0188a0a814b00c401f827b14aa294c25c8119011b03b40734073809e00c401f80350096051450f896922ce1b3c25c827b087a03a4014876709b21f3c1e0849b0236282a027c16d006b01cc01a897112f201cc02785c702ea2602039c073009e05240468345014a00a41a285f101a902962f883fa811b00c45058a1f006a171c4eb40738292172c027c03122ee013c4bf896f13062cac070884e809f014402740678e36019a027c149011a096c0528029137613541e0804f098e171c0768073015a270c3f689550d9e12e43e681430712126c1c784352295029612d8031038902362638115011a274c59585e7109e31443e2810b00520e0405289c8811b04540a48123029e17c40468a1b0b8e281a0a7c02902530e240094123822a048c14c849f140d048e2f381e8822b052401889d7022a287c2e38a0a822b00c408a802904a213541e080310972282c36784c7006203b403980ad0fda25a43e681430936046e21a84490233193c5bd4115868200c412883fa815702ac4ea410193aa46444cf40e7893e0b1c21b8248811f171c4d340318e7200c4228814880d7007401440318062012c035801d02da00a413d852912bd01ae018804b003a05b4014827b12cd00c601a8031009e007408080288063052407380310052062c08a85290946062c0a4897904f605dc0478955130e1fbc34882f70ec201aa08ac031005209ec26189811386259c4cc810b06821a4417b81b881cf17ec00e802901ce14a4251811512f2128c0bb808f052a267208ac97f02ee2702073c70f01cd04064b889d5094605da033c0130b020c240b683470d12071c08a90d1042e017c14480671f32034c09140e7803a00a44c089c30682042c316877309b630243d187fd13ca19b40d140b58bfa09840e980e70b06137c7c380b50bde17d42af830902fe3cf410d829d02020ee436286c70a860ea208ac2e9038e0faa080c6390c7a17bc0cb40ff9e9a03fa079c303070903762558824813b12a404e4035852200d205ec0bd0e0102b619780ac81a71c6c00985d1020216fc2bf81f8819b172c38f82e506ed02b624f80f1098e0334273409181322682044c3e9075a09aa037c18313ed01460288291006a052404884e100de0d7c0378057015a05ca028c0510522467c01a4051829203740a7809101e600a408580510112128c14c83fb011e45f418587eb0fda278c3e98eed17de1b745ba864f023102260ee829922fa02245bc405181e600a406e8091052200d406984a305320fec047917d06161fac3f687d31dda014436e864f021604545f7836d162a194c1b141158e722c1a069c0d301e600a406e814f0be2042c14880350692050c0488299011e45f43f587d3022a0a0c5f78fb116ee061408ccb1306ca0db208ac73916b103ce06980dd1806053c1488035003a01a407981dd22fa278a079c4bb022a128c8be8119160e0d141e084d522be02dc1c0838b01e5046625180511dda06ba08ac5f122fa2792079cff5000a0ab206ec09112fe053c04880dd094603cc014808f0fda3bb4028896c81e7024400e896d22ee014442180e18f8a0bba06ec0911301034e0489076817b02f428040cda08a1fb2048c149052200d461e8090815b088c3504091860a0a4401a835506c20a4401a809102da0bec141814506aa3ec40c2811906d902461488035081e05b4048407780ee27aa048c0cd01be0a4401a844520f2023c3f68eed0986113c06e809102ae02b433a918f13b9024683c808f0fda3bb426181530122279402889a0819b0a4401a80cd02ce03cc34f8699052200d401480d301be0c140ef83551dce046c08a815901c2330c2b940e1852200d41aa819b01c21442079c291006a033414880350052034c06f83051aa6077c1aa8ee7023604540d9815901e61b0c2c08587035903ce06f83050d5603cc01b81c304c604a20acc1d102b2065418f822b01e6408409481bf07ce087415941bf83820fda0d9c029052200d41aa8ee7022a046c18286ad0d6a06540d981c3037e01f401e8cbe837f00a4148803506aa0c146a98bb3035b0bc4070c0e104c506560e88159063e40120b3c381005105660d681d082af06544d740fb828a059a079c0e11fb5034e1aa80f3180603047fa836e80bb10b46c4403580ba130c02780350682042c31681770ee611dc032c73f08a500d60a4804b009e0174182844f09c2019414180350e4a3d7406981730976300c8018fc506c60e941da403597de0a0c1a3814901be0c1422781bf011e07cc3f587ed10321d0401a80fb144a32dc51140fb85060c1460a834702861a4460c837506c500d604787ed1dda084c01a8a8900a22982032c1490096013c02e80df060a13840bc820f02b21c9403280d385160c64876817280cb128c04787ed1dda113c09284e101a6296c5388e9101f6193c336806481a7128c04787eb0fa6)) (q (ReplayFast.packedGroup 6 0x82068c02101a2023c0778387011104163d9820081df023c06885cb013e023404480b300ee0d2c036827f05e603a419784af0c0a1d9c3ce82a30c9e0e6c03983d12126019a068c02102b605cc25e80d102b602cc0b940df83aa08bc89990eb21e6177c0d380df04723742018c4b3078200c206fceab03de07ec73b803d1b59032600a8028818f3aa42be8e3c815307540fa409386ee15040eb4015812600840b6806d002a01dc856808a814f2cac04d409382da005403b806d01d21c6c00180850702172c046808b00a203340f8407b8f62210c27585b50115005600e816d00da0d2c00a830501be00843fd8725011e022c07580a7018e168c2d5864f00e615dc22280a8802b01ec1a5816d002a1be404d806704ea0a2c047401580da0c0c0c98ee30192024c85b801501de168c247802100820aea077c193048a16348108fc2819304142c9802080f702340b6806d069601cc546876d108a03bc17c90ff0e920474865807b013603248488273011e3d7438f912d004103be04f816d00da01cc546876d108a0d2c896802101de0bd484d806681df05b40368a8d0eda2114896802101de026c139810681df018404f833f02da01b45468763066604fc366884d062603bc083c203011d03be54687690f22026419985ad047a061c0f6400b866e03bc005410189a211b428b400b899a1b3400540ff8b52082a07dc45d073a2baa077c4cd224103b622d8f4a81cf24bc0f240e388da0bfc34586c5090611ac24586c10a6a12547c9408f811e03b44bf408f81de00a426580e3011e039c50e823b0cda078c04a89e281cf03bc01480e71436038c1a280fb0536259207dc171011d03be04780ff01de278c084833d01ce286c071808f096203a424390110cda133411d8a1c81df023c393808f01ce286c071846d0d160bfc0b886c1034a2592073c08f01fe023c18d8a1d099a1c840718a0720a61d8c7758f89213a278a071c9d301ce038c50e8345099a023c07780fb01ff05c44b240fb811e449c50d901101d6281a077c1090216278c292802881cf040c0718a1d1ffe1dc43b2808f224e286c0b881a881c703b44bf808f0e2a05c44b2831b143603bc4e0834101ce278c741828305f200a4265810b2022038c07f40e781da25fc047817112ca0c6c50d80e70ee21d940b240ef86ce023a076c16f011d039e5dd806a801704fc2d4800a81cb1c6c00140e18b4601cc047807f0b560aa401040d5884212cc1e3849881a745bc7c840cb8a0e35aa062c4b320f5030e03b82f700cd017602e8e5080ff01fc89b808d00e616b404740c19046310205fc61f1abd001e00386a3064a00242d1872a816705b4044809f00ee02cc010808b017e018426683dc817f12f406284c107b902ce04f80770376022a056c09f00ee03bc03040ab811e00842d4808c8153019c13a809a814f0084095806c805b16a4095400b866e1434095848f107200b4775817b02c2002c0b140a58b860eca050c4cb0216129a001c00308f1027e00189e08137000c4df408f80062852046c00313f5022e0018a048113000c4be407780062742039c003135501b6001896280cf000c4ca406180062862028c00313dd013e236874680971b4c36a82f0804b12d40124047834208dc11c8ddc80873bac093403f846600fc76183931d6d00fe1cb8eb0806b000c4e8911f142d00c6268849a804b1c6409e40218006285a00dc645087d000e0288002802711040104003808e000c00984c5003602ca001c00320ee0514018803f003600d4169802500520e040028465008612e44ea4025806200fc00d803513aa113c01240478036000c4ab402589721b3c1e082d301f62dea009c0130037012c26280470006006c012804b8036000c018864c804b00944af4021828a0d3c1118f070656029c05082890182192c010402580060a5c4b3401b8006459c00181490036429c01284c5008e012c0948a4e8097006c26284e70fde1d843f687650fd63bac00190a7008e00d44ac8c9f026e37ec072402584f612e4001804b0fd61fb43a087cd0fe6290c24f80248097000c163895e808f12940704025823243ea00dc149029e000c36b80a4800705b400d800300a225c402880310006275c1a281750156009200dc01b09461b5c0018051006200fc8bb89d712e2274c1a2829922c2077c014915f0bca04041e08b9680870f047b4401b8036000c0288031007e25c44e689d5068a127c1fd814e8037000c02880138062275a001c0030026171c0b689788007004c02184a3006a000c018803f053200a40a185ff0095004e021800302ea0094077831113c9000e0218031007e00d400185c70662281c04d85a30b562f1c047400382da000c0218031007e12ec0a183c100260014023802909aa3bdc00d4003800600d44c0897f027625b200dc031007e006c09485f080370d140a084c50d9a006c01a824d212e36548b0915f0b2e022c1df8107017d011e0218047053218dc24f80768027059c0218031007e011c14c85f10706004a023c97913020ae40464003808600c401f803503be0afc00180ef13c9010e0568043006205d450f4043808600c450f8a1d083227d40b380310e36282c47e864f0119010e021803113ce05b44c182fd1415010e0238051006200fc01a8a1f03be00a4021871b0026019c17f81cb1336034c04181aa808f) (ReplayFast.packedGroup 6 0x14c32f80a7024902b6090804100a5029e1f68d630745025e392824108e2079c16b8599012e159a04fc021083502762b091708137134400140978c8607da00fc395003d02361c9801e81170e4400f4089872e007a03fc5a300fd01ee181809c80ef449c00140758cfa174a039c2370a56094c13c87950f26204c3fc809680cf019c0b880730d163e340b7869680e705c40b7866080cf05bc1c0869701ae04940b8836301ed00c6018800280bb12cc001405380ce014c02e406989e60fe2033c25f00b900fe01f83bd003d01862578104803710241fc801a80b7105400f4053825e04c46c140519de2016a01ac53d1f45008603a801e80270dac00f4003800605b40448021005201440308013006a0be41a3868b00d23d7c318809b0206047c7ff8775109e44fc047872521260604033808322da039a028c003002600d417c828302863634741824b0d26181c26b852f04ae023c0e7811f022e026c0cc8fc300f50086001816d0112042c265844f002600d417c808b17de01841a28fff036e1dc43ba866d1dda213c1b1911d0c9e0084188808e8043004c00183a70042022c2548b2b1d22026c2228072806b000c04f8035005201443ed877702da2eec0444035803a00d2028c0510cda083401a4051813e000c086808b1e02132c0b68088806b018402880210006004c04f816d0112022c25481110052042464f8d5318a21dc42f28eed006a01cc19a912d1d221b7c046864f01c212ec8cf814c806b000c0b68089013e327c3ba884f022200a4009808b060a00d4222809b1656023c392828b192e0e0418c808d003e36ac079836b00ce3a040418d70806b133401a405180060e9c009403581de0222009c051011e004c17f800302da02245f790a700c2133401a88390e82417c05340518622004a027c5cf085e3ff200fc04f003e02cc32a404f809e449c028404f803e02cc4ad89f30ffe27aa00fc01f1392014489380510ec63bac027807700a502760c980ae809f013c028805382de25d2027c7631dd600a400e804f13b2327c4fa404f80a21c9c1bd801d00a21c9c00f87631dd6014c59f401f8ec63bac028801f009e00a403bcbbb0b4a01da027c05102de1d9c3e7804f14f6007c53b809d14e901de4ec809513e9013e00f87670f9e0144059895b005605bc327804f14ee037453a404f80a20c6c05689f4803f0144393807713b2014400f80b312b60cbc3b688450ece1e7400e804f0402193c01580b502de29e45398bb714f502d602887670f3a02cc4ad82010c9e00ac898832f05e609fc3b187a11dd613ac09f8109067a327c12c82cf062a057459381b1043e02dc1a48264809f013c028407780a2007c236874708da0bfc34586c50d8214d41a3829100ee3d740fe407788da1a2c36286c10a6a0b8405980770cd5007e188801e80a73ffc08184cf01c5007e3b187a11dd601444ec805300f205bc00f8a7b193e2d8a029c0b312b6276413f82f3209602d200fc16f0476014c00e866d005205a400f8a64816b17ec02887631dd62d8464f816f14e902ce0b880508157108406a900b01a61e2203bc95b224e02ac59c8b5b005612bc03b40ab92b602ac255802b00ef193c0828076815b0d14014862d00561dc432789eb0f9a05c406e895a8157449c4e440a9810218ba023c3771cda011a051c0d912ed01e636b8611214e034425a871700f200ac359824e80f301e436b8611214e02b203cc6d70c22429c06880ab00aa1b5c30890a701a205bc36b8611214e03440598471019a1b5c30890a701a202cc23881010e3a449c18d91370056172c89986af02e204940588085109202a403c8adf15622b5c56c80a3157d02ce36b8611214e03d4068407980f202cc05a8a57021a296205ac10b02122b02059c5051c0902ae36b86110156429c06840ab896a1c5c05586e8815b10a406840ab8cba198c1e14077a14e2762036c3e722f1011e33182a0802b188c76f40138166000e0238013000605cc036801500ee02ac030808f013e0324222809b0bce057c04540ab8696027c09c801d031600840148067066e043417a9197011500560b980470026027c0368291020e03a4179827f0962415481c87630f420054014810d1a0202ac0e481bd00c2076c0c58066815719b433a80610e1e17d2023c013013e05cc036861101a20d2c145909300ee030c13f904b0115004e001817300da3c6c17f831100c2023c0778047004202b44258b2b0136143c03b80e90256168c00980aa815b1d9460e905500ed011e0b980030622044c07240038006011c853802080f709cc039404780e6011c04785ab016a01b2001c04702e601ec00a8003015a00a203dc047011e01cc0b9806d00f600841a5871b0ff502d608d812a808f0c44023817300e602d4030809f0cea0322023c72502e601cc308806d0232026c8cf8077008e034404f84b107a242140334047a33e01dc0748073027e0bfc83690a700ce030c010818901be12c481c8e0d1cf20c4c18788350d1219fc16e80470642023208cc72502e60d2c03980b500c21b340368333027e08841a181190612162c84d87fb004201dc0f084b120aa02343b1876d0f32211404f842303fd046608c8072823703ac04540b582e61d3c385809b016a0466138806680071c3c0014115a0a63c3c28c410781ca0082077c4c90191034604780d10e3e))) (q (q (ReplayFast.packedGroup 6 0x34c046804f1d9d000e02e807f20f5000600080590146021c03f80990006011405a90131da502d603f80030782017422d8072810f016404380a39aaa342c29b83fc810f016404380b706f200041ff80a3016902de04380751d81021e04380bf1d6602dc0278ec0817f0de40438059071202d46dd87311eea38fc0968e62816b3dd4769408780b236cc6e0853706ee14dc8a4809880b301646de804f1b8d01660448059017e02d41bc8001010d02d6044800108b202d40238d2b006102d639883770a0e011c05a40bf81123b1403a8ed8810f011c6958073813200c4022837d0a16141c28d4059811215ac05f80471d6500be04181d503b2018c03e9029007a00bc104804300e637cc70d8e291baa3914043825300b2099c8724073804a18440748dd31b92373c6e6807304a600ac6ec80130c4a0382074c61100560f641eb8e2f1c32383c6f8862500b208d439a8e30805f384c71b8df51c5a375c2988235005d01ce1ea807281cf3b5475d808b1d91034e0698ec481cb36fc76a801f1d75038e6c38d850116362a017c3d7005d038613489ba81bf01e436240dd804a3b1c04740c58c36023a001c0c50005034e069800280cf019c001406980d2000a055c0ab000503660cf800281a3145c00140b18a9a000a02ac055000502b60f58002814713c400140a18f12000a04fc7470005026624c8002812f133c001409588da000a048c471000501fe210800280f71c6400140798e4e000a03bc4fb000501d627c800280df13cc001406d896e000a035c4b50005007600e8002802b00543868eca80cb13bc001403980063fbc01c81d91e89016e2128002809f13dc001404d8c46023a00ec4f90039011e27a8002804b009401540439e8a000a016cf61001a4172012c05b011d00766df8493003e3b5200cc0d11755002e023808f003a000c393802b095e013400589dd138e0cbc078816f02a205f44b9876313ca3bac18d89e70b4a00a40128019210a268413b898a804b000c4da8273071200944d0400b800600ac3938047011e013417f814b0c2e05bc8538003012a12bc016806b009e01941a280290016133c236868b13aa1b0436286050a6a19ac3b1804300e901ae5058a09068a002a032c065009d01360018727213a01dc023808f003a00ac4ee80ff13c9011e00e80030e4e052c0158079008e05bc182804d012e1fec1bd8973016202446d5833913ba27940508013005211b46f4404780f200740a5802b0c2e011c03089dd138e2794009865708961f443b6905480c3000c393909c808f01e400e80030e4e0b5c2d1831113ba271c08a89e4803b007402380a700c201e40a589791416282419e8109193e133480887710c2e1d94026806e80c3023c0538047003a00ac257897914160cf40058a09193e01dc3b890c71399011e001816f008d013e4eb817d143d011e00e814b0056011c03b80eb009e01840268445011e01ac19d802d00da287c4cd833701420bd40b3809e80db0cec0058275133100b6016898080c30c1415e80030162018417a806d02120434051802908da378a036c305005601ec6d5801300d901ee03b83050006025c03f85091ca6019c712406d9c3e1984726406181ba25aa027c0eb008e01dc182801d057a000c393814b0056015c030804d212602c418b809700da004c03d8dd3042a028c027809880f7401c03d4097860a1c9c2388669012d01ee2c59035006e15e479c83cf1d15018600e804700ee000c393805700d60c140a5808f00c201ec0c9866702aa1bb2035c9c512de013c4e14061846209cc4b6804f135d011e00e802b095e011c03580610cae2604084818e80c301840154047829602143e380030e4e00ac25a847f008e02b2035c97113aa013c4eb401d857a052c001831b04760074014817900d6037c053898112e2195c078818b12d63dac04280d905ee043434e8e0081bf01ac001816f12f101ae035801d00520cf40bc802b095e1d644e6406b803a00a419e80a102f2007401480030636211c4ea402b80562804053897701be132c03540df800600ac500831b13fe02a44ae80a712ee025407089da805700ac4e5807713fe037c4ed80a712ee1334054895d01c312b44fb40df8056272c054895d014e04d44bb402b81c2276c13f80df13fe000c015864f13ee02a4179902f12b9038606f90a713fd037e001817112ba42b44fb40dd931626144a8898f0c12266a048c09112b102664ff8967013226ba06dc4290005019621b84c902161694032877281b300a409280850c2e05ac70440d7880245c206ac4031db502d611280b481a702346e384f71b79034669080891a7903362e28c4881933ad46dc801f1d95030e72d808d1cb102fe75c801f1da502de0468eb8816b3b146dd8e5c81673b540448ec8815f3aec764808d1b7d00563108014801302fc00440ad802638ca054c1710005029e0b78002809f1334256404d860a1c943fd8317182a000c0b88097009e13cc27a806d014e02a4056863b015e197c02640af860a000c2368171056e1afc803855f071902b635786a50af60adc80283a301b62f9a054c317215e18f402086af056d029e2e7907a809f000c8cf872506220d6418287fb062e305418c838702e2025c04180a7215e01b402780ac814f0d6404185cf014e02a46b680ad048502a636386c10c4a0fb405440a7856e) (ReplayFast.packedGroup 5 0x2942d4800080170344001c04700061ae435d800f0c76024400186bb008e002c04a86b9001e00540098039012a024402380030d761ae400780151b72002c00186bb008e025404886b9001e005404e8087002600a40868f91001a005c044801a8027002c00186bb0d723af4007809500061aec02380910d72005400980030d76011c35c8eca8037011c00186bb0122008400f80fd060e0bec4c5401580c6013a005c0270016024400186bb0d72011c00780150d661aa404a8379016e006c1bc80330112019401a80cd004900d67728c7a80672124019809b06f22f0c0124033977a2e445cc8b8d031a2f040288032804f024400186bb0d72011c0078015012a0f9c02c402580ba01cc10387af017e004400680ec803701740488095009228c43d7850700360e32005c09100061aec35c8047001e005404a800b0e62012402e87af0c663e4400dd0010769005601a863c8017011c04880950016310c620806f06f2006c039400b808e024404a800b014600941bc8027006e02d2005c0470016009400a80c1174900965d3812d18e5005604887af001a00447368f550029003e001800f00d60eaa00dc7af001a004400ac0bf00ca03b4103400f802a009400186b9008e0254048800f0f5e006c35d80c8804b024404a8015001e1ebc00d80030d761ae4040808d004902060408091012a005400d80030d761ae46e140818122025400a800f0f5e006c00186bb0d7200e6045802480370bac00d85c2801f024404a8849002200347a5838d1f22032c2e180a100721784007403980ba02440a28430803f04b471b801f1c5100de52e80b90181009e1bc8ba7174a01ca009c08d002500966da80891d79005602380030d721aec00a808e8037018c7c880390141004e0458dc2801702440514009800a01ca001c00300f201bc03280a9008e024404a800b06f2002435f90e120123bcc2a080071f220044013801b204900261bc80fb002e003432487af001202aa005c0370006024404a88491aea086c04c80a7008e021c014810b12d5000e03c80a9006e0264023809501221a94106884901023d840069007202604cc00180250b16002c015895f12a2004c6b84003801a404c05080031706155a01bc091012a020c031900d109200da04cc095014e024404c4031811e002c01585a912cd002607c80310012023a018c441006102fe1f28e6c816f45c404e83790a0e02841be801115dd028e053845f01460bfc09240a388be0266092822905120d1c891408781c6030c00f80891cad01664248522809f3e4431d404580c6101c7c84001808a01d400040458002011c76c40018002034c0278dc70002)) (q (ReplayFast.packedGroup 4 0xde2005c007000a000c0ec806305d640a40418f910136010c02a800b0b860372003c30900f20014001809f010603940498000800b40b435b80070006027c002801e800f40b435b80031b7d0016010800e8003001c0028001002a4684023840300c640a476a8ded1d1231547a488071db6152c30c82c2802b001400080150076167a00ac005008e031a003c005008e00040418211018e000401d859f000b000400a80010106009410880230036031c04182110ad60014031900d2052001c0218069005e00ac097819c804b00040418023000a018c03e9035205200f4073806f004a34e42ed8045040a02f2012c0230002039c0378005004a022c68d80450c760132012c0230002039c03780051abe0114770863b0189008e0ec80018006000400fc0af003e02cc6df401f803e025c03b805d1ee9007e04f802c8003007c07280230092039406d8ed5011e0734000861301a9007e6df802100fe003a00dc0031cc1005e02d803e802b018c81a4013814e0492007c0db001e01ac03d82870026156c2c840138b0201ac03d86cf00e2000c0098d4d01ae337a009c07b00d61d4a007c071001e01c400985810b0e0c2406d8509019e176411380790096000c37d8cdf1e4e035c360806d00823c0c88d40138002036c0548030801f00ac06d808f1332) (q (ReplayFast.packedGroup 3 0xc00580df00c20024029846900250026030800d0011002e00080610016003e1c08012801b029c659400b801201e4001800100ce163c00540018152003480380a700f2018479a8000801b000c03c8061001a1bec02f80a71b45003603c8000801702a46cd8cde8013000c03c80c6800f0494014816b00350016003800b000a00240068301000600742cf8011001e336c000400f80ea0022005c00d0106002c004400d800e002403f837880170014001801c8013000c007805d000a002c00c803f000e00241f883e5013614840588011001a3d2a004c007001e002c0028003007e0064004400f80060014005803f000e) (ReplayFast.packedGroup 2 0x405382ff00f2001c0008381000900060308001001e01e400180c70012000c03c800b1f02037c363800100c202a40429007014e199c15880571f96086405d91190702016c0568e85036a2f62004c09b0006002c03c86c7000203640548009200e043c81580168013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29680 : (runProg 6 (evenMask 217) (s29680,get4 s29680 0) p29680).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h64 h72 h76 h80 h94 h96 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29680 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R (R Z4875 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6108,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R u103 Z2827 103),Z7177,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4042 u8 8) u72 72),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1278,(R Z5294 u106 106),Z1278,Z1278⟩,⟨(R u109 Z2313 109),Z6278,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3030 124),Z7540,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4394 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u124 Z1448 124),Z5445,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u49 Z2495 49),(R Z6542 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3261⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4782 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5950 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u124 Z2663 124),Z6756,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3495⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3823,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),Z5064,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2058 103),Z6154,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u24 Z2856 24),Z7240,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z283,Z4171,Z283,Z283⟩,⟨Z1329,Z5331,Z1329,Z1329⟩,⟨(R u45 Z2331 45),Z6384,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3084 124),Z7625,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4487 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1494 93),Z5530,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2524 49),(R Z6602 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u96 Z3306 96)⟩,⟨⟨Z927,(R (R Z4801 u8 8) u72 72),Z927,Z927⟩,⟨(R u99 Z1848 99),Z5990,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2731,Z6812,Z2731,Z2731⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5129,Z1140,Z1140⟩,⟨Z2144,Z6202,Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z7285,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z340,Z4239,Z340,Z340⟩,⟨Z1364,Z5357,Z1364,Z1364⟩,⟨Z2382,Z6428,Z2382,Z2382⟩,⟨(R u124 Z3101 124),(R Z7762 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4687,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),(R Z5618 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R Z6634 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3337⟩,⟨⟨Z967,(R (R Z4822 u8 8) u72 72),Z967,Z967⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6024,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,Z6869,Z2769,Z2769⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3991 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,Z5221,Z1190,Z1190⟩,⟨Z2225,(R Z6232 u64 64),Z2225,Z2225⟩,⟨Z2979,(R (R Z7382 u44 44) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z455,Z4314,Z455,Z455⟩,⟨Z1406,(R Z5401 u106 106),Z1406,Z1406⟩,⟨Z2435,(R Z6508 u44 44),Z2435,Z2435⟩,⟨Z3183,(R Z7839 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4762 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R Z5773 u106 106),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R Z6672 u64 64),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3434⟩,⟨⟨(R u24 Z995 24),(R (R Z4844 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1948,Z6072,Z1948,Z1948⟩,⟨Z2785,(R Z6970 u64 64),Z2785,Z2785⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1025,(R (R (R Z4887 u8 8) u72 72) u106 106),Z1025,Z1025⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6126,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2831,Z7185,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z201 1),Z4122,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1292 93),Z5309,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2317 109),(R Z6289 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3034 124),(R (R Z7551 u44 44) u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u12 Z518 12),Z4418,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5464,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u96 Z3294 96)⟩,⟨⟨Z894,(R (R Z4786 u8 8) u72 72),Z894,Z894⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5960,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u124 Z2671 124),(R Z6772 u44 44),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5075,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2064 103),Z6164,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2869,Z7249,Z2869,Z2869⟩⟩,⟨⟨Z293,Z4198,Z293,Z293⟩,⟨Z1342,Z5338,Z1342,Z1342⟩,⟨(R u45 Z2335 45),Z6396,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3088 124),(R (R Z7717 u44 44) u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4507,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1498 93),Z5553,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2528 49),Z6610,(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u96 Z3310 96)⟩,⟨⟨Z931,(R (R Z4807 u8 8) u72 72),Z931,Z931⟩,⟨(R u99 Z1852 99),(R Z6001 u44 44),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2748,(R Z6832 u44 44),Z2748,Z2748⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1146 u94 94),(R Z5158 u106 106),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2159 u44 44),Z6210,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2933 113),Z7321,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4253,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1376,Z5362,Z1376,Z1376⟩,⟨(R u45 Z2394 45),Z6436,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3105,(R (R Z7802 u44 44) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4707,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5624,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨Z2575,(R Z6644 u44 44),Z2575,Z2575⟩,Z3352⟩,⟨⟨Z979,(R (R Z4828 u8 8) u72 72),Z979,Z979⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6034,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2773,Z6884,Z2773,Z2773⟩,Z3694⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4010 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1197 u88 88),Z5238,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u99 Z2235 99),Z6250,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z2990,Z7493,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z471 12),(R Z4342 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1410,Z5418,Z1410,Z1410⟩,⟨(R (R Z2459 u16 16) u64 64),Z6516,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3207 u94 94)⟩,⟨⟨(R u80 Z758 80),(R (R Z4767 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1712,(R Z5801 u106 106),Z1712,Z1712⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6680,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3455⟩,⟨⟨Z999,(R (R Z4859 u8 8) u72 72),Z999,Z999⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨Z2802,(R Z6994 u44 44),Z2802,Z2802⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1035,(R (R Z4892 u8 8) u72 72),Z1035,Z1035⟩,⟨Z2030,Z6138,Z2030,Z2030⟩,⟨Z2840,Z7207,Z2840,Z2840⟩⟩,⟨⟨Z244,Z4134,Z244,Z244⟩,⟨Z1307,Z5317,Z1307,Z1307⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3043,Z7578,Z3043,Z3043⟩⟩,⟨⟨Z531,Z4447,Z531,Z531⟩,⟨(R u29 Z1476 29),Z5477,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2512 113),Z6558,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3298⟩,⟨⟨Z908,(R (R (R Z4792 u8 8) u72 72) u106 106),Z908,Z908⟩,⟨Z1830,Z5968,Z1830,Z1830⟩,⟨Z2677,Z6798,Z2677,Z2677⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3855,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),Z5088,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2073,Z6178,Z2073,Z2073⟩,⟨Z2880,Z7253,Z2880,Z2880⟩⟩,⟨⟨(R Z297 u72 72),Z4207,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1353,Z5343,Z1353,Z1353⟩,⟨(R u45 Z2339 45),Z6408,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3093 124),(R Z7741 u44 44),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4593 u106 106),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1507 29),Z5575,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6618,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3320⟩,⟨⟨Z936,(R (R Z4812 u8 8) u72 72),Z936,Z936⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨Z2754,(R Z6841 u44 44),Z2754,Z2754⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1153 24),(R Z5176 u106 106),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R (R Z2210 u35 35) u44 44),Z6218,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z2952,(R Z7346 u44 44),Z2952,Z2952⟩⟩,⟨⟨Z406,Z4266,Z406,Z406⟩,⟨Z1383,Z5378,Z1383,Z1383⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6444,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7814 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4752 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z5678,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3373⟩,⟨⟨Z986,(R (R Z4833 u8 8) u72 72),Z986,Z986⟩,⟨Z1930,Z6046,Z1930,Z1930⟩,⟨Z2777,Z6906,Z2777,Z2777⟩,Z3715⟩⟩,⟨⟨⟨Z141,(R (R Z4015 u8 8) u72 72),Z141,Z141⟩,⟨(R u24 Z1202 24),Z5257,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u124 Z2285 124),Z6262,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3012,Z7514,Z3012,Z3012⟩⟩,⟨⟨Z478,Z4366,Z478,Z478⟩,⟨Z1415,(R Z5424 u106 106),Z1415,Z1415⟩,⟨Z2472,Z6524,Z2472,Z2472⟩,Z3229⟩,⟨⟨(R u96 (R u80 Z819 80) 96),(R (R Z4771 u8 8) u72 72),(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1736,Z5812,Z1736,Z1736⟩,⟨(R Z2650 u60 60),Z6690,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3462⟩,⟨⟨Z1003,(R (R Z4864 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1969,Z6088,Z1969,Z1969⟩,⟨(R u103 Z2816 103),Z7043,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1039,(R (R Z4897 u8 8) u72 72),Z1039,Z1039⟩,⟨Z2047,Z6146,Z2047,Z2047⟩,⟨(R u24 Z2847 24),Z7217,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z267,Z4143,Z267,Z267⟩,⟨Z1323,Z5325,Z1323,Z1323⟩,⟨(R u109 Z2326 109),(R Z6376 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3079 124),(R Z7587 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z555,Z4466,Z555,Z555⟩,⟨(R u93 Z1490 93),Z5504,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2519 113),(R Z6565 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R u124 Z3302 124)⟩,⟨⟨Z923,(R (R Z4797 u8 8) u72 72),Z923,Z923⟩,⟨(R (R Z1839 u35 35) u44 44),Z5980,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u113 Z2708 113),Z6807,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1111 24),Z5103,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2121 109),Z6190,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2890 u88 88),Z7267,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z314,(R Z4227 u106 106),Z314,Z314⟩,⟨(R Z1358 u94 94),Z5350,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2363 109),Z6420,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3097 124),(R Z7749 u44 44),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4651 u106 106),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1553,(R Z5610 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2552 113),(R Z6626 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3327⟩,⟨⟨Z958,(R (R Z4817 u8 8) u72 72),Z958,Z958⟩,⟨Z1862,Z6016,Z1862,Z1862⟩,⟨Z2762,(R Z6862 u64 64),Z2762,Z2762⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3982 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1160,Z5202,Z1160,Z1160⟩,⟨(R u99 Z2217 99),Z6226,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2968 u60 60),Z7356,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5384,Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z6496,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3176,(R (R Z7826 u44 44) u64 64),Z3176,Z3176⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4756 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u93 Z1595 93),Z5707,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2603 113),Z6660,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3385⟩,⟨⟨Z991,(R (R Z4839 u8 8) u72 72),Z991,Z991⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨Z2781,Z6912,Z2781,Z2781⟩,Z3722⟩⟩,⟨⟨⟨Z183,(R (R Z4030 u8 8) u72 72),Z183,Z183⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5273,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u45 Z2300 45),Z6270,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3023 u60 60),Z7520,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4381,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u96 Z1440 96),Z5438,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u80 Z2481 80),(R Z6532 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4777 u8 8) u72 72) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5871,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R Z2654 u60 60),(R Z6700 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3488⟩,⟨⟨(R u24 Z1007 24),(R (R Z4870 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1974,(R Z6098 u64 64),Z1974,Z1974⟩,⟨Z2820,(R Z7106 u64 64),Z2820,Z2820⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,(R (R (R Z4883 u8 8) u72 72) u106 106),Z1019,Z1019⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6114,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2828,Z7178,Z2828,Z2828⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z4043 u8 8) u72 72),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),(R Z5296 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3031 124),Z7542,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z512,Z4402,Z512,Z512⟩,⟨(R u96 Z1450 96),(R Z5447 u106 106),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u49 Z2497 49),(R Z6544 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4783 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5954,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u124 Z2665 124),(R Z6757 u44 44),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3496⟩⟩,⟨⟨⟨Z35,Z3825,Z35,Z35⟩,⟨(R u93 Z1070 93),Z5069,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2059 103),Z6156,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u24 Z2859 24),(R Z7241 u44 44),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z290,Z4186,Z290,Z290⟩,⟨Z1330,Z5334,Z1330,Z1330⟩,⟨(R u45 Z2332 45),Z6386,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3085 124),(R Z7629 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4490,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1495 93),Z5542,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2525 49),(R Z6604 u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u124 Z3307 124)⟩,⟨⟨Z928,(R (R Z4803 u8 8) u72 72),Z928,Z928⟩,⟨(R u99 Z1849 99),Z5992,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5131 u106 106),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2156,Z6204,Z2156,Z2156⟩,⟨(R u113 Z2921 113),Z7309,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4246,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1368,Z5358,Z1368,Z1368⟩,⟨(R u45 Z2383 45),Z6430,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3102 124),(R Z7797 u44 44),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4691,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1568 29),Z5619,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2557 113),(R Z6636 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3339⟩,⟨⟨Z969,(R (R Z4824 u8 8) u72 72),Z969,Z969⟩,⟨(R u109 Z1905 109),(R Z6026 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z6873 u64 64),Z2770,Z2770⟩,Z3675⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z3994 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1193,Z5223,Z1193,Z1193⟩,⟨(R u99 Z2229 99),Z6238,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u124 Z2983 124),Z7383,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1407,Z5406,Z1407,Z1407⟩,⟨(R (R Z2456 u44 44) u64 64),Z6510,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3195,Z7844,Z3195,Z3195⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4763 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5788,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z6674,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3451⟩,⟨⟨(R u24 Z996 24),(R (R Z4845 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1951,(R Z6074 u44 44),Z1951,Z1951⟩,⟨Z2786,(R Z6985 u44 44),Z2786,Z2786⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3797,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1029,(R (R (R Z4888 u8 8) u72 72) u106 106),Z1029,Z1029⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6128,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2832 103),(R Z7187 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1293 93),Z5312,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2319 109),(R Z6292 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3035 124),Z7553,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4422,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1468 29),Z5469,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u124 Z3295 124)⟩,⟨⟨Z904,(R (R Z4787 u8 8) u72 72),Z904,Z904⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5962,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u124 Z2672 124),Z6773,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3850,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5078,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2067,(R Z6168 u64 64),Z2067,Z2067⟩,⟨Z2872,(R Z7250 u44 44),Z2872,Z2872⟩⟩,⟨⟨(R Z294 u72 72),Z4202,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1343,Z5339,Z1343,Z1343⟩,⟨(R u45 Z2336 45),(R Z6398 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3089 124),Z7718,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z564,Z4510,Z564,Z564⟩,⟨(R (R u93 Z1499 93) u94 94),Z5555,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2529 49),Z6612,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3317⟩,⟨⟨Z932,(R (R Z4808 u8 8) u72 72),Z932,Z932⟩,⟨(R u99 Z1853 99),(R Z6002 u44 44),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2749,Z6833,Z2749,Z2749⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5159,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2160 u44 44),Z6212,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2939 113),(R Z7331 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4254,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨(R u45 Z2395 45),Z6438,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7807 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z671,Z4730,Z671,Z671⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z5673 u106 106),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u49 Z2576 49),(R Z6648 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3353⟩,⟨⟨Z980,(R (R Z4829 u8 8) u72 72),Z980,Z980⟩,⟨(R u109 Z1917 109),Z6035,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2774,Z6901,Z2774,Z2774⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4011 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5249,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R Z2997 u106 106),(R Z7494 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z472 12),Z4350,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1411,Z5419,Z1411,Z1411⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6518,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3208 u94 94)⟩,⟨⟨Z776,(R (R Z4768 u8 8) u72 72),Z776,Z776⟩,⟨Z1723,Z5803,Z1723,Z1723⟩,⟨Z2628,Z6682,Z2628,Z2628⟩,Z3456⟩,⟨⟨(R u24 Z1000 24),(R (R (R Z4861 u8 8) u72 72) u106 106),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨Z2805,(R Z7015 u64 64),Z2805,Z2805⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1036 u88 88),(R (R Z4893 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2041,Z6140,Z2041,Z2041⟩,⟨Z2841,Z7209,Z2841,Z2841⟩⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,⟨Z1316,Z5318,Z1316,Z1316⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3044,Z7580,Z3044,Z3044⟩⟩,⟨⟨Z550,Z4450,Z550,Z550⟩,⟨(R u29 Z1477 29),Z5479,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u96 Z3299 96)⟩,⟨⟨Z920,(R (R Z4793 u8 8) u72 72),Z920,Z920⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨Z2681,(R Z6799 u44 44),Z2681,Z2681⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,Z5089,Z1102,Z1102⟩,⟨(R Z2082 u72 72),Z6180,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2887,(R Z7256 u64 64),Z2887,Z2887⟩⟩,⟨⟨Z298,Z4218,Z298,Z298⟩,⟨(R Z1354 u94 94),(R Z5345 u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2357 109),Z6410,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3094 124),Z7743,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4594 u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1508 29),Z5586,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z6620,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3321⟩,⟨⟨Z941,(R (R Z4813 u8 8) u72 72),Z941,Z941⟩,⟨Z1857,Z6010,Z1857,Z1857⟩,⟨Z2755,Z6843,Z2755,Z2755⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3927,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),(R Z5177 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2211 u35 35) u44 44),Z6220,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨Z2953,Z7348,Z2953,Z2953⟩⟩,⟨⟨(R u1 Z408 1),Z4277,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨(R u109 Z2411 109),(R Z6446 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7818 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4753 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),Z5679,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2588 49),Z6654,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3375⟩,⟨⟨Z988,(R (R Z4834 u8 8) u72 72),Z988,Z988⟩,⟨Z1931,Z6048,Z1931,Z1931⟩,⟨Z2778,Z6907,Z2778,Z2778⟩,Z3716⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u24 Z1205 24),Z5268,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6264,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3016,(R Z7515 u44 44),Z3016,Z3016⟩⟩,⟨⟨Z491,Z4370,Z491,Z491⟩,⟨(R u12 Z1416 12),Z5433,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u80 Z2474 80),Z6526,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4772 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1737,(R Z5848 u106 106),Z1737,Z1737⟩,⟨Z2651,Z6692,Z2651,Z2651⟩,Z3463⟩,⟨⟨Z1004,(R (R Z4866 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1971,Z6090,Z1971,Z1971⟩,⟨Z2817,Z7045,Z2817,Z2817⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u88 88),(R (R Z4899 u8 8) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6148,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u24 Z2850 24),Z7219,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4162 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1324,Z5327,Z1324,Z1324⟩,⟨(R u109 Z2328 109),Z6378,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3081 124),(R Z7611 u64 64),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z556,Z4467,Z556,Z556⟩,⟨(R u93 Z1491 93),Z5508,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6566 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,(R u124 (R u96 Z3303 96) 124)⟩,⟨⟨Z924,(R (R Z4798 u8 8) u72 72),Z924,Z924⟩,⟨(R u99 Z1845 99),Z5986,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2713 113),Z6808,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z6192,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2891 u88 88),(R Z7271 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z321 u8 8),Z4231,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1359 u94 94),Z5351,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2364 109),(R Z6422 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3098 124),(R (R Z7753 u44 44) u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4670 u106 106),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1564 29),Z5613,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R Z6628 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3328⟩,⟨⟨Z959,(R (R (R Z4819 u8 8) u72 72) u106 106),Z959,Z959⟩,⟨Z1864,Z6018,Z1864,Z1864⟩,⟨Z2763,(R Z6863 u44 44),Z2763,Z2763⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3983 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1167,Z5210,Z1167,Z1167⟩,⟨(R u99 Z2220 99),Z6228,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2970 u60 60),Z7371,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4298,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5386,Z1395,Z1395⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6502,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3179 u64 64),(R (R Z7829 u44 44) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4758 u8 8) u72 72),Z724,Z724⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5754 u106 106),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6664,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3390⟩,⟨⟨Z992,(R (R Z4840 u8 8) u72 72),Z992,Z992⟩,⟨Z1941,Z6062,Z1941,Z1941⟩,⟨Z2782,(R Z6916 u64 64),Z2782,Z2782⟩,Z3724⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4031 u8 8) u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u32 32),Z5275,(R (R u24 (R Z1226 u8 8) 24) u32 32),(R (R u24 (R Z1226 u8 8) 24) u32 32)⟩,⟨(R u45 Z2302 45),Z6272,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3026 124),(R Z7521 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4382,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 Z1443 124),Z5439,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2482,Z6538,Z2482,Z2482⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4778 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1761 u97 97),Z5879,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u124 Z2659 124),Z6704,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3489⟩,⟨⟨(R u24 Z1008 24),(R (R Z4871 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1975,(R Z6100 u64 64),Z1975,Z1975⟩,⟨(R u103 Z2821 103),Z7165,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R (R Z4884 u8 8) u72 72) u106 106),Z1023,Z1023⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6118,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨(R u103 Z2829 103),Z7180,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z4046 u8 8) u72 72),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z5297 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2315 109),Z6284,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3032 124),Z7544,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4414,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5452,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨(R u49 Z2505 49),Z6546,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4784 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5956,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2667,Z6769,Z2667,Z2667⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5072,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2061 103),Z6158,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,Z7243,Z2867,Z2867⟩⟩,⟨⟨Z291,Z4187,Z291,Z291⟩,⟨Z1337,Z5335,Z1337,Z1337⟩,⟨(R u45 Z2333 45),Z6392,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3086 124),(R Z7696 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z561 u76 76),Z4494,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1496 93),Z5547,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2526 49),Z6606,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨Z929,(R (R Z4804 u8 8) u72 72),Z929,Z929⟩,⟨(R u99 Z1850 99),Z5998,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2742,Z6829,Z2742,Z2742⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5137,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R Z2157 u44 44),(R Z6206 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2927 113),Z7312,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4250,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1369,Z5359,Z1369,Z1369⟩,⟨(R u45 Z2385 45),Z6432,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3103 124),(R Z7798 u44 44),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4703,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),Z5621,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2558 113),(R Z6638 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3341⟩,⟨⟨Z970,(R (R Z4825 u8 8) u72 72),Z970,Z970⟩,⟨(R u109 Z1906 109),(R Z6028 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2771,Z6876,Z2771,Z2771⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3998 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z5225,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u99 Z2230 99),Z6242,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u124 Z2985 124),Z7390,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4319,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1408,Z5410,Z1408,Z1408⟩,⟨(R (R Z2457 u16 16) u44 44),Z6512,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3205,Z7846,Z3205,Z3205⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4764 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6676,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3452⟩,⟨⟨Z997,(R (R Z4847 u8 8) u72 72),Z997,Z997⟩,⟨Z1956,(R Z6076 u44 44),Z1956,Z1956⟩,⟨Z2787,Z6987,Z2787,Z2787⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1030,(R (R Z4889 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u103 (R u99 Z2022 99) 103),Z6130,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R u103 Z2833 103),Z7204,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4126,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1299 93),Z5313,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3038,(R Z7556 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u12 Z522 12),Z4434,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1472 29),(R Z5474 u106 106),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2510 113),Z6554,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u124 Z3296 124)⟩,⟨⟨Z906,(R (R Z4789 u8 8) u72 72),Z906,Z906⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5964,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2673,Z6793,Z2673,Z2673⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1091,(R Z5081 u106 106),Z1091,Z1091⟩,⟨Z2068,Z6170,Z2068,Z2068⟩,⟨Z2877,Z7251,Z2877,Z2877⟩⟩,⟨⟨(R Z295 u72 72),Z4203,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1347,Z5340,Z1347,Z1347⟩,⟨(R u45 Z2337 45),(R Z6400 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3090 124),(R Z7722 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4511,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5558,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6614,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3318⟩,⟨⟨Z933,(R (R Z4809 u8 8) u72 72),Z933,Z933⟩,⟨(R u99 Z1854 99),(R Z6004 u44 44),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2750,Z6834,Z2750,Z2750⟩,Z3596⟩⟩,⟨⟨⟨Z87,Z3883,Z87,Z87⟩,⟨Z1148,Z5163,Z1148,Z1148⟩,⟨(R Z2162 u44 44),Z6214,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2942,Z7343,Z2942,Z2942⟩⟩,⟨⟨(R u103 Z346 103),Z4258,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,(R Z5375 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z6440,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7810,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),Z4731,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5674,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u49 Z2577 49),(R (R Z6650 u44 44) u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3357⟩,⟨⟨Z984,(R (R (R Z4831 u8 8) u72 72) u106 106),Z984,Z984⟩,⟨Z1924,Z6038,Z1924,Z1924⟩,⟨Z2775,Z6903,Z2775,Z2775⟩,Z3708⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4013 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1199 u88 88),Z5254,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u124 Z2274 124),Z6254,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z475 12),Z4354,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1412,Z5421,Z1412,Z1412⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6520,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R (R Z4769 u8 8) u72 72),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1733,Z5805,Z1733,Z1733⟩,⟨Z2647,Z6684,Z2647,Z2647⟩,Z3458⟩,⟨⟨(R u24 Z1001 24),(R (R Z4862 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1966,Z6084,Z1966,Z1966⟩,⟨(R Z2810 u39 39),(R (R Z7021 u44 44) u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R (R Z4894 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2042,(R Z6142 u44 44),Z2042,Z2042⟩,⟨(R u24 Z2844 24),(R Z7214 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z256,Z4139,Z256,Z256⟩,⟨Z1321,(R Z5320 u106 106),Z1321,Z1321⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3045,(R Z7581 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z551,Z4462,Z551,Z551⟩,⟨(R u29 Z1483 29),(R Z5493 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2515 113),Z6562,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u96 Z3300 96)⟩,⟨⟨Z921,(R (R Z4794 u8 8) u72 72),Z921,Z921⟩,⟨Z1834,Z5976,Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),Z5093,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨(R Z2888 u88 88),(R Z7265 u44 44),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z299 u72 72),Z4219,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R Z1355 u94 94),Z5347,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2358 109),Z6412,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3095 124),(R Z7747 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4605,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1509 29),Z5588,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6622,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3325⟩,⟨⟨Z953,(R (R Z4814 u8 8) u72 72),Z953,Z953⟩,⟨Z1858,Z6012,Z1858,Z1858⟩,⟨Z2756,(R Z6847 u64 64),Z2756,Z2756⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3978 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),Z5192,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2212 u44 44),Z6222,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2964,(R Z7352 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u1 Z414 1),(R Z4286 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,Z5381,Z1385,Z1385⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7822 u44 44) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z696,(R (R Z4754 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1593 93),(R Z5689 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),Z6656,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3382⟩,⟨⟨Z989,(R (R Z4836 u8 8) u72 72),Z989,Z989⟩,⟨Z1936,Z6050,Z1936,Z1936⟩,⟨Z2779,Z6909,Z2779,Z2779⟩,Z3718⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u24 Z1208 24),(R Z5270 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u45 Z2297 45),(R Z6266 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3018,Z7516,Z3018,Z3018⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨(R u12 Z1421 12),Z5434,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u80 Z2479 80),Z6528,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3235 u64 64)⟩,⟨⟨Z830,(R (R Z4774 u8 8) u72 72),Z830,Z830⟩,⟨Z1751,(R Z5849 u106 106),Z1751,Z1751⟩,⟨(R Z2652 u60 60),Z6694,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3465⟩,⟨⟨Z1005,(R (R Z4867 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1972,Z6092,Z1972,Z1972⟩,⟨Z2818,Z7047,Z2818,Z2818⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3820,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u88 88),(R (R Z4900 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6150,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,(R Z7226 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z281,(R Z4163 u106 106),Z281,Z281⟩,⟨Z1327,Z5328,Z1327,Z1327⟩,⟨Z2329,Z6380,Z2329,Z2329⟩,⟨(R u124 Z3082 124),(R (R Z7617 u44 44) u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z557,Z4478,Z557,Z557⟩,⟨(R u93 Z1492 93),Z5522,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2522,(R Z6567 u64 64),Z2522,Z2522⟩,Z3304⟩,⟨⟨Z925,(R (R Z4799 u8 8) u72 72),Z925,Z925⟩,⟨(R u99 Z1846 99),Z5988,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2714 113),Z6810,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1120,Z5118,Z1120,Z1120⟩,⟨(R u109 Z2128 109),Z6194,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2892 u88 88),(R (R Z7277 u44 44) u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4234,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,Z5353,Z1360,Z1360⟩,⟨(R u109 Z2365 109),(R Z6424 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3099 124),(R Z7758 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z618,(R Z4671 u106 106),Z618,Z618⟩,⟨(R u29 Z1565 29),Z5615,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R Z6630 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3331⟩,⟨⟨Z960,(R (R Z4820 u8 8) u72 72),Z960,Z960⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨Z2764,(R Z6864 u44 44),Z2764,Z2764⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3986 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨(R u99 Z2223 99),(R Z6229 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u124 Z2973 124),Z7372,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4306,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5388,Z1400,Z1400⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6504,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3181 u64 64),Z7835,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4759 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5757,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u113 Z2605 113),Z6668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3432⟩,⟨⟨Z993,(R (R (R Z4842 u8 8) u72 72) u106 106),Z993,Z993⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨Z2783,Z6948,Z2783,Z2783⟩,Z3733⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4034 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u32 32),Z5279,(R (R u24 (R Z1227 u8 8) 24) u32 32),(R (R u24 (R Z1227 u8 8) 24) u32 32)⟩,⟨(R u45 Z2303 45),Z6274,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3028 124),Z7523,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4383,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u96 Z1444 96),Z5441,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u49 Z2490 49),Z6540,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3259⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4779 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5922,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2660,(R Z6708 u64 64),Z2660,Z2660⟩,Z3491⟩,⟨⟨Z1009,(R (R Z4872 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1976,Z6102,Z1976,Z1976⟩,⟨Z2822,(R Z7169 u64 64),Z2822,Z2822⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1024,(R (R (R Z4885 u8 8) u72 72) u106 106),Z1024,Z1024⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6120,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u103 Z2830 103),(R Z7181 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4047 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),Z5308,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2316 109),Z6288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3033 124),(R Z7545 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z517 12),Z4415,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u124 Z1454 124),Z5453,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2506 113),Z6548,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3292⟩,⟨⟨Z883,(R (R Z4785 u8 8) u72 72),Z883,Z883⟩,⟨(R u99 Z1799 99),Z5958,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u124 Z2669 124),Z6771,(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5073,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2062 103),Z6162,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R Z7247 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z292,Z4194,Z292,Z292⟩,⟨Z1341,Z5336,Z1341,Z1341⟩,⟨(R u45 Z2334 45),Z6394,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3087 124),(R Z7711 u64 64),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4506,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1497 93),Z5550,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2527 49),Z6608,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨Z930,(R (R (R Z4806 u8 8) u72 72) u106 106),Z930,Z930⟩,⟨(R u99 Z1851 99),Z6000,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2743,Z6831,Z2743,Z2743⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5148,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z2158 u44 44),(R Z6208 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2928 113),(R Z7319 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4251,Z343,Z343⟩,⟨Z1370,Z5361,Z1370,Z1370⟩,⟨(R u45 Z2386 45),Z6434,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3104 124),(R Z7799 u44 44),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4706,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5623,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2574,(R Z6640 u44 44),Z2574,Z2574⟩,Z3351⟩,⟨⟨Z971,(R (R Z4826 u8 8) u72 72),Z971,Z971⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6030,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2772,(R Z6877 u64 64),Z2772,Z2772⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4002 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z5237,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u99 Z2232 99),Z6244,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u124 Z2987 124),Z7490,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z465,Z4322,Z465,Z465⟩,⟨Z1409,Z5417,Z1409,Z1409⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6514,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3206 u94 94),(R Z7848 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4766 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2616 113),Z6678,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3454⟩,⟨⟨Z998,(R (R Z4848 u8 8) u72 72),Z998,Z998⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨Z2796,(R Z6991 u64 64),Z2796,Z2796⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z4890 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u103 Z2027 103),Z6132,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2835,Z7205,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,Z5314,Z1304,Z1304⟩,⟨(R u109 Z2321 109),Z6352,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3041,Z7559,Z3041,Z3041⟩⟩,⟨⟨Z524,(R Z4442 u106 106),Z524,Z524⟩,⟨(R u29 Z1473 29),Z5475,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2511 113),Z6556,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨Z907,(R (R Z4790 u8 8) u72 72),Z907,Z907⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨(R u124 Z2674 124),Z6795,(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,Z5087,Z1095,Z1095⟩,⟨Z2070,Z6172,Z2070,Z2070⟩,⟨Z2878,Z7252,Z2878,Z2878⟩⟩,⟨⟨(R Z296 u72 72),Z4206,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨(R u45 Z2338 45),Z6406,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3092 124),Z7725,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4574,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1506 29),(R Z5570 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z6616,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3319⟩,⟨⟨Z934,(R (R Z4811 u8 8) u72 72),Z934,Z934⟩,⟨Z1855,Z6006,Z1855,Z1855⟩,⟨Z2752,(R Z6838 u64 64),Z2752,Z2752⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨(R u24 Z1149 24),(R Z5172 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨Z2946,Z7345,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u72 72),Z4262,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨(R u109 Z2409 109),Z6442,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7811 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4751 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),Z5676,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R (R Z6651 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3359⟩,⟨⟨Z985,(R (R Z4832 u8 8) u72 72),Z985,Z985⟩,⟨Z1925,Z6040,Z1925,Z1925⟩,⟨Z2776,Z6904,Z2776,Z2776⟩,Z3710⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4014 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨(R u124 Z2276 124),Z6256,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3011,(R Z7500 u64 64),Z3011,Z3011⟩⟩,⟨⟨Z476,Z4362,Z476,Z476⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R u80 Z2468 80),Z6522,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3228⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R (R Z4770 u8 8) u72 72),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1735,Z5806,Z1735,Z1735⟩,⟨(R Z2649 u60 60),(R Z6688 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3460⟩,⟨⟨(R u24 Z1002 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1967,Z6086,Z1967,Z1967⟩,⟨Z2815,Z7029,Z2815,Z2815⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R Z4896 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2044,(R Z6144 u44 44),Z2044,Z2044⟩,⟨Z2846,Z7216,Z2846,Z2846⟩⟩,⟨⟨Z264,Z4142,Z264,Z264⟩,⟨Z1322,Z5323,Z1322,Z1322⟩,⟨(R u109 Z2325 109),(R Z6374 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3051,Z7582,Z3051,Z3051⟩⟩,⟨⟨Z554,Z4463,Z554,Z554⟩,⟨(R u93 Z1489 93),Z5495,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2517 113),Z6564,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u124 Z3301 124)⟩,⟨⟨Z922,(R (R Z4795 u8 8) u72 72),Z922,Z922⟩,⟨Z1837,Z5978,Z1837,Z1837⟩,⟨(R u49 Z2693 49),(R Z6805 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),Z5101,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u45 Z2084 45),Z6184,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u88 88),Z7266,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z300,(R Z4226 u106 106),Z300,Z300⟩,⟨(R Z1356 u94 94),Z5348,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2359 109),Z6418,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3096 124),(R Z7748 u44 44),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4618,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1510 29),Z5589,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z6624,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3326⟩,⟨⟨Z957,(R (R Z4816 u8 8) u72 72),Z957,Z957⟩,⟨Z1859,Z6014,Z1859,Z1859⟩,⟨Z2757,(R Z6856 u44 44),Z2757,Z2757⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3979 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),Z5196,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2215 u35 35),Z6224,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2965,Z7354,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4294,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5383 u106 106),Z1389,Z1389⟩,⟨(R u109 Z2420 109),Z6494,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3158,(R Z7825 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4755 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1594 93),Z5703,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2602 113),Z6658,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3384⟩,⟨⟨(R u24 Z990 24),(R (R Z4837 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨Z2780,Z6911,Z2780,Z2780⟩,Z3719⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4027 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1214 24),Z5271,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u45 Z2298 45),(R Z6268 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3021 u60 60),Z7517,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4375,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u12 Z1427 12),(R Z5436 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u80 Z2480 80),(R Z6530 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4775 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z5852 u106 106),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R Z2653 u60 60),Z6696,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3467⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z4869 u8 8) u72 72) u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1973,Z6094,Z1973,Z1973⟩,⟨(R u103 Z2819 103),Z7087,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z4903 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u103 Z2057 103),Z6152,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u24 Z2853 24),Z7238,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z282,Z4167,Z282,Z282⟩,⟨Z1328,Z5330,Z1328,Z1328⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3083 124),(R Z7622 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z558,(R Z4486 u106 106),Z558,Z558⟩,⟨(R u93 Z1493 93),Z5523,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2523 49),(R Z6568 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u96 Z3305 96)⟩,⟨⟨Z926,(R (R Z4800 u8 8) u72 72),Z926,Z926⟩,⟨(R u99 Z1847 99),Z5989,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2720 113),(R Z6811 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5126,Z1128,Z1128⟩,⟨(R (R Z2133 u97 97) u106 106),Z6196,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2893,Z7278,Z2893,Z2893⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4235,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1363,Z5354,Z1363,Z1363⟩,⟨(R Z2381 u106 106),Z6426,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R u124 Z3100 124),Z7761,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4675,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1566 29),Z5616,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),(R Z6632 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3333⟩,⟨⟨Z962,(R (R Z4821 u8 8) u72 72),Z962,Z962⟩,⟨(R Z1894 u39 39),Z6022,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2768,(R (R Z6868 u44 44) u64 64),Z2768,Z2768⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3990 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5215 u106 106),Z1187,Z1187⟩,⟨(R u99 Z2224 99),(R Z6231 u64 64),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u124 Z2976 124),(R Z7376 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4310,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,Z5389,Z1403,Z1403⟩,⟨(R u109 Z2424 109),(R Z6506 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3182 u64 64),(R Z7836 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4761 u8 8) u72 72) u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5759,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u113 Z2612 113),(R Z6670 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3433⟩,⟨⟨(R u24 Z994 24),(R (R Z4843 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨Z2784,Z6951,Z2784,Z2784⟩,Z3735⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4035 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u29 Z1255 29),Z5284,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2312 45),Z6276,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3029 124),(R Z7539 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4386,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5442,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨(R u49 Z2491 49),(R Z6541 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3260⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4780 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5926 u44 44),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u124 Z2662 124),(R Z6712 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3493⟩,⟨⟨Z1017,(R (R Z4874 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6106,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R u103 Z2823 103),Z7175,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29680 ok29680)
