import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s34074 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375385) (lf 129752305074196) (lf 90119)) (node (lf 8486322024707295297670) (lf 1008918473160097859) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 2056240) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3227975) (lf 8781713111068560949270) (lf 11476770955)) (node (lf 130303739125901) (lf 9297942725255005323292) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 8265105215404137693238) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 1130537662727225452) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 711654507528044572) (lf 1071947978161913894) (lf 117110136348821)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098997070630109332) (lf 8855446079352376918102) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7584194609) (lf 1107960283043332104) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551960982613777399830) (lf 1135001675037114412) (lf 127557845188696) (lf 10551960982613777399830)) (node (lf 4362543145) (lf 900812292907139112) (lf 4362543145) (lf 4362543145)) (node (lf 1007699) (lf 972862741596012564) (lf 1007699) (lf 1007699)) (node (lf 860249) (lf 6789140487533087719438) (lf 860249) (lf 860249)))) (node (node (node (lf 1089541) (lf 3522847) (lf 6125057705276382412822) (lf 1089541)) (node (lf 57728185999397) (lf 1008923970718318659) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304824) (lf 8855401021365870575662) (lf 106115624304824) (lf 106115624304824)) (node (lf 13134604257418583777316) (lf 1130512370469748792) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 13758603405) (lf 3473749) (lf 1071946878650023972) (lf 13758603405)) (node (lf 25841409253391) (lf 7822284264148849655836) (lf 25841409253391) (lf 25841409253391)) (node (lf 129756131049612) (lf 7896125303430559924288) (lf 129756131049612) (lf 129756131049612)) (node (lf 132507057873101) (lf 6124994647185017716744) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 1008913529384468508) (lf 15570108464) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 918821193858514974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 85221278351368) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 738667307924226060) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 954862087988478004) (lf 1044953867785797712) (lf 1843393)) (node (lf 1007679) (lf 1134999473530830888) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 891797948437413910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054572732) (lf 9530114062) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1543577607) (lf 3506477) (lf 8707610882799672016918) (lf 1543577607)) (node (lf 128104447385737) (lf 1135039058432458864) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 9298023803242437673012) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 15570526312) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745353871) (lf 3514795) (lf 8707755005684329529380) (lf 11745353871)) (node (lf 1071961176664227982) (lf 954848891365916700) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418185) (lf 1008911878103760960) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167084) (lf 747672308155727880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825377289) (lf 963857187447791646) (lf 1071986461069115440) (lf 3825377289)) (node (lf 101717107957927) (lf 8264916056523206393896) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1130538755527983112) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980596) (lf 1044912086343614476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88255274414894044026257412) (lf 107214598553654) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1400987) (lf 8265006130714777223212) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1130504672546062372) (lf 14832803997) (lf 14832803997)) (node (lf 1024097) (lf 738671705970737172) (lf 1024097) (lf 1024097)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 8707691947592964833302) (lf 11208417415)) (node (lf 1417261) (lf 6346436651858344083484) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 1135006070600597556) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 1107994370387132486) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3424633) (lf 7305739406784581795878) (lf 10134659219)) (node (lf 1466419) (lf 756691607272882206) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 954875279644983372) (lf 16309182611) (lf 16309182611)) (node (lf 16040911023) (lf 7969822176946659196936) (lf 16040911023) (lf 16040911023))) (node (node (lf 1269899) (lf 1080971124227833896) (lf 8707908139066776682552) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8264961092519480180776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 747682759824424974) (lf 123709622509781) (lf 123709622509781)) (node (lf 135805122822326) (lf 9002902897670079692812) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 30239724216359) (lf 1135012667535654947) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 954857687458938924) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 828753601303609382) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 81369229557780) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 9002902902068126203924) (lf 1335429)) (node (lf 22542605918217) (lf 112158642372675) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 16844980272) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7305658340891777351716) (lf 7453250302387237781643)) (node (lf 846771849111306380) (lf 7527082315773431414812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 76974940848136) (lf 16040943787) (lf 16040943787))) (node (node (lf 954862087519248530) (lf 864780749122306076) (lf 12348489776) (lf 954862087519248530)) (node (lf 101716973740197) (lf 7527136360068471586846) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 1080981566769725526) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129454063665) (lf 6051198665889813790732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12819095703) (lf 864786796906020910) (lf 135254426697816) (lf 12819095703)) (node (lf 101717107974313) (lf 8265096200508301541416) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 1071941933398343700) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 8560027918612425900046) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1409392645) (lf 3309861) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 57727649128457) (lf 117658683949142) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630403) (lf 1008901982499110958) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 972878682836893752) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603750411) (lf 3408215) (lf 7969822192339821985828) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 9298023790048298139676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040681671) (lf 918839885556187200) (lf 16040681671) (lf 16040681671)) (node (lf 130307900154029) (lf 7305586267904576503816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 85770363232284) (lf 1098987168514752560) (lf 118209782145159)) (node (lf 9002857885867424645268) (lf 8855401012569777553438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 10402988040) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 7969732107153134878732) (lf 8389566517) (lf 8389566517))) (node (node (lf 417827) (lf 1008913530995081268) (lf 1099005860212703312) (lf 417827)) (node (lf 1564861) (lf 7084360466799689891884) (lf 1564861) (lf 1564861)) (node (lf 6510321693) (lf 972859991139221526) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 891790796914212878) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 10066722838) (lf 2617368583)) (node (lf 1044928033423917192) (lf 131954482593904) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15503777927) (lf 7822338320538517733428) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 15973179502) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3424613) (lf 8781695104366632828964) (lf 11745222795)) (node (lf 62125695688749) (lf 9298167905236374257692) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271053890756684) (lf 8265096218100487585864) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 9298240007367613317292) (lf 747672310303211528) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261038683465875464) (lf 1134996726899245086) (lf 118759604551736) (lf 1261038683465875464)) (node (lf 105015777091735) (lf 8264925063722461151272) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401673) (lf 747682759690207244) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 7305739392490930634764) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 918839882200670272) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548349) (lf 7527172396562072010796) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 972867689868099620) (lf 6510338135) (lf 6510338135)) (node (lf 8389402689) (lf 7969732111551181389844) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1122313) (lf 3473723) (lf 118757322850326) (lf 1122313)) (node (lf 26941055082509) (lf 7527028272577902870556) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 8855301946572114755638) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 138004682096720) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1220629) (lf 3375485) (lf 8707691956389057855526) (lf 1220629)) (node (lf 12282405043) (lf 8855211861385427648542) (lf 12282405043) (lf 12282405043)) (node (lf 12544200349672429731860) (lf 1008918475173527628) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 62129856946257) (lf 9127460872) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478164980977407000588) (lf 107213659029544) (lf 118760544075846) (lf 10478164980977407000588)) (node (lf 9076653868811560468630) (lf 7822284270745919422504) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 137998239399950) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986913369) (lf 8707836057283482812428) (lf 7986913369) (lf 7986913369))) (node (node (lf 88859811120685952352403462) (lf 105564056043584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12685058205) (lf 8855446056262632734764) (lf 12685058205) (lf 12685058205)) (node (lf 15101305049) (lf 891803996086911014) (lf 15101305049) (lf 15101305049)) (node (lf 3211529) (lf 1098959680723877908) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3473693) (lf 1098959680724140052) (lf 1335431)) (node (lf 57727649128487) (lf 1008922871206674499) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819226783) (lf 864786794422992942) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 138004547862576) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3178833) (lf 9002758795676143108132) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 9297969746852769595420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1135007170112225334) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 666607514862911496) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080563219) (lf 900805692213452828) (lf 1044936275599491120) (lf 2080563219)) (node (lf 134702859493557) (lf 8855301933377975222302) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 1135030259856408672) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507124990184) (lf 666609716033650700) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12953313437) (lf 1080959579020197934) (lf 135255500439656) (lf 12953313437)) (node (lf 105565532897460) (lf 8265105207707556298792) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 828740400520232974) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 8781388851895389683734) (lf 10000343173)) (node (lf 101716168335525) (lf 1080987068958376032) (lf 101716168335525) (lf 101716168335525)) (node (lf 56630687899719) (lf 8264961099116549947444) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1107986671658254392) (lf 1892455) (lf 1892455))) (node (node (lf 1215997189164187654) (lf 3391835) (lf 11006509092) (lf 1215997189164187654)) (node (lf 131403384971431) (lf 9298059818845317169180) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040648847) (lf 9298113881832055013440) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091597) (lf 6125057697579801018376) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 130849266335792) (lf 963870385950048390)) (node (lf 65424767508503) (lf 1008893186406088734) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 137997836746760) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576213) (lf 6789149493632830849036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1466531) (lf 98964502765620) (lf 1099009158747635792) (lf 1466531)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1071941933532561430) (lf 6241755165) (lf 6241755165)) (node (lf 8523849793) (lf 6124994653782087483412) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 4765048839) (lf 3391797) (lf 1044917583901753366) (lf 4765048839)) (node (lf 3154485291) (lf 6198817663272125448220) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8265096207105371308084) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 16510050422) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 3309929) (lf 11140464678) (lf 11745353871)) (node (lf 35737416605737) (lf 1134992876461064220) (lf 35737416605737) (lf 35737416605737)) (node (lf 7718232147) (lf 9298122893429356281928) (lf 7718232147) (lf 7718232147)) (node (lf 69826438291503) (lf 9127198728) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261056277933637640) (lf 783718705078321192) (lf 8781541992974418231352) (lf 1261056277933637640)) (node (lf 135802102669463) (lf 7379508369780556333096) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288981) (lf 10403020812) (lf 6510288981) (lf 6510288981)) (node (lf 65428660084791) (lf 9395896332) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 125905692565637) (lf 954870336271843392) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389140541) (lf 7822338316140471222316) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 1130531060825522212) (lf 6376054815) (lf 6376054815)) (node (lf 7584096321) (lf 9076536755975767752724) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11342520455) (lf 3375425) (lf 972859988790345750) (lf 11342520455)) (node (lf 90671650296583557193433100) (lf 756690507761254428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127557845983430) (lf 8265042165009354391606) (lf 127557845983430) (lf 127557845983430)) (node (lf 1080992019110461640) (lf 1130533263338471512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704491029) (lf 3506557) (lf 11140726822) (lf 5704491029)) (node (lf 16308953267) (lf 8264925058224903012382) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 8855401042256591503444) (lf 134704738771155) (lf 134704738771155)) (node (lf 62129856913457) (lf 130851011411976) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312397) (lf 864785690951942188) (lf 134153707094086) (lf 10537312397)) (node (lf 3825655861) (lf 9298023796645367906344) (lf 3825655861) (lf 3825655861)) (node (lf 778333) (lf 738671711003901972) (lf 778333) (lf 778333)) (node (lf 974905) (lf 6124994650483552600078) (lf 974905) (lf 974905))) (node (node (lf 100616656707719) (lf 963880277192015907) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564735) (lf 1080958477025542188) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843)) (node (lf 3178765) (lf 7969822183543728963604) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597579) (lf 3408159) (lf 8781695095570539806740) (lf 1597579)) (node (lf 31339370061861) (lf 1135023662652096579) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 918829989951537198) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 138005219033136) (lf 7852597349) (lf 7852597349))) (node (node (lf 13758472331) (lf 3342675) (lf 891802890870849572) (lf 13758472331)) (node (lf 26941189316623) (lf 8855256896282189807644) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285601153036) (lf 8855337980866691924032) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792233005) (lf 7969660047360073564168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 30238650327059) (lf 954848888547205148) (lf 1107986671322202160) (lf 30238650327059)) (node (lf 134702859460773) (lf 8855337962174994251806) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215052822) (lf 738675560167014408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 675616913140924428) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075615) (lf 819754099167117364) (lf 1044943972181082182) (lf 15101075615)) (node (lf 516157) (lf 9298167911833444024360) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 828744803063103510) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 7305739393590442262542) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074183301) (lf 3375405) (lf 91269531746326) (lf 11074183301)) (node (lf 128105521160359) (lf 1135030264486920288) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217821732469624815622) (lf 7822284277342989189172) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 1269840) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171595) (lf 3539291) (lf 130852890460196) (lf 1171595)) (node (lf 855780147877691534) (lf 7896161312436369653788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130856783528078) (lf 9298122889031309770816) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127590573) (lf 7969732104954111623176) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972877333) (lf 864777994370547742) (lf 1062968266563715120) (lf 5972877333)) (node (lf 93694038668630720082395158) (lf 6420241649148895789096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061472918) (lf 1130531058946473992) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461493) (lf 9395634188) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88253503491431971867082756) (lf 1008906383028650038) (lf 8781713156148537688168) (lf 88253503491431971867082756)) (node (lf 2056383) (lf 7379562415175108132908) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1130494776941264932) (lf 16980386013) (lf 16980386013)) (node (lf 8523751521) (lf 7969669061156398088212) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 101165136543766) (lf 13355786375)) (node (lf 15772000427) (lf 8264852999531353325596) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 8855446060660679245876) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1044943975603830854) (lf 1908841) (lf 1908841))) (node (node (lf 1155209) (lf 3482023) (lf 1044926379994775590) (lf 1155209)) (node (lf 11215908654132681343016) (lf 7379454321087469649950) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309199059) (lf 9298239987019668127816) (lf 16309199059) (lf 16309199059)) (node (lf 16175194343) (lf 1062924286098276360) (lf 16175194343) (lf 16175194343))) (node (node (lf 253979) (lf 918841537642201128) (lf 1071957873766563896) (lf 253979)) (node (lf 135802505322663) (lf 9297969753449839362088) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288969) (lf 1062934733606715404) (lf 6510288969) (lf 6510288969)) (node (lf 135805928259798) (lf 134149814779916) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8412490009117514285188) (lf 1008911876090257472) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4094009373) (lf 918828890439909420) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 1098968479434702884) (lf 15101321375) (lf 15101321375)) (node (lf 3219847) (lf 9002758786880050085908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490266249) (lf 3506497) (lf 8707836062781040951318) (lf 13490266249)) (node (lf 90673421238057828838834188) (lf 9297933718055750565916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127557845983368) (lf 918834387998048310) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080992019110232232) (lf 1130538760896692312) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 117108525670547) (lf 3408255) (lf 135251071254566) (lf 117108525670547)) (node (lf 29140480991253) (lf 8264952079822667284510) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1008922873220038740) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584194665) (lf 7969885227341442498568) (lf 7584194665) (lf 7584194665))) (node (node (lf 34636696838159) (lf 918841537910636588) (lf 15838576720) (lf 34636696838159)) (node (lf 4362543157) (lf 7896107275837910876200) (lf 4362543157) (lf 4362543157)) (node (lf 778323) (lf 10403086356) (lf 778323) (lf 778323)) (node (lf 958553) (lf 675618014800035854) (lf 958553) (lf 958553))) (node (node (lf 6715398561535624495238) (lf 109959619084355) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8523358271) (lf 8855247898978539700270) (lf 8523358271) (lf 8523358271)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 108861583835156) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 130851816718356) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1008918479804039244) (lf 1384489) (lf 1384489)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 108862053597232) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3293511) (lf 747687701318516772) (lf 13624254603)) (node (lf 103915460010125) (lf 783712105525526556) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 8855401025763917086774) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 1108016360619688046) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 774708756574732316) (lf 1107976775717748774) (lf 117110136283269)) (node (lf 93091568025198314593337380) (lf 8855256897381701435422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653364884) (lf 9298167937122211463254) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129722499121) (lf 8560262102494514708488) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777399822) (lf 94568939765804) (lf 129756868477016) (lf 10551960982613777399822)) (node (lf 532537) (lf 8265060171711282511912) (lf 532537) (lf 532537)) (node (lf 104576584825608356753915930) (lf 972858891627593748) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 860217) (lf 90169483231246) (lf 860217) (lf 860217)))) (node (node (node (lf 872488965) (lf 3178789) (lf 738672805482364950) (lf 872488965)) (node (lf 57727112224777) (lf 1080981565829988419) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 963865986225324078) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 101165472284728) (lf 15906709733) (lf 15906709733))) (node (node (lf 13758734477) (lf 3490133) (lf 1098968476816900132) (lf 13758734477)) (node (lf 34637770711055) (lf 7896071240443822080028) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 8265060184905422045248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 675614714117668872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 1134996726765027356) (lf 15838576688) (lf 100615985488007)) (node (lf 9002857885867424759956) (lf 8265096195010743402526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 137997836484616) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 6789140486433576091660) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507292) (lf 963869287243235380) (lf 1108004263508508752) (lf 123158188507292)) (node (lf 417835) (lf 8264925065921484406828) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 85222218137622) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 118756785979406) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 8781397859094644441110) (lf 2617319431)) (node (lf 128105521160329) (lf 1135039060579942512) (lf 128105521160329) (lf 128105521160329)) (node (lf 118210990497927) (lf 864790092957876276) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 16846225512) (lf 6912794663) (lf 6912794663))) (node (node (lf 1302671) (lf 3162467) (lf 8560262117887677497380) (lf 1302671)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 9298239982621621616704) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 6789149491433807593480) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972860937) (lf 1008893184392585246) (lf 1108016358136594480) (lf 5972860937)) (node (lf 101717107957911) (lf 8855211866882985787432) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 698140415009931276) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513849524) (lf 1098955282677366796) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99517413531813) (lf 900825489529700416) (lf 99517413531813) (lf 99517413531813)) (node (lf 2056363) (lf 8855301941074556616748) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 11007123492) (lf 16980353229) (lf 16980353229)) (node (lf 1024065) (lf 6789140490831622602772) (lf 1024065) (lf 1024065)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 9076626829067826954262) (lf 13355901063)) (node (lf 26941055131685) (lf 6420223628153316507676) (lf 26941055131685) (lf 26941055131685)) (node (lf 12101532535098593321030) (lf 7379562420672666271798) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 132506789404873) (lf 138003205521488) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161191059) (lf 3449251) (lf 828753596270444582) (lf 14161191059)) (node (lf 3691421747) (lf 6420241643651337650206) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 963882478899740748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1080995317913796782) (lf 8560117987306438590472) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286173) (lf 1134999476013858856) (lf 8781695115361749106744) (lf 1286173)) (node (lf 9076653869361651925142) (lf 8855256902879259574312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441764553) (lf 10403037198) (lf 119311441764553) (lf 119311441764553)) (node (lf 1112522164304265398) (lf 1044912086343876620) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88858040197222780681601030) (lf 1135012670153392192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953559197) (lf 8265105209906579554348) (lf 12953559197) (lf 12953559197)) (node (lf 6510288977) (lf 1130504672680280102) (lf 6510288977) (lf 6510288977)) (node (lf 3514795) (lf 972858889278455828) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 972858889278717972) (lf 1597573)) (node (lf 57727112241189) (lf 112163273293900) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1925315) (lf 118757658394672) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3391821) (lf 7969741127546529169444) (lf 1155085)) (node (lf 1062952877763674276) (lf 7822230220953321111580) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921869) (lf 1008906380545622070) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234301610) (lf 78074452492296) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954862087049461892) (lf 864776894858919964) (lf 891813885987192880) (lf 954862087049461892)) (node (lf 134702322573477) (lf 7822284265248361283614) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106488855) (lf 1135024762298269782) (lf 48934106488855) (lf 48934106488855)) (node (lf 7583965233) (lf 666609713886167052) (lf 7583965233) (lf 7583965233))) (node (node (lf 14966579351) (lf 918829992434565166) (lf 129757942218856) (lf 14966579351)) (node (lf 106115288719529) (lf 8855392010868080934952) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056413) (lf 1098963531162615828) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 9076536752677232869390) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 57728185999369) (lf 117656200593475) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663171) (lf 1080959576537169966) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1044936279022436408) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 3424599) (lf 8560118002699601379364) (lf 25840603750407)) (node (lf 91277957943850287122169870) (lf 864776898818342940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 7896161332227578953792) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091621) (lf 675614716265152520) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 819742003734659206) (lf 107212853723164) (lf 118753162035248) (lf 819742003734659206)) (node (lf 1499191) (lf 963857190132301854) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 16845438984) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 8560027917512914272268) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351843) (lf 1080962877555081268) (lf 1108013059601662032) (lf 1351843)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1130522263792844822) (lf 6241820749) (lf 6241820749)) (node (lf 1040509) (lf 972855590743834638) (lf 1040509) (lf 1040509)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 891795194289455126) (lf 4764852231)) (node (lf 1044936279962468488) (lf 138549404876924) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8486466154191170060422) (lf 8265060178308352278580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 16846274670) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3178857) (lf 9003056033251550101540) (lf 96217938911367)) (node (lf 35737416622121) (lf 1008892086894460956) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271053890756680) (lf 9298113886230101524552) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275651919880) (lf 89620801896478) (lf 127555697705016) (lf 1261056275651919880)) (node (lf 135802505339063) (lf 9297942731852075089960) (lf 135802505339063) (lf 135802505339063)) (node (lf 729175) (lf 85221546786828) (lf 729175) (lf 729175)) (node (lf 8523800663) (lf 7969822179145682452492) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229469349) (lf 918841539252813888) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575925) (lf 8265042159511796252716) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1044925280483049499) (lf 8523620447) (lf 8523620447)) (node (lf 925793) (lf 8560027921910960783380) (lf 925793) (lf 925793)))) (node (node (node (lf 4899020805) (lf 3506491) (lf 127553416003606) (lf 4899020805)) (node (lf 59926672416805) (lf 7822176177757792567324) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 9298023804341949300790) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388457) (lf 138005084799056) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1946329107) (lf 3391869) (lf 8781478932684030279718) (lf 1946329107)) (node (lf 12148170899) (lf 774706005782396958) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 1080976069211586636) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 118756383326216) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10478164998020038606868) (lf 783720904101576748) (lf 127556637229126) (lf 10478164998020038606868)) (node (lf 1515577) (lf 7896071247040891846696) (lf 1515577) (lf 1515577)) (node (lf 119311374647496) (lf 972862741193359374) (lf 119311374647496) (lf 119311374647496)) (node (lf 7986913337) (lf 6051198666989325418510) (lf 7986913337) (lf 7986913337))) (node (node (lf 100617059377319) (lf 105561572532288) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091061) (lf 9298167914032467279916) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095064) (lf 1130512369261789222) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227913) (lf 101165002326036) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597575) (lf 3490077) (lf 1107966880113098772) (lf 1597575)) (node (lf 31338833174537) (lf 1008922877850550356) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581121) (lf 7896107279136445759534) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 134150821412912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 9076545771971115532324) (lf 9887652997285959254020)) (node (lf 1062952877763625100) (lf 810733703289798684) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12249124504285802504266) (lf 7822320312737077985344) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691241495) (lf 900827138327379996) (lf 1062950674377408560) (lf 3691241495)) (node (lf 101716973625493) (lf 9298023791147809767454) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 1135039055949430896) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175186156) (lf 8707529812508821061644) (lf 16175186156) (lf 16175186156))) (node (node (lf 15100797085) (lf 1135002774548742190) (lf 134156257230956) (lf 15100797085)) (node (lf 101717040857256) (lf 8855401018067335692328) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 9529851918) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 9076536757075279380502) (lf 11074084997)) (node (lf 92919941079177) (lf 1135030259721961507) (lf 92919941079177) (lf 92919941079177)) (node (lf 47833655336967) (lf 819754096684089396) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449944167) (lf 1130538758749208632) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215997190170861574) (lf 3440987) (lf 118758262374436) (lf 1215997190170861574)) (node (lf 131403384971407) (lf 900805695837372444) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783528134) (lf 954868682575216704) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091565) (lf 738665108900970504) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963870386419851398) (lf 810737553727979550) (lf 134148203872304) (lf 963870386419851398)) (node (lf 30239992635415) (lf 9298239963929923944478) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 972862740790706184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576181) (lf 91268860657676) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351717) (lf 107214464335924) (lf 1108016358136594512) (lf 1351717)) (node (lf 1564851) (lf 810742499382820908) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130534358420930582) (lf 8389369885) (lf 8389369885)) (node (lf 1040497) (lf 675621311187435540) (lf 1040497) (lf 1040497)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 1062931982679670806) (lf 9597689991)) (node (lf 7181033515) (lf 6641539521041959993372) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 954862085505450036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 16846340214) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722761) (lf 3342697) (lf 891803990382477350) (lf 9597722761)) (node (lf 62125695672361) (lf 6346436652957855711262) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839151123) (lf 963880279876485192) (lf 5839151123) (lf 5839151123)) (node (lf 13503521126143666995246) (lf 74772159791112) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1261056277933621256) (lf 864783498371137576) (lf 972878680488017976) (lf 1261056277933621256)) (node (lf 100617327796375) (lf 7527082322370501181480) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385289) (lf 16845471756) (lf 5973385289) (lf 5973385289)) (node (lf 69826975031351) (lf 118756651761676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229436549) (lf 963875884313002048) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094074925) (lf 7896125292435443646508) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 1062939682415673380) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13490004103) (lf 3408193) (lf 1044917583902015510) (lf 13490004103)) (node (lf 90673421238059478307651620) (lf 7084324429206577840156) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 118760746303624) (lf 8855337975369133785142) (lf 118760746303624) (lf 118760746303624)) (node (lf 1080992019110461608) (lf 1071975468972752984) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5704687637) (lf 3539325) (lf 118758396592166) (lf 5704687637)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 963886876946251860) (lf 119311307530389) (lf 119311307530389)) (node (lf 7584211025) (lf 134149546344456) (lf 7584211025) (lf 7584211025))) (node (node (lf 12684861589) (lf 878307491996762156) (lf 135253218738246) (lf 12684861589)) (node (lf 3825655861) (lf 864783495888109608) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 747682760227078164) (lf 761939) (lf 761939)) (node (lf 7986815065) (lf 675618012652552206) (lf 7986815065) (lf 7986815065))) (node (node (lf 127005875314855) (lf 963880277192015939) (lf 127005875314855) (lf 127005875314855)) (node (lf 4362592311) (lf 1135001672554086444) (lf 4362592311) (lf 4362592311)) (node (lf 843811) (lf 1071947981182058534) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 8560117993903508357140) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335443) (lf 3440927) (lf 9003056024455457079316) (lf 1335443)) (node (lf 26940786647049) (lf 116559172321364) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806208975238779568176) (lf 8265096203806836424750) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 12349300792) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 3375445) (lf 972867685371478052) (lf 11610988677)) (node (lf 61026184060967) (lf 819740902544556060) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 9298059838636526469184) (lf 130305886871693) (lf 130305886871693)) (node (lf 110016382146554406048989228) (lf 8707529810309797806088) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 13288128560) (lf 47832447049751)) (node (lf 134702859460757) (lf 9298059819944828796958) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662547) (lf 6789077436038792790028) (lf 16443662547) (lf 16443662547))) (node (node (lf 1581213) (lf 864790095440904244) (lf 1098987168514834502) (lf 1581213)) (node (lf 499763) (lf 1008898683964227624) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1130504671606538262) (lf 1728667) (lf 1728667)) (node (lf 139104664527037) (lf 7969822180245194080270) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 738671712145571973) (lf 3391789) (lf 7305658333195195957270) (lf 738671712145571973)) (node (lf 128104447402121) (lf 123156242088032) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504384708614) (lf 7896071253637961613364) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 2056272) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 3318163) (lf 135250937036836) (lf 10671480967)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130856783495310) (lf 963875881829974080) (lf 130856783495310) (lf 130856783495310)) (node (lf 130307497500845) (lf 8560027915313891016712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3825393673) (lf 878307491057238046) (lf 1062977062656868400) (lf 3825393673)) (node (lf 93696104730989123407855638) (lf 7084324435803647606824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664330421) (lf 891789696731316236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414894044227608610) (lf 1008913531129298998) (lf 9076870068527682142312) (lf 88255274414894044227608610)) (node (lf 1466539) (lf 7527136367765052981292) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 90170355744804) (lf 15101304989) (lf 15101304989)) (node (lf 8523751489) (lf 8559964871516177481748) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 828744800177422358) (lf 10134610055)) (node (lf 11745452171) (lf 8855148809891132719132) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 9298167918430513791028) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584161865) (lf 1071965573368102982) (lf 7584161865) (lf 7584161865))) (node (node (lf 9530605704) (lf 3252619) (lf 1098969576328527910) (lf 9530605704)) (node (lf 11216124826914795126824) (lf 7822176178857304195102) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 1080973870188331080) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058031) (lf 1098953083654111240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 1008898686447255592) (lf 8707836081472738623544) (lf 1286299)) (node (lf 135802505322647) (lf 810740300359565352) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 1130533258238197772) (lf 6510288969) (lf 6510288969)) (node (lf 135805928259766) (lf 891789697402585100) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 1107975678689460260) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 9076545763175022510100) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812293645844612) (lf 3547567) (lf 9076770944255903072278) (lf 900812293645844612)) (node (lf 90673421238059478307602444) (lf 774704906270769180) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 8265096208204882935862) (lf 1663051) (lf 1663051)) (node (lf 1080992018976014504) (lf 1071984265065775208) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 117110136283283) (lf 3441023) (lf 8560181054193896308774) (lf 117110136283283)) (node (lf 64324987412517) (lf 810734802801426462) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269854716114) (lf 9298239993616737894484) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129722695761) (lf 8560181037701221892104) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 52228882882575) (lf 963864889196724268) (lf 15972810832) (lf 52228882882575)) (node (lf 3825639465) (lf 8265042157312772997160) (lf 3825639465) (lf 3825639465)) (node (lf 778315) (lf 16845537300) (lf 778315) (lf 778315)) (node (lf 958521) (lf 8781325797102559870990) (lf 958521) (lf 958521))) (node (node (lf 8486322024707362447522) (lf 109964250038344) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4228309039) (lf 9297969756748374245422) (lf 4228309039) (lf 4228309039)) (node (lf 1990885) (lf 101165472088112) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 9932767252) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 134150351650836) (lf 1106053)) (node (lf 26940786663461) (lf 1135019264605519939) (lf 26940786663461) (lf 26940786663461)) (node (lf 8523341855) (lf 9297978763947629002798) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 138001997414448) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3342663) (lf 6789149506826970382372) (lf 11476787339)) (node (lf 130304812884133) (lf 7084360458003596869660) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 963870384271835190) (lf 1925323) (lf 1925323)) (node (lf 15906726059) (lf 1130538762373087342) (lf 15906726059) (lf 15906726059))) (node (node (lf 810733704834072708) (lf 783715955829489692) (lf 8560262118987189125158) (lf 810733704834072708)) (node (lf 93091568025198314593337364) (lf 819742002056183838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269854716052) (lf 1008923972731666518) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 7584161873) (lf 9076842994153359736840) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572064459407374) (lf 94566456254508) (lf 130856380121176) (lf 86441664369572064459407374)) (node (lf 466985) (lf 9298077839840896450600) (lf 466985) (lf 466985)) (node (lf 1827037) (lf 1130522263658627092) (lf 1827037) (lf 1827037)) (node (lf 729145) (lf 7305649321597894688782) (lf 729145) (lf 729145)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 6789140491931134230550) (lf 1409359877)) (node (lf 31339370061833) (lf 1135024764781297750) (lf 31339370061833) (lf 31339370061833)) (node (lf 614467) (lf 8855446057362144362542) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 101163324801080) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 101166076067876) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 8265006121918684200988) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 8855355995265201438784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127639757) (lf 6789077433839769534472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532423) (lf 1134992876326379548) (lf 15972810800) (lf 118208171532423)) (node (lf 9002839869819446395028) (lf 954849990877544478) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 828747552714588168) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679221) (lf 90169349013516) (lf 7852679221) (lf 7852679221))) (node (node (lf 303139) (lf 1008905283517022260) (lf 1062977062656868432) (lf 303139)) (node (lf 1007659) (lf 9297942734051098345516) (lf 1007659) (lf 1007659)) (node (lf 6510321749) (lf 137998776270870) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 127552879132686) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4764803079) (lf 3408175) (lf 9076545764274534137878) (lf 4764803079)) (node (lf 828755251310133384) (lf 131952335110256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15503909063) (lf 7822320306140008218676) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 15838961772) (lf 16040927463) (lf 16040927463))) (node (node (lf 1433743) (lf 3309923) (lf 8707836070477622345764) (lf 1433743)) (node (lf 26941189365801) (lf 963856090620674076) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078755400) (lf 1080969472141819968) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 91268592222216) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5973155861) (lf 1008913529518686238) (lf 108863999754296) (lf 5973155861)) (node (lf 135802102669491) (lf 9297933724652820332584) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 738675560435449868) (lf 6510288983) (lf 6510288983)) (node (lf 1103514964915290292) (lf 1107962482066325516) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95119098552453) (lf 900825483422752832) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056347) (lf 9298023798844391161900) (lf 2056347) (lf 2056347)) (node (lf 16980353181) (lf 891802896575283236) (lf 16980353181) (lf 16980353181)) (node (lf 8389533793) (lf 90169885884436) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 108861718052886) (lf 13356032135)) (node (lf 24741897609229) (lf 6641584557038233780252) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101460473106039095304) (lf 7896071254737473241142) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132506789404841) (lf 127553751547984) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161207443) (lf 3187075) (lf 7969822193439333613606) (lf 14161207443)) (node (lf 3557187603) (lf 7084324430306089467934) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 8855446073854818779212) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385))) (node (node (lf 33537050976269) (lf 1135014319756378152) (lf 8781713129760258621496) (lf 33537050976269)) (node (lf 9076626847213796245654) (lf 819747499614322728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 16845488142) (lf 123709622509769) (lf 123709622509769)) (node (lf 974965) (lf 1062926485121794060) (lf 974965) (lf 974965))) (node (node (lf 88859811084653856798556166) (lf 1135012667535679552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16980123837) (lf 8855401020266358947884) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 11141341222) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3383707) (lf 1044916484390125588) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 1044916484390387732) (lf 1138823)) (node (lf 31339370061863) (lf 963886874261880899) (lf 31339370061863) (lf 31339370061863)) (node (lf 12819292335) (lf 8855301942174068244526) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 127553751547952) (lf 1925283) (lf 1925283))) (node (node (lf 42333143932939) (lf 3440973) (lf 8560036937906308562980) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 7896017197248293535772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59929625501773) (lf 9298239977124063477814) (lf 59929625501773) (lf 59929625501773)) (node (lf 1941613) (lf 5534689829625983565832) (lf 1941613) (lf 1941613))) (node (node (lf 954862087519248516) (lf 878307490923020316) (lf 101160438923312) (lf 954862087519248516)) (node (lf 103916265447589) (lf 7896071241543333707806) (lf 103916265447589) (lf 103916265447589)) (node (lf 65427317907527) (lf 9298240000213807661152) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507192107241) (lf 6789068428839538032652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140077751713934) (lf 1008901984982138926) (lf 130857453863016) (lf 8191210140077751713934)) (node (lf 106115288703145) (lf 9298113868637915480104) (lf 106115288703145) (lf 106115288703145)) (node (lf 1810587) (lf 1107970730417373204) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 747675606690611214) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483200005) (lf 3211559) (lf 8560027923010472411158) (lf 2483200005)) (node (lf 89464347826474012186542088) (lf 117660831432790) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1728707) (lf 1135002772065714222) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 1071957876786708536) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3539287) (lf 8707691955289546227748) (lf 9961448981879698046982)) (node (lf 91277957943849737030778894) (lf 7822320292945868685340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040681615) (lf 8265096213702441074752) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 7969669054559328321544) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 963857191810515078) (lf 756694358199435294) (lf 127550328799280) (lf 963857191810515078)) (node (lf 31339772698647) (lf 8855446048566051340318) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1130512367248523272) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852433461) (lf 9002749775282748817420) (lf 7852433461) (lf 7852433461))) (node (node (lf 1368227) (lf 1135006073083625524) (lf 1071986461069115472) (lf 1368227)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1044920335768289302) (lf 8389369941) (lf 8389369941)) (node (lf 8523849841) (lf 1044913185855504398) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 82468741185558) (lf 2617434119)) (node (lf 1044936279962452104) (lf 138546921832515) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1646665) (lf 918833288486420532) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 16375832692) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3211625) (lf 9076843009546522525732) (lf 10671480967)) (node (lf 62125695688745) (lf 9298239962830412316700) (lf 62125695688745) (lf 62125695688745)) (node (lf 1728595) (lf 954873080621727816) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 9002758780282980319240) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1261056277933637652) (lf 86869874860062) (lf 129754720993336) (lf 1261056277933637652)) (node (lf 101717107859607) (lf 783718702595293224) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 137998104920076) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800631) (lf 8707691942095406694412) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413499013) (lf 954868685058244672) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 9298059827641410191404) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079)) (node (lf 925761) (lf 8707601874500905631764) (lf 925761) (lf 925761)))) (node (node (node (lf 4899282953) (lf 3522875) (lf 129752439291926) (lf 4899282953)) (node (lf 59926672416781) (lf 8264898035527627112476) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 864791192469504054) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 138005219033168) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1946329093) (lf 3416479) (lf 9002839861568947552294) (lf 1946329093)) (node (lf 16308936883) (lf 7084333437505344225310) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623764) (lf 1135019264740130892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7584211049) (lf 127552476479496) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606860) (lf 810742501865848876) (lf 129755660517446) (lf 10478164998020038606860)) (node (lf 35737953558581) (lf 8265006128515753967656) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687688) (lf 1071941932995690510) (lf 123159866687688) (lf 123159866687688)) (node (lf 974953) (lf 6789068429939049660430) (lf 974953) (lf 974953))) (node (node (lf 96218610196615) (lf 107215269642304) (lf 96218610196615) (lf 96218610196615)) (node (lf 16980091053) (lf 1008900882987483180) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 91269867634726) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 7305739396888977145876) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 9002983966861419020308) (lf 1204363)) (node (lf 57728185999399) (lf 1080980469741125716) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592305) (lf 900815591442022446) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 138005084799024) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3244369) (lf 828752495148138532) (lf 9887797121270128132100)) (node (lf 1433647) (lf 7084369465202851627036) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 7896107289032050409536) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 62129722466349) (lf 81372987424776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838725143) (lf 918841536836894748) (lf 1071957873766367280) (lf 5838725143)) (node (lf 134702591025317) (lf 864777998329970718) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 10402881584) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186152) (lf 9002677717688710758412) (lf 16175186152) (lf 16175186152))) (node (node (lf 1581215) (lf 95668451393582) (lf 135255768875116) (lf 1581215)) (node (lf 105565532897448) (lf 963862687690440744) (lf 105565532897448) (lf 105565532897448)) (node (lf 1826971) (lf 85222217875478) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1044913185855242254) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000375941) (lf 3424553) (lf 747680004737122326) (lf 10000375941)) (node (lf 128104447402149) (lf 1135030262339436640) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027664485213765386246) (lf 7379562419573154644020) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986815079) (lf 13288824902) (lf 7986815079) (lf 7986815079))) (node (node (lf 10671480971) (lf 3473755) (lf 127554355527716) (lf 10671480971)) (node (lf 131404458746023) (lf 7822338307344378200092) (lf 131404458746023) (lf 131404458746023)) (node (lf 122059348295822) (lf 8265105220901695832128) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057627309) (lf 6789140484234552836104) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675913) (lf 819744752982736926) (lf 135247849717808) (lf 1543675913)) (node (lf 65424633258023) (lf 1080950780444147742) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1130522262853320712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134706483601589) (lf 8560036924712169029644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 9003056061838852423768) (lf 29140078370853)) (node (lf 1564843) (lf 8264961094718503436332) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1130538756467507222) (lf 15101305045) (lf 15101305045)) (node (lf 1040481) (lf 6789077440436839301140) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 1071939182068629526) (lf 10134560903)) (node (lf 11745468587) (lf 7084261378811794538524) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 8265105214304626065460) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 108862053679174) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171597) (lf 3244397) (lf 91264834207782) (lf 1171597)) (node (lf 62126769446957) (lf 6420223629252828135454) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438002440724053245970) (lf 9298167929425630068808) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 972852292208689160) (lf 16175194347) (lf 16175194347))) (node (node (lf 1269787) (lf 864783491928686632) (lf 1044936275599687736) (lf 1269787)) (node (lf 135801968418983) (lf 7822230227550390878248) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 891797947766325260) (lf 5973385289) (lf 5973385289)) (node (lf 135805995245751) (lf 127552744914956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6641602578041397330052) (lf 963875879145463872) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074909) (lf 8265060173910305767468) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11342520453) (lf 3440961) (lf 1062931982679932950) (lf 11342520453)) (node (lf 90673421184014633310388236) (lf 7527046286976412385308) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127556839325832) (lf 900819989488533558) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855486620552901755048) (lf 1130537661385048152) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46732801187861) (lf 3359103) (lf 127554489745446) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 783713205037154334) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007239381) (lf 8855446078252865290324) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584210993) (lf 135249057988616) (lf 7584210993) (lf 7584210993))) (node (node (lf 8117414155484147122316) (lf 900827139401121836) (lf 14496235600) (lf 8117414155484147122316)) (node (lf 3825655849) (lf 7527172394363048755240) (lf 3825655849) (lf 3825655849)) (node (lf 761931) (lf 85222083657748) (lf 761931) (lf 761931)) (node (lf 7986815033) (lf 6789077437138304417806) (lf 7986815033) (lf 7986815033))) (node (node (lf 100617059360903) (lf 1135017068199903304) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362592303) (lf 7084360467899201519662) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 8707691946493453205524) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597587) (lf 3473695) (lf 9076843000750429503508) (lf 1597587)) (node (lf 57727649128485) (lf 116556688949315) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575609) (lf 8855392014166615818286) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 16845832248) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758472325) (lf 3391829) (lf 1044925280483147812) (lf 13758472325)) (node (lf 34637904994319) (lf 7379562406379015110684) (lf 34637904994319) (lf 34637904994319)) (node (lf 129757137707210) (lf 900825487046672448) (lf 129757137707210) (lf 129757137707210)) (node (lf 110016824881924623227781164) (lf 9002677715489687502856) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 100615985488019) (lf 1008895937198424092) (lf 655408) (lf 100615985488019)) (node (lf 134702322458773) (lf 900806795349000222) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 747682759421771784) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662515) (lf 82472767504396) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843357) (lf 864790088998453300) (lf 8560262136579375169606) (lf 1843357)) (node (lf 499755) (lf 9298239969427482083368) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 10403102742) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703836) (lf 9076626824669780443150) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3440941) (lf 747680006884605974) (lf 1105927)) (node (lf 101716168319113) (lf 123153758814275) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430052551) (lf 8265006135112823734324) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 14496784472) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 3375457) (lf 7969885242734605287460) (lf 11745222791)) (node (lf 1071952929991475342) (lf 8855392004271011168284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1071978770662473870) (lf 8855446067257749012544) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127393965) (lf 8707601867903835865096) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5972877321) (lf 900827138461597726) (lf 1071984262045827120) (lf 5972877321)) (node (lf 93696104703966975552176150) (lf 7379472340983537303592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1130537656016338952) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 76971183046668) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274378863047984037892) (lf 1135007172595253302) (lf 9076897090125446414440) (lf 88255274378863047984037892)) (node (lf 1466523) (lf 7822284272944942678060) (lf 1466523) (lf 1466523)) (node (lf 14832804045) (lf 137999715532836) (lf 14832804045) (lf 14832804045)) (node (lf 8523620417) (lf 8707538824106122330132) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7969822184643240591382) (lf 11208351879)) (node (lf 15772016811) (lf 9297870667660967264284) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852041) (lf 1008905281033994292) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161833) (lf 1130534361642156102) (lf 7584161833) (lf 7584161833))) (node (node (lf 1204243) (lf 3375481) (lf 1107976775717486630) (lf 1204243)) (node (lf 11216124835161333678120) (lf 8264898036627138740254) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16309215443) (lf 1135017065716875336) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 101164197019656) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302683) (lf 1008913530189774888) (lf 8781623057767711047736) (lf 1302683)) (node (lf 135801968320663) (lf 7084369471799921393704) (lf 135801968320663) (lf 135801968320663)) (node (lf 794713) (lf 1071941932861472780) (lf 794713) (lf 794713)) (node (lf 135805928128694) (lf 8560181039900245147660) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 8412526040113556504708) (lf 1080969474624847936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389107741) (lf 8855392013067104190508) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 91269867372582) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 828743699055116308) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3162439) (lf 9003056025554968707094) (lf 1138699)) (node (lf 95119232770189) (lf 8264925057125391384604) (lf 95119232770189) (lf 95119232770189)) (node (lf 7181279307) (lf 8855392018564662329398) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 1108013062084804712) (lf 1925227) (lf 1925227))) (node (node (lf 99516339626117) (lf 3506559) (lf 972868784883367974) (lf 99516339626117)) (node (lf 31339638464533) (lf 7084369466302363254814) (lf 31339638464533) (lf 31339638464533)) (node (lf 990910679573217428) (lf 1080980467258097748) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129722695729) (lf 972852292208951304) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551816850382935736334) (lf 1008900885470511148) (lf 16375513168) (lf 10551816850382935736334)) (node (lf 3825639465) (lf 8855337967672552390696) (lf 3825639465) (lf 3825639465)) (node (lf 1007711) (lf 891797948303196180) (lf 1007711) (lf 1007711)) (node (lf 7852597337) (lf 6125057700878335901710) (lf 7852597337) (lf 7852597337))) (node (node (lf 8486285992611741450374) (lf 954875282128011340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228309023) (lf 810743598894448686) (lf 4228309023) (lf 4228309023)) (node (lf 1876163) (lf 138001057775664) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 118757188632596) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 1204357) (lf 3473689) (lf 135249863294996) (lf 1204357)) (node (lf 31338833174565) (lf 112161125810252) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575607) (lf 819750798149206062) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 10402529328) (lf 1892515) (lf 1892515))) (node (node (lf 13624500363) (lf 3408201) (lf 91270471270436) (lf 13624500363)) (node (lf 130303739076749) (lf 7379508363183486566428) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 8855446061760190873654) (lf 1663115) (lf 1663115)) (node (lf 16040943819) (lf 1130538762775740532) (lf 16040943819) (lf 16040943819))) (node (node (lf 954848892909928580) (lf 810737553593761820) (lf 8707836071577133973542) (lf 954848892909928580)) (node (lf 93091568025198314593222676) (lf 7379562407478526738462) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 9298239994716249522262) (lf 1761367) (lf 1761367)) (node (lf 7584161841) (lf 78074720927756) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671546511) (lf 107213927465004) (lf 134154915053656) (lf 10671546511)) (node (lf 106115288719541) (lf 918826691416653864) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 13872483031964266987576) (lf 7969732108252646506510) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 90170020102166) (lf 2483101701)) (node (lf 57728186064937) (lf 1135024762163740739) (lf 57728186064937) (lf 57728186064937)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 138001057972280) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3359063) (lf 7305739405685070168100) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 8855301932278463594524) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 129757137707148) (lf 9298077853035035983936) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127639725) (lf 82472499068936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782210711) (lf 89620667678748) (lf 1062958370958917680) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1130504670667014152) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566549) (lf 7305649320498383061004) (lf 8389566549) (lf 8389566549))) (node (node (lf 319523) (lf 1008905279020490804) (lf 1071984262045827152) (lf 319523)) (node (lf 94905178124558540946620442) (lf 783720901618548780) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 972862741730230294) (lf 6510321741) (lf 6510321741)) (node (lf 8523800687) (lf 129751902421006) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1543626759) (lf 3457327) (lf 828744798566744086) (lf 1543626759)) (node (lf 1044936279962468516) (lf 131949851967555) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14430036103) (lf 900818889976905780) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 16846258284) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911371) (lf 3342691) (lf 9076770951952484466724) (lf 96217938911371)) (node (lf 35737416622125) (lf 8855446047466539712540) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271052884082760) (lf 1135012667670364224) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298226494919463764140) (lf 7305658325498614562824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5973155849) (lf 1080953531370700830) (lf 12348686392) (lf 5973155849)) (node (lf 105015777091751) (lf 774711503340535848) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1130493675819008012) (lf 5973401673) (lf 5973401673)) (node (lf 1135041811574325428) (lf 101164465455116) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 125905692598437) (lf 918839888039215168) (lf 125905692598437) (lf 125905692598437)) (node (lf 9224227824150015983770) (lf 864785694911365164) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 8389533761) (lf 7305649324896429572116) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 10066984982) (lf 7305658333200028598407)) (node (lf 33538393350181) (lf 7084306414808068325404) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101532535098123534344) (lf 8265006136212335362102) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108608430249) (lf 138004279394384) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8560118003799113007142) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 8264916051025648255006) (lf 7717953587) (lf 7717953587)) (node (lf 12544308438262711230546) (lf 9298167931624653324364) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856946281) (lf 108860778528776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10478020865789331144716) (lf 92369916510248) (lf 13288210502) (lf 10478020865789331144716)) (node (lf 9076653869361651826838) (lf 7527136365566029725736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622493385) (lf 891797947900542990) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986913385) (lf 1107962482066587660) (lf 7986913385) (lf 7986913385))) (node (node (lf 88859811120682653817520134) (lf 1135014321366990912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685058221) (lf 963864886713696300) (lf 12685058221) (lf 12685058221)) (node (lf 15101321433) (lf 16845684774) (lf 15101321433) (lf 15101321433)) (node (lf 3178761) (lf 1062930883168043028) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3440925) (lf 1062930883168305172) (lf 1204359)) (node (lf 26940786663433) (lf 1008922875703066708) (lf 26940786663433) (lf 26940786663433)) (node (lf 12819292319) (lf 9298023799943902789678) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 138004279394352) (lf 1990851) (lf 1990851))) (node (node (lf 42333143932933) (lf 3457357) (lf 8707610890496253411364) (lf 42333143932933)) (node (lf 1062952877763674252) (lf 8264952078723155656732) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51132727140365) (lf 1080963974583681078) (lf 51132727140365) (lf 51132727140365)) (node (lf 68726792478797) (lf 6124985639985762959368) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1237015) (lf 900805692213190684) (lf 972878680487821360) (lf 1237015)) (node (lf 103916265447573) (lf 8265006123018195828766) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 1080987064327864416) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507124990184) (lf 81373255860236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302685) (lf 1008913530592428078) (lf 134155988795496) (lf 1302685)) (node (lf 864792845495992488) (lf 954855488435683368) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 6789149494732342476814) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 8707601875600417259542) (lf 9463472261)) (node (lf 89464347826477860678565896) (lf 1080987066810892384) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 7084369478396991160372) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611172) (lf 1130534360702631992) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1215988393071165446) (lf 3359067) (lf 108862657576996) (lf 1215988393071165446)) (node (lf 96218744414351) (lf 8265042150715703230492) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966907023) (lf 8855392024062220468288) (lf 14966907023) (lf 14966907023)) (node (lf 132507057823917) (lf 8707538817509052563464) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 129749620490288) (lf 963870386419851410)) (node (lf 65424767508519) (lf 9298167906335885885470) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 85221278613512) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 747674507178983436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1400995) (lf 98966986276916) (lf 1099008059235991632) (lf 1400995)) (node (lf 1548443) (lf 8264952087519248678956) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 1130533258909286422) (lf 6241820701) (lf 6241820701)) (node (lf 8523849825) (lf 6051207677487115059220) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 972859988790083606) (lf 4764917767)) (node (lf 1400875) (lf 138551552360572) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 7896161325630509187124) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 16846323828) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3228009) (lf 828753594659766310) (lf 11745222791)) (node (lf 62126769446959) (lf 1080949680932519964) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 8855401035659521736776) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 828737101985349640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028832359645192) (lf 107212987940894) (lf 135252279214136) (lf 10330573028832359645192)) (node (lf 135802102669479) (lf 7084360464600666636328) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288981) (lf 828747552983023628) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 125906229502117) (lf 954868679756505152) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575901) (lf 900814491930394668) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 1044925281758674980) (lf 8523604055) (lf 8523604055)) (node (lf 794689) (lf 9002749779680795328532) (lf 794689) (lf 794689)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 135249997512726) (lf 9740205152082650513412)) (node (lf 59926403915789) (lf 8855193845887406506012) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906121) (lf 7896107283534492270646) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 1044953869060997208) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3557007381) (lf 3441021) (lf 108862791794726) (lf 3557007381)) (node (lf 12282388627) (lf 7379481342685233922078) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262711230484) (lf 8265105231896812109908) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 62129856913489) (lf 129751499767816) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 130855172161606) (lf 85837127663780156267462668)) (node (lf 31339772813353) (lf 8855301938875533361192) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159866671304) (lf 1130534357884059662) (lf 123159866671304) (lf 123159866671304)) (node (lf 974937) (lf 81373390077966) (lf 974937) (lf 974937))) (node (node (lf 127005338443943) (lf 918844288233209928) (lf 127005338443943) (lf 127005338443943)) (node (lf 16980091037) (lf 9298239971626505338924) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 972868789379727398) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 828743700665794580) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3359007) (lf 9076770943156391444500) (lf 1335435)) (node (lf 57727112241161) (lf 1135023665269669972) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 8265060175009817395246) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 135250333057072) (lf 7315726437) (lf 7315726437))) (node (node (lf 11610988683) (lf 3342673) (lf 11006246948) (lf 11610988683)) (node (lf 26941189349391) (lf 8264961085922410414108) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939109294114947084) (lf 8265042170506912530496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162339885) (lf 666607517010395144) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 5838921751) (lf 954852741669879836) (lf 1098979471933243440) (lf 5838921751)) (node (lf 134702591025301) (lf 7896107270340352737310) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 698136016694919176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16175169768) (lf 6051207673089068548108) (lf 16175169768) (lf 16175169768))) (node (node (lf 1843359) (lf 107214061682734) (lf 972886377069412422) (lf 1843359)) (node (lf 105565532881064) (lf 8855446054063609479208) (lf 105565532881064) (lf 105565532881064)) (node (lf 1728715) (lf 137998776008726) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 101164599672846) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 6789149499130388987926) (lf 11074117765)) (node (lf 101716168335497) (lf 1135030259721961539) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027736542807803314182) (lf 7527136372163099492404) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274567) (lf 16845946950) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745222795) (lf 3490139) (lf 129753378816036) (lf 11745222795)) (node (lf 131403384938639) (lf 918820094346887196) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 8855401031261475225664) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104127590605) (lf 90169080578056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825393685) (lf 864780749256523806) (lf 1044953867785797680) (lf 3825393685)) (node (lf 65424633159703) (lf 1134993975972691998) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 1044920334828765192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461525) (lf 828739301008605196) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29140078338053) (lf 963877534855512118) (lf 9076843038133824847960) (lf 29140078338053)) (node (lf 1564827) (lf 819749698637578284) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037)) (node (lf 1040449) (lf 675621313334919188) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 1107967979624464406) (lf 11208302727)) (node (lf 11611234443) (lf 7895918118056491204636) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 963869284760207412) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 138001997496390) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171593) (lf 3244399) (lf 972868784883105830) (lf 1171593)) (node (lf 62126769446953) (lf 7084306415907579953182) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 1008916276150272072) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 1044909887320358920) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 237595) (lf 900827139132686376) (lf 1062950674377605176) (lf 237595)) (node (lf 105015642742935) (lf 8264952085320225423400) (lf 105015642742935) (lf 105015642742935)) (node (lf 729173) (lf 1044920335097200652) (lf 729173) (lf 729173)) (node (lf 135805189939383) (lf 129751768203276) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389107765) (lf 8855355984270085161004) (lf 8389107765) (lf 8389107765)) (node (lf 1843423) (lf 1071946881670430756) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 747678907372978196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13490004101) (lf 3473729) (lf 8560262110191096102934) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 8264916049926136627228) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296258696) (lf 8265060179407863906358) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1049465172316979368) (lf 1108004263508508699) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516339626131) (lf 3383707) (lf 129753513033766) (lf 99516339626131)) (node (lf 1482805) (lf 7084360459103108497438) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 9298167936022699835476) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 891787498379329544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 918828892922937388) (lf 15570108496) (lf 1302559)) (node (lf 466999) (lf 7822320299542938452008) (lf 466999) (lf 466999)) (node (lf 1007709) (lf 81372115238932) (lf 1007709) (lf 1007709)) (node (lf 958569) (lf 82472901722126) (lf 958569) (lf 958569))) (node (node (lf 127005875364007) (lf 109962102554696) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 9002839851673342902292) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 9076897043945958047764) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 116561319805012) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953559225) (lf 954858786970566702) (lf 12953559225) (lf 12953559225)) (node (lf 7852564517) (lf 891813891691561016) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3424597) (lf 1062939679261065252) (lf 11611119757)) (node (lf 61026184060943) (lf 7527136358968959959068) (lf 61026184060943) (lf 61026184060943)) (node (lf 120960038027404) (lf 7822338327135587500096) (lf 120960038027404) (lf 120960038027404)) (node (lf 139104396091627) (lf 6051207670890045292552) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 118208171532435) (lf 1008892084880957468) (lf 14496235568) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 8265060166213724373022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 1130494775062216712) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 7969669056758351577100) (lf 16577880275) (lf 16577880275))) (node (node (lf 15101075613) (lf 918833290969448500) (lf 9003056051943247773766) (lf 15101075613)) (node (lf 516147) (lf 1080956278002286632) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 16845553686) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703804) (lf 108861181181966) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 8560036930209727168534) (lf 1006706695)) (node (lf 128105521160357) (lf 123158389571680) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 8855301945472603127860) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 16846094424) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171591) (lf 3408225) (lf 8560181053094384680996) (lf 1171591)) (node (lf 1071961176664260750) (lf 9298113862040845713436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167116) (lf 9002749773083725561864) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5973155863) (lf 954849988058832926) (lf 1099005860212703280) (lf 5973155863)) (node (lf 93696104730989123407757334) (lf 7527046293573482151976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603593) (lf 1107970729612066824) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 972854491231944716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88255274414891845003001860) (lf 100066497904694) (lf 9003083094431732973676) (lf 88255274414891845003001860)) (node (lf 2056371) (lf 7896071249239915102252) (lf 2056371) (lf 2056371)) (node (lf 16980353237) (lf 828752501791981604) (lf 16980353237) (lf 16980353237)) (node (lf 1024113) (lf 6125057704176870785044) (lf 1024113) (lf 1024113)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 8560117995003019984918) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 711654511487467548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1080962875072053300) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 1098987171132375110) (lf 7047028777) (lf 7047028777))) (node (node (lf 1543675923) (lf 3408249) (lf 101166210285606) (lf 1543675923)) (node (lf 11216124835161333661736) (lf 8855193846986918133790) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 16040943791) (lf 828737103596027912) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 1080956280485314600) (lf 9076770962947600744504) (lf 1269907)) (node (lf 7010591510958326464662) (lf 7379517376979811090472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729161) (lf 698140415144149006) (lf 729161) (lf 729161)) (node (lf 1112522164304265398) (lf 8707754992490189996044) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368103) (lf 1080969471201927232) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 9298113870836938735660) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 137999849750566) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 9932505108) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006739467) (lf 3211591) (lf 9076843001849941131286) (lf 1006739467)) (node (lf 130303739125925) (lf 8855220867485170778140) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 954863185017077814) (lf 1679563) (lf 1679563)) (node (lf 7449976939) (lf 1130538761970434152) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670533) (lf 3539327) (lf 1044926379995037734) (lf 117108525670533)) (node (lf 64324987297813) (lf 7379517371482252951582) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1135023662786642004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194641) (lf 1044909887320621064) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960965571011592206) (lf 1008913530458210348) (lf 16509747280) (lf 10551960965571011592206)) (node (lf 466997) (lf 9298059825442386935848) (lf 466997) (lf 466997)) (node (lf 680011) (lf 85222083919892) (lf 680011) (lf 680011)) (node (lf 7852597305) (lf 738668407435853838) (lf 7852597305) (lf 7852597305))) (node (node (lf 8486322021408760414342) (lf 963882476215304259) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8523341879) (lf 7084369475098456277038) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1269808) (lf 1876131) (lf 1876131)) (node (lf 3326223) (lf 127553281785876) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p34074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa341d68292a60f162425c48b78b060e9c98388b6a61b01fc058525584224952985c46b085214941b353098d021afa8eac40d23a9204e40983a7260f2304435530581ae12da0ffc23700ae06b492c865105620ad40ff530380ae08dc958483390de20ca0ffc1ff26030d041e352ff88fe128a92ac1a705361bc492a5253a4a6198297ec681238148460d6835d24214a6e94d8660a5f7165c29d52f9869e0e5297bc1ad069e19540fd52f588fe12ca958c1ad25612276476889ca3bf477c20d52f3a47e168407284e283cf069c0f352f187d60f1a100c061035a0d7410052ef8c6e10da2f7c5ef0cc12ec60d68bb0a5db032400f5299834e4a62455c5110b0622ac47188b297630d345d852a38c724a8a953d2a711394ac632a92b0a5d70d3c3ae48d38fde234c33052e58b6e4b92943c063250d4ba627985a0895f12bc2d052e78852018c297844aa5cb11fc2d044bb847601ea25bc4b70b2212ea971c0b10fef23943fb48d791b6235a970c7970d394b7e41582daa4a3069c92852dd806201ea431c8f710c60e9a951c1a7041e4a8a96dc5d70bd54b6638c8758a5af188c340870d0d854b5619692a8a5a706b45d84505a51602c2280c5010b0e1412284c07f0a114b461f08288a59f141c0974509a5961422966c437259702c4964c7fb11014b1e3238672a58b0eec15c525183ca0b74415d25110554b0e1d682b8a58314a495fc351025d4af618b8396a4cb069c93252bb862e042295cc5070eb94a1e324842908d24a1a949c423066e4a4c954929fa53e220a95bc5db0b41488e214864708d2488a95ac63b086d0d6638e83c686ab0d541ac83c6a56706b40ff52658c824992958c34f03fd4abe321887ca55b203440c52ab84ba0f1a954c1a70c86079a913c64b244d4a9e47688bf0bc94a96380841905b94a8e14c81e4a54305c401a92388a13108c31f850908714a7e45d8830a53b182437145238a46147c2d0529ba48e232a94cc29b03c914e6304873e886b108c21a45378a6e163c29c529789ae14d294ac56f087a15a2194c33706514a4e31f850f0871062e0c592748fdb22ec3f6529180aa01ea1b3c65300b2112a1b2c36507660d9a947c6250ced48f60d2923c8653069c194528d8066016403d528b905e1fee46d87faa513183c30192878a4e112a942c007000a04aa941c00502590ca631c804d03cd0c9619483ab064947d62ed843d0a612ec603291f4826704cc62083db175104ce1e883cb079a2ec2097c133001e04ba940c1ab006e07523a3c47f09691d0e07081048d931d1c2fd87428d8b1b242fc86c4907f236441f527f8e521cb4658527d8d021b8a93dc7190e8149e61a58345078d49de206835ea4eb038409652738bee17e4371527189c21682469c86f11a506f60d2802b04de06f2898c10106451d8634086c68ebb1d7430187608dcf44bc89886e72259080632a8200a4df1024903486d874e21ec436485d91c62172936c74b191549ae1a88532a4d313643905267835e095c00f487d808a21f2932c32f03cd498e3218437884610da92bc02724ad498621180510871497e0d686510c25497646187e6a4b7175c25a5259846e194402b81fca4af06942298209008606f4473c06f104b209447387e8909b236c42652558cc20794929c8c3119549464728848a49f491c448487d884610dc037887d11ca1f9a926c2550571227e471889e8e3f184c3c8871f0b41492e322867291c30e9c43888f710c51f863f088e0a49300ac787524791ca21f2922c58d0b3e127a921c1a5037948fe3c8923ea4831fcc413523f8e36168291ec2fd0c3600b40df523b8e761e8291cc0e1020d48de2de849ea46b05641fe8113030148ce39b87310c2548c62e88159022a05fc917c515245b47c440d522b8f7e1eac68747b18f62330465e87ad197d1ec69158d0f0f623432915c7bb0f8e34423d1c5c30f4504363c787a10f461c64314861282130424003810c8fb306ac019862d062a08f40ed47d780061f643eb480591c62012914c627046a19d2913c1ad069a08e40ff52258c3606f2911c5250895488617883c6a43f0ba41b0521d88d21c5290dc0e10261486626b85a09adf16f42d04d6d9ade35b42d05217919a485647388248217038401c831d021502260b08088a42716dc40bc47f093d03fe07f8816a42319540ff520f835a0802906c0e10255482e23f84b8a413034415f40ff91ee22f207cc0ff01f2007a903c255057d48162de84fca4070dac2105201835a195c10047f391b61fca46ac8db11a947fe38c873ea3fb16dc24f51fb8b7247e61f591f78f1e1e8a8fac65703fd229e47b88a6a3e7203445f483b91da20ea8f8c7e1115547be1f091e0a3db214c471880ea3d719740da909ca3d31a0436051e784aa0aea33dc6470ce119e633c85f70cf54796326875a85870da41dd82c2a3c706bc0d883c6a3c3095414751df90e62036476880ca3bb070c1f3828890a323b442851db885610b42d051d98a82133c27551d78612474a8eac2e923a52ac61e883cf1561474e12a83e7078d47460ab85b302d51f963f288a70a29473e171833a9187239441547d58faa230c2fa484791b2211a421c8f71085473626b84fe91d723b447551cb90e2472647b8816a38f23f440fc8c1103d23d647b88f48fc71f8c40951c5890212728e1c68b078216828e0c4850965) (ReplayFast.packedGroup 6 0x20bc0f44a7f80ea062a472d317215d0a5e22d90b48317015403d80550316232414b82030476090c8428f81212a429c32182990092079441787fb0162143603f80d91e45062e14b805500d242c403d80d9031629fc28682371f0242ac84a90a70e1218dc02584371102225426585e10aba15b4854450d84060c6c60988e51efa17842b6850c9827420c60989f11ed60cac90d4f7d8aba2392609d31508463dfc8418f21034e498c4f8807f0052221419587df01ba04c253fc203021e42c422592e711b24c8431888db1b9629fc29e856d0342065c38a8b19199e32640a885d107ee20048e4818094ff091c6098a7f1f0e3e243b98f8a9827422c8468773212529fe10188db00920a646e781e502ee20bc09787fb069202c4160807f1826152c79448db9efe420c8508f2100924a8a0c5c05500f6080c06c82972162062c98f931d26320c6c2289315211a236c795418b80aa10a422593210c0e29fc070818b003e302624384b894ff42c402a80d900f6080c46c844b0c623024123932125ce425c6e5856d033a065c38a812f06920e24160908714fe0a647c14a7f94fe30846158bf901de1d2c7e84c0998123f2c7e380490532079441787fb016201fc795845b1e5123964728f891f0a3df438490c924c5239647284cb1122230c9239325217e498c8465325a386422498a92eea387012414c863903c923968e18709211a190c6e788e513e14c8e44a84caa643193c225531f846e42ac22890a6a63b3e242288f84a6334264228909ca51718dc38484372193493c2654fcb9f0e116c7c44fc7a116116c8464dcf80920a640f2928b0165372e38486f72191302684d845b213927c6931890fa53e4aa247bc41924a10b7616e882b03c5236e14c807f0c8642f218dcf851e4e01fc8449099053201247e380b101c21fec098882f0656078a14bc05500f6015446d82970476036418d931d119212dc322931b118e080c8588fc70ada4c542f085e7032e12d4097812d08561214195801b0ad623dc372866b0996184c44885031186491c38c92a9086e18fc849431b91924c6c463890f01c249d40c5815d0312063c25a92390e8610ac2ce8487003e478c18d84fa921f23241018fc71ed60514286d3151f0e426c949908a853b012c949429786d601546048247035a4c6402a88db181203641b58247118e42bc98f87830353108c087909d1f12372c6e790cd1e563f2c025863f00fe00a421b8881110a1fec05880af052e0a740bb812d01ba1f7c0d489f10a1a060440c87db079205940ba890ea63f0d743ae4c0986d6015446c824691b7015446d8c09263b49d4979c1970ad9302602a92f311924c6c25b8645047642c446d80d90ada06842f3874711ee1c3436e90b7212e3e0c8438f2509220a6420c8c08a637163c2cb84b49f8f42647c290891f8e3c9c0d38299009200a403f80b10ff21fec41781e303ca0cac2f8813101ba1f5a98cc0e1031612d42158487003d4bce85892f3262f114485a52f380aa0dac12388d9215d236e1b580552162236c4649224a5ab1c3433848db848e236446d4fbfa132089c85f4f6ba62a3f047b58fbf2527498c321829925254a8e03f82a5217b02c494581e491b7236c85e845121854a4e442883303c9495692a909d041a423292ac215044e420a91dc65103f94896859844f215d231e2c288c68a0b14140f451c3a1321c2485f48f78ce215ac2b686250b6a140a476c5d70e8d23960bb88e3865604ba46dc45b089e42fa46cc65708952326324844a918f162425a48c5a3b64bca460c63924a922ee3c991c2917300fc95148b580a24a4a459c05125a9228e0d2922490f71e3c91d416b82ae05aa0bec15902f9060e0ac81828f331e243cc41bb834a06ea0e0c1a5038106e60d281b8837f06940df416d82ae05b20b7c15702dd059e0ab816682d3055c0b4418582b206120c0c159030105fe0ac817e83d3069c0f441e3834e078a21cc423087107960d381e48f531e2c3d4443b884610ea410c87b1041205643d881490df23044514809918220223efc86f0fbd1ffe43787fe8fdf21bc3f747dd91761f72441c8bb11051ff645d87fc8feb22ec3fa488f91b2223a444c8d9111120de46c88368c43238c310485391c6214a41ac8e3106921a647688688fb723b43ed488b91da222a435c8f710d5216647b8858912b236c44a47d391ca1f4a310c8c90c4117d646385f4916323142fa45839172160a457c8b30b05226645a858290d722bc2c148699162160a26ac89909a90e9e43583a690cf219c1d3486590d20e9a3edc865074d000e3ed80028fa71f4c00147dd8fba000a3efc7df00054ad602592b4a513018c94452a980a24aa21b3c42906cd49660d69258a4d31e4493441bd8c3a06f2931c05124c5492601692488f471e3c3d1523d844248f2914c64b2451039e0af80e68e431e44390425f835e097a0fec1ad03f907ee0d681fa82eb056c0ba41dd835607720edc1ab03b5075e0d581d683b306ac0ec41f9835a07e2345c7930d151e863c787a08f3f1e3c3cf479d8f1e1e72225c42908950bd60d882f489c710b427141d5835607520c6c15d03191e963c787a4a423018490852e78ca64b9a913c061244d48060329200a62b012c0288f7ca6270eec1da8360a623007c30281fca61f135c29840b5816a007a5d8c17701650a4e11b8bb0851b)) (q (ReplayFast.packedGroup 6 0x227c457524f8c5a076a90dc5850a694846019807aa19b0f9c8f050cb80ae01ea863c6450ced42fe31381d8a17748544668660a173135c95b50a7848601ea850c049053218e492850938c96189c95981fd03b647540ec5089876a0a3a813c03303a93f2e2ed920a894f18e410b81e4894312842c484a69f07195c06281fc9efb0adc795c651241d238e07080b524e9142e15b923a8a13103c1b144f789ee4ba2098c177034502ce7c180b311c608ec02b80d90c9607f414a813108de113479585090096142c7e592c908691426795804b0166238c11d805701b2192c0fe8295026211bc22692110a123ca4863807f0c7e4b32284c04b1e4a142485d4f2b91c604c423690ae97631c2c263450ba166142c81348e3816604c42268f7d085e012c471930301b22ec48668f2b0c7e01fc21b88810ff602c414a9259096d2ec67be804b0262113431b843711021fec47180b300ae08dc06c8bb1212e422492c82951f954226792807f210e42e2471cf7d0166422485588e32125020614086850101424e3bd877121964b64866508d880e1082844c7832149421e02592b5053e4b2a818c2e9063d40a632a81fc9efb04c47be878121693f4617892689f97409c792804726193f1e12e86129f7f163c2cb84b897630d340fc812f052a2ec26e3c5950b3e12d2471c42f0ca212da442c6010d7d20ce2ef818c83d31a24040c08104bd02ce7c190871f7e012c098844d0c86498c44088850ff620cc6e3846f212e0a6405981e911c63f1c089902a9f8f3efc098844d2162498c84b8881112a157438584ca9b8f04c42268fbf24c6221441988810ff6190c025842f212e0a6405981e911c6044c6e348e391c602ca7dfd087026242bc024846b08da03647df8f292186426c03f863904223e1a7dfc0491f7e42d431c82111f0e01fc7924fbf8f0242727c5c5e10345238e0bb88e303d13e1632286230e1a19ca7bed0b308d642ba7b5c5b70bd53c5e2de8dcf88fe12726e5c5b90f39333e46392da98e716d427e4c6f8226078a58cc17102112bfe21b86ef25352b66923926285bb16dc24e42978b7a205a098cf8305ba015c098823b0c9607f433c86770c461b74389413185ba015c46c8297026242c4813804715fe01ec01890af212e2c6456c90b496bf1c2c92784c696333f1409c90b295ff42c4098829705ba409c023805711b208dc57f909716322d7c56c90aa96bf15b40d081970706325408a8b0696332c6485590a90c6e1c2421b88810aba4c8a58cc13f21652c5e07d80e695ff42fc3c190a685bb3e0c84382dd009604c414b864324c622144198aff01b23df40898b1895ff498c44087fb0096408c14c80b100fe036478b42dd85ba0b0c85748e591ca2c5c0898c6e91cb045c08a8afe85bb0b747c147ff83ce4a7c21c42dd852e04c416e87ff01b2371c4728f6b210e011c7c292631efa22140898833163307a414c90968fff0b7414b81311b8e011c10180d90ffe421c4f881131ef92b6631b8709086e15b444085e126451ffe85f908921323c9c31c8f8885bb0a5c09890b100b24c84225863105ba1c5484b8dcb0ffd239647285ef15b10b76816902105ba08448114ad996f2045456c48e596f2045c5af47ff999e045c08a8c73163217be2ef850d881e06321b3c29903c90b7681690212062012415286ef03ca20bc46188d7119617bc36942979f060a5c09890b105ba015c1b3823b0c9601ec0fe802f052a409c023856d0cf219dc2f086e50c463c9485b807f09221ffa1b3c2dd00ae236447242dd852e04c41b3850d01b2409c02390af05ba15b40d0839506563c9484b807f210e141632182990a0923de1d4836885bb421c1b390a505ba425a001c00301610b7610682dc8fff1ffc05848b38dba12da286d087216204c41b382031f16090c47b80471166429c84a86430a1a3e1a459c36704063e2c12182dda16204c447b8047065a0b7432188b31062220c21d9097022a373a16ed09905321c2c20c82dc91ef40a481290212046012c32182990e1623da7c5c36711cb23948584f8980fe3e1a7c2c6390c8642fa1b3c13100b20d9c990844b0c62409c0238f8900f600bc8438f2500fe42e41528f8521753e260988059089618c481380470406036484b8f2500fe421c7c3c29921790a5e14b90b09f0b0cdc2824f818c8e19da3ffc4c90ffe225a6e3d021009240a4816902304224a4a609c64725b129fe0d686512566007c46dc2ef01cd0c6e92a90ab210a084484a40038ff6000a14bd22500b2232414b90b28587016446441a99b8a371c2d0418b881a0b0a098c0550316001c0178131035204b40bb8a7f06363e0c0258f7d210e484432581fd052a02cc3fd8881086e18fc85d431b80aa04c446490ae8353015409888c90316001c858922525e604b2098cf8314fe01540c5800702620cac096817711b642c40178c13006212dc46385df032e1d1c18d9211069a19440fe82950dba3e047c2804b035202cc31b87fb110210da7c2cfbf214d3e065bd8b7509862df218dc31b1ed6421c7bec04b24c622043fd80af016601fc14c8f209ed742fc844821121310c6e18d89f1210d236e0c58007005e015422588d9264218c409681771f06236c8439097042242d246dc8db1b9e421a609c0551f063c94472807f089623643189087009204b40988177065602bc84b87fb0532) (ReplayFast.packedGroup 6 0x29d6311859f0b1a1c34340849f0d8525de4188883087500066ff80011c89235611493f08fe72f440788a748cff01fc04a4001875e0f0414789770cfe00046948d510b3e163425293fd006235e413693ef00ea2cfc10e80771c8200cc01888d50c8a1fcc94748d582b629d41d7858d077a166c1938503175603d45e847f382b629d40188033075e0ef4121831f27f51a6e312867080033544034867f0d3600042488e550962036a000c69b0b3e1634251800100d219fc1d783c1051e036c6e2826d00d21a745e484b108e91a7622f84b11cb11a6e2cf858d0946000413683af07820a3c9f7869b0e061c5c5eb469b885e01a4732845908ea2f22000c67f12ee008434d861d0436000402288e708a638e2000c00104361874951882711aa09b403480db0962395472f870309224b82000c21b0c3a4a8c413884d0fe62354136802127de025400088e7089a1894322826d0ce21b9434e87c305bd37162588e548d3719fc4bb94010d3600e411f8e1b028235e234dc26d00d20ebc1e0828f0b3e163434d84a32162036c3818bd70cde12c45e484531b895006a00826d075e0f04147859f0b1a1294a01820f1bc9500e9f78b3ea80301a433f94010a16036aa00c2351b854ffe03480da8cff0f041db867f018a0afa425d21510954ff669480331b85374e6ce8e1b1ab30d349424d4588320b7a34dc491216119fe4bb8dd31c9235649fe8d450cfe080c10e82051aae4c746a4467f8c3a1bac33f80210d36490a9fecdd31c921bac33f8d5927fa370c30e81bd0d37209c46a93ef0d354ff66e18203043a0814720931d1bc9374e6e98e48a7f703bc5d5531d8c9607f26e9c97700660ebc1e0828f1ba64c746a853f98c961c4298ec26d1a524fe46f281fd0cae192c71a8e41008a116430b8229263a38e29fcc29b041e2ce26e9c6eb007200cc1018d5104da34a46bc8dd31bca4fb614d863d00860b6c41581e49ba708c40a08e1a9ab3374c9f68d589ba709a41368dd2a7ef4fdc14f82991be54fde2cf85950b1a166c6b0829b1ad925de4bb8dfea7eb379414c8d6292ef39141d783c1051e167c2c684a31aa209b49f7897692f301e4337847492ef057c0b0897712f2007a68ed3f5040a086c68e53f59b6e083c68c53f3a7e608741088db6a7e737341028df0a7e318dc43e53ef9aa2124471c53ed84d635120bfc11502fd21ee2df83eb10f54fae048816c8d431a843568612a7d310f406888b2a7cf1e4c34385a0a7cb06bc0d682b8a7c716a49ad53e1823e049400f53df863a4f429eec6ab0d3e184a1cec7330e72184a13dc6030bee1d1213ac27b073a09d297dc5db25f612f29edc5cb0b9a2c529ecc1eb05794f5e05f8447096d4f5629084b4a7a70fbc3d0451d8a3a16829cec5c527394f2e1e682c727954f4631681dc858315fc27442bd85820ed415e53cf818a1b7415f53cd858a4f2e1288276a7931a348fb53c78d6212729e2c1eb26260aea9e1c5b923ed4f063da87c119b94efe32a81faa77b137c07353bb888e1d1a9dcc3e523ed4ede2c38534a76b01740fc53b3a5a612da9d8d2e711b20d829d7c3d3036a0df418353ad890e02229d5c62b03b14cde31493370d854a76301929ca3d70b4c8f553a983da07d41c953a784c60c028e3c7a9238e06129d2c08b04f1075e31581d6a747078415353a18c5a18ac3d2539ba7360c1a9cfc54f09d54e761f791f6a737214c41e53998dba031425c5397889212da9cac4cf0a8214529c9c487017202229c8c6af0d46184a9c7c1c305d60c7a9bdc3ed26f54e2604d9388a71b070c18f538b8c9619c29c4c097003d4e1e0e18244a70b0ba419153838b22128a9c0c6590f0d4dfe19d937d90ba206a9bdc5b926d14de632881faa6ef017415f5375841243629b9c1f5017a0ae29b8c81511494dbe31581daa6db070c190536b888a184a9b4c6b323ed4d9e11e9210a6cb03149375363862e1b229b0c2990671219617181e110ca211c154535f8c9a1d629aed23f0e894d6e077816aa6b30c9c1dd828aa6af0ed41455355913e139a9a9c4f10b414d461718862a69f0bec13c534d8c9607ea9a5d34502914d2631681d6a68f054c0b59345901a200a81dd1ed060d3b1e01c81d49d5307ac15c4ea18c4e075a026d03b009a01440278ea0809b40ec763804d1d5140ee0208043008a40ea9a1c627268300cc0ec42c388da0b0a99fc64303c9239e47392a2a67b009c4739328855718e402184a703ce0b8c1fd82ab2677211c43253398c72186c38486608fff141c19587fe8a17017428553378c121d12151c61b004e18e401f87e90fce485446188a3037e22e425381e705c60f4c15082a310c620e413b5335806e076217ec2fd03714cce418844d0fda01ba98ac03926294cc601b80daa65f08d40ed532d80c20d34959532b807218b418e81daa653186c9515327909a0b6a992c63708b2009c469c61b11a51a26344825ea64718242fc8744a63f186c31986f121764a8a98ec0230c661bbc469c8d300dd1486290851b0b414c66189810495ff18cc57f531784d20b6a849c235212512be25584aea53318f494c5315847e189c986c31303b54bce31d802310f91206240868aa5d30ba41b152cb8c924b262348676a56f018484952b58cae07f2263c895098d3e260248f88a54700ac1349242a53711bc019824125214a4e283843aa4ab))) (q (q (ReplayFast.packedGroup 6 0x8a46fd4d3f9c5638323b7c2030ede34946df4d33a10e3772692c0371f051dbe31187f70406167c2ca8d1d1b92348468c82191a4a3e1470b876f259612ca3b7cd3f0ede34ca6e4c7f71a3a080c7058dbb259a188c7c28e171bb65004965876f1b91382e101821f043637ec7c28e0b1c2f0f041db92f726ee4ac2705ce171c161d947094e0b9c2e192c3118f7d251e1c34a0084690ede382a68ecd1d1bba36ec1048d209f0f192c7be4f838c560a1c0ec4e35800a00bc0004d8f82be0584305860d003d1fde3fb88b781b200023fbc59f0b2a014c6c7417b8062041a0bcc17902f622da2f8c15f02c206b4032801e82330a9431e90bc815b069c3fb88c303ca078c05685f102321f4a469c20908be18e44694e2d8ba6060a34ec4530d39387e3db8b9a9bdf019495a4877907e21da6dfc59f0b2a00046df8d8f01b5375e228928a9b7f02fc0004d9d9b3a37741148df09b3b083c10b8e0c9b1f016425a4d7d8b3e165425c4d6b817e036a68bc0011a8602fc68b4d5185364b7c94c4d4f8c8a4b526a1c0a701b52ce613686fd05b529a6311867492d7190c21d49058c723e2233ec0491f0d000671c867d120a06b46ff815f02c235440008203047608cc6a18e410e1229a471a8dc30c6e4ca430d90ba8003353c000896b14d3114471a496b8002353c4828b390ca207f414a8d510d96077c71a8dd70c6e012c6ce40019bfe353c00089050cfa06b459c86511f0a07f41e0815f075e0584214801f00660a2438486dd12d629a45a14d4f80022ce47c28e40967319f44828b390b3e165425981ad02be05846a1c42900ea007a5e9d32917634c9c4134b39920a0f041db8d43280129a6720821d1b85262e21484b292d735ac6a8490597a637fc9fa8d51076e0f0415c83af1a9e0a240ad8a6912d624140489245131529a66ff8d51076e0f0415c8a69075e353c144867d0002167c0af858d02c2127c5d8801f1afa4fcc6b58075167135f62cf859525ae12e26b5c2691b85353e33e859f02be16540b081ab0066007c21484b517a7035c33e4bcd88de19da5d8c4291c6929a6217867d11ab167c2ca80d7096919f671c80011bfe235433e8e410c46167c1e083af0b2a29a42448d29263e12cc25a870d25ae0a246b58b531c6a37945afc20f255d29a65348d2896a708d42854a75818a036a534c67d14d2114c71a4a699aa237fc46a867d1c8200042cf83c1075e163453481b304360a2424f8e3525ae4bcc7244a699a9e37fc46a867d1c8200042cf83c1075e16542c6859b14d20a240d48a750406347496692272562363c29d8ddb0a1e49145e94a75a5e629d2534cd4f004637fc46a867d1c82167c2c6849f16be29a410182351bd2010c0378bb10fd529a60b0815f0356056c5e68b3f14d2256400f8039039a35f40778b52979b083c1128bcd1bd12d7e6ff8b5f1b7d2ec644a8bb09baf39246eb8d629b7f23547208def046a36fa6f7c67d01b6167c2ca92630966375e2858de49b7f498c6f24d898c9619ca6a7c00111aa19f46a78e4094eb29d46eb4d4f84c2167c2ca858d093e4b5c2594bcd9c3e489c98a8da1026a35f25e4cdd71c5a4c546c4467d91aa390433e800107820ebc3118bcd0d021c347c2823505122f225e6c67d07820edc5e682391a874ad47c182be979b19f45e68d290b2a167c25c86571bde38f422e8e38979b2f3423483af076e10842c685950bd6056c0ae81a2979b34a42ca859f097219f45e682351f052f366ff867d11b200041e083af05122f349438e1b028e38f25e6c5950b3e12e45e68dbf1a8604ec6a74dbf84d236fa5e6c6230cae06b421483b7077a031490083630eaa184c5e786710d3e1eac5e64dbf9b7e04ec6c74def97a203149074de1826a368a5e8c3b7077a488c94383628cfb34a400093f10c4637fc33e8203041e089468e8de1262a4b2c6b988d7828637ba369c06f24ba4a6233ecd5127e219242149405089a37fc000859f0b1a127ca038e491bca010c14d9299105e213433e8e391b861bdc98b467d80864a6441788d7109a18f414d844d0c46057c1d7858d02c206ac00f8bd10dca494436982db0cfa098436387a1251e08fc20c8e1a97a311343118675038a2f4436254078002188c1e0815f075e0584340870d0d8619d414481c50356007aa02cdff27e2000431184290b3e0f040af83af0b1a058424f94050d021c3436182890356007c0e28f84a80b3794011804300de1f9c46192991c914fc646a8e40a633057c0ad8039263138ae1128e2aa10f35246f98de9210e358298fc0231aa14b3610d82251b7d3df611c867297a30ebc2c68bd09b3b01fc9664d6b889a3904322867091ab23546b3cd2908be38e246acd511bfe34a49f887811c7a34a446a816102be06ac214801f007235e46afc135261a367246acdff1a521e0446a8d671b86357c6b54d67845219642cf85950b1a166c0d4933d263e010c01f80411cb637a46b38da10a163df41a6824ca64b38d49928dc2a7e3008c1148e73a7e238d26b5c229267a4c7c01f8e73096235aaa01c6090d8d357e114933d263e00fc020930d1b6212c46af48d580462352992c045264950062cf85950965421e03f9086a653087499453fd808a10e29fdc68124bd4c360af815d0a4e04b2970c1cd05113716101822b044637ec9868dba97a31a6c3d04bc9a48a1b0a5d5c6010d8d) (ReplayFast.packedGroup 6 0x204272cca7d03c229b272ac06103f903f639f832281ef03dc07e801e9ca316f424e4e4d87d244c2724c117029938f61dd83ad0782380a063c0c7003d38ae64081151601385e176872090f3202443c468b890a1a2a706c2eb003d382e69283269c07478c7e383c69be700dc85f4ddd87ea37726f8c05d256537a60e182489bbb0fcc6014ddb85da0f1a317c73d0c5d374e1e391e304b2184a4c5c42b131536c61f38db09b9b073c1464dc9a396106a6e2c25507ce008c8eb82889b7f13642814dbb810a097a6dbc1cd051936c61458dad86120f1a6d0c10102e9367626c84fa9b2b103c1e34d9183861b4c18f4d878f8633026bec11b1aeb17440c04d738396184a6b6c6d50db2184a284c2e90a11359e0d9824c9ac3176c25c4d5f84aa0a2a6aec6d70db6184a282c0510a09228e2eb88a2807f114401f4119809204622bac5750581355e2d2939e9aab08448504d4f846a4ada0aac61f02a905fe2e8817e9a930f549ad4d3f87ce4db217ec02d05f90d9e024836689ab109c26a48d787b2235a69bc5d7241534ce2eb8f6a8d7b0f7435e4d1780aa49d268ac627265d2f2610891c28be310a42f84aff87ca4f0a4c8c5c527a5239e120934291b3019446c48d78b624faa46ac5b123be4faa469c5ad01e20f740b548d183d649da466d12b027a41322f7c1270bdd22e69178180916b0ed41d4828a914712e42c485ea90fb174408a81808fdb103475446d387760eac0e1828a8d7b16cc0b645f3822605f22cdc6bd0f45131e3468712894f070c126433f8c524fea19ec33f073e0cf2151c5bd03cb11fc85c41a982be05840d4415585fe06fa01fc05115fd00f692981e48047008c01e8059116d008e0118d28807b235401187ed1a2d008e7228155004611343118d4f28020554722859f0b2a00f4000805f0b3612e201ec0d51c8a10a415185f102aa19241e083b70572129c6be4023807a1fb4011403d8046035421482a30be200f4021803f1ac100f61db8429054617c41e082b91bfe05840af803d003e008c0aa8e451a32131c3868d631bca38e414c870b132100f601181551c8a10a415185f11bfe346401e84c70b371924311870d088219c2263ce491c72056c0b086f70b36098405284891bca4a64263882e8b3735446f240239a6e34646ff859b000200f472281551aaa008c03787e71186371c02e8de9253217cc72d459b8b361b4c98f459b8b361b4e21787ec8b3710bc72281550002166c2f9c6810e1a1914369459b808a346403787e711861fa400084231bfe05542cf85950b1a166c45188b500c221f42f685f30c7635746b68db111ce01fc3eb80df02762f2245ac42f1a664fdc99f48a3800201745af887d0c7637ca369c59f0b2a1b4c37147ed8b3e165406a84b48da7033c25a469d89620ae2151c2a32802055434e864b054639142cf8595094e0adc25a469d854639140aa83c1076e500432284a70c67031415c42a3800a000401a80050545129e34082ab8e1a1b8a151cd790286357c71e415580d205546b38e40835306ac01b801e82ab390471c869d0352346436988b5006a00dc0aa8dff0e120a8c258815d1b8635e430d8e490c6619844669215247a04d46e942a38e1200dc01a84291a3239146e18d791ac6186c01f806f0fd21fb490a88d1037e198417f86350c6639347288e490d021c64314925e82ab06a445a8035000a1b4c34e8d1902aa01bc02180411ae6364498688d682ab06a445a80370da6022c6e18de50086186c68c87e9242a06fc45183d30fda23443f388c302aa4ce446984a71a2a1bbc12882a3055522d6369869d085234640af81610be222d469f806f0fce230c6ff8dc31bca06ac45c801f00be358a69fc15f02c200f4021801f035636da45ac1a90da61a7421485f11a3222d468c87ed11a237fc99c8de4916b01bc021803f01aa3582369c69d085206a40348e450042009c01285f11b8635e43158d25050e0774189824a8d3b06a468c8e451bfe1a7401080251c721c249928d790c560a1c0ee93df062639343bf8e1a8d3b34647394329850e02920d4cd19000234dc69f805d035235d41948d491bd24bcc6f943299a32000469f805d035234dc6ba8329263e18e4000803d1a3201bc3f388c3094e1a7414d887d1c051a76000803d1a3218e403787e71186079c195924700b6396c6d888b508724ae47414329800200f47068d571be239ec01186d28353000469f805d1a6e1a740d48e0d1cb2355c6f8802316bd06a669b8d3f0d3a000401e8d19035220c43f6931f00dd06a668c8d371a7e1a740d48637263e21f20d4cd191a6e34fc34e8e450d02000402d805d007a0044009859f0b2a16342cd8e031aaa37a46d0933d065206a4730862b0c9a361c309469d8d3a399422c8e549b0f39646aa8de91b423954011845f00de1f9c46183291cc21ddc38c8e5e9aeb35d422c84531cc935d672c845f1ca934fe6e38d378002017c9ff4d199c8a080c3b78d191b3a34dc692800100ca3486101876f1a3234dc69280011b3a01746904d379a6e38341118dba9a6f08a410d8dcc9a4334642cf85951a7e12f268cc76f0fee080c68b8d211a6e349410e8d189a7f1dbc1018d9d0ca234fc9968d750452086c6d68dcd0c563494000800503b60c4c09a8d869aeb1dbc1018d951c1a088c6dd862b1a4a00040028dc5026a35d269fcd3f0456)) (q (ReplayFast.packedGroup 6 0x1afaa7ec3d529fa52a2a8ac3710675544e3968cf69c93152c724551187aa055c427885710c61f8c2bb8d48aa1f03bc1ea815729460c042bb94d6aa1b47b46a4481385c6204aa51c3d501de528c6a4550ba50a1d0a983c585260d54262708720a6871d349a155078f220bcc1e3545d8b9e5172a82c7230f31079663d81e51901540e3db8c3caa0303cc55d459b87da166aa7fc1ab035a091aa7ec0f5293152fe07783d51a2252fc8f691d0a9f71ac43ce54f987ca1caaa7bc3f307f2322aa7ac115029953ce4068166a9e319bc38b54c5848e531412554ef8ba23412a6dc72329b553b638c875aa7e34fc45cd54eb84721c52a74c68d2771539e2df87a0a9cb21644318339049e077c15c54cf87ca1e82395c407299d17d6392872b0be9538e3968304a9c3192430954df8f6e2b2aa6ec5c30d624bfaa6dc68d0f39536638c827b0eb5535e4298866a9ab3164a69c7b318b95346a108c0307fe30a2a67c38b0841533617c8270a17710142e9840903d60e2ca66881f11fa10841d583ad06c242ec15d54cd871610142e98e2d0302029c08794c9a9921fb2a65c3fd10b2472419c817d03be029c15c54c987762342a63c6dd27b1512ea25880e810b0acc04254c580664f42a61c53d02995306404885684c7098c1d354bf99160b8c39480ef060952f61fb841aa9770a24a57c62b295d52e60fa82b8a96f0bbc1e354b5806e52ce31381daa963088c88854af8066076aa56c62705190c0e4288302a95716cc6a454a987aa16bc07a816a9afb0ff46be54a78bee1d02a52cb5706e22d82a51c80f10a60c029bec11b0ba20cec9be8180a943214c40d549f86ea0dec618549d8c4a1d02a4dc24f10c552668f68304a92f23c43f18d48a65f16cc1ee932f0d795256147828b006e493aa49c037006a0c7aa48c74d0e9e3412a47d277291b4ab446b548ba4ee343aa44c6830971521e4ed87b7147d521676987051dad520e0028106a8c348e4a30548187d6002c1ce947f864600e4190547d80620912a3dc5d3080a0602a3cc3eb0e7616fc3d24e2d880a38b2a3bc66328eb10fc23a44a58b7a12942cb8502a8e70ddc1c18c669993157c2ab8cc890f321e40a854718dba482aa11c6270c4a0c92915d22b28463442a37c43d24a7176c92940d181a251ba593c11702262c9aa37c6dd057951b636e93b3a7660af2a35c805103551a62b184d72409074e0e98324a8cf096c9d65465890a42e29fac38527e93cde889909504de3cdaa31d37d0671518618f944903b1517e0f782bca8bb1d4c3d452ab8f264aaa36fc6df0dc2184aa2dc4d70ac616f427d54598246047400f544587be4fda6edc7911bb5486615f82b90ca24aca344c5bd2431021604286889b0f361ca2254578aae33baa2ac7b718515116a228d10a8a719bc38a4d878f56361aa28c4d70a05513e26f85a09c9b1cec726544d9036512e402814ca6d712e425b848526d5512618f862d0645511e24286c6a88b1edc65f541588fe50526cac2e91b29510e3d98b30a8831ecc5f64d738202393419282ed1ae54d2e2e885432695052640d8805029150fe47e87a8a87b1554273857f092550ee123824d00ae483aa1cc6cb0e2550de3d98aca8d0b1a143614e5b86420ecc21042779cb609daa1ac62b23d150ce02d812aa86303ec191542f8bba0632a16ce83281550ae5e094298f6e2fb2a13c5af01e2155c277542580d2052aa11c7b31a1950861fd84031915507e3a784cf0a82046c28a541d8caa1d6aa0dce5b04e1506611090d8a65f205499754178802100c598541589721b64350849ca82716642c584fc84eb204441f8274a823054c2ab8cf49d071edc741540d8e9e4dd626788b98ba222e29a2d34502a542762d7940c9d673acc84e93751dad3ace75982170446420aa07c5af079e5036078816aa817501c65e430b87760c2c145540987060e145b654078f6633029abd357084136c63c783e71b620a2c2c683150f494c9e1f38309264d3ace759820b1d8150163598712a80303c48ec53f78812108295cc3e7039a4ae29fac37716c14fce005801d020d4fc63d98b96a7d7216419c53df8ca21b8a9e5d3cb19154f4e1f387390d721e7a9e5c7b3190d4f0e59887b316594e7e1128229041e439a9cbc20d1d894cf699e881aa6ef0f748e8536d887e12da9adc64b04991a2e9c8868b0c254d2e26788b8a6871d2c640533f85d20d7a99ec80502a14ce63128716a65f23cc3cc532784fe0f1a979c3e725e54c9602a812aa63f19943095317887a4c362ed84b2a5f70eec14452f3839e189419052df8b66234c07892dea5db191c3ad52dfa6e2476296ac3dd26964742966c85910154ae60178288a56f1d243d452b5913a200a957c05725653cae02b8f2aa51709548e5c41123953686089833a8b8317046d0522fa6f248ba93bc5d32469497603092faa4a74c6c299523da77e48040fc80610a6d48be90093b5096d44c60749130a3af0bac070831ea3a70eec19351cb8dba48228e1c3eb1cf544c60458166a17b1acc36950bb8e92428636587a8a10f070c1464fc7887e11ca067c6e1003e033c9cb487790ee4f2a7c1c6b327393df621e84729d53476c0864e838f9a343a73dc6b10f4539ce21e84b69ccb06c47064e5f87660c7a066c79304b20f1a05ac0cd0169033e06792ec8197057c17591d2818f032c0634e5b907e) (q (ReplayFast.packedGroup 6 0x3d92a52ced30426435229cc6290a721b1a928c63d24a1527e078814c86170f9c185546387b20b4446a544987d60e743d24a2f8b0a28ba76ad09b21ae082476a539fa73e512410882271d8551269cf8ecb041a3b8aa01c5fb280550de1008530a45706ac9155431a9260292a08cd7d13a54ffe04e801e962f0bac58b53ef8bfe183436353418c564d025d5c5f717552d2e5a582c716894d4e39e8320a4d31cd493444f589ea4d4a9cdc32506460f9c0ec537f8e6a50c26e9c3e71ba54d66406816ca45706b412251eb901a235a8cbd1972342116477e51d1a7de3912872c2cb1d6543661f3935894f30ecc1d48326919b00c41934845908a23321e8c3cf079a0f4453c40ff81fe06026d6c30d1b5908ae1dd83ad064d085610a90cf21b208ac7604215a1ca3b5c10a8ecea1cb085c10991109c1b112c30184e2972f016c02e933e95ab478c70683c695a7180c2fb873e945f162425948cd95ae2bb41628ae490cb3cfc137909a90b3443c872829b22b915662ac854f192521164228ad5058e2b4a422c2cb05a22b8a25ec597097903f6a2480fc9083413c76a81351fc520e64668ed286df0b1c88742cd8c1e17f43a2427581221a5413a88d6849f100443e41e5858a07920a4c19b029253520f2c251055105265178195049e07941668b9b15962cc4645952306de05241f0884105c6044c41c83389083077c0f08c2908120314926483981de0f5442d8859101a4d848e88d1082932e6c5f681b519160b8c1b781951662548c56583d52a76052420480c501de044c18094a3109e15dca7242cd8f6607920a4c149059a0b4c5d141e5945e06541278b9682935344a4f814917362b2c5f68c29191606d412882e32a1d05260a48a59152e29dc4228a7c829348aca9d937f02924ffc578414987aa1e2ca9d86cd273607940a48bb483cb47ac3c783d5036a094443294630d1a09cc41c884123921f8c43e95512952170c0f2539b95ce54cc580537fa6fe4e6c9ffc14918054e6e9cd87ad17d54e6e36683d50f161eb41288865191148ae56e8b41169221145b04b979a1e2b1c5cb8b2d190e0dbc0a44a2f945e5352715c1d725021282517ca2f049e38aa680c37b172d28be5179437245634042cd840707ca10843c78a2f032a093c9f891eb23c64e6c9ff8a3f166233a461480ef0cba16c4a0b82cd1a925044405880f2392201444f87e110fa34142ed94a504b252fc67c81090aae1cb47f18787029a13ac94a810f0e92133429d54bf8bb6528426b94fd0eae111408794c30a6152968f183c705120d0c06a94bea7ff1ecc517539b818a55228f5c58d29d23462680ca2f286e093c91583e52a6a28bc1ea93f10f662fb40da91eb01de518c9cd8623185219cc06286e0946306d416990951d8e3f72517c407032a093c6878a2f14622b1c5cb8b2d080a174c077922b0f1e0f9421094a50b3633942d88d491016203c8e4880510fa38b40c08d01014e043ca0894bf04aa4ffaa08c3e50f1e06ccaa1803728c6528c002827f05c200041e353ff8bb6101c1f284210f1e093c5cb8a31145e52fc12c94cb050253f49ff9410a9fb176ca5084d70eae111429d54cb87ca1e7c9dc85890b7e12e413d86e2a97f0a2414580d90d1a34641e382ef068254b49c454a5880e0f94210878f158e03bc1ea824f172e28c4517953917d254d49cd8c25018a518c3468d19294a097437094a119ea1cb481d94a8a94316fc91987a08dc307dc37082bca8c70f9407783d50f3e4ee439185a32a1a0c1a9cdc3e5058a09447e081090b7e4ee43d0868d0e464e6c139537f8f5a2cba0a4c2e301de518c9bf82090291518e17183d501de49dca508300a6ff1014089946291f3152c2bec115289a21f2150c72d29f9093ea6a88f906d60e2c0ca937f1662093c0cd8aca849f322c171952302b2044c1ea94bf07ca4d848e48859246a05f419c857d10c6093c1508c290812532a9bfc8f906d60e2c0ca937ea9a70ffca9253619016213caa648f9aa5e065447c922b29a60f94210840907e206540cd88f92a9e2b2c5988c29191603bc1b882e30226542c1648bed0b3633a42d88d491016472442c936102f9542e7ee950b208d554654b8c770b623522aa7c1950f6623e2aa6c3d501de352418285a30e461e82aa5c80b239248d2a31d46324ed23e66878b2d18b2321ca919524908b1b342e9815905c60ffc3c582c92a42094447c8819108954be39583e5245518ce0f58632908b21143d4952f0551552612a94a5878e0d0415c549fa93e5292715c38506fe2d5a593cb271c5536861fe8da0a3d3188c8f455378c5a1d02a89d5372a26316aa9bc7292a6d551e31581dc93e311344f8554586fe0e0c61e5543a49e076c315879eaa83076c00785fb05e954fe0d8801b002204b41b4553da692075c3ce537d87fa4df2a9dc15702b22962a2ec3ff28b954060779500aa732e5c0da8be8aa6f1c9c6285535a692075c3cf414987fe174c0898149030154ce1288864aa630b8ca7e552f866e0602a96c44700cd54ae26e85a0aa5307bca62471f8ca61c7aa93c0f323b1549693b874d1b43206c42e8da0aa470ff42028c8aaa4309441e987da9b430b8c1b88da0a9170f5c3cc537f8f6631645968c8729160b8c202874d02264dfaa8fc851060954761b88304aa3720ec3ed82fb04e554661f683c6a63f19ac98f55178c56) (ReplayFast.packedGroup 6 0x390c30b86370ec638ec37d866111961274217804d0b3a164c3c786551b36379c28584b4807f256472186170c6e1d8c71d86fb0cc2232c346849d009a1e4c3c8878f007e394c6cd86551bce258492f4655a48e230c21181a7255249843a887530faa2e843478b86807f256472186171c761e4c3c881ab1802184c32a864d1bce00fc7254c0192b2390c71d86fb0d1a01344b0c71712c1256624e8763009a1e4c3c8878f0356189c6da8c011ca6191c309896512b21a444b04c01835601343b186271b6a38ec7008703173e36243a6874b1802379a6f1c7910f1e1cfa6dac7930f221e3c5c086630c2625943d589689b671afc38694e89b3710bca744b77a48e1e4c3c889570c2619549318de68eeb18b43ba4b518f7e1ecc5d0472f96fe2ddc3978b508eeb01343c8878f26561dd25c0cb810f562dfa3bad4130e7d1d8e3ba87631a56114c71d47638ec638da24ec04d0b3a162c24f8d2509391dd63ba80530b261d8c2ce84b48eeb113402692108ec711343b187751a5535a602683c3076207540ed862b051d1dd6026928c8ec708d472184610f2238fc31a8d691ca518d63ba87671c3a34b472742358356189c6cb42318f261e442149542821738747218e370c6a394c09d8d9f0a5e1d8a026d5951a56013411a8e43009a08c40858e1c910714a4441410b8eee393c0a38141027638fc6bd8d9f09f2042a3b1c7910caa0d743b148838f221b3632a8758809b013436688831a5a1ddc6fb4d938f2235a2441d595009a220c3668d2d0eee34f26b4c6530a4a1d6256cce4f0efa38fa441c04d1a5a220c46188cb0d9a080c30c8d930c72198470087091c75220e02186cd0406220c22f84591c122f2494c8e691cae12c46b44883809a1e443c78883009a1b346cd8db30086080c02686cd1b36232c94c8bc91c9635942588ad91c6d36ce30c820300864a6431c81e7065619843848e6b0ece1e4472991e51c95366e69687771c2934b63c8878f11070c54a9b46cd809a08fc721404d809a1b3472147ff8f221d643ad850706563002026ce1d009a191c3b88e52809b06ac3138d970ffe38740269595110638da600c90f24c1220e10187911bce190c3b88e530eb21d6c283852906565674954929f27f91ffe3668e1d009a56540d58d390c4e365c69687ff1a3e190c0288d2304060f0c1dc83bf0c8e19141b08d41057634ec932832f053620c4600888325251ffe6cb8d2d1a3e1e443b88d410ffe565cace47ff8c86014410187910eb21ffc3ad4d978f261e4421494e09b27117c71d4c058f2616741e285930b16394c71b89b788521c7a366d5950cb2092a026c3bf07720d7caca82030786164c3c7859904964bb44db86310cca191432482bb0a7601347198df91c3236d4742832d053630143d58c06809b01341dc83bf06be366c36683c307720aec7028deb1cba0cbc14d8c008d9b0f0c1dc82bb1b2e364c6fa83310a1e300464286cd1905365e932832f1062220c21d8db318020a6c6cb4c0198021d2c6034d9b87860ee415d83bf06be37f46f18d9b1c4238bc19b850f2b3126de0d583bf07720d7caca824b0c4e4bb43c987910c26164c2cc84290a760efc1dc835f1bce394c4db832f066e366a4dbc9c10e9626daacece3f1a56115c71b52ed8f224bb2acdc4f90e7d566614d8c009c4f39b43ba8e26ab2f14a43ac5595847a56541208e42ab2b1e0c70e46198c32393a921c26b248500f60248211053200f2794c26b1e51564e3228651049110ee027850f087500f631c803cab2303c4a25909cab1f044c91a8371289956361cb83629adf11fc6b7558b805a187c0e0558980aa4b72930c64324c1561e01890ca84eb06d413a5539aa723162ac2c3a907564b9c46c835eab0706d41bd9094ab0316d427d957f8b1e17aa72dc3df1cb534066808c58aafb089410f909eaaf7015c0fe5483801e520a9abc3e126ad55e60cd8106aaef461c3cb9182968b1a545a2557582d255ce8f985e4a54f0f943cf45a58b4a172495391d8a39b16d42b091ccaae34ddc9568180aadf3524956887caadb0f9473d44818d4a1202ab5c3d502d555a602e931c830b10140c255338e961462a72d533096d507e2e8941e9baf012c6eb5467879e53920aac02d02a94f8e1ea93e281930324a33550985e654221e0c3c100461a341d7828eaacf009c858417982b205e2056c04701594f562ed93d491c7016c47148d587b223529d8c0632761559694a84750add2ffe1ff8bfeaac7087410290feaa0f057ca835359a6b22062ab0c5272a915576aae80a4aabf0fe41fa83f3180d557600a8106aab70f640b64ebb844e089410c8ebaaab30ea41b154e587b25392aabc00d000a0292988c1ad26214e5e769820921a9437e9cb90df041e3b729cbc225272d084e76890d1042644222e5c5cb0b9a172459555558b2612d2aa9c3f710f9554617687350e41553e46c84b6aa9b176c29944bd8b1e12f2aa4c0630895550e32b8612aa673584225468b8c260964345552f87b205aa3d2c3eb0f4954b61d983a90641549690085ef11b1542e0718106a9fb081410d8ec8a9a306aca6854e98b26167425954e587ba2f122e0c3e90b812c5e26d8b16a9ab01b40a8526985da49a29cfc21b216136560ae8d94842b4e7c10a525185364942a68c1af0515532e3da8c9ca98718ac36354bf8d1a008a7b2c26b04d2))))) (q (q (q (ReplayFast.packedGroup 6 0x27445094a3f9ae2535c1804a038bfa002c0ee897f131e26a44b0801d12ba06d416281051f81204e5358a3907ca18d440989450d661e7c9dc85bf0599251631a8148902718d44bf814905ea263c1288a6b14720f9431a89a907aa055cab68421140628fc1f8840711ae1e2c40989ba85eb28fc17a87ab14710bd63c584090c6a26a41ea816302ae2584302801d0c1e1e3c1f28b3d12ba1cac21089bb05ea1d6c1b5894505c60ffc3a68d8d078e526c9b04b3d87ca18d44d4816312c217f400e800b0032080c0ed81492ada280c4ed897f014a06d404881051e11276e3598d5e928b007400581048c6b0f7c4ed895d071a4fdc51f89db12ba0e341ef816312c20074009800b131e18d439589bb032a251409585d3022655c451c887b020e0ddc7da49db93b6058c00e800b020e2cf41c381950c0a080c00992b31376284c2ab8961003a251409581131f623ecc7dc8211041e15bc7dd846f1d192cf61c289611fd5276e535887b147125860748a431242258407789db13512b661f7817493b7276c51c8a6b8f5628fa532c3872119290e0cd948693b710b439d89d18b7e140a4c5c2e306e61d3c9be4979a14642441078ebe92cb1e3c0ad85c523b51b4e3698d3e92c303c4509495981e255d2460c5fd0c1e067446081a1121a4b6c2dc85b513ce4fcc4e8873f0e4e155c078901491831ffc441c7b70f86293a415c42b278d1ffe2dc92da8fab09040ed477f8b6255ba2cac5950bd51d8e10e82052209180639690148bdb449c84c826f1e750d9e204924c85b31d8c46087d506ce10a416c8601223608ec877820301ae03647cf8f891e9d0d9e21482d90c02446c11d90ef04821dfc10188830bda10a406b80d91f3e3d3c14c82690ffe4a8a16cc7630c02113c3ea823b21e2190c3b1844f0c021f5488e823b21e209043bf82031106180406b80d91f423d4414c836704d220ac16c48cb8c3a490a441c7630c021f5446084290486220c20c911b089e4472460c429118245ac22d9166918311542279176910710a48a3844f22891d8e30087d511061d8c121911f2292106444187630faa180412191491182232c302860f13da1d643d587b513ce276c4abc5b9119f17542f548cb8faa180444187630486452446086050c1e1dec8c388cb0e561d6a465c3e507be5272460c7712311220e21491688fff212c16c47d58c021134009800b00f51dfe214922521611dd61348f688ec745d42289180887718fc21d46018c021d8a3b3c7670f721ebc521476794921f1452747639dd610a48ba845322d11cbe2eb898a8c031804214872e8ea303647a9472f9dce113c774471f84aa0f84145471187ce070c8e991dc8d1f0ba41f3938c8cff035c2394637885225e231ac401032a251230bc4290856177c30b462d901e227c2744617818612d230ac54f143d084e86f82128c0310a422e845722cd16761a393008b3317dc30086c28b2703cc0778a6a893b2d540788a64837b09a40158491037a490433f429d843a08d4110910c846b455410c912c821747dc9ce85b9034501362dc94ce807f159c2f5403d8b2608d472186370b321bec0d58593007a08c430a804d1bde0a5411a849d007e1d8c7008229053a38740858661119e2134952429d8b2600f402692d3069e0a7201ec5990b2608d424e86370ec6390c37d86171c02379c01e80431aca23042588e4a8b33391c0d585930c5608d401f86351c85127601f849d046a38da24ec49d0b2700fc71b449d8c5a390c6958711085212743c881ab0eea164c3be87731d023a1c2cc868f0ca64e422c9c4290f2616741e285930b1606ac7388e750c561d9c38f8e788e230164019804d0ea118b6388872f1c860164019804d1c961d440d587910f2610a432786130c5a2b623a8c46b00f51cbe38884290f261e440d58d391a76193c309862d1a7a1d9c3be8d411b2634d2388cd2b0c6e1b2c346849d0ec601347218e010e22185c37486cb07860ee439780d3057e35946f7803d1bcd1cbe34683c307620a3c6a9849104da2f5a31ac635180918de01f8e57046a399c31b803f1cae08d473384290f2616741e285930b1606ac316871f1a5a389a347c7930f1e530a31bce6b0ece1df47368d931cc518664f387ab13d916663c9878f2a2d00fe24e842f0f261e3c2cc8e430c4e00fc6d98e46807f366c30c868d0b32390c313804d0f260f0c3c883b103561914309800b03b20a3c026850b1bce00fc700820f01a634aa30cc42f0b3a55522ccc03f1c0201341138229042238746958de700ae4ac414ec6351ca500fe3b1804d1c7600fc6bd932b0b32390c31b8619053a354c6928e470df6198446592470caa03546b2465580964bba14ec08b0b32013401f8d7b265600e46b483130539166624e8763009a1e4c3c781ab0c4e25647238db50d7d0a7670e8e4f0efe390a01fc49d085e1d8c02687930f1e06ac01f8e470c561afc70085991b6a11d4a7487910f1e19543d58965053919563c88969053b4fec6f3829d01ae35922ccc78f170100fe0748e3b093a1d8c02687930f221e3c0d5868d12b2390c31b86170df61984465803f12ae2dfc5ba8b7d0d322cf4388859916ee497c72986551bcd16663b1804d0b161e3c2cc862d039e140c3978e4e807f25643b1842f08e211d401f85f70d1e394c3a887ff1bcd1d4698188831c3a04dc6cf468f92b2) (ReplayFast.packedGroup 6 0xb0424a45538aa616ac2774d8d8b5650f26b9cd7318d21edc6474d898b5612626bdc62523fd35ce6b8819f190d35c63da8c8e9adb1cb42754285a3b20a1443e4d69887a55323b3c2550ecd359612a92070ecf0ae48f08767051135762ab83832b21356ea2681809aa70fac3d048138b5e03d44094331822a4d2a142c89f103509fe13f8285078d0cb6198832d21b90cbe82b832f2069353698d91f49a8f083c94c4d41a6821282252c8c1094934f63db8b9e9a7719348fb8681021934d6340864f0c250c662ea930e81ff173407f85e4850700dc141831927a1002e0058dd28d17002c3454d2d80165122693c00b1cc92b560058ad49a3f002ca5040f7801603da602c00b28b11b7e00586de9803002ca0a4bd7801635ca5e9c00b26d52e5e0058d6c816b002c05a40cf8016033a063c00b018d2e060058e0296ff002c71e4b7780164fea19fc00b067d2dd60059390969f002c6ae4a7f80164f82535c00b27b91a8600586a0873b002c1ce40f9801603e2532c00b2711238e00588e2949f002c53f4a498016499a516c00b24bd282e0059232821b002c08646138016184a00fc00b003d25861ef89608cab114486486548fab00cc3ea49fba42a4ca24f7d02906c607e24f6c00b24564c7a4f3c03d13ce349c10c8d1a93cf00f410d82251b8125fe01e897f1b7a35341378e109397015c11d92dc9383192c11d92ae936700f410e82291a35265e07492d4930f24b449882c5125d25fe01e898712fe37524c3c26b04d2356a4bfc26d1a8d25d6102821b1a3d259601e8ddf1b7a0824691494f807a1e441d8878f077e1894532949c927b17dc3ac44fb89ae158427d493b81e205a2495c00b081a095417491d5019605841e09493003e2e5ca5c491587760eb418f4913843a09a45e948c1801602649ff488386fe0e0c5a7449d8b261272415c2d105ae2f5a3b3c00b0c564fea0d4c00b03520002397c00725051b063da87cf1951076e8c18f53092245d200ec89f1119002e00e800b16ee076a214c4112411002e005801d0852076a009c40923cd002e00e81db149e004c00594048c2f03a40b5461587b24272302c605213e42b41128ebc8c0b1814772821b22251816abe82191db117f6202887c86370c6c215c42b0432087410290e688571854103941888531f2c52442d9818a0af2009c01305b210ac005842901aa12da215c42b093e1b0425042d9803a076c009956d149d004e00e800b0c0a10a4009842b0bfa12cca7286170bb6029c0cd856d05b225d44f789fb127a244ca468e2c8cff09bc134912e8c170abc2ce45fd803a076c0cd89150852002c25b80c5085612cc2ef93170cfe17f42b4887b0f6a24ac5168997136626ec4a745fd8016182c2fe86c70e261d9a33fc00b085219fc25b46ed8e5e1c1437691b28e5f46ac37991ba8c33114422f8ee6803b002c3974019a16253f49cb400b803a076c005819f00321e5449d4019803a076c00588c11106179c4b2400b803229ac005882b0c31220e44189e692771eac44189ec8c33220c30c490d8436081410e8eca8017002c00cc01d0342076a005c00b003224ec4f6890d003a076c40591c91c5a029c4bf490d803a076c535890d26f61eac4f3497f885210ac92d4019803a065c0ed400b910600740ed88c10bce17a45358013001600643c7937b23b602940004969a10a42541078eb48c2b433c10591108aeb11bc2b542cd899e03c42ba886a803b1ed400e8b77149e4e7495393b90b7e18541668959138225fc0ca894e803b00745bb46379b92554a00eca6b0e1a2dd450585fd003a004c0058019033624ac4e584bf13f61b7431b8997262225a452786b3130e02940ec8091058a3c847a0820b1e5d272e5358b75033624ac5058b7f0122272c4c34b7f94d62dd400580191ea202944e5c6b313952996acd831e92b30f7c53245518aa225625bbc7cf0f6a27b25baca6b1056293e3da89cb8f82293a4b9c0d500012436486897311ae272a360c60b0bfa1b043614b3d8146484a535c42b08522cf425a85d703b629ac524c7b514912cf6302860b018a1b8a535c6050c161b8c214842b018a12d42eb87cb03b505b61ec826d02d9290e01e83c307620a2a360c5c30d8128fe0a08fb8940716a45014a39879e564250fd5732951116622c8ee8853b42740789344846b0a7411a4a1381e6563a501c5e523e64f8a4ddc4012add26a6077814c92ff1f042e68a4f1256044c1bb92351032206c406880527c605344d980f110f6287a48ac5a90b4e24524b0ce5f08412576358939c928b0fb4359879e92430fb49b441db948624840ed948691df06d416890949057170c4154813a9524dc427546358aaa183e0368152885b554c08a944c85eb02842e041db928a18d40b1801d001604144bf881305ea18d44d481db13760b8c47741db9352258430285fd0026002c1c5895d03b607f4216860f1fd23f641028fce8c1f17f430787410e8a27462df898f8d664ee2477c81306d618d44d483d512c223bc216830491df214c47788570fc618d44d48961085a263c9bb8d491472168c9dc498f92fe18d44d483d50d1a1acc51c85b30f3125fe409836b05ea263c31a89a907aa058c0ab89610bfa0074005897f03ba0944501838b020a26ec17183fb147e10b4182884f10ae218c3f185771aee09a40b7442d885a1c8c394872d1472)) (q (ReplayFast.packedGroup 6 0xf341c1855f10f2106a190c267021e48ac008844d01ae01a40d681af003606c40d5855f081604ac49b87ed13120c841b083a913d251ec40d880502a2052c1bf80e9063e266a190c401021e1d2497389e90ba651ec40f88fd214212da133d22b01ae03640d681ab06420d9419689b506ee099c08989370817065c19bc9d70f6a27a2196c1ad06ca06ac1c18267065a0cdc3db89be87c7171456c433782260cd63db894a865b06b41b281af032e0cd419682c7065e104415c43358f9e26e2197c7cf13190c86915844d01ae181ca7f85ff0ce206b40d781b106421fb41af8df707520fc4207832f07061f3c3e187b714762654525819d058e39ec49388d5140d0cbe1d486070bfe113433889e90bb61ed43d589d713c616e408585eb0e1a149425b43218c0e18443ad4267a08e40941348f1a829f18342de83e30812101c20583f10752181c008801b0c221d6c1908983129626540a7812b035a0cb41c6892d12cd053e4a5815904a206b40d881ab058a259c1c6922b00f20c7c034886d13ee03a408983770abe40dc81290631b32053c19a8267100a219a190c61107c6101c303875b0c1a16f4204840b07e206b4008801b06420e34095832f130e174c19b89510e9a044c82282990536471a19bc1ad03561d340899033040a4112197c32f0e9a0cda496c1e1022640d219bc1ad21ba415c0f0811312610cbe496874d0226415a196c92f065a0cbc823432d866e0cb4867492fa2320cb482b486d8022006c0954321864206843da87ab14690c862de81ab07c60ea40d8831f10da0c82306c60d07c521b639d8009003655e2306c40712c626fa2dec3e3083a0f8c2058981081224c449785bd1266101c49a8999125a006c008894b0256264c164894706e2181c308860d03361d6c436874d1f39264e2058407126a0dc40d6841d219e181c8239117066e53b488c49819302264a4ccc1ad03560b140f081b52105264e1f18409132a260c4d785bd13260b141648967148a266420e860d8c1a1844a7f80d713d92666204899513060b2452289af080e26fc1b8811300360044205812b083a066c4368f749327101c4df83710226006c008840b02561074823498187c6101c4c089638342258a4c0c01b080e0044205812b0c22181c3ad874d02260ddc20e906292c71ed44dc486d8036002408285ff035a18440d5801705323f4c87689030e8255b4052908504d23cc22dec5bd07c61c8c02683a910da1e842df87b5129326bc3968a1a90db1c8c4d2872d29ce283a2dec72307c61024203840b07e237d470e886d27de258c52589ad129226f44c9878b05c60564a90885b0f6a046c71085bd1449258e39489628b7b16f427d486d8c22101c303875b10da29044c08693133126063d98a4a90db102c203840913020fc46e7886c930338742da8e210f822602436c6110c0e1d6c4368dd90d3226668ca8729135e1d344cc4dd98e52267a47fc56725b521b652589ad129226f44c9878b07a605642e982e30e9a094443688ff28721ea21f1c1a107c6362e3e087ab14750f8e1f181a10f1e27d652587b5146926063da8a4a92c71eac4d748b792c61eac4b343e3801206bc00881b1002e0f8c1f28df9078e008c000868d0f4602921f1c3e31b1606bc00881b1083e22da1f1cd8b1bb227d41ef89810bfe18443a08df507be25b41f187c112fa3864481837f1fed27d66c589f51bb306bc00881b1116f22dc1e349f587be362c4fa80d90bfe18440d587411bb2384c717826b0ef63c8a717c68d03561dec79b4e13835609bc136877b212937666ec826f04da428a6eccf2d04d63d0a6c5cd8b083e48ac71b83df1c5d362e4fa85ff035a06bc30881b103560f1c210815d02b634740d08e3307160e343a08d8b0f2e38844d689bd129217343bc958f01de248a6c5c01b02b6002408281ab1c26362c6ec826b120538ce71989629c3b38744d6872d142d38763948727134127d601189f523c525e64bc8e1d21b6082476d4e5d81820ae272bcfd91fd2084480d4e53a11608448614e3fa15a444c1348f4c93eb0f8c1ef89f5083e38fc1bd801b0012041472981b512063faa729c1ab214938be71f841f07c60f7c0d681ab1c5e0dec725c9691c7b3b3c10490ce9c5f06b40d58e2f12d208341128eb09c5f006c0048105035a06d4102821b12063a3a4face2f1c6e0f8c1ef80691c7a38fc0d08e4b146a01e42d489f501de35242ad837f2689392e71f81a10f8216cc7109497291538fe4d681a10f82269271ec92303421f0448e4e2f835a06ac7178e3792c60684719c7c112b538be20f82449c4f06bc0d883e129a252fc1e34a4193561ca45204e21934a1ca451a4e1d84360814766491781de245a70cc0090036067c08247538ea6375270ac5b5119d241e07880f3120d384674a8ff908a63fea704c555053938162dc8f6b0d624e0a701d4111369380648494a9139937e60ad878f07de478a6fbc607035a18443ac83649beb25b43948980920725b407789029bd71edc4b34de78f6e260a6efc7cf0f82278a6eac2e32a29374e1b695309b93057c0b0801f12e64f926e0cdc11d56416c0a08fb69b83370474b813b1fdd370609b81351dbd36d615f8b77057136ce2ed843d0e8d367ea2593768237046c1b9874f07fa473a6cdc5412819364e3c485ad10d10b062d880f112762044407888f113e) (q (ReplayFast.packedGroup 6 0x26241628eb314960cdc33b856511c2274c08a905687030e044974a4b803606b40d58ed493eb035415c4967829e0cda133c2670342259a4afc20d04323ac245bc5bb25b506c609c81431d45006e4af81a1116e006c1f094d10d1a008c52581ad035e06c40d5896701b2252420e824492cf362c4fa495f916e006c13388790c220c824adc4f70ad5254e0778fdc916f22dc6f58953029e21e40d0895f12ce1ee44ad4a4b835e06ac968814e88170fac3a2433788160cda197c3cf23be503a133c267065d00fe2da803e943727343db8a1a948b10444a4492f835a06ac4b4892f1c79071e0e38d5e948316d496d43578e2a1a0438b435386ae0d4c1e34a3b81be011c3e94003808e01fc0014a3585de4ef2512c8cb04d62ec250bc5910b1e48dc8989204942b13646b74a0f8b7e281e31286230f3927f618a924e93ef00cc86549e982be29941e049e393c627a43e68b9c93d3278c3e38d3c93c72dbc3df8b70846b08d485849dd881a095415c81f50f1e0fb44ee8a6502be52da4eec3ed0f1e103412a83c1244235924edcff1026a3b8233fc67f1e79275e2e7953284ff00f413f492787fa249a49dc5af127516562c685948c67103431949cb807a353a4e3c03d212523fe2da88fe8087010c6a349c38e1a47a218cc561063126fe1f093f6937b11bc4e549b9846e561a4dac62524f50bfe17f958a830b174c0c243c3876a0f0a4d7cd7315311f5631387d4846306b411849ad807a36e24d5c03d1a35269601e8dd0861f00f46de4173861e05cc08449a387a6546a4d0c78f1d51267e3138f869337176c5e9468b972e1a2a4ccc3771c9126560049480932700f499340cf8c0e033a4c6c2ed26fd261e01e8dac87870f0c5bf49818546371c0af8447118249124bec7cb0f6a2e7a4bdc2f10e4125b626b85631ad1258e995828c92a3176ca38487987da21e24a4c78f2a31251e1b380d5051124be0d681ab123b25a4102821b1d85241e713814e90f31acca68486d87da276a433c43d1a9918463db87cd148918361e785b102d516f61f3831e89f74edc2f5432d899e204a117c06d045d006e00d819d029e0cdc196814f003606743e78336866b173491a42fb8aba33220c4c2c70835006e17d814f00360cbc2ff86110e7e24bc3a0401b8c1a219c19a8867031224741c48879120e18341b5886d07ee006c008812d128e10342de82c7083621c48e4955309f5251e30381ad0c2206c43ac8368923b219c30682fb03120dac0a7891d0721249e0898d9a920f219c30682fb03120dac0a781a3120e0e2448ec73b0f6e252c49383cf137e15b450d48df879e235420d8873101a503c50a8e7b13f9219e30682fb0312053c4b781a30b72219c29e854b119e274a433c1a312120f6449b836b035a06bc0d5891d0722219c4c487ed081a035c1248907182654fa433c909133603bc2dc83d90f1e1c8c200886711be241c470491d86d60e2439d89b5139a044cac849078bfe184443a874491c3274c3a589e891bf06b40d587870cb20924034829d02a627344008931239221f44e9486788020f6400888dd11be4724406887d213a235c0b389d3139a271c0458001054518360a78197066e065c205c7cf065b1edc51d42fb83120dac205832d128e063c30688790012006c0d58197120e25f44d2891d020a2634077815707ea0b1c1288fc11aee3fa420d82fb11c118361968947031e102c0c4836b0712065c483897d123a26341e682c70c1a21cc406940f141e21ec43349478f9e102a49ac5c329f524ce16388d4865b102c1968334926317542b085ea90eb158470a432d865a0674205899110cd0cb6205818906d60cb41c48875125f1f0c3db887b149521d6004801b036206ac083832707920fac43a87c3137a285c2b6c1130ebd0cb60a781a30ada102c196801b001204146f3840b001206ac00b87c30f6e1f34522894914963fa47e785b90f3a09a435880a51e2924b62a5842c8adb102c00d8009020a053c0d1818906d64734436856d12071edc493486d920621b4216897a8adb47342da892d01de15b429e957f09fd24b64d195530f861f3440c89ad13562034a7d88d7133d15b68e6842d09f71edc514440b83120dac0a780090022006c0d5896f081624dc2b689d7033a24241ec84fb0712266c08280ef125a47344e9812d022a152c7d98faf029a09a4a798802925b24244e68e0112471cb448bc80f113e509a27dc3d9126e0dac008801b136a0e44095811309f627343afc5572b2113ee4da81130b6a1d7c07484fb136a274c701946b1c911d7e4da86070c2206c40d58327239a0fac3af89d31c06278c3a788190b66415c819880d04d2556a2b6c5e10ada068a483c1ad035e104472e487987960f344b648758f86248a436c54b12f5219e3e787c3146915b64c88dde865f278c3d589e8865b241c48b89a084cf1f0c3db8a4a831353fc0a7818904ce270c337832193ba1ecc4f44267831248ac03c87b713ed06260a781891bce25ba0c4d22b01ae01a40d681af0362099c0878321079a0cb40cb8189057215b41b083830abe054440288750c1a0b1c197460d88361f3c6ee456d889a0cbc163860d06df14a42b6432d821e48ac00880d700d206b40d7801b036204b409587ed065a0d84294836f0b7918361c1855f221d0dbe1c1855f06dd0cb619682c70b7b1edc4ca432d87e2) (ReplayFast.packedGroup 6 0x13a445088a51112205423186150cb625c49bd89de9133274c21385ad0e4e139c452881511a612560ce890a88cb06844e989eb0342274c69989c908ca274c0c3855f138911963c589d3030e2714213842508ca13044ef819d032e242c48089390b62174c435880b11ae25c49bd87ab13c911964e9878b030e27142138423084a06740cb890b120224e42d885d310d2226440c8887111e38b42328495014e01a404580da953304e474a490182ae05644858195120124fe2138423127d29ae39684ec94330a8c49580bf12e5244648d854912212836916851293e7150c4f949f98aaa152450649d3943229043db8a1d14d624a44e981870aaa27e2535c5bb25b6286653587b7145614f450c8197129924ce1fa893294d715843db8a1d14d606744944a6b8a7a274a513c5d310d5288e92a84e894331744543922d2aa50e861e7837923be35220c3c3a1032e061c4a64a058b7217aa4ffc72d1025274e213862d8b5e03c4316940e830f1edc0c3493f93a622a428941878342061a45bc88f093122be9b8909c830f27ac49f89e5074224e40c389d50b9e29ac45b81570b5a15044574187874224e42b2843d0bb217ac2c388c7030e14ca49fc93f13d60e8449c85d90f1616e421384250bd629ac2b2819313aa242c2e781570b5e495421385af0aae2e5a49fc5b9074201340cc8723129a0e84213842325b623fc29e8565033e24fc4a089010b5e139c3a585cf0a222496453889a923306640cf8900916f064c48543a1874216e451145838ba6101443e854317990e8650288b713fe0e8447f84270b062464506891b0b5a249248cc789143224642d98b7e943317440ac8427084a150c6c98aac8b071e242dd819f0bd6171c50e8a2b13d616b408a83f70b0522de50289ff07421e240ac8427084a174c50c811511fe28342d6886b1016234c45b891a9433174c20289ff07421e2454c8582940b27fc1d087890baa17ac2c385a3087a55340878a05080a174c2c14a0590ea28744ff85d50bd616ec2d183a11252109c492c0f117ae234a2c1c159084e10942c1882103010e864ff84270742289c2ea85eb10ea168c2db85bb1432281449280f1034227945eb860c9803174c3d44bd7901e227c5e9c55709d10e864ff92db0ba2168c2da8a190a862a1c1d088a8979b206c8f88a869763016400f4b7f82b2109c21285d10a9621a4556c8a9150d2a662d192da94474b6c4ffc5670aca14f4556889d13fe174454388ad1042554c5118a9916ea2dfa5cbc0f109d12dfe4f5804d0e46509c0cf892896eb17445438b4f915a20842fe4a998aca159c556889d13fe14f42e88a87115a208408a947b1439288e2b28567155a22744ff853d0ba22a1c45688212aa60e845118a19139e16cc0cf89189447056421384251b2616bc4f2819f12490e862e88a87115a20840ac89d3074221f24ffc53d084e28344ff8a270e4e16b427349ff953216ac2d789ff12360fbc0cf89d51cf61f345114aad8ace159429e88a9155a15c45438a0d0b5e246c0cf89d50f6e28aa556c5670aca2ab456cc5d30ba228aa56ac19f12352ab6454853d02b2109c2128a87141a22bc5138a99113621ac3c58a2a953314f421384e709d21c8c0788991123522be21384250f121c9c9aa88ae950f109c21181150a2529fe391804c94d723fc4e744ed89da15cc2774a659b0e1f3c6c387c10f6a331a3b1c7631ca5292e13e898694531cd40a740c7818e063250dc649096d282ea3c873b1c1527de1749385064e0e2499a49e984aa0eac177828b23c200dc00f49dd9a924b346ea49d3884a109c43449cd8d4a053a4dbc05f11912686a96933e8cff3d9433f499b881a0e2c9e249898c4619da4c0c98119ae1f1466e4983807252ca4c0c7b90f5a33524b7c0c3096d259e2eb92f49297252c07780f31559252e54380f11889078e14c804903c508ce11989f6926f18a4341814e801300244ee492f801227a2495c009130124260048d34920f002469d44a580121292481c0091255230600488c091c700246cb468b80121a2a470c0091a59237e0048d1e81ef002407b4879801226da3fbc00918091b7e00486de8d430024600461380122f5a308c0091335181e0048b96816b002405a40c78012031a2ffc00913410e760048b74870300245a74359801229fa19bc00914d50c8600486a084cf00241ce40f9801203e20d7c00914c906b600488e283570024505410d801204320a7c0090c25007e004801e803709fc0ec401786b21e82008c3ab0f361c82004c01100121842008c00906420024133878f0036080c30385ff035a06ac483841d0ce60c6a004c26710f200243ff896680130e041338879029e1e3c00d8203035a00240d780110356005c46f831b06d60e5c1ca807b07d636543fb8ad507e20cdc2b288e10f6e24bc4c148e184ce21e40a78381035a006c0d588df0636080c1cb887b066e0dac29e806912de067448483d9053a286a46fc01b0406181c2ff8bcc8703099c43c801b11c20e04133887911c2379c00482670f1e21e40a7801b04060e5c1f581af002206b40d58d1d002e2b541f8887b06d6238437282d1066e067446f8902925f0f3400d82d1129618dc51448e1835a06ac00d8d1d029e099c3c782030c0e17fc00481af0022005c4b78385125e0e5c1ca887b07d62b546ca89cd24f210341a489370aae)))) (q (q (ReplayFast.packedGroup 6 0x34b63e587c1173922660fa889903520f1a44cc2f103ee22624c3c9870511347e3c78d1e8ab30d142ac4d1f8b7e42e268dc6232959342e1dd80e71491293601884fc8d17176caa68535088a1d54345497b89ba25ea221c44300cd28d621e88c68243048451a497b8eaa25ea3b1c7632136435c1059136841b2934a528225041933663408610930317844c08cd90f5e336a442c4450c8a4c32378c5f711091b9e3738d03234a1bc48d64d038dd61bf48d34c4f8d0635820fcd201276a4de40fc93bf24b926ce4d98d38841b08347644c45a0163bf409a9070985f19143018610980b0a3c31582888d5324643544559819a053a2a6c5590f6a2aac6598c43193a204c2bc854c97ff32cc621837318d90f5e1eb83d51551287e2f08a648fa31f04607454d8b52153450f47c985c603bca8e47c588c23ba22adc55b01fd1ef63e287d10f7a1f2468947c58f8a1ebc3dc8cc28f8b33143e28cc697af1f3c5e9c7b50f9633125e6c607088a4bd25bfd285247118be0e786690c5d2dd61f38d9096bb194c323847695b3176c26b8531088a55443454ad581e233822ffc5c311c1160e2c185fe955b42746294a4584aa2912543c4a90a4129fe0af944e94d709641474a4d9dbe438c107910c892b06ac24a4a4780b64832521d31b0a750bce17993bc94770e0c1bb8a3a947b04a4090801e94770dfc6174a37a4fe31043938c3894570ddc5ae4a278b0e486a510c66f1bd11aee17483688d531aec354814e943b11fc29044eb8e4e13aa22cd17708b2459a1fcc3f908062ffa063c411018d0a4612c82908e4313743904a198d664782508d2950a75283612a828894130b8c0f0833894030e7452149f98f821f2c59949f38f6a1f0459b49eb8f6a315a4f4c59d12320e0415d49e58f6a338a4efc6d90e2927663e587b51a1127562ae945693a71edc61149cf8f6e2b124e4c7390e660cdc4e2c6071363198c38a49a78f6e2f9a029c73304ce181ca3b936d087e034c02984b307c6121c07b418b831607dc5c0499d87121d724c2c7b71a1125c63d98cba8d4311fc91f86a092ab1ed465d494d90760f2c1fa8251299a54824a1cac5295233ca4a0c2ef003d118e2ab8462927f1ae4353814e927332ec3a68c64925334243a68c82923f1f74458491b8f6e342a009c6dd0e26004c38a49198f224882488c7d31045061e0c38a3a8007061c00145f5830e17d23efc1870fbd1f4e0c387d29163061c45847dd830e1f723ebc1870fad1a8e36e8d33243a259a009c68d0046188c1f089bf04aa49bc00986a30472192c6f8814f0f221672485c0ef01e2313a480c55505812376078957091a71c8c9d746b58d6a1282455c7b51a15228668587b50f56340a44cc39d13d1153e2e2898e8903552c46b44659b4248d2231c0f31ad910964a286b327a61ccc303868b0cc61c3a211c0c30bdd061e0c387b508c622ac4508465084655b45048425254e4ee42df854f143a22644d887330c0d118e211818708ca22acab687b514121c4c212c463030e16a4212868d0d6612022a7c54f030d22de1f288de8a9f153c3da8a1c91432284211c1870f6a108a450c46511561aac99c88a0915722ac3e081869157061c3da8a4c91431aac95345138b7e06ac3ce446588ca061a240c9850122235c213c8b71021061e0c3842713b21edc51e4427830e28f40ca8943084e28842a58b74884f118c0c38427142212042d985b1146e28043c78a188903118c0c38a3d084e2844240880b1a92269c3d5887b146d109e23180f10b5e109c240889b17a512060c38a3d0902144a44cc463084e27fa435c4dd1c2d160e34191f686e70b8c1b982a08a2706544a1448182b2109c212878b144d03e60ad90b927ae121c07c446389021ed42408463030e066c2894549821e14ea289c7b713b112060c38481147912562e2945089031f3c231819b13d5118e0c38463123d11963e787b513d5118e3da892888471f2c523437d83c20cf20c8c0f314d5061e231819106fa067c0c384231232246c2c18928830f06442728463030e27e44f9442386fa06642328423129911960c885af02ae119421384250f1621ac44d8b96884711942318a2b022a108a232c46315b20df40cc84631282173c4a64423832216bc0ab837d084e108c289893f11521e2444e8a4d14fe139a1bec19108c6274c4ea8187138a14fc213837d1216055c2d780f109d2226c4f58427084a1e2c2e7886a86fb064423189d313aa064c49c858313d506464e981a113d60df423189d3030e109c2118191138a275448585cf032624e420281150a92283443e419186fa2464202846506fa06442318187022a060440d91f1150e067c488446586fa118c56a419188c6173c2e9891b032225021bec15713a6125444c81a1139e11944e485b313ca0df40cb893886fb173c21384230e96274c0c389c50a8e144445388dd23e223ec2da84050f521ecc365887b13be267473d86b1075a1e7438784810e4619640d587870cca0df44aa489988c6274c0d089d4892b055c2d881a108cb118c4e98187138a27542a3878b084e108c21285cf0e9622aa231c1a113a6118c4f287ab13d5118e231846513a615844e78187138a14f4213819d121616bc07884e9114a205430a897126f6166c4ef84c11391118e4e984650ac2273c29e889913ca12544e98187138a109c21185af01e2) (ReplayFast.packedGroup 6 0x2f82088c1630b9a2edc6e48c7f101615448e484bf030606047018c74810317341f2808102222ecc2408c32822310042e68d49101647240c18181246a029c087855d140612fc6f48c7481030f94395808117662d6c12883d9058a157413b868d1a7902061f2840708420dac20085cd0f1e141c0778d4907aa202c40791c9100a214c0c18181014e02a405581110aba054c03480db1a7a1a3404080231a8e0f1c19b82e10c620a84a518305034a009c39287df0bea13543c6847d04a605e269ec3e527724a9c2df8d3c9ccb014c31783e50f6a27444c789450d66157469e8e63a7a6397e3998e5d8c0e1c4a717c3771c7934f62c285870802173471794d91a7a48d40898819101a4f8c1bb8e5398a638f60788d5a9a7b173463f8c3301e20dfc5018d5b097e043c69e8c749c5f09ec39184010b9a1cac7178c531c26206444e94269c2710047094e2f8b9a352440591c91c271c5c0c18e13251d18be3178d658f6a359213bc8d7012209da6ccc3db0d321e2446b8091101620449978863107e4d3a504ca93141229c25f7c7c10f962fba317cd910c5e014c510c19513e518be02987b50c5e28840cd8ad98b9a39242408e32944310042e685e112b2066c71b8e331c5e0f4c46b80910aba202c4088a03239220fc25f818303024f04053810f087a39cca3782c10eaa181c33487170d1a4f34ab280791b1518be02987b51c7a394c5f9862f033617347198e490aba48d4089881b100a1f041bb949f19fd18be26b84010b9a392491a81131036156c402885d2782158c317855d06ee05440348ad91b321d24510833d03c2362a729ce3d1c6e1574729819b1c65394e2e680ef2b1e39263e08c909c5f38cc7178e369c7b10042e68959033638cc71b8e2f1a9203bc2ae81091016203c50181212392201425f818303024f04053810f087a0b0471e8bf38f822fca71ec40707c210841b5815300d20d3c12c4e378f823182719c7c115a138be20085cd1a92202c8e48181021e25b42ae93c1097e280a714c3d90539389e40686148ab712fc2ad437d86ea0df2712c085238236ea4e4d1f713921e82710c1b51f8138762d48ab69c331c8c9534e1583362ada709c0a7146937363578dcc9c17066c52f4df981ae18426fac6511ca9096606d8067035d074e39e810303a507460d7893f051e0a3412c8a4903a2053a6e4ca9b11ae2eda6cbc4bf0986336a4d4c37f13512e5e2d38b969a07555c06d4bd386660e9a0c8c5550321282e1f58a0a803718ac00d43d7a53a0f5a29bc53724792d763818d028c5f1abc31747c987aa1f22521c3e7271d28562ab81908f7b1e4450a475387fe1d4a3d8c7bd0f6128661f68a18920709543f645a58a8a16923a9c1170ea5219e1db8dc88a9b0f9c481454981721522029c7cf00a5152606a8dd080a7014c50f4495880a382a07cc3ef0b8a056c6cb8df50b8a1e3c24a80f901aa0f8a160c5db1485014e36082c1097e532c70987b51322056c2e28bd3273a1aac0298d1f0b2e1a7c21e85db0a9a4f6c2f08c11162a15742008867014e060c40d88050a92158c0d591f501ae2d722a4cc4306fe32cc3a280f30e3215240a6486780a6310c9ce869f07de17147398df90db2241c386810f11be219c0c08cb31036559407988052849014e9ce869f0d5626442ed80529c2715347c54e0b887a176c8e488f503060604053810f1ce64c6c36592b70a75380e0538deb821e37a651a8df88a9b1b0416084bf2996030c2f7818f17a617740ae843d146a39cc98d892127ce1b645ff87b5072230445558c6d0aba2f1c1bb88d7101615346f585631c512ffe1f582670f4115365ff8aaa85831f3c6f487cf143e0b043da854c9c031b640d5454d9952169c20085cd17a6157407f85e5021e22f445f91c9101a222c44e8183014e15342e283ef13224e74391868d0d3e37e464e8d8d196606ac36c84949bf3176c21e8e732636241c29d454d955615346fbc8d7178d0b0616087b5162937d636c88de892b056c2e28d970f1e12dc07c8445092937c639c87330c0e1842160c5e114ca1f3c1608de98f6a30422a8c5a70aa1379e3e58c0c858337a4061818f0bde1b042d38ddf058221ec51d83911bce389440587b51bd7055c6368bc718860fec12883d926a10b063608ddf0aba1ed45e38cb301220b026f4c18f018615365e986b3128a24843898a350e4616fc36c86d504ce15326f3c8d71a922ea2277cac1152603cc2774aad9a922ab22a8c0910aa1377e3da8aaa9bbb03c461c4dd9942214d26e8c0f707c507760ee8039006e0f8a68fc5db1a3e4d726e3d201241e1b6425b43d7a4e62422099c3d107ae04ca44cc255113136f6aa092189b73158c94b4dad9a361c5a6ccc5db24023664aa64da18c9214c26cdc0330062245495c45379bde4bdc1a6853683f307e42ed8def25ee0d3429d4d4d9a9a42c26ccd201286d365e3c9946494d7053c49f8a6a936726cc69141fb83f64de49fc4d938f8232326c8c7cb0f6a1f046894d8b8f6a1f045d04d878e2a1c4c25b8623087a111433b45598eaa1d5c2ac4d779da6413409a8fe09ae71f2c59a4d6f8cd6053a155c6810c8a0aaa6a6d5631a9935b691a8c069acb1f046764d5f87aa0a72615c7b51855353e7bf8f9504163e326a6d0d5041644b26a3c407123134f621e853a9a771f043e58cfa9a6b47dc3cf85bf04f5)) (q (ReplayFast.packedGroup 6 0x14c06886c080a7014c06887b50b01014e0cd819501a21ed470e8ab70aba2c842e680530f8231e4676837707fa044c2a78ad51ab5014e02980d1164217342ae87c112b233b462683e51426153c6a480ef0e562f64670880f170e1cb442993ae822354d46d840d19b1a2f5c0298d8d01a2178c25f811108220304a178a1f0bba063c2f786dd27d24e649e78ba70ab64c1c25b8485075a1b6c5ff852711be28ec084894b1fe103466c680d117ad36360ca811081a304442ee8053082203042f7942f032a4a2c36e939901a236342c484850e2a380c25b81ef17fe08e42938a3b0aba454a34ac6951985382e1bb83d305c603cca714e03a3961b746c6825d0e2a1c4c6fbc66b0d8d37ae3da8aea9b930e349fb46db8db6517a6e2c7cf16e536d63da87cf178d17d63da85f497e71ed45f94db1836a42c26cbc87b116e30660fb81ef072504460888bd71b2e04446b687cf183122ce06288b29833014c2e685a70aba179425f86dd1832532a4d8c6db1361365e0888bd7022235b43e788bd2392173491a8d970f6a31b26cbc7df00a5363606293b2928302dc05e8940913300f444c49f79966363464e48e18f1e056c1f7840d05d20f1c12d92ab0b8a07dc0fa88e104ce374407b86ab13ed35ce04f8a189adb1ed43e78b149a7b37dc5554d1f818a531a441c385110504460cd8110983303147394ba7818a51b2088c05302222e9c5f8c7b51ae52e9e4f983e5145f4fdc2adc0c50dba2e9ca7582bc82231f0402981110ab628263da84808ab7169c16987b517e22a6c08983fd0ab628ba169c7b515a104463e08053141236441f287b51a3e15743e582d3183221ec23e83fd02210b4e20483e508420dac2e685a712b2317c4e480ef1406203c6cb8805029a03146f5427585a609d268fc0530f6a10241f2842106d617342ae87cb169a306443d847d19fa044c1fe8e3c98331ed4156c5a708fa0ff41564bd38f963232504c5cd0b4e1ed45e98a130aba2fc460c85e5097e282446b880b239248d463a80c50dba514c9d94c19917a22fc8e4880d246a37225f8c3e50e562e9e0628ba6941328245e74bd38b9a15740098bf315b225646308a03097e28249e04ba78dba361a509c3e527ee102412a894510da1acc5099495047e1c5a5cbc0cb1b621a3435c80231b8a376c0d780bd1b692d360628008945f28245594a138d6636c2504c0c50dba39ca4f4c00901aa28624e4cd4911ae2eca491c8bd117e472440692351a9230ca447c3ad279d1f7e06286dd27b2361a3cfc38728891e3612a8a0d0782301401e89e883cb0fec0f081e4897b1e3c2ed8d1f247e16845ff8607088a12f2040c8d7097e55ca029c0810f1a169c029478d8f6a3062029c08100a613563e58c2a80a70204029819503361c941f287b50aba2a0c57a85cd0f1a12fc60a84d5174e235c1ec880b101e47244028853246a301c203872b12b210845a68bfd06d606d4077814d060e043c396896d183d135621e898f128a1acc4e885870b0a307c38b87130c4a19bc2128607169a2ff438c838507aa135429d478d8b9a179450188bd17fa47244ac8d6c8e4b1f043da8c2c8103014c0cd80810b4e16a4317c7b5156d17d63e58bf08aa310f420081830302029c08784b7146a241c160408181021ed42a885818f9633aa2a8c7b50102014c70a87b50c5e02042ae8053032a2c842e684010a9e2b542a8895918f215ee08983771ab515466708c4d124635222a7c3e510f627442df8c4d17b21e840778d490e46563c4078c7910a61cac9d78b8689df256463c44d5821e5642156c5cd055a130c62f8c8f01de563a156c5cd01fe280c0898c328103020402987b5055a06546b942ad810218bc3da82ad00a5125e9e482768223173408892350f96206467e8e2717e10ab6156819b09031f2c56742ad880217341f282ad10f625642ae847d022603fc2618e2f19f911f63e58c8e855b10042e682531a92202c8e481830302029c08782ad0aba280a156cde91b2d094e3e58c5e8103014c31781950f6a02042ae817915d6382c0ca88d70122202c408880f0fc6210c41f888f100a214c44f825315f621ec4ac8b25160a03c41bb814d055a15442bd8579092e355c3468e18855b043c0ca8959160a0fec43d8b2507b2055c12883e5097e2c744e48de9087a28bc0538b970d961604138cbd30559094e1ec83e501de09c459285bf23ee1e843468723279a1f2412942718e5a0dcc9d78253960a1cac5704179832a153c4e889450d661c8c7318a5f164a2bec48b8d4881031734029862f07ca1ed4040817912b2157423e881b2392201445e82710bca044c25f819b15660ddc4e4843d02a228bc03486d50db2099c3cf82ab08e905e60bc84010b9a094c23e88191036217413881130ab6066c08984010b9a056453d8a93156615741bb825107a6284c23282e314122b043b687db0cde158c737447da46a09c60cd8a9a84a717341f2872b033654d45388a7b152606d4162855d04a20f4c1298819239220ec45e827304e212442f24253880217340c18181014e043c6f490b1097e2aca0bcc4010a9e05e44ac8a9b0226156c2128ab282f32514391854f13a22b042ae86b3131e17341f28a9304f6284c54d872b1c26206444e84ee810310042e680530c5e0f943da8e65010221ec4ac855d022248d408983771032356c40680f111ae) (q (ReplayFast.packedGroup 6 0x15dc4a6486b8e6621aa132c851101a05ac0b38301060a15dc137826513452b8e46092fe925b0e0c4964ad9878e0ac41b445ff8d6e17fa131c157079a03bc1314ad58a86564255cc4c109252ad62c2818c951b0e440ee824c95134b141b441dd87de17149d081dc94471edc62e4a03913e13b21b6c0bf003d098e2d880912ab6203c42987e306da0b8c180826311a9046e08d941f1405282e12b93929177121445d4a03995a21ec61e49f79782024455249e5899e15044ff49c999de52a462a44eb899e13aa00ec01d09d927164db84b8931709446cc49899756262227fc5b509fd252e0d7828c9287174c24a48d38e660cda463c3eb0f4247dc39c873307020cdc38a864b057922fe3038714917b0244a0d88d691571e848fb86290d861a04a4448138aca3df23f2c30b29290ad612a81ed056a541c0d741c787da1ae40e347af820600ea317c85d06f917962a285cb822a14422d3c37b0a2116961b885118a223522261c4c31a9116062b987e48a1b143454480f31569143607780f1189113be956861489170024360819b09151206240880a8917122c00481950d81122e24580090d82359431785810a1a21ec3da8ce1124e13ba2c0c7b51641143608a85450f6a31349f184c381de0dfca25448b80a600244f24189806a5572009c3cd07ea0622004c7cf0012004c5eb4111822224ec2458a228903229c9ca4009832a0022088c80b0222203a129c7b504a50ab63e08acc8013004c00480ff83362f5a004c0530026364428685cb0012276407f84c30f6a2cd46628acf07ca0ab207fc5a701fe179445f880d0902235c2fa40ff8b4e2fc408a840501fd00260098bf100a6004c6c8850d00122f5c0298d91098627641f6850d0f6a2b3c156c1150b0211f4156892710f633f22c0c40712b21084129836b0a9f4f8c288c0ef289514362a289d88013172c4ec8bf10b4e04542f280ff117a100420283fd239205fc053847d0012135225fc4f7020d0f2e08b811515f90c0e3328714859b094416282728223227c0ab82cc802704440c780530b9604443da819b1ada004c6da805312aa15742d28111273a1a7c4c885e10606310c43d82670ad20f2c25f8c9d0cc610fc23843cb822a2644391939d0d1a169c2f280ff117e1004445889d182226c44fb43038b4e0dfc1818cb301e60f2c95a85dc86072644391939d0d3e169c0d58303097e143464e430386fe0f4c08a85e501fe0c0c45e8401036a47246088dc502fe029c36d43038bca03fc45f839f060514369ce869f0d56204c4c841118222014c00985a50f6a16042e48545032a2aac69e85df1016203c4538805113e030c2868c4307d621ec65984cf01e2355c39187650f42144421788c68a1b03bc1bf8999029a31b4087850c822317840d18053002616943d787b50b4a1784088887b12b215a41c3875d0a9e297c56089271535153e2a285a70a9e235c405880f2392201444f88ab164a2c140788998915704546be907b18fe1d94a00454f9bd62f844938bb6822316941f285450b96178408884bf0a9e29ec52f8a931566262c54d872b14e254d40da879f0ad2042456080f31f911e7e1f288aa8a9f044425f83e50a8a169c4e4880b101e47244028853113e153c1ec879f15f6311c08a887d07e210042108bfd06d626c49e7959104ba237c629479f87ca03bc1bf83cb133217745928b050b7e1cac3d088d315c1153e6f58bb301de0dfc2ee411187ca15142d385e5117e20343cf89c9022a153c53d8a930e56044453848ab8b7e4ee43d086ab0d3e204e39889c503551ebe2d3895507ca1ed45f38ac516560f6446b80911016204440791c9107e214c19a8c850e562e541c2895918ae06d407794a3060e0e8c39182790d1a4a9a2d2c1790b490b4e16987af1c6516965f9842501da27cc2f08a650b4a204c4ac8ad890271ebc2fe948d05a516962f08a650b4e16947198ad91c6e352407784071376203c39288050bba4f3c1b583ad084116963d7840505a655bc49144258f8222aa009c053002616040bc89210b7e15744a287230d664e740ca87b5155632cc26780f11026169462184bf084a32722c0c19512a905e62f0819514c9004e00986b3273a014c2f08581034624842df80530bc215a42ae85a70f6a05e402985cb0b4e04544a1812f20d1250e08a89210b7e1acc9ce83ed13d2101c4ac842106d6250c5608a83152610040798d5a928704544a183990802564460f4943822a55bc729491781e2314a2c0c9550d664e7449085bf0aba251439185cb0b4e284c3da8ac5165633cc61184010b0212fc669842518ae245c4a1458181fe280c0898c5712b23212009c0530025153e2f280ff0b020ff454d40138f82004c16980ed8bc2066c532401393e61f0445581150a8a178453285cb0b4e153c25f801313e622ac08a85450bc229942e58725080226ec43e881b100a21748f8892312b204bc3ae87b519221d3c1bb89990a32415c0a8833d01da2d7a491c7b51c6d153e07f8a03080210141fe854f1921170657982d515c5040617481010b8239341c48a0a870f0f7c097872f05d20e1c39594609217242c54680f315710f2e396952683e30f341e58bb281ef027c1c481c323ba245412b80f700e207c49c3479f94be352457d45dd8a8a53d22c0c8bf101a35244918afa8a9f31843cf8c2c81a302fc03980da80a7) (ReplayFast.packedGroup 6 0x2bf408f956d07ca065407c819b03e216fc3d0872304c62a3c57c8c4b291e3172131c263045e1f24427885723921f8c93b88d7163d098e56582cd23da1f220f8c19b2ada06540f88263151e2be4628826587b22eda131c22f183e202c40791c910a649dc3e4872d164508bea698a5883e331741b8827283bb27542b49343164e41ea092cafd023e03e4618956d18ee0f940cd8a9701de235c4078853024a16fc9dc87a10d3e1c8c0d593af16c219944ef4125952e235c407889f189a30c41e98c7b0542155c0c88393053a31c4034866f2aca11e208fd42b04f2047c0ee8aa501de055c07c8c6705c60dc420183d307220494060841119821e2c1ff874d03e250bc0878dd510b60c0413241f198ce33043a683ff0f160b8c1b8875d196a44643a9830110b5049655280ef02ae319c171837107a62bf4605825107f6543c0d98cc10f16218c405816f02ce328c04582690d623cda08fc40303ba03e457e83910f6e0de411784230182537c20d80ef02ae10441f98463285e043c08f8125074a098c35881f0874b0b8c1d285772a2227743b287c888c70b8c3ae94911a0a38c44cc83011005108e1bc94df08360b1ca2a42a1aa0204241e98a9718f61cb42ab94a9054203d414e8ff1101e33d4034856f10a619bc6b38306880707740d1430187a621449d387da84c72b2c1318ce8859b2b2c46b8ce8845f1edc64541dda85603e40ee822f04f251cc1c8818f059a0c0463394d319810c064778e1e859b108c587422f845e09e6a818c5c845f2bf407c94730722063c117827913224e7439b87310d3e053c332952884f309cc3db8c6729a62c3a139ccf91662322c07985570226382ca60814c845f03e4a398391031e08bc61e8c3117ee2be40098871239249dc5af422f95fa03e41c8822f13224e7439b87310d3e053c3328a8d298a3cac38a422f95fa077407c9473072226449ce827b287619bc3868cc90ade443c854915d04d23d2c0b880d51fe23e6c079829f183503e657e80f9032a55b40cd822f04e62ebc5738bd514ee2fb42d884052ade1f7c5f14273832a066cab68273151e2be46258c5d11ae101440591c910fa1f7c62a427387ca101c21082730b7e4ee43d086290d3e1cc46cb838105b109ce13981b507a60f94203842106d6066cab69501059a307c408880f107e214c180830707461c8c953868d04f2024407a8cde859b54041e9836b15761cb4183885710de2852139c3e5080e10841b5872b0336065456e8a6d173603bc20288f90fbe2e42117cafd01f20f94203842106d60654ab6872b2a6a066c1178baf17462d045738bd514ee16c40778d491376202c4078be3100a2fb42e984951796157c307422f87ca1cac0cd956d045e2d5c5fb8a8f1896094416283d911ae09dc407868d113e4a9c9dc87230b7e509c628422f87ca101c210836b033655b41e98403036a118c2df93b90f421a34391822f01de0c1c42a8857107e1f8c46b82cd182d08be2df93b90d3e22dc3468a7d04a20b14139883d0f3e277c41a8aaf0cb208ba231c1090b020b1453e80f51835100e1f2840708420dac395819b2ada06545a48add14da2e0c20080ef1016203c47c91c9113e2e445cd85d31c5a12540538b7b1b0e064436a86d9116e2e2207cc46310662a945e08c3d08062db41bd8afd01f2330420680f5034632b406085ef196a173c3a5854b02ea043c0c685911076328c3588e5090772a945e080f5195a16fc07781b506f60f4c46b89f70b62204440794a3107e214c1d1827929b64eba419c463178230f42018b6d036a0dec0ee83972149118e23194288b03540471044639446100c1cb940908c6387c16888ef29be3b1c4a9446388060774a0483971c3e23bc511442395ba23bc57c440381f2347c57e41f1918212820b7caa513ee16c40b740f9aa8a03e40d1840f03e21edc2118c3d154a32d42e7874b0a9605d41f7c10f05f3030c419417581de05342c0851081f3063c0f88afd08c62f0461e8c0b161e25340ba80f9196905d60ac840307a609441f785c50f1617f447c881901d220eca90939d02ea0be434693a4929b174c2018c3d195a03cc2ab88f91ab632d408783ef0b8a176c4c8939d264609ec19b810d0e363762231c7b703e32bf45f4836b198230a45f68c5d03e20fd4163801310e6118c598818f1596055c46a894c88c733040098873113a21c48e481772aa6068c68283ef01f233e44ae8ce90b5606442318cd70af215425f4ccc107062fa24a6c94d19d2022ca6e4be998522d7e6608bed058e442257ecd3d16be343c5f48e83197a2bf45af8d3d1d06256465e4afd990e066c0ca8ac7165a49dc40c880d0c2a2bf269ecb5f1d06052465e4cf596ae0b8c5b04af3818a176c5794c4986e231325fecc29191607845cd4b5f96be0654a1645818b02200207ac72d01ea52a45f3d1ed275d2d7ea2094430f662f9c6248bfd1916044c1bb819b15960f643af887b19f1119691a84652b1e20643b48b5e98f3300ca698bf6989b0dfc6184c4997ce25645fe4c1f8c2a235c66f4b839706235c5364bfd82922f9e7419406976f044c5d9c3770ebd2e1e2a589d496bf21443e4441b87e60f3420d826510e52bf643d8cf495e711fc7e585a109ba1b7a132c15701de0b8c13249a388fe268a571c5d329dd268e53f85db1f961d1c1eb844715c52536406955b02ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0c9e593f10226548c0b792770f661d3440d862f184905be5658cf917fa03c42ab875f029a0e6c9f5880082630fb40e1838d0842396c9ab83b50e66477449f80d926b64e1a092c1a301f21714490942c82470f3c14e41018c9a053a04fc0c312b2027a07bc00f2051027e0d180c301f250b4359809f07c603dc4b189908187030c08080f91426052208ec5b12945040607c80c30336040409189d1032a04745fb8c3118ba2a3c6288af928420ddc2ab80f10226174c6ad411d81f225144e894d903360654624812503220474a1080f913a206540cd812502de1e2c4c785a30d660fb40db82e3026106de1ea85850b0e31ec3af810f1422289a08ec0f9033627440ca811d024b0494565419198f22bc208ec22f152d040607c80c303360fb420381230d6627444a28d350e561084a4a836b0776040438b928f0c4a1d1438c8191023a2fda0c8c0f907da1acc4e889450e56101c210949507760dac4c7858d0b0e06540cd9417036e2a3c57c8c510ba6155c13180f11ab631540878190836f03e44a289d10d660fb469a872b080e108438b86250e8a1c64947949507760dac0cd811d823a03e44e8819b2a02101c1f6842106d61cac4c785a30b1a161c4a281950d6606448fa810f0a7a14440a68a59128620020c8c1f90e2e0da43128558823b540439181090ad24b645c38fe3202e1d2c5618b91139233bc1ea880f053a214c10d8306820303e4061812313a22514391898f0b460fb40ca819b18ba30a45658b31020233e41ea80ef1a92155c4ff811d101615e48e4855082470524061411b800a0412080cc2913763412061c0f9018650b46b981a3143221b401b89e904aa0fb40ae84290182104452286d7057236f415a81c71459030e061811b1816328c0918101154a16c461e8c6702022a9407c86b305c60fec1b883ed19821e2c098c0ef07aa055ca51816b0366202ca4d828a8247046ca05411d959633e466b8aad0aaa280c40740c381f250b435983ed0262046c0618b0e82371edc08d40c3881e030c17c8123023a06bc146828f01b600cc524411b98520fd4a168101023504c6a1681010261046e07c86b319d231746148acb01de16c430683a1101e0b2c4908717113e2e6c2df866f19f2064466b41019f0603e657e80f907d639ec07c8101023621ec0ca8bdb15ce25640cd8bb514ee03c408983fd0aae0ddc6ad85d317d9046ea158101823603e40808959032a21ec0ee83d9036e337c63d8b230b6202449ac9276836f2bf407c81010aae07741ec887b032a256408d816f07d6307c40587e3239206dc1bb92770ebe0a740348a2f02360ffc421878b020206540cd953b15e20944431833315fa04040ca8af104a2043c08d83ff01f221ec4ac816f0f16066ca9d8217014e02fc13882a70d960b1438a8add0cde19941c6856f241e216210bcafd01f20fac6f480db0ade555c6e390f2836f077407c810110f6307c407889f101623d48e4819512b2046c5808c771c5a06dc3b29426836f029c57e80f912b2065458084050ba61ea43658217036e300a10bc6cb07b2094414f84c704ed077607c8afd020221ec0ca811b0336296455d855712b22a5c3a6811306ee51ec40d885d067a077c13c84050ba651ec40f88fd0f521b2c40d885d067a077c53e8e5905360e3488c904710b2514c1b7416fa68604bc59385690eba41ec2a581dc823703e4080819b12b2065443d8b3119f2322c1328aca820303e4080811b194621ec6568557042e319ca398273031e2a941ec80f12b22030c087818f154a0f640b787e302ae33041ff878b285e10446058251074e0ccca17841101f221ec1f58de90ade494ca9290f284e73304633874d195a155c2d5878b0eba32d42b485cf022e133c73b9395115247c443488fb08f6517436580c30bbe12e210bc0f910f632b42ab8afd19820fac3c7818f081e365455283d901e205bc40588a704e6085c65a42738b9e1d2c26783ef0a29046e3db811a842f17bc0608dbb010a07c634f8712823703e443d83cd0202046ca39818f29ee33e46458acb04e60b1c61480c108221d7c0878117285e341208dc0f910f60f3457e818f081e2b2c6748cf911ae0e0c3af880d021e21cc0098c2901822ad4463410183e2046c605810118ce2c3c660874d194603e457e9473022649dc40c881b101a201442e87e110f6235c19e8cad154a155c166899102a22db439182170f0d06de98382a0823707c40808c67161e328c660874d01f22bf493b82d910362a9442e91f11322046c0db8cb485b30f6412885d307fa03e41f588d71016472447a8e2d0f52029c365829f260e125a080c1f1161e068c57e80f9198204046568263196a06dc4c84263880a1d2c19841b78e721ccc0db41f181f2098ca3981f10f6e0f3443d8b3119162b2c2b68cf883e3098c3db81f0859b264439c873307024e7418183368543031446341f181f22bf443d89910e721ccc5988c8b19f2249c0f842638346098c3db8afd01f230a447082798dba0b62131c263034509ce6748acb07062352131c0f913221ce439987b701f22bf45988383002621c48e4955303e334140dbc60727ae152430840ab8b7e1e7438987370e620e02054c25107a609dc45e8e2d0d2e06dc05580a9123d0496645837319f1047e2ed8a7f118103e608f8195024a2b9c07c8bb5175e534c5f64125824a) (ReplayFast.packedGroup 6 0xfee3a5874f15350fe61fc8c1107f631b2214c89d0aa50db604b836c8543080c15044238b562ae220dc5ad09d50e962c883a480cf02f4033430187f60c02208c5af2801100e0c88e2a87ff2f5ca16427187ee09c216cc09b05b10b3e05f82ce87af1734571425785ee095a004c4890011025e04b8a0a87770d2c2ac43a58b12160a00bc791002d0e1e33f90b086df0dbc432826d1e510dbe862877522710c0e314874085f31a6434a42f5843a086c77f4271880a100460841ef9f7e0f5c98d41b1859217020d1c2d114c505e616382cb14c103fe3938aa081774724a3d40998362026417b825709160f9c12a8409288a028c1e089868133122c05d8099238603b205dc1790bc2068c04c82f704ae0b9c4ac8ba681432034a974099891615740bc82f704ae178404c80a113f21ec41ef840905ce10844ac8d2d06d610440898335103620140a8806d1301028607f85c3014211fc1dd40a185ee095c1f585c30132178443d856f0f4205e40d182e712b219e42048421062a0c5c05083870176311438581ef1dd6117c8c041ef91ca2df483b821d205502861f587a30d1a008c2e183ff0f1e0bdc5798256813305e42f0809905ea21ec0d189f912b2104419a8819101a0a5c17c827081330bdc12b80a107d61e8c2e187a10d4a2ffc04c8733074207bc03c83a5049502860bc82f704ae17844fc87b11a760f7c204819b12b20dba04cc0a100ee0bdc12b809900e6349c06c8d410182035c03481790bc20fac2e187a11ba2068c204842112b20dac18b84030ad20e1c0598bf113b217d408a830304d23c7a201c179277a2fc408781511002472419a947b08f9028617b825701321784201819b01421ec46e880bd01b5100e0bc82f704ae17840d183df0812256420189f91a760dbe1b783fd08231f2c6c944038bc205e40d183df0f46170c3528bff080615a47e3440385ee100c12b425b817a25ca04cc25b016e120c04c8088880703146d943ff8bee17e42ff43f3a8b60c5ca3441ed9d4a08a482f406780e207b403343ef88a646721f1c03311990eee06c849e874f00cc99843a5862a09221d0c6670cda053a0e9d47f03a628a20e4c1c928fa2452199c1ef0cce092a07dc0fb003d0b9e1ef8dc885b309541f392e0857328fc75642578362256417382d9057206c41d2840110fa2064406825709160dcc199819b05a616a41d04333924e0c2a17cc5a90665095e15c82e70a0e04bc16c81b1074a100443e881b100a2064406811502b215141ef85e10f1e21ec2b48da71b520a3c245875d04ae1e8c2cd907b04a21a940cd8a090b520f64aad87db01160b843b8905d02a2107403482f9078d0e964f9848b2ada2fc2181c5e10aba15a482742f99b76036a173c2f905ce0c0c1c9c28f08490c0e4ec82e785f2014c181819b05ce55b44ac82d306e60e4c2d48335103220341d0c2970116028caad8bf287272564029956d03361734169830b03222fcc30a880b239248d41b9c7b51c910c2e3e0830a85cf014c23f85db1b221e3c2e182e714fe02fc460881686df1f041388bd301e2173408992031ab50cce04580a32ab62fba185c7b519fd0c0e17c82b917e2014cab682b913e50be617c800906060be43e78ca08607014c17cc2f917ad0c0612882c527450be68e18a1e85cf176c3c785c313450b3e2ed93ba85930b2416782c715d10b2658882c915c90b96366933e85b30b9416c87c10f962fec1478bf885cb0b643e78bf485b30b9416c84d485cb0b9424591c30f9e1f42172c7cf1bcd0b66245956d0e490b3630194a6857305e412981790f9e248c14782b58f6a310a156c72715150a8618d902704290a3eab6848a84ef120484e427383964d4a138c7cb0559071e3a589388363071c50f417982f20fac0ca81b10915095e1f5859b1cf617d2117cdb32781085e36c847f0f7a0c8472841dd88261ec20e3cbd707d639ec24541b792ba122a0d8ce7b17ad064605186b48153174c3c5840104a20f4c46b880b239223d4431947b1c5a0b8417382e5021e0d8c3a487a90da21b3c14f80a8831f0c84250418d8ba610143b287a882630f4c2d888bd0746528a092c3f70c6d03e60658eea81ef027c53240cd875623da065c0cb0f8a45da065c45b08ba3bb2063ceff232e115477b40c380c604b2060c07700e6007a04fc0f90b36027a05ac61d24ad027e07c83ed0f1e030c04f815d016a095421480c1082229146ed87670572032c04d81af0ca207b4030893f018e1f942c287a4816b027c0ca80b4817721040d88fb3027a3a4205ac0cd01f2027c0c780c307da1e3ca0493d310f650b4359894512420c2c2c3858502de02ec1ca81fb01ee04c409283b5051e025c1ac80e7035e02d406c87130e2e110c863412582ba2524092825706b104c63ae8569170e04c4640926d22bd049607380b5031903de995923905160a341da8124817705bc6ca825701ee02ea0b7c09b1b6d02ee12b840f0b0a161c3fb8d0b0176063207bc40f26560a3404d87f701ed04c63ae94910ad22e1c8af40f785d20c5c08392e901ee0d7a066c0f90186070c04f815d07da4f4ca1686b3128a42f484388b50e6603340a7866501b2564c38a412581aa063204fc0c301f20fb43c78125013e0954a228409172d027e07c80c3024a04c404f93f50186027c09280f9026221ec9e9819b02de1acc72f894482df)) (q (ReplayFast.packedGroup 6 0x14f44f088191036207c406888b23e223f43a585150f5215fc2b984d109a61b2c367819d1552235c38987150d1a196440284930932114c047808d029605443e987dd070a1dec41188b105fa18820c2c009197e072c66185d10a0e05f4271842f0bae118c97a874704e2331c36580a7022a061440f88fd0e961ea2271c0e30a7a0ffc663417586fe05d21ffcb4f09d5072e3d98cc682231cf41748389039609cc19283c90c2d038e272811109c632e40be8cb107fe038a272c009148232fa088c00909c632e465f8197022a2c4a071c00909ca13f45548cbf0bae138c65c8197162603c429f80e3290615446c1847f0222329a071c00909c632fc0cb84e509fa2aa4078853f1626175c65c85591b4e36a47dc8dab0222329c2db847f093e168407188c08ab300240788b13197e175c65c9275025a36146c08d8301ca04449728ca68aa3520c05f8fb900c612d229fd0710a7e402a2a7c3850c69058e0048ca7197e138c2b0817d06e6326c658816301e2154429e854f178a024446b8f0f101e065c91c8805113e2c4c78e84ed02261dec63586351e8e0e245b8454f801232fc271856102fa32c40b180f10aa2065c04b854f162515460848a370d9240122a7c53d193613a466385d3080a15ec6358a3d05d214d45b891dd07120ed41b1453580da0e1432f81531002201c8e488890306119c053842f058114ce38b86d90ced13a66e6853d09d2421c7c0871689d3331c2e984050af631ac3aa87570739138e0048cbf0baa05f464d8197033a2c4c554854f1962155407884e90aa2329c7a98ffd0122023c0848bc509c648e4a8590690a6614d4089865318d61d540ed9175073a130466144e385ee05f464d8cb10aaa00c401c8eeb216601b40dc8827109a447c16f86e509c5154600484e9242632fa274c009197e06742a7817d1936065c58980d9019613a42db8009119e32fa274ccb11552022c49d880f113e202c8e480f10aaa16bc653890109823bac7fe84e9198601b49508035099a15e45b88107246a19ac00a8c6b0d1602922a7c00910ea32fa2a2c0890181044607885af0a86133c2e88159022114fea41927482fb331c0be87b319850e061c083c3057d05f60048cbf0bae14fc2c49399181e16d4658858709fa2aa42f48197162610040788545197228d46b4931723ea029c08786cb0e9205f46638549903e174ca1f4545801232fc2da8cb10b4615062e881150a860cc4142876b1ab514fe0048cbf032e2c4c96d88ff0aca32c465c8263198d13f6004819d197d13ae08a89d689c71c1c38086f52302460c8c284d58c464c22263c1971625125e3c88793029d122e81b9047041e3a9223ec3a92111109671f826b04da3c8a07cc4ab0a4103de00480f6819703e4065918108be45d2009c8770025106e00487b719ad100e2018b8d0e522d52201c7270e5a2d6219ac7c306690ffe64d853f19610f961f287ab0f6e2dc21f2cba10f862dca1c9c7c30f7e1eac662437386e61ecc3db8cc286e7331c3e68d1286e3175c2d043358f6e3182185c7ab16290b8e349869117750b4e2a0841a851f1c6c271428b83563f4212bc255081a24641c08255081a24648f381f711320e74145425381e603bc560422f8bb61a8204cc25507c247bc1e086a8810316142c7898309f9014e02a812c80130264029825300a600241178d9109160f940cd85c30e5628243d0839307aa4f8c077872305c60dc4a4c4053801202641ff8009051e0024201808101321784212805303360b4c9f180ef1016472412b87b50f821574616819513e6173419a840106e6060c395847f0bb6029c1d783b10d1212d418586c902124a5430042578102095c2124403845e002404c83ff924655b4029808113d508be117897d06f60ffa117c009051e0024117819b05ee02042128d8b05a6014c1bd93e301de0644201880f17e6201442981b5275e42c47e187230bc60424a2d815300da4f02117c36b045e25f41ffc0091b220f94245819b0b36170c50485f50f420f549f180ef036a1c8c81d439388fa1ee46b8422f86d60bdc004839300a6066cab68191080606541698bf31b1627cc2d481b527c603bca5185cd2162202c407839f0bc64724402818302a6029c036822e872700240408392823f035c05940098f9e17841ff8a650102255400485c30f1e537423f82cf023d002604080530011095e02980ed818a2542004c009194102062f080ed0102095c1ff8a091b2210242d483e5084206541b5809917e2179412942578f9602040768a0904ae094c24b85a9185626ec0ca8bf0892f02045eb448189b64f9a0dbc3ab2ab10206040828f09020204076854505a616a404c89231a9203bc0db880b101e0dcc8e48805032a27cc08a817f0bba169c053836b1b164fdc1d687ec8903020412b848b2ada248c0768081091655b42a28481022a1f041bf84970a9e2a0224bc37f010203b4245956d080223e407782d289030204245956d14410ad68119021042240b2040c0990f9e287c07685c90a8a377c15a848b0b7e1ac43ce8081299647140d586630e2d0ad615a80ed1bbe287c2408545065a1c8c49a848a892b110c6ee40818b7e24846da80810d821ac43ce87310e6e3972040c5a90101120e3a5874f18d912063da8cb288c71b7413c80c52a9d110e07780f3154106de08b85a481db066c5eb81b701d9) (ReplayFast.packedGroup 6 0x169407784c7080a23e4450878d014e38b440c881b101a214440288d7275e1714391945b09ca1de4307478d880a174c44d810f1ab651ec3bc881910a24eba094c41f081209543d689f50f1902f609480bc911f44ec374913c8e3f16e404f44eb92b20d8c40884eb0b660f741c5836b01de52ac407881510a623cc38f47ad83ee103412a83e1125e2464500859c8e3f1eac3948515275e0c1c3cc843303661a3438f45ef92b205222f2c7ab09c513ae0d084ea8b070b3494744eb833620f205ec36312b24ea405e889a86c725640d0809f111e0d8c2b983930f5a15b21b1c88f0342027c0ca88b712b213ac9b2899b081a23942e485e50b0617bc2d994ab2946202c17091c906c6043ca3d84d291cb03bc4cd87bf11c3154c2ae837b146113ae44781a1033613ac2a7819b0342027c3d685c2911f1034447842091bb2f9ca5548d5902215ca467c4251e6d22de4ac86dd116d233610c821d2295231e888910b0bea3e4245ec7212a1204b245bc1a102910dc62db847f06e11a4645b8691168a2e12348c6930d222cfa45bc4fd16861a645ce48b1881a4dca453d11322c2087411490ad00663b92452c37b01b21094ac1489b881a2a2244cc78f029521de3d98aaa90e3329c3d58ca8892b3cfc78581391e31110e24a8443150921be31187128e4b0e4c077872490db16d485c486995561eac554486590c6326c3d58c9c90c71f0c3db8cdc90b31bd4383901890af19946b74855a2e64644228917e828f21540a39025027a3ad20a3c13f028e3a7a42ad02b215204ec75c484f832e1f92420cffb026e419a41fc7ab07fd20f63d5854e907752cc38b48358d5a2f3419048338f5610ca408c7ab0ad915ee078857a8fcb065407b47cf8d6e2732347c3890d1d10a63d98b148803299c3dd8a70850b10042d880f1050a32dc2ea85eb0aca1f3c2148c988fb70e0c19747d1959a1f0c55347cf900620641278cb710ea15946578385193203c431a47cb88c211447814461818e0fbc22d844f1df50fbe22f845d07dd031e063919708c2115c8cc47c5822a4cf443e47a3870628aa30cc72f252111663d1861908b1110622384410ad51f0608a8cba8f73045455147b5a5e64b1a18fc395063d1ec63d68cb28f4b1d7c67847a388b23bb4229916a8f3f1efc58847938f9a1f0c599429187da1a9c148428b8516053a3bac4911ea91ce639c8aa689fb1dd465281a109f91e2e1bf88f88f0f24949ca47758f6e33aa3afc7390ebe1d9e3db8cfc8ebf07743a9c0f1125907760ee81970e831edc59a47398e72077604f81dc8e73067439bc7b7159d1c961c980f31579062e206818a8daf25641c946d18b72354a367c55f29a9120e0d78d1a838f071c2418cba8d831f343d98c9c8d6b450c38191b28d67196c32e8b788d530f3c6ae460f86f6183a350c0e905a51a5e2e98405267a06022a8c55114e61edc53d45518342154234ac40106611a2e2db8dce8d131a247de906102823aba344c6891fea04d47724689827604dc74d42b98d120ae40a381451d191a26752905d02863ed233fc115022e2c0a336cde11afd19561df803d063d092e337824a8c6f2b4c947462f96ba1b9c37b870923711886339924b26d9185e25887148c031eac28a45ff87564bea2bbc5d1022a23721c9c577072630fa2bbc1a10aed00260049500813f002404f45f98012544a2fac0090ca917be0048d008bcb0024a9c4149801205222f1c0092a45178600494168bbf00246eb45dd801228ca2e6c009184d17260048d0c8b8b002467345c380122b22265c009099517060048c708b5b002464445a98012322a2d3c009164516960048cf68b1f002467c458d801234122c1c009165916060048cbe8aff002464b457b801231422bbc00918b115ce0048c5a8adb002462e455d80122faa2acc00916ad154e0048b988aa3002453b454f80122b2a29fc009155d14d60048a8e8a2b00245cd44c980121322262c009098913f60048ce489d7002456344e980122cba272c00919a9138e0048b3089a7002468744d1801233a2263c0091a21124e0048c28886700245f643ff8012335a1c9c7b718bd0dce54d83730012068454b43738f6e2a5217eca5f2aa62b1212bc257043a088c69142579a72086c70741cb84aa18ca0c2c7c30f6e2b420bec109024215aa0b1c7c30f9a2b320a5c39306e5038e34686af0046095a047c373001232fc663819716261014004816316e232fc071808f19721584658817d193613f455485af01e2331c29e85d30af631ac0a581851016352430a8c41178a0ba41c481911a7e329c3918552830b002465f814b01c6023c65c8561196205f464d84fd155203c466385d5239223d471680a7030a154c65385b7059e11fc90987471b9e230422286ad092e29fa0c2c723146e063417483890d9634fc6b08fcb0e2a1c4c2428df68297002465f80e3011e32e42b08cb109fa2aa42d780f1198e226c45291c9102a38b40b480a70116036c03a814a82c7002465f80e3011e32e42b08cb102fa326c27e8aa90b5e03c4663853d00da0e142a78e091002200c1ea946723922034620819702d22c4c04585d328f613a408785348297002465f808f197213f4554921302c5023e0048cbf098e06146638ca7011e038c29e83fe811f17f400481cb198605f464d81150a0e32fc2318c0f086610c420285d101c6))) (q (q (ReplayFast.packedGroup 6 0x1edc58844fb83ee065c22c92850cf2192c1c4921e89cb027c0d08097033a175419d8359858214ec26f836c867707dc04f937b021e0cec91c8359147a139470884eb0f6e32bc0788aa689cb043c0fb855f07d601a4948932523ae0dac121885509ca13ae6628acf0d5233f2272c6970e9a2c0a19dc1c3039a19e4948832e831f4e7419d40e38dca027c071818e88e310f423844d3836a1732252c54b135111de2d185b30b62263c2e2447581de03c45d644619fda3db42fa8ff2866701e419944338d9212742018ff6884b052419a441f8d5a0c8424b952a883717b420d8f2704d63d7a20dc26904da4302204cd4901de4d1217dc2fb0ade1b2408485f9001240521fac3850f450fce8a38edd08a6451219ec173149d01b603681f6818f11dc06381f6865f11d422c81f6861f14642bc851683ef0c3c0fb832f19390cee8fc8108865f07dc43281f7061e0fcc58385d3067a0cec1978c95022a1d2c131854b02ea324c43d8c34865f07dc187857f07e62c1c2ea83f50ac2324c2dc833d06760cbc4908bb90c2a202c40791c9113e38b405383ff142a30d21ffcdf10da10cbe18781f7065d0fd618781f7140a15fa1f9c30f03ee065c2bf43ef81de1e2a1cdc1c31cb507de0d0809f03ed0cf60cd830f033a15fa197c7b319310c3e3e6833d061e1edc20d832f182a33341fa83ee865f0cbc20d85b90f6e24c41cd43ef833a1f6c19d432f867a106c1978197033a2ac443a83830f862c6c0928cd0865f0cbc3e18cca865f0e0c20d819d06760cbc1fa83ee867b0cf443143ef861e106c1fb819715dd0cf618787b708360cf49bd8bcf058e305219ec7b719b50c3e3db841307e61edc20d839b07de0cf41e68875199a067419d8bb70fbe0c3a1f9c6c119b50fbe3db83f308350cf63db8bcf082621943db833d08350f0e1e187650eee40721e1d01b0eda407a1cdccd307360cec1e18c9d07fe0fbc1f9c19716390fbe3e1892d0ea633740778ccd10f6311a1e1c1a107fd0e6e0ce83fe867b4dec19e43818b0e55fa1bac5d509f50d9e80187a7200d0d8e74a8ffb08be3ffa1aac3551ff50026004857b0a690d567ff84511ff10d162488ffa8683372c04f433d8f9a336a19dc53f0676068454e433b8f6e2aca187c33b061e318a19dc1a10b810c3e3db8c74856f1c1489d42b38db60e02158c5a904eb1eac3d98176839f1abc0e7873d21b104a60948392836b1eac24941318b9a15742e185c50aa60b140da813082ef027c0bb4195810e0f1a0bbc1770b021edc263417782ee027c0ca84e884bb54343e4417784b603dc04f85ad04ea027c2d68177098e0ff42e99277103e23f43a687a90d961c520bbc09f056205dc2a9819b083a170c263809f0b5a0dd408983fd0ba649dc3a6881b103e201442e88fd0d9e0df419e833b0f5213942e681df07361b2c4d8866923ce0aec5db871304ba0f0c2d286c724d20fcc3ae42b1813e16b40bb855307be044c9fb85cd098e49dc40d885d0e9a0df20bbc3df013e16b408983fd02ee0e3417385cd0336131c2e185d324ee206440d881f101a217447e874d0f521b2c389871506ee027c2d6833b067a0e6c152829b213a3e4482391190b4a50cc06b812f0a5a14bc97e898d13d90abe391938084eb15cca6984c684b7027c07185c883ef20fc27241f5848619e2063c0c708c20fbc3e58ef883af465435a86eb0dd244d20eac24d2716091204cc1a10131053e3968abe829303bc07982530f562afa0a3c5fb127904a6394872d19f502de24b8b808133066c2f780b70132051c0948149107904a612a89bf116204a20a4c7290f5603bc28a88dd0865051e04c89591021038e3df87ab09a502f61bf83850ab102de39583ad0c65026604f80990aa6065427490bb098d026604f819b0b8625642b980bd040603bc1bd814703ea02642ae934903ae3a8476381d5029e395c0038005029217e425285c904ea171204cc0bd08120f8412a836723ce035405b864d23de301404c80e3261107d601e81f5069e06a40a7855d07c209541aa414f840609840eb8ea11d8e4a040ea88a71e1a09b47ee414792b2027c2b9837b0336170c077819509d2080c05e814f06ba07dc1a7825b0aba23840da85c9204a3f0c08a810911421d540a380d9114a3c8c19080910b89051e0a38eb50ac601b4272425b817a0d3c0fa83e104aa0a24497835501b2279c6fe414f813e053c2ae83e104aa251a0a7c09f029e17240c7c7b3098d053e4ac809f0ae606d41bd8149063625a484a80d701b2109438682bc8293256404f8573036a0dec0cd85c301de065427483d5017a052415e86cb0c9a131c15b840502ce235c47c808b0b8a22843aa818e8293027c20f80bd068a25642b9837b0336170c077819509d2102406b825b01ea0f1c15987130e2a188c32383c3098e1d5420288f9114103d64d6830f041e26aa05ec1a112b205240d08363013e13ac1c5855312b215cc1b58409032a066c20f84e90b8603bc1ea84c7080a23e445080bd02521574307834d18320d040a780f50d960ac415b816711ae022c2e28001055e246419042b79016203c47a8853031a4eba157c00112fe2b6207ac09f0ae60afc12e8713013e154c2ae80f50b4a0f5407787150c4619dc363856328b636e43918be7142d053e204825b056e0abc95587130e2a2464311814e8c1f027c2a9857301ea) (ReplayFast.packedGroup 6 0x1b7c1aa833b01de4dec28c839286770cec39c411d813e005c083853d0b36036c0d08097033a4dec25b80590cae007c15e811d021e139419d809f26f606742cd81a109ca065c28cc7cd0f660db2272c4fd0e720e4c2d884c2823b039c46d82e10bfe28ec1c881b309ca13f439c811d0725139632d91550de6458a086c71f07da027c00b810723ee1ae435387a103ee036c1e085d70342025c2cd819d26f61e3c2b593d50b2e139413d8109021a146408482eb0a7628f41c844e589ca005c1e0871f0f1e041c04f856b27aa165c1f687a123ee1ae435381f70bae06840ce8bff0e66111430889070a7648e41aa833b0f9a1ecc2b7c0f11965139600b83c10e3e1e3c083809f0ad64f541f691f70d721a9c3d080db012e06749bd856f17fe1ccc2228611120e13922b7c1f702121c941aa851980b212a428c801e89831c143858fe485d70d5428687250886130488e8419228d041e08382eb0ade447437991248adf1c2c37a917a8ab313ac3e6853f95ae2dcc1318b688a2f00644fe820c89d72dac3dd8b9488b31ffc04f436d962a32ec6218ca904e21dfa19dc7cd10ed0bae06b836d002e0f0404f85d70e3e0fb43c784b1095a0cbc2d08d1b0c8a13845354107813e035c1b680170782175c0d08097033a1c7c1f6878f0bd647dc3d0853d0d4e11642758875102603e4083832f17fe0bac18b864706764ef2275c36b0b36027c9bd84fd032e06840ce87390b62129c28883930e76108c078944b02d5129e04f937b0742129c08a8984894f027c9bd874088b30fb438f87a123ee1a9c04f85d70bd614f42cd937b09fa035c1b680c5014e005c0cb83c1034206743c784a72212116439c85b1050a0e4c2888d49101647241d08741022a38b468443a19622045465b42858e46027c2eb871f0bd614f40d0873b17fe1ccc2b5843f065e192c32383a1229e13ac1b2810f09f62c446578c0d050a2dba27dc4172b221e92275c1c70ebe24a2253c71f07da47dc35c86a7013e4dec1bf839317fe05340e184a70cce07520a6c385029912d609b813f02763a6222cc81309be07dc25783f288931e94657442786fe0e4a1c7cb930ebe2dba1acc2710af905ae27e87390b6218340b5831f962232dc1cc88f8829b0e0c5b740cf8922451a033c2531525005e38f83ed23ee005c35c86a7013e175c0ce871f07da17ac3d080d901aa13e4084923917fe1ccc27d814d0c2211144838358802f0a1c06782810d4e027c2eb81a10e3e0fb42f580d901aa019c00b88ff0ac221ec46f831f06a7191450d431f865e2364124839711060856884870b0e0e455200bc09f032e0fb438f87a10bae17ac00b86b9013e06841f6827b042a15ac2139474842b0bac30181210c22564c18f4017813e065c1f6871f0f42175c2f5868d00461ae4353937b127e2ffc38d871d002e039c10a85650a5a149c19742158e361c74073868d0046027c0d0819d07da1e3c2b5812f084e0d4c1a48249042a220c24e8fea80cf1c7c04f80d501b20fb43d086b90d4e025c9bd81af0a2e0e3c0d58066871f112422c84b680cf1a9c1f6871f0f420e3c04f81970bae17ac35c937b088209ec25b832f0ce649f4481812f00cd0e3e04f85d70e3e17ac39d8bff0ad61104275410783ee15ac0be80f9072228ec1f940cf820e022c1c781af01b2027c04b836d0bae1c7c2f583ed0f421a9c25a873b17fe110406784b705560cba28bc517088e14b419744b5813e4dec1c983ed0e3e175c2f5859b09fa1a9c34681a1033a1ce4077853f088212d423d81688a7f23fc46f81f7089238421c7c107071d14d626d850286c707dc1b188c91c21146630884b725120bca1c7c68d00460a0414386b90d4e027c0ce937b0e3e0fb43d0819701b2035428c81f7071e21d4296832f06c611145ff87248a5b30bc34d438f801e027c9bd838f11921a6c291c645096d0e3e0fb800f013e06840ce937b065e0d8c99088d91f7e092429682ef05d60e3c291452d8492027c0ce937b07da039c4a4812f069240c4291c215072603bc5374519813e175c38f85eb0a7a065c1f687a10b364dec27e868d00461a9c0d0819d0f1e204c39c85b1084e0cbc21f893f17fe1c6c38e839301ce043c097851106a6092444144278d721a9c04f937b08d2188498d84b707421c74073812f169a0aaa083c6a7013e067438f83ed020e036406a842711fe04245ff84fb887e13ae9b684598c8a0cba213c5d7029b17ac3d084f90ad5041e074809f0bae067438f878f10ea04240838a7f08f60532211c767195d053604f88750b364dec27e82870d721a3404581a1033a05a45538383157a022c0cb80d914b6204c0fb855f1b1222344028635029a29bc08981d5071226ba0b4c5b1084e05a20e8c09f012e001c002845903a2065c0d0937b0e3e0fb42118319250a2d3408587a10d721d1413d929d0ce212dc06b832e88470014003842288b3145c211c1970259074604f83ed0136073414483b502de1ae434680050002001c2eb81a10b364dec38f810f0f1e07dc22c80691b3621ec1b581970bd6157c096852302a211ec401888b03a21f343d98ca9084632ca0e8c09f26f6001400381a1032e04b443d819d021e0744275445983ee116427d86708a2f030440941d1813e0fb404d81cd05120ed4002800710d607440d0937b021e07dc2af84fb00d2366c1b581970d2e)) (q (ReplayFast.packedGroup 6 0x17e47fb45ed8d920024084901481eb03d44ba89648b93159469945c187524b0a2aec8330ab916fe31d86f705b110ce08484328b7331b43d58c6a81f303e44db45ad993e2d9c6538a9f07ba15fa2d4c21d0d21169e13a85148ae715b439484c688fb234c23243c18e9e1d2c647437ba23a1174768431b8c860c6a16cc2d9086d0b7631f843685b3220444a84c482e305c4a4142a58f6e2f6201dc03b003d0a2614482a5053e0a6482142a59ee20a6c7bd4289a06a41541528f7284ab0ba41f383c104aa0b64866840d00360a22109c72725bd07ee16e8d2523f904c62a9857306f604c20e1c95907c21b949fb842103424d5c23e8177038603640fd82130c01166e38684b68b0309d4271457f880201b414e457d8aca255a2bdc5a7034215ec58541eb871207ac125457b8f6e2c922b7c3dd07b61542249c58d09c6093c2494125879a04922afc90f086d040638c81008ab31acc2758b928aab11448be4547870e0dbc227841a8a5b13ac26a8ade8a331d8c6a6845b089b43d48908205216901be226806e8997113433044c5889a132a21cc44d087110de2268436886b113421a4467889a13120fbc46703ed01ae03581f68a27157c0fb445d88ba07da27dc54703ed115e22b81f688ab11540fb445388a607da228c45103ed113e22781f6886310c40fb445f88be07da22dc45b03ed13ae32f81f689ab196c0fb415782ae262a1cdc38d073512d62ed8834849701e412543a58b3e0e920e8c5bf03a1129e38684d487f3557c1fc448b8e3e2ffa23cc3b10ca91196368809e8153055c0544461881a2b62005c497001511164cf832e887f1eac608442b8f6e1f0c67643458f6e1f0c616411ba01e0d14788400f801e046a205c72f0e850b2688691130df644420d8c2c903622bb2200c55503ed097607783fd022609742b8846484bb0dfc12e85110ed2277212dd1f708161e72071c0e304b50ae631786e70802223a0eac2b903a9100637386ef0df6450215cc4b505710fce2f480f887db185c19743bb81f2112a1afc6450b72281c2f385670ce21c343ce851309e24f9a1aac70b084d0c6e028897685d701d4038801e820b00540824291800e003c03d42678ade2aaa0f7c73909fa0e4c21385b1268a55aa0f6c70b0de644520eac2b913b604e409e8e9283a31cc46ce41cd8e061bdc8b24103988a040c09c81431d55071632b864b065d065e0cb809e82d7068404f4103a0163edc09e8e968197032c23c81f6802f1e3c38f8017000e026c002800102d6040c03a80db013e175c0e2828d0bd60a140e686b9052206749bd81d100760cbc084866704cd07460ea92bb0075073600b809b0206071403a809f0bae1c7c1f6803b0f421c7c04f84f90bd505ae1f681078e3e1e82081c10302d6027c0d08883002e00141f68107263a05ac1b5809f013606849bd81cd051217fc1fa87b52625040e00b809b03a2036c0b5836b013e001400081a10e3e0cbc44181cd020617fc148843f132907460b5836b002e027c0d08d9b110505ae1f68017020e027c04d80050002175c0d0937b0e3e17ac8fb86a70d7205ac03b80d703de07b41cb839510f62ffc2b583bb088a074429d41ed813e0fb400b809b02d600cc14483b50bfe1c7c06b803100ee1e8439191f70d72175c2f581070b36065c00281a1033a4dec6cd81ed10ea19e4397811f042a27bc21584fd07261ce41af8b630b6209720f6c1f70e4607b49858def26260bac10a831b07262dbc5378b8b1ba62d8a175c52d119107b625b82ab05d505ae1f6871f0f42027c2eb85eb002e026c0028001000e1e3c06d816b050a07b4147c3f303ed0a1625780f909e20a3a0f6c16b002e1c7c1f691f70d721a9c04f85d70bd614f43d081070b36065c00281a1033a4dec47f85650e5e0a1410a8739094e411c27d81ed16dd0a1604f85d70e3e17ac2b288ff032e068498e867304f60d5427e8739050a44221aac7cd0f6604342458b7282d7005c04d809f0e3e0fb43d081a1072e0c5418b803a821b1f343d987c11629040e3c781f7000a001c01d832f0196040c25780f91c19041e04d82d923c20954a5d8a74802f027c2eb871f0bd6005c08380db021a01e404b80c1013e065c0d0819d26f61c7c1f6856508d6159c8fb87a1263612dc353890702d624fc5ff871d0212493c1cb80e7051204bc12a93df262505ae1f6871f013e005c08387a10e46043406d846b096e4c6c2b3846f0aca14f403c8097018201cc2cd8069032e06840ce937b04f61944693835506d64af43ec80e7021e054440088032392203444e84010e72108c078816a8803118428c840109d603c429f955315b514666a6870509831c2c890446188c213046a64461880213ac29f8411085a2b6a1aac3ed0e3e027c00b8107021a159c06d846b096e1944483846f0aca14f403c859b00d2065c0d0819d26f60d54074923906ca0fd40a98803101a08540b54355813e4dec0ce81a1002e041c06d810d00f211bc235856706760d54211814d01e211847f74355802e041c06d810d013e159c0d0819700f2159423785590cba0e148aa870b2221043600b810701b6027c9bd871f07da043468d87a10a5a1a6c1618522821b027c2eb871f021a17aa08ec4db17624c6a086c1f70b36027c0cb81a1033a4dec38f83ed23ee1e8435386b9021a158443d88df09e213e4398811d1212) (q (ReplayFast.packedGroup 6 0x1b2c0cd854f0b66060c34686990e2e02f40ab808b2ab6202c8e48843246a07941eb80ed0369060e372800902ee03dc0cd854f0b660f6c15887e50b02044c04d8023265e1e6404888e911e202f48e487e328f648d484e85c7042e163a0abc0850dca00240bb809b0e1a03dc0cd854f1066060c997869902ad060e419809102af128405e408584061b940048177106603dc05483df01361e5c0118157007a0c240ac841d078e021439d80da82b334946f9871682af03dc3798723001203dc054838505621f942c086e502ee044c1ef815905c20c9c074815682b3002410186e502ee0f6c3f285810bc60564158809b0d961e245d381b503ca094499d40a9801202a2090cebd041e423a04dc6e5001205dc3f287130e2a1a3407b8581056204842d3809b0263044c0cd854f07ba16cc09880e926ee2054479879906ee055e3bc8d9e826316cc1ee83df071a10841d9896106460904391932f0f32022c47480db2392029c1fe412180121b940bb820302422e9c0da4121801203dc0cd854f02421074372817701520f7c1c2820305621f942c081130bc61c543898295269a04c405382891b0e04ba098c1e10b660f74089868d0046027c1fe8819103a206c40688eb108e21749bb879906020ce407487230aba0b844c983268243002407b86e502ee02a41ef838504060ac43f2858102261c4c346871508424fdc0cd83b3036a4d342a781e107ba16cc81b90eb219e0a7c1fe8f8f1032291c4759505064502a615887e50b0203dc04dc43d033609742a74009813603dc054819b0a9e10f404c87e52956202c8e480090f56124a004c0a9013e03dc04c84d3001215740cd854f0fca178421e8157017a52ac40a88f3101e214c40580ef0b660f4c2ed8435024215cc1bf93af060e522c28a868d04d60e2c3898dfb042e17ba090c5db2392027c7168943024102f63d584d0815303dc203819b0a9e10f4004809f0aba0f4c3f2809909a6178427485dd098e0e7c45080bd0152171205ec5db0a9e1f9404f84e90ba602f440591c91286060c090c2fb014e24ac7e583c5042d02f6167847f0bb6027c0778d4902ce52a42d1808b0b4a000425187bd096902a6054838b02610026004809b813e25645324009813e03dc04c83e10336153c395819108ee10f46a4880b239200242b9809b0d961ca43f2809f09d238b42e180a71b0d026e6a4880b11ea1f9404f8729031a13a2004c0f7087a1f9404f809909a6178404d83e10e5602f40cd854f07aa064407784771a92203c429830507460c1c090880b1086101c210809f0132134c04b800906a201a4036821b04120a9c15480a70d96036c9b687130e2a0a043b78d4707390d4605e8d49101647243f2809f08121eac27485c306a2144a21ec09f11a910d63f2809f0bc9048604f855280131b9404f856905f6002408486c90a0e10f480881212012131406088911d3a491c0228434813703dc0c8819b0a9e11dc1f0872b017a101c210809f01321f9427184c70ada14541ee94ab01de0e7c40788150b1a214c47983070f3206cc34680970e260a3438b809b01b228f426b82fb0d9219a44bd860689af027c26b896d03f2160c4bc478b821204823bfc47f0bb6107a3b4d01d04223f6a3b3c73d02011d8e6f79569096d158e9b7883a86a3158c26b83508ebf1c54484832e8e9f32bc3d98cb28e9b0dbc0ed82a48bcb17942744745866e372a39dc8e726821c5a38ec45d089e3b9a33dc6790cd619ea181d49d06061c5a2f9c5d127290ff61fe85f28aa71eac2a946f38336153a2afc1150d2d0146028855e8bf3447422d91208bdb159496d425f84be36ec60445698bf215a45c385ec856b243415a46738ce645e2377d18322f2113c8b646e9846e4cb2373c027043601ba368d18b22da11448bc46cf8dd64472360c26f05491ae637a92508d6b01444b54457a2ea3ba422b91668d6712a4543895a8d4f1a9c67d42a5854a2eea354c6730d371c0c37491248cd719ac31186250d351a9e3e18cae8d37038c6e5869381c606840a54673a2da114c7774667961a044c63246618f6e33ca32fd1471dba117c8a5465d97862dbc6578aa7029a0f642bf465b8f6e297a252c7b7166d0e7e08a85d10a960fbc077837f094a05d41cf88030eca547a32ac06d02a104961c181248ca3227c328841088531f3421446518e46119229bc53722f918d60a38f808c67154434c8a9e829f053c5484195832a1682317c45d2305173630185f70b32096a2ddc61d22f116b6ab38ee88a6f45c42298ef28a63110c0848a371fed0f061e0892885f313f4067d14d019e3d1a171c08f05c62f0c34982f909f90f361e783cd0aa111d623a855089db1094221442b8e3e17340d08531011e16ec2da85e90856144c3d5826719662aac9bb880f2292227c3bd84ec8a63144c21585cd0bd2452420c911e8857144c38f85bb0b9a16dc0d085e9071214c42c2805926ce03642da836b029614dc1f287630c9219dc31181db085616b22c2c3e500da144c77545378b1216149cc85368c4310ac4384617811e18563d58cb28c1f4cbc3e186018f562aaa2c3d423206219dc1d4823b243d146606593670a310dee1bd911e8a6316142c385308b9b25642e645bb8b76066c2e6c71f14c90d468fa83511ad114c693585308b87173412788a08a9f027c2a787ab0b8517be36480090212) (ReplayFast.packedGroup 6 0x112c00a81cf0efe0f120b8c4f302e10dee095841d0c92060c279801511925524a418102864f04ac21e832701b6005416143278256035c20e8015136d02b614c807f00921b9405690b104d228946a891790e1a45ea056c29911ce0904019826125220b6c83380ad10910a6e8bb90f11f420a64489412b878e032c02c87150dba4c8410481e1040e0c1406b86e50a260a6c88f91811f46355487992592402452421586c902550a6e1e380cb00b2144c38a86dd01ae03641c1914924b214647a9911f08ee460200ac015033a0dc432486770a26188c313840701b2161200ac4f3002a0e0c13981e10b120dc42899149048608e41bd84ff21e64e641a2829b053212c47d14015802a13cc324819d0a260dc404781830dca04ac8c391490a2a28dc07f838906e2067404781830eb6153c08783268a2b080c88f95772292129ca018243047246141308eeb27da43ca095c5130ef6461a00ac27303060dc427986490c4a35ec0ce81e1064e213c08780630a264a3c39f86c908562dfc942812b002a145404788690a9e0dac5218621280602940ed454f9b3e1eac1334515864e043c0c183710a2a0e0c51c81848a2b0dc427fc7b709f71f0c67f44f3840e04c2271cbbd0f762f8225fcbc905320844417884d167112be32280bc858b100427d8c1d058a30821f9c79307e512ae08b811314ad05d63a587b307421ce40ba839287871e5c04743bb9a0e2ccc216808e85730b8429e8183033a112c99088c9054e070c15c84fd0e7216c40a5887b031a0e4c21380690811017e1038131033a2264170818d065e06d4103805f095625cc22584f503861e72008c0170e3e1e3c197801101b60fb402f85cd12e60eea008c71f065e15ac292851b095e06d40c1819d002e035400883c3097b0fac4554011865e1c7c38b86ab0ebe0d5c38a868d002212a401184bd0f410f0e38f832f0ad614943c788ab075e2a1c25f93370786138c274c7cd0885138e42c8fe10e0a3f921e1c725078512fe15c87251ff63ffc22f8e948783220c1cb865e831b005c0c180db2aae06d4427871f04ba0cbc46c844b264212e432989df0386121c0c688ab057202941e0872f019912be0da8183002e1e3c25780db006a029400a8161010612fa257c32f0f1e017c4b9838b0e3e1e3c25744db8e3e063a26bc6a922f619cc35486ce89a7136c2b544d1a1e245ec0218ee8895f15ac27984ae893f127c8b88451231d131e88e912108a2446a25ad06509471144835449fa35215548cd43bb80be0eea14dc40121e60a6c8c244938b8228321d1c0d901ae022417540fb8b4229341d1848701f511de87986391f123e8a22bcf51234244ac7d5890521f91156aab8d6a87fb016406b81c308960ff400b86c30c1233621fec6bf2612313a1e3c3fd078d0f5e1eb911e887b073c24f859103c110d642786188843035c1be441d88ae1c74775845708a645a2203c28d0e990ff6203845b07f9101e8bb844f22d50ffe0c3906687fb0f1c22a916687c30f8405e859711090fce3cf8b1287c309cc05e867b1b410f7e31491fe87b745248a3844f22890f5e88e844f22350f1e8ba916908a24602004c74500110f163458008877347ec00443b78bda00220fdc1fb00110ece2be8008874731cc004439b8b9200221c6c3ff00110e2e1f9800886bf0d7c004438189fe00221becccf00110dd61c0800886e3255c0044351a4b6002219cc86d00110c9e1ba800886330dc40044309967a0022182ca0500110c06351800885f7259c00442ed91da002201fc03f00110b8643a8008859f23fc00442c58632002215dce0500110ac62ca800885535604004404d809a0022153cd3700110a8e4518008850f34cc004428195fe002213ad37b001109ce2ea800884bb158400442518ace0022116c565001108262eb8008840f16d400441e58bb200220c9c193001106660cc800883c317ac00441d38bd200220e7c5b70011070e2cc80170de106d62f380088367036406541a1801202742db88c110ce49c20cfc649017906760d08008833700242db881701a623b20c6d1911dea117c8bf4183833a00220bbcff502af033c2864131a5b60022090d06b2322143c8b540f79ffe41ac09c918081db1a7415d40e3a4260022068c19f001102f633c866b0ce1002600480e2815302f484b80a91c9502f648e822512bd02a6103821f1d81027e02b923a81370eac0db8df506c1025e856902f069a0482042c8d112825322004c0f70de61b94004817701361b740da808505621f942c080f70152044c1ef83dd01da025c1b5838d0b4e078404f82ed0e6a49a43a4837d10b6217c430880d106e207c40486bd26ee022c0748327036602f41fe80691a8502f60a887810459027e36c839d0c0e1c5c33481cf00da265a04bc0090dca05dc07b80a907ba03b4042809701361b6436a82b10fca160408983df038610841ce83b30e6a26340e98e5b07360c8c00f82870b4e03a4068838500da4b52042c6e5001205dc07b80a907be1f942c082b10136027c41983db010a169c1c6819b0842153c1d983b7077203b4139860702ae02f4a01869902621c5a0abc2a30c0e1d7493440ed85621f942c0811304ea2ecc2c740858dca00240bb883301ee02a41ef82b10136080c1c2808527ee06d49bc81e1058a433a042c0850dca00240bb883301ee0ac43f285810136))))) (q (q (q (ReplayFast.packedGroup 6 0x1c020807908de05dc0c8828103d30e5c44182c90dfa1c0c8aa41918d9206440f486fb0dfa44ca0f4d13f0e0646a20c8c403070a06742018397146e0b5c1644177808211bc03c80d9033a12841cb88830e2e0be2020c007045a094429e8177033a213c0c1819107261c9439c8449084e16bc1ea85111a920a7402083a1101e2034429887303ba52f439683070436009a0c8c70104a2060c084819d0dfe13a47f04027804e232c41286e682ef07a40bb8251033a060ca788717072e220c23491470e2e53c40848feb228a110c0228191019e52d424e821b2149064601286e508ce225c3f7806f05a214340c8847483d30674a78839711063b720bbc251012e3f7ca788ed1028244240a1c19d072d001e1288007012f060c0844007828608b40ce884f000e025c0bb4007833a001c0a54177800e050c128818329e2158c1cb88830c0a10ca04bc72f0d1253c41cb400782ee005c140871f0f1e050c722822d04a214f40c184db23ee0d04a7883ad0e46025c1c8800703d23f9c22187cd0e4907a60c1824d03d1001e11f828327a20cbc06d800705090936221872505aa11d20f4c183201e3f34385839308921ce41968be5196e09a41638f13184203543f6409782ee53c41a0825109b6213c00b8143045a1a2439793d1049a11a404b8ff5201e0d547f34177802e0a0438f814304a20e5c441818309b654f47fa86050939050e128807901b206740c184a1072e220c0848176812f3bbc8b68045004a0f6c7228141026a050c11682dd00de080c0ce884f07c241d48308daf20a616fc1ca83970dce083c84082e9012e41041868b5325f2167423080db04fa07a21f0ce450e5e0f848898605041e272c87443e1a44e448c10790f685bb050c09a81410fd622541ed83fd05ba41d41f0905287fb455c88983e18e16131216ec3db109e1f9c923804525820b748ca4143828604d40a08045004a0f6c8ad90792272213c91391070c86083c03787e71186491c954843906564b3a1edc3db0ce503ae0d280eb012202343ee882903810f6e72383e109520f6c8c586490e2602f21f0ceef22f218bc1ed918b250e41b41048e4507c227141fe81350d6640021feceef22f2074c31743e19c8a074c29043db9dde117c8bc43d79ffe11447fc437ba32245fc1b7c45122e50d4e03f8170867345fc193cef508a645ca185c7cd0f6e0e4c39c8b35073e3422162c12f162e0e4214fc3970d760e520efc249172632dc8728c2083b7213c0ce81bd8616023a0a2c19d025703dc65d80fb8f56023a07bc7c3123503864ce8f8080fb29d41554015802a01f407d80f6802b04ac00a819f01c201f40a2841c81c304ac00a80e1089e04ac03e80d703b63e7a095c07d019604ac0de845b01ae3e920dec0cb00fa051606b8fa08257032c03e80fb81ae3e8a03ec0fb00fa03dc0958145223e0a6406c870b1ea606f48598913230106f6095807d028a447c38580f7078e016407d9367229210646aa9180828b005405e80a706a504ae053814506a604ac0a2c0fb00fa44ac07b81df014e468410880d908ad03de00a80f6827f270c153407d802a01f407bc0cb01c3067c20e407d81ee01f407080151ff605140fa914681c301f407b83c70bf23fec02c8145228e4d9c85880fb22ee2f2406c882d13f63d4203ec0f7037a17e409f8031078e0164070801f00fa01ec10180fb22ee18e433e413f81ee06f41e380590bf203ec8339177027e2f248a3882d01b24d9c90a8f51265242c20dec1db053e419c018884f030648e41708d1681ef005407d844f01ee00c40de81db053e419402a958901c2080c00f807d023212bc8b7429f802a04fc0fa83da83b700540cf41bd81ee00c422d840101f601241e385f91c86390402c829900f6080c427818301b23d5403f8119231a4c842548339016248e42bd87fd20d620c463740f788b603ec0ef81bd078e17e47ff80f700b20514973914b2322036428c86411f123d520dec44f002a03ec0ef80a702561924322864707ae0af48b782990dee0b12095c015017903ee00a81bd01f643c422d844f21ea067c87740fb802a076c14f845b002a03ec095864b017904ae1e38fff01ee195c0a286e9229503ee02b8031137204ac8a583c71c86390409f88d9041241ac0c180fa853f0a7c02b8401064e0f1c46c820903060dbc7fd80311372451c09f85f1078e00c471d906701f714ac91c8743040e03ea1b7c3c7028a04e48a3829320cd0c9e1198057002a192c11d89c1025619d45348291263a026401780310c4a120c1c3850106822ef45ee87c717bd0a7e00a81db83b6032a0dec1bd22e9076e0e280bc837b06f400a90f311b2076c1f080ca83b7195c46c911f002a08cc859832723021c241b780d901c63d4c27e891303b60a7c1fe927323090dbe88f91810e1208cc859829512261d42193c2330306005411d82e1025619d4534829102f600bc68d84a103b60dbc3f98ffc837b00541e3841d07ae45d487992290c9608ec09590b30cea29a40ce802f1a36128437781db0a8e3d4c5dd882b037905c602582990a0a02c408b87fb11021ad2095c0570975005600a80d9064e101a00ac28702e204ac0c1841d0c9213cc00a88c92a92520c7fe8eeb026a41a20b8c287080e0c9c06c817106f5101e210841c82e3117406c8d29083a101c031817115323a9a203c12b0c92) (ReplayFast.packedGroup 6 0x1fc02780df030e000c3eb8891052a1fe443f84c9263a02bc21d8491022a1ad487b90f90c463e0204ac4510e2a0be41eb906b098e3d547d2832b01be0c0c00190f5052a027a023c25d015a015c019811f00620084128814d02ee036406b843500c202541eb81a5098e45ac8328f9f1e9e011c06f932900fe244204ac25d015a015c019811f034a00c40108251029a05dc06c80d7086a01a4030819d0a7a196408e80eb223641940fb8f9f1e9e3fe4023888700fe037c09b88eb0fa61f5c8a287f110461fe41cb809501260bfc17b8491091e05940dc80b10f320b2c04740eb84c2106c31180ea841b033c152411d90f60e5c441914480af09440a680ad04ba05dc06b8061033a015c43d839711060a14507830680af02b4128807b00ae053412e817701b2035c21a8061033a0474106829f060f148c33b430380fe141214fc29f22d6131c87a906b1eaa0d4c7d2429f88a2131c877821107c908363578dac823b02b4128807b00ae053412e817700c20674075829f041a047431182f9872a0fd4142429f8bf61cf4181411d84a2053407580ad00f6015c12e817700c2083431184c704ba02b4128814d00c201ec02b820d2756047c0758623001a036406b84350306213c0ce853d059a0be408e8269053d0be65c287c316cd0b3610e844c853f094412e8f1d08c62114126c1150255047603482070aa216c4a33811d028e140c1b280e906d64d1a106c17701b2035c21a8183033a1c5c85f811f04de02347ab8f590f2e118c106808e811b09a412682a50aa2023487b906d22da05c47d3426f9e72448c126c4910d8107068e88023054a09ac1378d4a81d703ac3b0853281d71c544c48712815b01840a68183033a06d412e8251060e02b407581cd03823e0433b83270c960f9403687650a6e0b3486f82b7062a081475b41c184a2018407581cd033a09740da8183029a0c1c05686230c4a0f6c29b87970382023a106cb4b05960b445d241c187ca118c165834481d709440ce806104ba06d40c1814d060e02b446c89b70c924a1c46480db0cee555c3118627116a18d414f80a907c902b643d8a0f072e220c33b8649049901860ce806110f60cb2030c19d029a02b4128825d036a060c183806111b2192433b862700320f92030c19d109e0534056825104ba06d40c1830703820cb417c800d00c20e540758349244e016c06d83e5014a01b400c8d2f149503ae0ce80ea80c30534056825104ba06d40ce8183060e0be4075806104190be6128819d109e097410382f901d604b493a8535251e192c106c20d07c90be60ce884f0382097410380eb244e04b493a85350a2e0f920e0c25d04a2001439788c9065a21ec075c25d04a218d41f2812b067201b4755850f1ded02b6128825d029a05dc06c80d7086a0a4417c8183033a02b403d800125ba0084019811f034a45dc1aa871312960e1c2dd835f054a154408d80ef0c6a070441183b501d60f0c7d4804f1ef10f0e04683fe876b3d6c78e8f670a1e04aa1b7c2510c463e0433b8bab2572366c1da829e815b053412e825100ae0d5406c80d70e2e1c4c32286770c4e047c88e8f511f4243c4015820501590d5617c825104ba035c0a681770b3645da0bbc05902ed0be60ce82f9065b0e5c441914685f30be443d819d07c90c1e38b868d00460d5c38a8207065e0fb41e084a92642193c06d800d000a0294357839d10f249a217cc25109d50536427819d04ba094429e82f9029a0c1c26a825105f219e48bb43078cf20e845b7806d09d63bfc21a9072829b06743e6814d0cf2060c427830722aa0e5c191c87b02950c1e0a685590a5a0454aa984e5103621ec402865513c50be634982510cf2067443d805f072e220c06b828500b20ae216ec7170e2a1a34011821685af0c8c19283e711cd0b264de82330c96161a15bcec508a643ba0e3c75d038e0dbc8c84285a29611448a242838e3e281a13dc3db077218dc1e1853682ef0b0c99087148253001c0c1810903ea0f14094850d1ff2114c74a4129800e0f6c246856b050a09cc0fa81cd02ee14f40ce81d302521b2413d8625002e47dc12d80bd07920ebc38d8755247e1c4c193853b095a043c06d8283056e154413590af08a63ada15bc7710a22564461c87b718a504a60e68537068225ec0948a370e26106436a824d10ae0e5a142c00703ea0a140ce8390850b067451d824d9dba114c8a241f5800e192405e8713096215ac29280db1632074c0c1819d250e07d412686dd050a37bc6e3866b17a2238c5434285a50e15ac292864906ca28ec142928f129e09140d48a86850b0d0429884251fd5093600384470ad507d632480bd072e0e443358239019a47dc364897b1cb907367688453223505de003817707b61bfc003817707b6075c00381770dca12bc05e864909ad05de372800702ee07340c881f50cf602f48ab919504f61dac8d741cd82ee09340bb86e5000e07d433d84af017a465413d91230dee07343b591be84fb1c2c89d424d8e160ada0c8d12f0e0e46920bbc6ff000e05dc364819103af1c040eb41e980b22a1c99041d78df244b20c8c6e503ea19ec25781d70d360644375910d0ed644ca0c8d1590ed646c20bbc6e5000e1c7c1408177032202f4335860304b506460c886fb0dfa44720c8c1910e0644820c8c701225905de372867903d101062b5800784a2)) (q (ReplayFast.packedGroup 6 0x1ac41d7871306be1c5a070ce8b1f42114c7cf40b589ba13642b5409b89be134a044ce071a5e0f9410d820f044a42c46f68e232632489c33640858ad60052007c081094e13cc12880030cd602140078e5d01c249a2007c4f300060214121809b04a2213c040800f023a051408a828503b5003e0ce8085072213cc0018239047e090c04d866b04a2060c1038081094e12c446480db1cba003caab84d905e222d428189b506d1021604d864509e6000c3358497036a09441038081094e1b2c04480b511b2232472e84a9000a13642d080851c3502d6044809b09e6000c04084a70d9602d40ce80750faa08ec06c808501cf0a341064085833a060c4278a3b010a0d940a281330e92076c15282fe8113026c2798b17011213cc04d800304a2060c04084a7016a236425888c9270e340a044c645000619ac24b81b500e2090406c80d705d600040738915064a022439a868710ad039e128848712b502d6128819d07b60a3c0b281cd0f2e13e429b409b89e6000c1288183109e020425392870e5e026c05a840b035a345c93a84f90da6340a05ac081094e13cc1288003250e213c097809b033a191405a8b7501ce0f6c0b7828f02ca188434c87ab178d039e174929b048e0b5a05ac081094e13cc1288003250e19ac0da884f025e026c10380b500e24a6c11d80d900a604b414682ef0a6a04041b08723081a06740c1884f0c4205140678133011e039c17f82a90c0104ce1bc8334816b06740c1884f07b605bc1478165028a039c0e580b48137213c09781830712090c11f823908160f6c0a2809b01ce02ac22a836281cf060c0ce81330c42023c0ed86010d320e7c5d4409b833a060c42782610396026c055808f016b1eac17f40ab866a03bc0c2409b9ff63f1474a8fd5016a3fe2040c6450e3e005c96b8281060e065c10c834123ee4e741d583a9075a0ebc18e815703aa02ac0d5835f0d0e0054182837525b219bc0408883013604bc0738105041907560ab801725ae1c7c18386450432010409840e783aa039c17a4157863a005c96b871f060e47dc1d783a907564e741a0864504320a0c140878f076e0dc4170867709b6096c38c815703d207d20abc327047603641b08a3b02ae3faa193c1291ff605bc221431d802e4b5c38f830723ee0ebc1d483ab273a191410c828305020e5c1c8866f048608fc11c83db002a0d7c12d818f0ad604a43aa90b106d24a1c0468ffb04d611d2183c01725ae191405e84590772001a17fc36d15550be62148b10841b233c1064105806a0414052412d8e5e04b46c7848085eb036406b854485ab067438b83b9029509fe11680070e5e09fcaa342cd93e23cd211ac88308d611bc128822d0dca001ca57818301ae047c0848235093a3f747f68fef1fe6177c7b64235846a233446342ab9756500c3ac42a9811e16cc1ee879911d223c48e487e3295630ec2fe8af6854b10142a485fc853f412c82885f51ee50a5e1678cb2852b47dc1a08c13036d0a163e184a484fb06fc90b84ca84db124474442479826161a113c0950ef6127a111c32f051e088c3bd86370a6d088e197828f0ef61dc4335853723fe0ce210cc47d0771077e17a8ed3044644b20ebc1351ff504fe1e280e30612035409f41cd851e047409d81371d29064696e831d048d061e33f8c8302262ca20b8d2d7068105be1478419011903b6076906482cb023420c808e829b053438286ff04f905360eb8190823b419c753845320c903b6251906681d7037c4208137096902b612882a8808f0824259402f815a213c017403381d63532017c11d252200cc00186190a4e147c263819d03a6035c017804701da03ac6ac8285044e086485a40ed84e60f9400b83eb071a22aa017c61905224c9494895890066067406b818301be03b424e82731c6a00bc25b93e7029a1f7c12a86e109161b1434886d0829b12dc0a6929d0dc649cc0e1825b0da205bc348414d871a0f9208ec1cf252200bc40b40ed9a9a356411a40eb859a113422890ae81bf0f5c7fd40b1800615aa057cd2b08be390a056c003065e149c2b540a39d4e41ac22f9066813f0f541cf409d85d223649d8933e812b0a148a340638e720b542a84061872a0fd417c91468007000c14b8003040e373c030825101aa09740da8003012a0b7415c8063033a226406c83c110f62364051809d109e1a349d5849b004613d427b822b14f203b44f183f300da00647598ea70e1604540ef40958cf2118c90582ab078902360e6911c80c3000c06a81b50e8d015e5a387b71675011e1cb888305090086248826d0549000e12e8251033a053403080ad086a035c06c817700ae001401080330062047c0d28047012a027c0ce8251029a02b406c8061008e000c12e843502ee3c7402b80311e1e04dc7a3839710f6035c7838f39004200cc08f81a5012a1b94799836f040a0a645128f56800709440ce814d00c202b412e843501ae03640bb8057004200c4019811f034a011c04a8005000641247bb809f2072190c1028f88800709440ce814d00c202b412e843501ae03640bb8057004200c4019811f034a011c04a8005013e0674128814d015a018406c825d02ee015c0028021006200cc08f8047086a035c0d2809500063dbc09b8f97072e21ec7c9818306de0a34046400384a20694372825d00fe000c7ef81711faa027e231931c8007) (q (ReplayFast.packedGroup 6 0x1ccc43d8cb3026e05740f28d950266231404389370fee07cc0e44137885204342f94133881e0b942844051997604dc02881150265014665d8b73061e013c337907f20fa1c6496c86cd0c62014481f41379976043c187804f059e32cc9ca85d10267213c58a41018f0e1042049c4af05f501ae340814e80c70be4214874080a70cbc0cd83c7065e03640ce8183109e035c26380b10406014c20c8095046e08f408f806301da040403587390956013c7cf8f4f00fe09a401580930fe21fd4461882903c64ca487d406b898e0cbc1e380d90162014c20c8095047a047c080806301da0674427853d00d201ac3ae83890266013c0fa8f4f022a09a407b8017034904ce27e813307250406383870b22ed01ae03180ed078e15ac19780b1098e014c20c8095046e105c03880d90002213c06b837b00d61f343b68187009e45aa035c19d036a060c1038389019a040408a80f70f1e005c083810b09ea13e4341806b115504060fa830a80c70f1c2638053083202540ce8183109e02c429e832f00d2043c68b812f02a2037c1c488010156472400b806301de04040e58429072504060a888012392554c34b8c5680c7018c17e947b0395014e1e3819d0306213c080849f00a605543b2877b01da0dec960809482030f1c2b5819d0306213c058853d065e01a427c80df026e03b40978101041a2954542837f0d2e2aaa09bc3c7016204dc0aa809501de05d41c481a082eb2bdc08a8c3a82030f1c2b5884f033a014c24f84f901be03bc058812f03f608340ba804f0e2e1c541ab86290202310c3a5917282eb2bdc2e881830a7a05d4621420d878e13c427c832f00e20364000819d036a081c43d868f07121cf423c85a1288e1b4438b82e283f7067461d887b0255014e1e3856b040e0cbc39181fb01da345c29a805283f70f1c058853d065e01a40fd8ca10cce16c43bd809508120e2461d41fb878e14f41978069022a0f2c58485b10ef60254204838915ed05563dc8a54817f28ec1c8809480d7081c98d84b71c02140a027c04b085e0cbc027820d085e012c042801500d605547fd84f9017e14dc87881fb21624c543bd914683f7021400a808d0006080c372821707b61c4c51281fb053203540704217811a1b94386917b096e4fb406a82691ea10556106806b009610bc0428015036a060c427804f1c72011404680030cd6199424b8203028204d4147811d047e08e409790b121e20cac1c492a9105a48540aa88cb22fa0f6c27a89370e1a1cc48bd80ab0d710836027804b1dd105be096813e817f021400a84f90a6e0884001404f885e012c04280150006085c007884f096e02fc10f84f924ea14dc08e804f085e114c778808d0406088415b86b9041a05bc98a8eb6844308e43bd828e843f021400a8003042e003c21781b508a6012c8e08857040e011c2cb85030e6a1cc474a8463109e3bc46098ef5033a060c05587a705fd085e00a81b5085e4bd4229804b1a52021400a81b5042d0836229842f011a1b947788d51096e09a406a8e8883fb40f409a8fd6838f0c6c95441a5934e2efa025c42f010a066c106800f098e1b5400a800304061b940ce80d701b2012c11e8233012a10640fe8431034a071c8788d551f41071e7d68f631f1243fa0d2c42f08a2071c7aa8fa521ea0cac181404b810a0054001842f0336083400780d706a2121c17580dd01b2213c0ce84c70db2118c10186e5023e069410f832b044211447aa8fa5005609a4025830300fe43d43e982371092351404a4221885e02140cd820d001e047c00a800301ae036426386d90dca088411b829b1ea10886042800f085e0254110877106f5088696c8226843f0b14a1d420d885e4c120fec4c7010a10641bf87710ef630ec1bd8767093d07ee38684a1001d072e0e581f58f6e104c092838316560f3c0de81f504a215ec84e89e5101e194457d41f584ea2bac0de8085025a2c84499846315e9072e0c1865a837b067422c8125850a06f2054c65b14a90196562812514bd00360fa80a900ca072c32582030e1a142c36e922f1bde39540fe837d0006060c002800d290637046b580a502520ba42de41f58152072c32582030ec61c4c31181f52592031415141f58ec6031425b41df88921ce451c959101e20c7a0eac1df216101068e182bb0d6201020e6c3dd198506ce058801483430f2c33340e58ade0f4404740e3889a082c86840d38172036a04cc0991a321a341e24099878a026417d82031f0a0bb40e7881701a60cba04cc2870406000c29e806508fe073c427819d0306026407180d901aa03d40fd82a727aa0c6405480190c9e0394270836b03aa3acc1e2870b056a1f3c190873908920e8407887c3077502661018003088223040714065840607340e7820900ca195c0ea881703660f143468d1908fe0264118852111b237bc18081a10f9e1a4a04cc3c50d6e1ab410181cd1bde4b4c04c814a83b7095c4d99097045226920eac2872596188c1e241cb83963aec84b821f04423b5a0e5c1cb1d6a425c11490aa839b0bb428582fa8397072c771821d1d9d072e10d94b0813f0b840c1809f07ee072a04fca9f013e32820e5c7b7156e0fbc67141ad88e610720cbd4850e161c1c77f4165833a18820abc66b01bd026e00a80610a760cbc2cb809b0745053e3148100828b053c39482ac826716c4204412d9cf6) (ReplayFast.packedGroup 6 0x1e40ce8397072a0ba40c1884f00fe01cc06c800108d60944116846f00ee14f403480c30e2a04ac1f2802b04aa4964226801b06960d24090402b80f206741f2812b09120e5406b807727560aac08f820502420d348bb802b1e690326014846b0192066c0b240c38062077c06183a08193012403c8029033a0e5c0c1884f00fe0944116846f0a7a00c403480c901bb077c211873902460e82064c4650e6618a445f404d8c9a01ac10c804d072d030e209841702c60a74353407f805211bc8bb802908de1302024c02908de00c48a5402980620054210846d0052452c00a807900e601dc06c80d705621084064802908da44847aa917700571c2c2628fa521ea224403f804905324b8a014c015084211b403982b101ae0364427807700f203ac38281110192045c01580e321a23e4c88f8fdf034e012403f80290272412423884c50186224c06e87d681c7125479f80fd0ee63d12015c01500f201cc03b80d901ae0ac421081110192045c0c1810101d611b400a90970c361c140c182cf098a042444982f7062e48540158f3f0efa3d0a015c02b01c606fa064c3750526032208bc0d9022e1e047a9411781ae045c3c08fa2822f045c3c090f2822f01fc10884bf0eda1e043bb8119230646248c3806b230904460188781229103261048def03c20b3c15180c90b160cf40ff4101a6560c4c056810881fb14bc95f40eb8f0245d2068c7050be9032e0c288688177190c31f9102812302440f3405580aa149c0428177016f035c15c4091822e10e2043c0370651018e0318015025a21ec13a81b5040e1cc427894c510ae020434f88ba80c7094403c866f01950146277947a809f02440b4403180620674043403180a202dc027838306ee00c43d98c6880a3013c05b814b0ef61dc41b58051070600c42138cb70b9e21ec2328caf0e6602ec1318062817732dc0c9813301d62a9a028c0b70f66014205bc04f0ef61dc41c2837706fe02dc06886d703321ecc05d80fd12b22a4a07ec7b301fa2d445ad8ae110f6174408a8101171d03f63df87b329f2256463040bb92b2315a05bc0b7191e0e4c64189af0f56173c646819910f619fc0808c7c816f1ecc3df8c8518662d9464882e7033221ec6038b050d2a31fa04ec8af0821013e3c1877b013a02ec0278281009a01ac6098714809f1c7c1b580fd07060dfc02780b702620944088871926be1c52088c99108ca0424221901a809f1c7c098804f0eba09d438f856b016221ec61b8ba9022226441a08107150a1a7cac28091233e3d8442b81051b7d044696c8c130ca6014a07ec6b1126a1c649af8c130e1d02763c187710176067404e83f514760864332919081d7043c08040bb833a0e0c07d8030813b0e0c1c2919106d602dc04e82830e3e00542b580b10cca0a2c34f82952a920ce205bc66f0cc60864441409d8e3e02742ba81e1002a0794337853f16d50276161828310f6220c3378665009e00541458e6106be07c2043c0310f561ecc1bb83830ee21e0c1b58273010e0fd451d8c6b18d20ecc10c84650c06199418291910a4a14a4a0e832f01d601c40c8408784e600c43d9837f0ee21e0c043839302961e3c38f83b907d61a3404e8757074a008c28e81e0813b1c7c1db83b92322067c05e81c303360ce2043c0310f560dfc1c187850ee21e0c1b582e1010e220c61c8c4104ea027407e80b70d624b5c0c1844302120d9a05bc71f273a47dc54283c9036e42740878127101602ec57b409d87660dc438f82e10eaa1d5c2928337273a096c0c7844302ad021e01887ab070602743ab8086813b141c1bb83850f0a1dc43c1809d07ca086407e864b0c9245cc0e390f8813b00c43d583830f0a1dc43c180fd0cca021e10c808e80630dfc1bb8383070a1e143bd87710f060dac6368c4316e60144043809d00620b8405b8137045a04448da413785c209cc21581e10a4a127c088c3df0e2d02de17082730cde35ec21581e10a4a14a4111824104762682018c36b0f061dc41c1837718da0dfc621838516e601443c28087013a0b84139877b016e03f4337842b03c2044419c82c90482161c1b28031030648e2088c36b250e0d9411d8ef5027641ba07ed1b71cfa39fc0e9822d06f62a1c38a40b78cca2b4c8de409d843219943ab9190810f052c2328733077218a43cd871f04e607841db80870a4a1d5c48383a52619021e662808703e62ddc05e86ec810f0d94293837b067212bc982405187060ddc636837f18860ba41c28b7306d632ec028808711a230444568821109e093c58a408780a222b441088a911d62274406838306ee31b41bf8c4305d20e145b987850ef61dc43c1836b010e180c304848b0296331c05b873524d2184c69f835b06ba2aac0728bc7049616cc3cc816d013a013c89440b7870632ec1c28b7306fe310c1bb8c6d06d632cc04282d30cde092c03c81eb028208047824087909e2c5465d808702960ee4232879b10f618a465984111556056c267810f05d248c41279375014e30441f8820912061b7c05b920b0b31021e4278b1519760ba40438cb3099e104455583e901fa0864918824f014e1b6c60840fd9966331c35080fc810f32ec43d8cc703062aac127887d02fe16cc60883f1014e04441594051870632ec1bb8c6d06fe310c1c28b730f0a1dec3b8878306d601440a58cc50f1e1c7c1dc84650f36)))) (q (q (ReplayFast.packedGroup 6 0xcc3898645033a00ac00183e50c6e19dc04c86271a36012c36e8053068a0b2c137909680a70394018808f0c2a15fc31980772325012e0158041001200cc3898645005206741f2809902ca036433b8d1b0c4e000c0c1829102f60e1c08d855101e213fc5de403380820024386802f01ae361c01481d301ae036402080090e1a00bc34680230c461964015853d006201a41208665092e12dc21792870a420a9c243944705d617fc9de80e902a6201c44481f6805f0024020802b005200c405882c30096035c1018243047645447cc90e12216036431e8f891e910026020871700560024314803300a60b846f1802b00520024019805305c206d40e980d70306213c018809500821c5c38a806b0d1a008c0ce80550f360b041c6802f0f1602fa017c02f0a3e4c9417583490686065202ac02b00520024019805303a6035c02087170d1a008c117803100d200a429e8009006600ac02981b500821c5c38a806b05c218a439f80b50a76043c0a88803113a20048e486c9012a00bc1c4868d00460c440ff936301be1f6406b80d903061c8c0ce85390926030c1fc86970302099c2b8857909ce13ea019c0410e2e1c54314868d004600ac014864f092e074c0f4400980821c5c34680230e2a00ac01480090066074c72781e8806700ac24f4009805600a400480550066213c960876506f500ce014802b00aa00c404a4009833a00ac01880090366015c030809512f6035c1cb846507ca010438b802b098e00c404a81b30e2a156c98d81f90c0e18ac0194057805606cc0c180290006010438b868d00461c540ce853d006201a402c84b100e601ec25481d327aa015c1df83b107c500260208715033a00ac018807100ea119408380bf00a602544bd823700121934066407580e200ac02080b7005215ac13981830336059438b80d701b200c404a823d046e03b403a8715033a14f4034805701860e2408980c90a76026ca85822a81931b2c3a491e52806124c388827101d2054c400880311ea20341b98c0126ee183466340b780560b8402940b3849a030a038c0410e2e1a340118715005600a403880738f1e1c7c0f4407180524c2c020802b0e2a01c40c193210a360b843278717033a14f4018806900ae385c1ce80e500f20a740394079830a01de07f808e80e7067427f861680af28dc0a283351abe13fa020c19d029600ac01488990082080c33c802f036609cc38f801701b2035c02b80592616000404c81e911560eac1d483ad07d60afc1cb82a12b1a48ba02bc041040600ac00b88990cf200c40308095098e0e5c1dc846507d634849a0862900660264342859c808300ac02084af033e4c12020c04100e201cc0ce8057005214f40188069030601dc00b8079084501de29e87d10d4e01dc14e407980f20f3414e873680f32a9c7148bc280ef0f3c0e64057833a00ac020807700ad01ce015802905c201ca03bc07100ea00c485384af03da443437a915880af00a40a5801700e200ac018821500ae0214039c0b700a5015e014884f085214f4018806905c2060c02b83890f661f345558c6d178e099465940578f661f346218aab178e32cc1e9829c808301040ce80498f661f345b940418052000c0c1853d00d22e2c0ce8a6f0062278c5b78017079a0a72015c0d900520944116807900560674024804101320f92024c19d005211bc01587150dca01240b280c90db20862015c19d0052060c427802b04a208b429e803100d203743828707223901360fa80a88093213c0ce8073019e060c01580570e0e0124000802904a208b423780790a7a00c403480dd0e2a01dc06880e3016604ac5b58aa30f1e11941f5804d0eda03c418b81ff0ed102ce0348031005214f411682510056060c06880e301ae01e429f821d01661f649a0899308ca0fc4061808f0aee032a071c57b1956157c65940d180d200c4014853d045a094401587070306037420a841701a20a740fa87c50cc103460c18079030a005c10c81790aa226c40d14077819e038c174819d00921224014822d08de01dc03c853d00621c54068864d00d64d7c0a3821927361e44a01812b018603a42a6835881a300ac01880d081c706740158029045a01e401883950eba03463b6914e819f00ac02b8707091200a40ce80c984a208b403c853d00d20e5c11a8393089203cc0c181ee80af01e4018910900ae050a03fc61b04f9015e17b802908de015c1ab87150dca00c4884804900e60004015846b045a01dc03c819d01ae0e5417480c90f1e005c23283eb091607fc9d583170c62425c03f861b249209f2064c19d072a0f9409580c3022a03241a68349003601fa064c29f2099030e0ce884f024901fe84b8d4f1a9a082c06890d280af00c401491090912067406b81d3036a052c03c8143002e12f2024c02b005211bc03c814d0e2e001c1dc8049223a3ce42489122809300c406784890092015c248877722fa1f6414685a92161015e02b87d90eee464a02bd0b7051a08741348b4280933d5c3bb8f590fb20a342d48f24805700a423780d900fe448401584a10e2e13f48bb8775231500ae03980d900020124014846b045a11bc03b8079033a035c1cb839506560ba4064848900561e3c00b846507d64eac314873300ae4c0c1a6833f03161c540e1957a80af047c0ce8079089a015c13482cd1eb900ae06480290092) (ReplayFast.packedGroup 6 0x422007cfd7001e404a008c50f0c7e10e2007c003045a4baa006d2471186190c048400985ee0c5c18990b1037e187c8be40038052060c00a8009005e4a1c0cf8013001a06740618003010a2364095800f136e09e408a8289068a10fc0474003802a0024017819f0dca000c3358013001a09742928447003a05841de83af0b3e25cc00081a9125e35840c486071af21c840a486c9286208e40118003040637fc6b18de51b860a64008401d8012111c00a852504ba004c006802f250e0594001866b11c6067c0e9819d0a7a03e42908a8701b611ec24287130c22022c363868d035e0bcca8480e90e46183c04784ff0b56007424c402f8026003400a81d3033a00240a580c307da1c5438b80db0c9e1a34ab0802301460454095825d150e002400a956101461e440578d31073a06240eb4013801a00540e9819d0012000c0298013010a236409f82dd04920c241e28817286a00d2009c00d002a074c0ce800900a6004c0a583ed0e2a1c5c06d864f0d1a126c011841e8027003409f40118c3a09ac16d884b0375003600a81d3001a00443588dce802300343c780150012004404087130d1a008c009838b136d004e00a8009001a004494380310006199410c8081002e067406d8013020a08e476e8feb026a4162008c3ed005d003600a8009033e003402f8010801b003434680230f1e00540e980090d6e0c6440b80b501aa24240204021862a1192006c0150012067c3c781d3033a213c08583af001a15ac50e8010801b00240cf8f1700bd00260068009095e12dc06b800d001212bc25b80c512de02f401081c300660a0400b808d036200540068009095e02f401081c309ae00cc140871f0c06000c335818304b60ee48fb825d07260f2439c830b073e32da019c00d0d25008600680930011007e01480da801b0034004c009065d00360ce8021002a007c12e8507001a1c34001802900620a3c11c808d03061b9429e803b04c200cc087804309fe105cac8818480870234001820305be2124461924709a20adc35a916f00863b9a019c015001a000c332802900620a3c11c801f0e1a00ec1ce80b500420974029811d0a761d546bd85370066044c06140338b7213fc3db87271921008600f800d0e1a000c0148031051e08e400b816b0075007e006870d0d1a000c0148031051e08e404681830cca19ac00a8085109e081c0ce801f002e1ac443d869f066e004c1c881ab0516118c02380b5014e4b0423d8503023a03a4010804d022a069416389d2804302140ce817502aa0bfc027819d013e045471685b1034a028440c401f802a0674427802900620a3c0c1853d003e030c09580cb00420454047811d0b664b042e583390e96310a00fc085033a213c006870d000600a4018828f047208fc1c482c5025e007c06a82590069007e04280db1ad602e43d7801e801b0054389800d010a05bc00740218a7a02ac216400d8e2600840ce800c80430f14040400d802a097401483db000600c402981830cd6003404787970a6e1cfc6bd80b50a76043c434853d0a9d003637280030cca19ac24b802900620a3c11f82390e26005412e800d05ee00cc01080d501c2023445982b705320d12010c3db011a12841468165004209b42298f4e806700a400a825d07b6023402981830006080c29e90f1216216b413581b9144a209c14c884d01c20b7c27f81d301aa128414681c1095a15442d084cd0c5900360148015030604a408484ed1ff5000e0ce8029001a035402a8031051e0e5c00183b907b612841f2816500da09b47744003802a00a402a819d016200cc33c80030e1a188c7c086770672192c01d80170c6e1d9429b4055801a005401986790c9212c443792c8801b00540e9819d0066015432492c9140e0f9400a80330cf2192496486230e26189c058851b0052074c00686dd095207e468e80f50a41015600a8029033a060c019867900060234018828f072e0154322870d251e086413d853707ca13fc20b857f00f1015600a80b10066361c33c4033802a02c40ce81d300520f04197803307da1c5438b80db0c9e1a34692821900460f940ed8a86806700540ce80290306000c0a58017002202640194053836a0052027c04d15ee29545728b0901de013a025c1fd1d9100ee389868d0046188c01882e1002a00a401a81b50306004c14780d314ea0beca748d6b23824c3471286c70b2e012c332823f04320e44084817d0075012e7c08395072e14ec174834925e100d606a8013806200a406d808b002a06d40c182bd00961c5438986230d1a0a9c25c84b72aae11ec04194471192488c0528087071a0b846c38611006a09141c8897b0e4601541e687b700a615440098a8280a7060c0298253122d014e01480db0116059c029880e80ab00a406d808b0306110c02a836715550156029880f1276059c1ea8c3880a7227c1b3942702d23382025c0290296010615384b7033e00ba019c049173e1edc32e402f802a0634008402980560024019871f140e00a40d986770c0619146fc4029801200cc00b88e7033a010401580290062090c11d8665043200bc2b5827301b2035c04b80530e1a1a7c19b84b7057a4a1c179825f275a0baa017c0090476090c0198017008200a41708063025a05c4017403380120674018803301b2012c121824100a71284073404b805203640c180090082)) (q (ReplayFast.packedGroup 6 0x3c00b80112aa61d4c40c8be123d63382008c00d0006003c1d9801700021edc1e7803100160fdc004819d19c619840d28bb728c624cc6428b951a3e308a007c0010f6e00140058cff0ea6004c07b40058f8600060098003059e00a40ce8003001a0014047800104320ee430185f70cc61d7a000c00f00120674002808f000232ac00b8cbb001632845df88d710164724427947b101e227c50a8174800300c4007800b0012067408a854b002a00046548cb30b6221ec2618c428003152c0058115001a1b9400185fd0e961a5c40d82a523e2275c217863b008a0b6400040058f56003c1ee80030f2a0014018819d02562b5414b400f8016060c001800d033a2aac202884f00621eac04783b3154605542fe82630a961d2c47c881b15420a9445c80e90fc2094436584cd07020abc38a400d833a060c19d800f033a004c00c897104120034018800f0016067408a801b00222b542028cb28023006c004800b022a0064104800d001e06746ba8819101a427464f88d7177a005c008808e80370064104800d001e002c0ce83dd07b2023c00b801509c500660098209001a00c4007800b033a213c65780f1074232dc2e88ad50a860e646ad40138052000c1168f7c802306743d8400f8f9a002c1fb800909fa16c43db8011001e0e4cab78d088023000c1db871f0d25003e01887b7079e002c0ce8d09022a2b541918cfc801b00fc001400b801a003c005884f000606f411681f4801b00340ce884f07e50036007800d03ba003c005884f00060ecc0fa400f8016213c003857b033a000c0de8b15045a1eac586808f13ca005c57b8ae508ca0f64391809c801b213c0ce84288017060c0ce884f015100260ce884f001a002400580071615002e0068013033a213c0048b0d001e002c109808e801300240ce800b02950026009800f001a0674005808f0b660f140018019197604542a58015098632cc621825100221cd40048320803300340ce80fb0017000c1cd800a802b174408a854b01e216bc2a08399013a56443b582768017067442780990016005c007800d002a006429f801b16162b9458a83d90b9e1d2c13b401b878a1ac4005800d033a1d3c1e286a5001e00340ce800301e216bc4f28263124e15046218c6d04e2122c1c483328033002c00b800f001a06744278b0d177e32ac0288cba802b0f14358800d033a213c08683a0801f00340ce8183109e2954007800b1542004c55182631555004e1cd8002801f060c0ce8869001b003c0c183c50d6200340c24011815a000a007c00d0f9a060c0ce8738801b1f3400683c50d62002c001839b033a0774224940f10164724aa98984801b073c00183b700620f3c0ce80c302560014aa98ad51032203427f8251142e00fa005c3c5000609440e887cf001300ac7e34007859e000a000c029035a459c000800700523aac01880091dbe000c128822d0a7a213c0c1819d0016003474b831708ca0012006c84f03060674005800d001e03c44e78aa2801f1984655400d9dbe0e2408a850f0af63c04078834f14a2295400c87c300422972005ced302123a5c4858443022a105c2bd80f3053a294a004ceab1dbe000c116884f033a0e54001875d021a3c040c3876d0cde3bfa003c0030002001c01580311dbd001e0018001000e11bc77440078002459c00390b100060944116884f030604bc960872f00520d3405d92391dfe3a5c0ea8197049200b42c9807e800f000c1168001000e213c097872f06920d0c13f838900360b52003c00302c2057c0608d2e800301a40d6884f002200340009167000e002c0ce800f20ce0e5419583970006094411680690692005400e80090032083c7038012801301140048002803b559c71c8012802b0e5c0018ded0026006402483e5071e198c10c4013949637ca007c003008a080c11f956700de1f9c9239067258202ec21b400b833a00040068011244e41346d180690006071411c8251045a459c0228397072a0d1c00590b10436009c02483e5071e11f483a400b888a292c0ac4007800608b403480db033a074c00a8007244e08e40e280131b4a368c82683970432003c1f2830d273d001e001822d002a01a40ce80db000e19bc3318669072e086417483e50112006418a801d25821cbc02d8349117a002c85f401da09a083c81e4007800608b400a819d0306094429e836b000e077a00ac12f20cd004e7c38a070295001e833806903a60674001822d0e5e052c00b8a0700260124003823f2acd004e10181d90031001e1958069033a0114001804900de0e243f38007118601f495490d50dea4402008c069065d003601891468003000409d9146800300040878069000620e46bb822d04a2060c0b98109062e041c0024009a6664aa2002c19d0165000608780690012080c10d820f216200f4006800500720e9c01b8001065e06741ca8397061a012c007c60b2ad10036001800f04a2002410d90b1041e08a4101810f026a060c0ce8395001a01a4336804b201a271c68a90bf00ba007c1a38a4a801f002410d90b1021e01a40084009821e01a40049567004a003c008c0c7262a040a007c00304a2060c7fd800d86260422004c00322ce011403787e7248e0044034813d001a00248d180c721fa0d3c11c819d072900260019167008a01bc3f3800d026a491c00887e9242a09440c1800f0012) (q (ReplayFast.packedGroup 1 0x14018800b00020fdc001800d0306213c3db8ad11582005c1d985570aa22b14216806505a20b1c198806714e22a0c0f583fa8013000400580090f6e) (ReplayFast.packedGroup 0 0x70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34074 : (runProg 6 (evenMask 217) (s34074,get4 s34074 0) p34074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h12 h34 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34074 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3432,(R (R Z7252 u34 34) u98 98),(R u1 Z8 1)⟩,⟨Z988,Z4603,Z988,Z988⟩,⟨(R u29 Z1567 29),Z5526,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z6456 u34 34) u88 88) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z7388,(R u65 Z226 65)⟩,⟨Z1131,Z5113,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5693,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6680,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z504,Z4123,(R Z7608 u104 104),Z504⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨(R Z2186 u98 98),Z5853,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u64 Z2855 64),(R Z6861 u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4362,(R (R Z7748 u34 34) u98 98),(R Z747 u16 16)⟩,⟨(R u12 Z1430 12),(R Z5381 u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2307 45),Z6206,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7084,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3467,Z7307,Z35⟩,⟨Z1004,Z4675,Z1004,Z1004⟩,⟨(R (R Z1654 u88 88) u128 128),Z5573,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2548 u34 34),Z6500,(R Z2548 u34 34),(R Z2548 u34 34)⟩⟩,⟨⟨(R u72 Z288 72),Z3712,(R Z7508 u88 88),(R u72 Z288 72)⟩,⟨Z1160,Z5141,Z1160,Z1160⟩,⟨(R (R Z1973 u98 98) u104 104),Z5719,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2763,Z6766,Z2763,Z2763⟩⟩,⟨⟨Z554,Z4172,(R (R (R Z7646 u34 34) u88 88) u98 98),Z554⟩,⟨Z1355,(R Z5284 u127 127),Z1355,Z1355⟩,⟨Z2220,(R Z5982 u88 88),Z2220,Z2220⟩,⟨Z2942,(R Z6947 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4442,(R Z7797 u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1476 29),(R Z5417 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z6258,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3207 u128 128),(R (R (R Z7129 u34 34) u98 98) u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3533,Z7327,(R u1 Z90 1)⟩,⟨Z1031,Z4714,Z1031,Z1031⟩,⟨(R u103 Z1798 103),Z5606,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R (R Z6546 u34 34) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3763,Z7534,(R u72 Z334 72)⟩,⟨(R Z1199 u88 88),(R Z5177 u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2042,(R Z5746 u127 127),Z2042,Z2042⟩,⟨Z2782,(R Z6806 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z579 12),Z4231,(R Z7678 u88 88),(R u12 Z579 12)⟩,⟨Z1388,Z5322,Z1388,Z1388⟩,⟨(R u60 Z2245 60),Z6024,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2994 u124 124),(R Z6976 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z908,(R Z4512 u127 127),Z908,Z908⟩,⟨(R u93 Z1496 93),Z5459,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6360,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7203 u88 88),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z7348,(R u65 Z128 65)⟩,⟨Z1095,Z5073,Z1095,Z1095⟩,⟨Z1838,(R Z5652 u127 127),Z1838,Z1838⟩,⟨Z2651,Z6594,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3860,Z7579,(R u65 Z434 65)⟩,⟨Z1254,(R Z5207 u127 127),Z1254,Z1254⟩,⟨(R u109 Z2128 109),(R Z5801 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2832 103),Z6832,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4300,Z7718,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z5358,Z1408,Z1408⟩,⟨Z2269,Z6118,Z2269,Z2269⟩,⟨(R (R Z3050 u124 124) u127 127),Z7006,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z941,Z4545,Z941,Z941⟩,⟨(R u93 Z1528 93),(R Z5493 u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨Z3333,(R (R Z7230 u88 88) u104 104),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,Z7262,(R u65 Z22 65)⟩,⟨Z992,(R Z4619 u127 127),Z992,Z992⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3656,Z7492,Z244⟩,⟨(R Z1142 u88 88),Z5118,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R (R Z6721 u34 34) u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4146,(R (R (R Z7633 u34 34) u88 88) u98 98),(R Z508 u76 76)⟩,⟨Z1335,Z5259,Z1335,Z1335⟩,⟨Z2197,(R Z5859 u127 127),Z2197,Z2197⟩,⟨Z2859,Z6903,Z2859,Z2859⟩⟩,⟨⟨(R u80 Z756 80),Z4378,(R (R Z7752 u34 34) u98 98),(R u80 Z756 80)⟩,⟨Z1441,Z5398,Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z6218,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7089,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3495,Z7311,(R u1 Z40 1)⟩,⟨Z1008,(R Z4690 u127 127),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5580 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6507,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z314,Z3718,Z7515,Z314⟩,⟨Z1170,Z5146,Z1170,Z1170⟩,⟨(R u103 Z2015 103),(R Z5724 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2770,Z6770,Z2770,Z2770⟩⟩,⟨⟨Z558,(R Z4187 u127 127),(R Z7657 u88 88),Z558⟩,⟨Z1359,Z5299,Z1359,Z1359⟩,⟨Z2225,(R (R Z5990 u34 34) u98 98),Z2225,Z2225⟩,⟨(R u60 Z2959 60),Z6952,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4452,(R Z7805 u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1484 93),Z5432,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2333 45),Z6267,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,(R Z7137 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,(R (R (R Z7333 u34 34) u88 88) u98 98),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R Z4720 u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z1810 103),Z5618,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R (R Z6554 u34 34) u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3778,Z7553,(R u103 Z342 103)⟩,⟨Z1205,Z5185,Z1205,Z1205⟩,⟨(R (R Z2054 u8 8) u39 39),Z5769,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2786,(R Z6810 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4246,(R (R Z7690 u34 34) u98 98),(R (R u12 Z586 12) u16 16)⟩,⟨Z1392,Z5335,Z1392,Z1392⟩,⟨(R u12 Z2251 12),Z6050,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,Z6983,Z2999,Z2999⟩⟩,⟨⟨Z923,Z4519,Z923,Z923⟩,⟨Z1500,Z5464,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6374,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3280 64),Z7208,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R (R Z7355 u34 34) u98 98),Z141⟩,⟨Z1107,Z5079,Z1107,Z1107⟩,⟨Z1852,Z5659,Z1852,Z1852⟩,⟨Z2666,(R Z6616 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z459,Z3873,Z7583,Z459⟩,⟨(R u93 Z1281 93),Z5218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u34 34),(R Z5810 u127 127),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2843,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z693 u16 16),(R Z4312 u127 127),(R (R Z7734 u34 34) u98 98),(R Z693 u16 16)⟩,⟨Z1412,Z5366,Z1412,Z1412⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6140 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3055 60),Z7017,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z962,(R Z4550 u127 127),Z962,Z962⟩,⟨(R u93 Z1532 93),Z5499,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2474 80),Z6414,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3352,(R Z7235 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3455,(R Z7269 u104 104),(R u65 Z26 65)⟩,⟨Z996,Z4655,Z996,Z996⟩,⟨(R u93 Z1593 93),(R Z5541 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),(R Z6476 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3689,Z7498,Z267⟩,⟨Z1146,Z5125,Z1146,Z1146⟩,⟨Z1940,(R Z5707 u127 127),Z1940,Z1940⟩,⟨Z2748,(R Z6752 u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z513 12),Z4151,(R Z7637 u88 88),(R u12 Z513 12)⟩,⟨Z1346,Z5264,Z1346,Z1346⟩,⟨Z2210,(R Z5868 u127 127),Z2210,Z2210⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6909 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z806 80),Z4406,(R (R Z7757 u34 34) u98 98),(R u80 Z806 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5403,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7107 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z7316,(R u65 Z63 65)⟩,⟨Z1017,Z4696,Z1017,Z1017⟩,⟨Z1773,Z5593,Z1773,Z1773⟩,⟨Z2575,Z6527,Z2575,Z2575⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3735,(R (R (R Z7523 u34 34) u98 98) u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨Z1187,Z5155,Z1187,Z1187⟩,⟨(R u103 Z2022 103),Z5736,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2774,Z6793,Z2774,Z2774⟩⟩,⟨⟨(R Z562 u76 76),Z4198,(R (R Z7663 u88 88) u104 104),(R Z562 u76 76)⟩,⟨Z1370,(R Z5306 u127 127),Z1370,Z1370⟩,⟨Z2236,(R Z6000 u104 104),Z2236,Z2236⟩,⟨Z2978,Z6960,Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4467 u127 127),(R Z7812 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6278,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3268 64),Z7175,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3564,(R Z7337 u88 88),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5057,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5633,Z1824,Z1824⟩,⟨(R u113 Z2614 113),(R (R Z6562 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R (R (R Z7568 u34 34) u88 88) u98 98),(R u103 Z346 103)⟩,⟨Z1212,(R Z5192 u127 127),Z1212,Z1212⟩,⟨(R u45 Z2095 45),Z5777,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2805,(R (R (R Z6819 u34 34) u88 88) u98 98),Z2805,Z2805⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4258,Z7701,(R (R u12 Z590 12) u16 16)⟩,⟨Z1396,Z5342,Z1396,Z1396⟩,⟨(R u12 Z2255 12),(R (R Z6062 u34 34) u98 98),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3015,(R (R (R Z6993 u34 34) u98 98) u104 104),Z3015,Z3015⟩⟩,⟨⟨Z928,Z4528,Z928,Z928⟩,⟨(R u29 Z1504 29),Z5474,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6380,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3284 64),Z7213,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3614,(R Z7370 u104 104),(R u72 Z173 72)⟩,⟨Z1116,(R Z5087 u127 127),Z1116,Z1116⟩,⟨(R (R Z1865 u98 98) u104 104),Z5667,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R Z2675 u124 124),Z6636,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),Z3878,(R (R (R Z7589 u34 34) u98 98) u104 104),(R u12 Z472 12)⟩,⟨(R u93 Z1293 93),Z5230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,Z5839,Z2165,Z2165⟩,⟨Z2847,(R (R Z6844 u34 34) u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z708 80),Z4327,(R (R Z7738 u34 34) u98 98),(R u80 Z708 80)⟩,⟨(R u12 Z1416 12),Z5371,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2297 45),Z6179,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7055,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z970,Z4565,Z970,Z970⟩,⟨Z1553,(R Z5505 u127 127),Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3372,Z7241,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3462,Z7279,(R u65 Z30 65)⟩,⟨Z1000,Z4667,Z1000,Z1000⟩,⟨(R u64 Z1624 64),(R Z5558 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2524 49),(R Z6488 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3706,(R Z7503 u88 88),(R u72 Z277 72)⟩,⟨Z1154,Z5134,Z1154,Z1154⟩,⟨(R Z1949 u34 34),Z5713,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2754,Z6757,Z2754,Z2754⟩⟩,⟨⟨Z524,Z4163,(R Z7641 u88 88),Z524⟩,⟨Z1351,Z5273,Z1351,Z1351⟩,⟨Z2214,Z5974,Z2214,Z2214⟩,⟨(R u113 Z2921 113),(R Z6920 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4422,(R Z7770 u104 104),(R u80 Z813 80)⟩,⟨(R u29 Z1468 29),Z5410,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6251,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z7119,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3527,(R (R Z7322 u34 34) u98 98),(R u65 Z69 65)⟩,⟨Z1024,Z4704,Z1024,Z1024⟩,⟨Z1789,Z5601,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3741,(R (R Z7527 u34 34) u98 98),(R u103 (R u72 Z330 72) 103)⟩,⟨(R Z1195 u88 88),Z5172,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5741,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2778,Z6799,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z569 12),Z4211,(R Z7668 u88 88),(R u12 Z569 12)⟩,⟨Z1381,Z5313,Z1381,Z1381⟩,⟨Z2240,Z6008,Z2240,Z2240⟩,⟨Z2990,(R (R (R Z6972 u34 34) u88 88) u98 98),Z2990,Z2990⟩⟩,⟨⟨Z904,Z4494,Z7833,Z904⟩,⟨(R u93 Z1492 93),Z5454,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6352,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3272 64),Z7181,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R (R Z7343 u34 34) u98 98),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),Z5068,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5643,Z1828,Z1828⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3830,(R Z7572 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1222 u8 8),Z5198,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2115 109),Z5784,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2819 103),(R Z6824 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4280,(R Z7708 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1404,Z5350,Z1404,Z1404⟩,⟨(R u60 Z2259 60),Z6082,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6998 u34 34) u98 98),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z932,Z4535,Z932,Z932⟩,⟨(R u29 Z1508 29),(R Z5480 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),Z6390,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3320,Z7224,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3618,Z7378,(R u72 Z186 72)⟩,⟨Z1120,Z5100,Z1120,Z1120⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5679 u127 127),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2679 u124 124),Z6648,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z492,Z3882,(R (R Z7595 u34 34) u98 98),Z492⟩,⟨Z1315,Z5242,Z1315,Z1315⟩,⟨Z2178,(R Z5846 u127 127),Z2178,Z2178⟩,⟨(R u64 Z2851 64),Z6849,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z741,Z4336,(R (R (R Z7743 u34 34) u98 98) u104 104),Z741⟩,⟨(R u12 Z1425 12),Z5376,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2302 45),(R (R Z6194 u34 34) u98 98),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7060 u104 104),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z983,(R Z4587 u127 127),Z983,Z983⟩,⟨(R u29 Z1557 29),Z5517,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,(R (R Z7248 u34 34) u98 98),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R (R Z7253 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6458 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R Z7489 u88 88),(R u65 Z227 65)⟩,⟨Z1138,(R Z5114 u127 127),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5694,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2713 113),Z6694,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,Z4130,(R Z7610 u104 104),Z505⟩,⟨Z1329,Z5254,Z1329,Z1329⟩,⟨(R Z2187 u98 98),Z5855,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2856,Z6863,Z2856,Z2856⟩⟩,⟨⟨(R Z748 u16 16),(R Z4366 u127 127),(R (R Z7749 u34 34) u98 98),(R Z748 u16 16)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5385,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2312 45),Z6207,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R (R Z7085 u34 34) u98 98),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R Z7308 u88 88),(R u1 Z36 1)⟩,⟨Z1005,Z4679,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5576 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6502 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3713,(R Z7509 u88 88),(R u72 Z289 72)⟩,⟨Z1165,Z5142,Z1165,Z1165⟩,⟨(R Z1974 u104 104),Z5720,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,(R Z6767 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z555,Z4182,(R (R (R Z7647 u34 34) u88 88) u98 98),Z555⟩,⟨Z1356,Z5293,Z1356,Z1356⟩,⟨Z2222,(R Z5984 u88 88),Z2222,Z2222⟩,⟨Z2946,Z6948,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4446,(R Z7801 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1477 29),Z5426,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z6262 u104 104),Z2329,Z2329⟩,⟨(R Z3208 u128 128),(R (R Z7130 u34 34) u98 98),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7328,(R u1 Z91 1)⟩,⟨Z1035,Z4716,Z1035,Z1035⟩,⟨Z1800,(R Z5607 u127 127),Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z6548 u34 34) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3765,Z7546,(R u103 (R u72 Z335 72) 103)⟩,⟨Z1200,Z5178,Z1200,Z1200⟩,⟨Z2044,Z5748,Z2044,Z2044⟩,⟨Z2783,Z6807,Z2783,Z2783⟩⟩,⟨⟨(R u12 Z580 12),Z4235,(R Z7683 u88 88),(R u12 Z580 12)⟩,⟨Z1389,Z5323,Z1389,Z1389⟩,⟨(R u12 Z2246 12),Z6038,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2995 u124 124),(R Z6979 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z920,Z4514,Z920,Z920⟩,⟨(R u93 Z1497 93),Z5460,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),(R (R Z6362 u34 34) u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7204,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7351,(R u65 Z129 65)⟩,⟨Z1096,Z5074,Z1096,Z1096⟩,⟨(R Z1839 u34 34),Z5653,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2660,(R Z6604 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R Z7580 u104 104),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z5208,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z5806 u127 127),Z2133,Z2133⟩,⟨(R Z2835 u127 127),Z6833,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z671,Z4306,Z7719,Z671⟩,⟨Z1409,Z5359,Z1409,Z1409⟩,⟨Z2270,(R (R Z6130 u34 34) u98 98),Z2270,Z2270⟩,⟨(R Z3051 u127 127),(R Z7010 u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z957,Z4546,Z957,Z957⟩,⟨(R u93 Z1529 93),Z5494,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u64 Z2452 64),Z6408,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3337,(R Z7231 u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,(R Z7265 u104 104),(R u65 Z23 65)⟩,⟨Z993,(R Z4620 u127 127),Z993,Z993⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2516 113),(R Z6466 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3672,Z7494,Z247⟩,⟨(R Z1143 u88 88),Z5120,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1928,(R Z5701 u127 127),Z1928,Z1928⟩,⟨Z2731,(R (R Z6738 u34 34) u98 98),Z2731,Z2731⟩⟩,⟨⟨(R Z509 u76 76),Z4147,(R Z7634 u88 88),(R Z509 u76 76)⟩,⟨Z1342,Z5261,Z1342,Z1342⟩,⟨Z2198,(R Z5862 u127 127),Z2198,Z2198⟩,⟨(R u64 Z2860 64),(R Z6905 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z757 80),Z4386,(R (R Z7754 u34 34) u98 98),(R u80 Z757 80)⟩,⟨Z1444,Z5399,Z1444,Z1444⟩,⟨(R u109 Z2316 109),Z6222,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7093,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7313,(R u1 Z41 1)⟩,⟨Z1009,(R Z4691 u127 127),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5583 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6510,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z3719,Z7516,Z317⟩,⟨Z1172,(R Z5147 u127 127),Z1172,Z1172⟩,⟨(R u103 Z2016 103),Z5732,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2771,(R Z6771 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z559 u76 76),(R Z4188 u127 127),(R (R Z7660 u88 88) u104 104),(R Z559 u76 76)⟩,⟨Z1360,(R Z5302 u127 127),Z1360,Z1360⟩,⟨Z2230,(R (R Z5992 u34 34) u98 98),Z2230,Z2230⟩,⟨(R u60 Z2961 60),Z6953,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4454,(R Z7806 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),Z6268,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z7145 u104 104),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R Z7334 u88 88),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R Z4730 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1815,Z5620,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R (R Z6556 u34 34) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3793,Z7554,Z343⟩,⟨Z1206,(R Z5186 u127 127),Z1206,Z1206⟩,⟨(R (R Z2055 u8 8) u39 39),Z5772,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2787,Z6812,Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4250 u127 127),(R (R Z7691 u34 34) u98 98),(R (R u12 Z587 12) u16 16)⟩,⟨Z1393,Z5338,Z1393,Z1393⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6054 u88 88),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3005 60),Z6985,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z924,Z4520,Z924,Z924⟩,⟨(R u29 Z1501 29),Z5468,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6377,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7209,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3595,(R (R Z7356 u34 34) u98 98),(R u12 Z156 12)⟩,⟨Z1108,Z5081,Z1108,Z1108⟩,⟨Z1853,Z5661,Z1853,Z1853⟩,⟨Z2667,(R Z6620 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u12 Z460 12),Z3874,Z7584,(R u12 Z460 12)⟩,⟨(R u93 Z1286 93),(R Z5221 u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,(R Z5813 u127 127),Z2159,Z2159⟩,⟨Z2844,(R (R Z6841 u34 34) u98 98),Z2844,Z2844⟩⟩,⟨⟨(R Z694 u16 16),Z4314,(R (R Z7735 u34 34) u98 98),(R Z694 u16 16)⟩,⟨Z1413,Z5367,Z1413,Z1413⟩,⟨(R (R Z2292 u76 76) u124 124),Z6142,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u60 Z3056 60),Z7039,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z967,(R Z4551 u127 127),Z967,Z967⟩,⟨(R u93 Z1533 93),Z5501,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6416,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3353,(R (R Z7238 u34 34) u98 98),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7270 u104 104),(R u65 Z27 65)⟩,⟨Z997,Z4656,Z997,Z997⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R Z6482 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3690,Z7499,(R Z268 u8 8)⟩,⟨(R Z1147 u88 88),(R Z5126 u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1945 u34 34),Z5710,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2749,Z6753,Z2749,Z2749⟩⟩,⟨⟨(R u12 Z518 12),Z4152,(R Z7638 u88 88),(R u12 Z518 12)⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨Z2211,(R Z5871 u127 127),Z2211,Z2211⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6912,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4414,(R (R Z7760 u34 34) u98 98),(R u80 Z807 80)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5404,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7108 u34 34) u88 88) u98 98),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z7318,(R u65 Z64 65)⟩,⟨Z1018,Z4701,Z1018,Z1018⟩,⟨Z1774,(R Z5597 u127 127),Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6528,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3737,(R (R Z7524 u34 34) u98 98),(R (R Z325 u8 8) u39 39)⟩,⟨Z1190,(R Z5156 u127 127),Z1190,Z1190⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5737 u127 127),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2775,(R Z6794 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R Z563 u76 76),Z4202,(R (R Z7664 u88 88) u104 104),(R Z563 u76 76)⟩,⟨Z1374,Z5308,Z1374,Z1374⟩,⟨Z2237,Z6002,Z2237,Z2237⟩,⟨Z2979,(R (R Z6961 u34 34) u98 98),Z2979,Z2979⟩⟩,⟨⟨Z883,(R Z4468 u127 127),(R Z7813 u104 104),Z883⟩,⟨(R u93 Z1489 93),(R Z5442 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6280,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7176 u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R Z7338 u88 88),(R u65 Z115 65)⟩,⟨(R u29 Z1057 29),Z5060,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z5637 u127 127),Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z6564 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z380 72),Z3800,(R Z7569 u88 88),(R u72 Z380 72)⟩,⟨Z1214,Z5193,Z1214,Z1214⟩,⟨(R u45 Z2096 45),(R Z5778 u127 127),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2810 u39 39),(R (R Z6821 u88 88) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4270,(R Z7705 u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨Z1400,Z5343,Z1400,Z1400⟩,⟨(R u60 Z2256 60),(R (R Z6064 u34 34) u98 98),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3018,(R (R Z6994 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨Z929,Z4530,Z929,Z929⟩,⟨(R u29 Z1505 29),Z5475,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),Z6382,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,Z7216,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3615,(R Z7371 u104 104),(R u72 Z174 72)⟩,⟨Z1117,Z5091,Z1117,Z1117⟩,⟨(R (R Z1866 u98 98) u104 104),Z5668,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z2676 u124 124),Z6638,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),Z3879,(R (R Z7590 u34 34) u98 98),(R u12 Z475 12)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R Z5842 u127 127),Z2166,Z2166⟩,⟨(R u64 Z2848 64),(R (R Z6845 u34 34) u98 98),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4328,(R (R Z7739 u34 34) u98 98),(R u80 Z709 80)⟩,⟨(R u60 Z1417 60),(R Z5372 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2298 45),Z6182,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3060 60),(R Z7056 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z971,Z4567,Z971,Z971⟩,⟨(R u29 Z1554 29),(R Z5508 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2498 49),Z6434,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3375,Z7242,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3463,Z7280,(R u65 Z31 65)⟩,⟨Z1001,(R Z4670 u127 127),Z1001,Z1001⟩,⟨(R Z1627 u16 16),Z5567,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2526 49),(R (R Z6494 u34 34) u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3707,(R Z7505 u88 88),(R u72 Z285 72)⟩,⟨Z1155,(R Z5137 u127 127),Z1155,Z1155⟩,⟨Z1960,Z5715,Z1960,Z1960⟩,⟨Z2757,Z6759,Z2757,Z2757⟩⟩,⟨⟨Z531,Z4167,(R (R (R Z7643 u34 34) u88 88) u98 98),Z531⟩,⟨Z1352,Z5275,Z1352,Z1352⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨(R u113 Z2927 113),Z6921,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4426,(R Z7773 u104 104),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 Z1469 29),(R Z5411 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6252,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3202,Z7121,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3528,Z7323,(R Z87 u98 98)⟩,⟨Z1025,(R Z4706 u127 127),Z1025,Z1025⟩,⟨(R Z1791 u39 39),Z5602,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3756,(R (R Z7529 u34 34) u98 98),(R u72 Z331 72)⟩,⟨(R Z1196 u88 88),Z5173,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5742 u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2779,Z6800,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z573 12),Z4212,(R Z7673 u88 88),(R u12 Z573 12)⟩,⟨Z1383,Z5316,Z1383,Z1383⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z2991,(R Z6973 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z905,Z4496,Z7838,Z905⟩,⟨(R u93 Z1493 93),Z5455,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z6354 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3273 64),Z7182,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R Z7345 u104 104),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),Z5069,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z5645,Z1835,Z1835⟩,⟨(R u60 Z2645 60),Z6586,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3854,(R Z7575 u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1224 u8 8),Z5201,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2116 109),(R Z5785 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2820,(R Z6826 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4294,Z7713,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1405,(R Z5351 u127 127),Z1405,Z1405⟩,⟨(R u12 Z2260 12),Z6084,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7001 u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z933,Z4536,Z933,Z933⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6394,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3321,Z7225,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3620,Z7381,(R Z191 u76 76)⟩,⟨Z1121,(R Z5101 u127 127),Z1121,Z1121⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R Z2680 u124 124),Z6658,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z495,Z3883,Z7599,Z495⟩,⟨Z1316,(R Z5246 u127 127),Z1316,Z1316⟩,⟨(R Z2183 u98 98),Z5848,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2852,Z6850,Z2852,Z2852⟩⟩,⟨⟨Z742,Z4346,(R (R (R Z7744 u34 34) u98 98) u104 104),Z742⟩,⟨(R u12 Z1427 12),Z5377,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2303 45),(R (R Z6196 u34 34) u98 98),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7064,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z984,(R Z4588 u127 127),Z984,Z984⟩,⟨(R u29 Z1564 29),Z5519,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2508 113),(R Z6450 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R (R (R Z7249 u34 34) u98 98) u104 104),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R (R Z7254 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z990,Z4615,Z990,Z990⟩,⟨(R u29 Z1569 29),Z5530,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),(R Z6460 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7490,(R u65 Z232 65)⟩,⟨Z1139,Z5116,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5697 u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2714 113),Z6696,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4134,Z7612,(R Z506 u76 76)⟩,⟨Z1330,(R Z5257 u127 127),Z1330,Z1330⟩,⟨(R Z2188 u98 98),(R Z5856 u127 127),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u64 Z2857 64),Z6872,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z750,(R Z4367 u127 127),(R (R Z7750 u34 34) u98 98),Z750⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5388,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2313 109),Z6208,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7086,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7309,(R u1 Z37 1)⟩,⟨Z1006,Z4686,Z1006,Z1006⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5577,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6503 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z298,Z3715,(R (R Z7512 u34 34) u98 98),Z298⟩,⟨Z1167,Z5143,Z1167,Z1167⟩,⟨(R Z1975 u98 98),Z5721,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2768,Z6768,Z2768,Z2768⟩⟩,⟨⟨Z556,Z4183,(R (R (R Z7648 u34 34) u88 88) u98 98),Z556⟩,⟨Z1357,(R Z5297 u127 127),Z1357,Z1357⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R u60 Z2950 60),(R (R Z6949 u34 34) u98 98),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4450,(R Z7803 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1481 29),Z5429,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2330 45),(R Z6264 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,(R (R Z7131 u34 34) u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3538,Z7330,(R u1 Z92 1)⟩,⟨(R Z1036 u88 88),(R Z4718 u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u103 Z1808 103),Z5610,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),(R (R Z6550 u34 34) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3773,Z7547,(R u103 (R u72 Z336 72) 103)⟩,⟨Z1202,(R Z5182 u127 127),Z1202,Z1202⟩,⟨(R Z2051 u39 39),(R Z5749 u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2784,(R (R Z6808 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z581 12),Z4236,(R (R Z7688 u34 34) u98 98),(R u12 Z581 12)⟩,⟨Z1390,Z5325,Z1390,Z1390⟩,⟨(R u12 Z2249 12),Z6046,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2996 u124 124),(R Z6980 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z921,Z4515,Z921,Z921⟩,⟨(R u93 Z1498 93),Z5462,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2365 109),Z6366,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3278 64),(R (R Z7205 u34 34) u98 98),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R Z7353 u34 34) u98 98),(R u65 Z130 65)⟩,⟨Z1101,Z5075,Z1101,Z1101⟩,⟨(R Z1840 u34 34),Z5657,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2661,(R Z6606 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),Z3866,Z7581,(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z5211,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z5807,Z2136,Z2136⟩,⟨Z2840,Z6834,Z2840,Z2840⟩⟩,⟨⟨Z688,Z4308,Z7723,Z688⟩,⟨Z1410,(R Z5362 u127 127),Z1410,Z1410⟩,⟨Z2273,(R (R Z6132 u34 34) u98 98),Z2273,Z2273⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7011 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z959,Z4547,Z959,Z959⟩,⟨(R u93 Z1530 93),Z5495,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2457 u16 16),(R (R Z6410 u34 34) u98 98),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3341,(R Z7232 u88 88),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,(R Z7266 u104 104),(R u65 Z24 65)⟩,⟨Z994,Z4651,Z994,Z994⟩,⟨(R u93 Z1590 93),Z5538,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6470 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z256,Z3674,Z7495,Z256⟩,⟨(R Z1144 u88 88),Z5121,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1938,Z5703,Z1938,Z1938⟩,⟨Z2734,Z6748,Z2734,Z2734⟩⟩,⟨⟨(R Z511 u76 76),Z4148,(R (R Z7635 u88 88) u104 104),(R Z511 u76 76)⟩,⟨Z1344,Z5262,Z1344,Z1344⟩,⟨Z2206,Z5864,Z2206,Z2206⟩,⟨Z2867,Z6906,Z2867,Z2867⟩⟩,⟨⟨Z776,Z4402,(R (R Z7755 u34 34) u98 98),Z776⟩,⟨Z1450,Z5401,Z1450,Z1450⟩,⟨(R u109 Z2317 109),Z6226,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7095 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3500,Z7314,(R u1 Z43 1)⟩,⟨Z1013,(R Z4692 u127 127),Z1013,Z1013⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5586 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6518,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3724,Z7517,(R Z321 u8 8)⟩,⟨Z1174,Z5150,Z1174,Z1174⟩,⟨(R u103 Z2019 103),Z5733,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,Z6772,Z2772,Z2772⟩⟩,⟨⟨(R Z560 u76 76),Z4190,(R (R Z7661 u88 88) u104 104),(R Z560 u76 76)⟩,⟨Z1368,Z5303,Z1368,Z1368⟩,⟨Z2234,Z5996,Z2234,Z2234⟩,⟨(R u60 Z2962 60),Z6956,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4462,(R Z7808 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),Z6270,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3266 64),(R Z7146 u104 104),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,(R (R Z7335 u88 88) u104 104),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R Z4731 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1818,(R Z5624 u127 127),Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R (R Z6558 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3794,Z7555,(R u103 Z344 103)⟩,⟨Z1208,Z5188,Z1208,Z1208⟩,⟨Z2083,(R Z5773 u127 127),Z2083,Z2083⟩,⟨Z2796,Z6815,Z2796,Z2796⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4251 u127 127),(R (R Z7692 u34 34) u98 98),(R (R u12 Z588 12) u16 16)⟩,⟨Z1394,(R Z5339 u127 127),Z1394,Z1394⟩,⟨Z2253,(R Z6056 u88 88),Z2253,Z2253⟩,⟨(R u60 Z3006 60),Z6987,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z926,Z4526,Z926,Z926⟩,⟨(R u29 Z1502 29),Z5471,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7210,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3596,(R (R Z7357 u34 34) u98 98),(R u12 Z161 12)⟩,⟨Z1111,Z5083,Z1111,Z1111⟩,⟨Z1854,(R Z5662 u127 127),Z1854,Z1854⟩,⟨Z2670,(R Z6624 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u12 Z470 12),Z3875,Z7585,(R u12 Z470 12)⟩,⟨(R u93 Z1287 93),Z5224,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u34 34),(R Z5816 u127 127),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u64 Z2845 64),(R (R Z6842 u34 34) u98 98),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4318,(R (R Z7736 u34 34) u98 98),(R Z695 u16 16)⟩,⟨Z1414,Z5368,Z1414,Z1414⟩,⟨(R (R Z2293 u76 76) u124 124),Z6154,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7042,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z968,(R Z4552 u127 127),Z968,Z968⟩,⟨(R u93 Z1535 93),(R Z5502 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2490 49),(R Z6418 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7239,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,Z7275,(R u65 Z28 65)⟩,⟨Z998,Z4658,Z998,Z998⟩,⟨(R u64 Z1615 64),(R Z5550 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2522,(R Z6484 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3691,(R Z7501 u88 88),(R Z270 u8 8)⟩,⟨Z1148,Z5127,Z1148,Z1148⟩,⟨(R Z1946 u34 34),Z5711,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2750,(R (R Z6754 u34 34) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z519 12),Z4156,(R Z7639 u88 88),(R u12 Z519 12)⟩,⟨Z1348,(R Z5267 u127 127),Z1348,Z1348⟩,⟨Z2212,(R Z5907 u88 88),Z2212,Z2212⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6914,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4418 u127 127),(R (R Z7761 u34 34) u98 98),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z5407 u127 127),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2321 109),(R Z6246 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7112 u88 88),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3510,(R Z7320 u88 88),(R u65 Z66 65)⟩,⟨Z1019,Z4702,Z1019,Z1019⟩,⟨(R Z1787 u39 39),Z5598,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2577 49),(R (R Z6534 u34 34) u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3738,(R (R Z7525 u34 34) u98 98),(R u72 Z328 72)⟩,⟨Z1192,Z5158,Z1192,Z1192⟩,⟨(R (R u103 Z2025 103) u104 104),Z5738,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2776,Z6795,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z567 12),Z4206,(R (R Z7665 u88 88) u104 104),(R u12 Z567 12)⟩,⟨Z1375,(R Z5309 u127 127),Z1375,Z1375⟩,⟨Z2238,Z6004,Z2238,Z2238⟩,⟨Z2982,Z6965,Z2982,Z2982⟩⟩,⟨⟨Z894,Z4470,Z7820,Z894⟩,⟨(R u93 Z1490 93),Z5449,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z6288,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7177,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R Z7339 u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5062,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5638,Z1826,Z1826⟩,⟨(R u113 Z2616 113),(R Z6570 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3813,(R (R Z7570 u88 88) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1216,Z5194,Z1216,Z1216⟩,⟨Z2107,Z5781,Z2107,Z2107⟩,⟨(R u103 Z2816 103),(R Z6822 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z618,Z4271,(R Z7706 u104 104),Z618⟩,⟨Z1401,Z5345,Z1401,Z1401⟩,⟨(R u12 Z2257 12),Z6066,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3041,(R (R Z6995 u34 34) u98 98),Z3041,Z3041⟩⟩,⟨⟨Z930,Z4531,Z930,Z930⟩,⟨(R u29 Z1506 29),Z5476,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3318,(R (R Z7217 u34 34) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3616,(R Z7372 u104 104),(R u72 Z179 72)⟩,⟨Z1118,Z5093,Z1118,Z1118⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5671 u127 127),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2677,Z6644,Z2677,Z2677⟩⟩,⟨⟨Z478,Z3880,(R (R Z7591 u34 34) u98 98),Z478⟩,⟨Z1304,(R Z5234 u127 127),Z1304,Z1304⟩,⟨Z2174,Z5843,Z2174,Z2174⟩,⟨(R u64 Z2849 64),(R (R Z6846 u34 34) u98 98),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z722,Z4332,(R (R (R Z7741 u34 34) u98 98) u104 104),Z722⟩,⟨(R u12 Z1421 12),Z5373,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2299 45),(R Z6186 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3061 60),Z7057,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z979,Z4582,Z979,Z979⟩,⟨(R u29 Z1555 29),Z5510,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3378,Z7243,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3464,Z7281,(R u65 Z32 65)⟩,⟨Z1002,(R Z4671 u127 127),Z1002,Z1002⟩,⟨(R u80 Z1638 80),Z5568,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2529 49),(R (R Z6496 u34 34) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3708,(R Z7506 u88 88),(R u72 Z286 72)⟩,⟨Z1156,Z5138,Z1156,Z1156⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5716 u127 127),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2760,Z6761,Z2760,Z2760⟩⟩,⟨⟨Z550,Z4170,(R (R (R (R Z7644 u34 34) u88 88) u98 98) u104 104),Z550⟩,⟨Z1353,(R Z5276 u127 127),Z1353,Z1353⟩,⟨Z2218,Z5978,Z2218,Z2218⟩,⟨(R u113 Z2928 113),(R (R Z6922 u34 34) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4427,Z7776,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u29 Z1470 29),Z5413,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R (R Z6254 u34 34) u98 98),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3205 u128 128),Z7126,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3530,(R Z7324 u104 104),Z88⟩,⟨Z1029,(R Z4707 u127 127),Z1029,Z1029⟩,⟨(R u103 Z1796 103),Z5603,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R (R Z6542 u34 34) u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3758,Z7532,(R u72 Z332 72)⟩,⟨(R Z1197 u88 88),Z5174,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2029 103),Z5743,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2780,Z6801,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z574 12),Z4216,(R Z7674 u88 88),(R u12 Z574 12)⟩,⟨Z1384,Z5317,Z1384,Z1384⟩,⟨Z2242,Z6020,Z2242,Z2242⟩,⟨Z2992,(R (R Z6974 u88 88) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z906,Z4506,Z7840,Z906⟩,⟨(R u93 Z1494 93),Z5457,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2360 109),(R Z6356 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3274 64),Z7183,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z7346,(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),Z5071,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1836,(R Z5646 u127 127),Z1836,Z1836⟩,⟨(R u60 Z2646 60),Z6588,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z406,Z3858,(R Z7576 u88 88),Z406⟩,⟨(R Z1226 u8 8),Z5203,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2121 109),(R Z5788 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),(R (R Z6829 u34 34) u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4296,Z7714,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z5352,Z1406,Z1406⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6086,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7003,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z934,Z4538,Z934,Z934⟩,⟨(R u29 Z1510 29),Z5490,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),(R Z6402 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,(R Z7227 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3642,Z7385,Z194⟩,⟨Z1127,Z5110,Z1127,Z1127⟩,⟨(R u45 Z1879 45),Z5689,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2681,Z6666,Z2681,Z2681⟩⟩,⟨⟨Z502,Z3885,(R Z7605 u104 104),Z502⟩,⟨Z1321,Z5247,Z1321,Z1321⟩,⟨(R Z2184 u98 98),(R Z5849 u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2853,(R Z6856 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z745 u16 16),Z4350,(R (R (R Z7745 u34 34) u98 98) u104 104),(R Z745 u16 16)⟩,⟨(R u60 Z1428 60),Z5378,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2304 45),Z6198,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3066 60),Z7082,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z985,Z4594,Z985,Z985⟩,⟨(R u29 Z1565 29),(R Z5520 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2509 113),(R Z6452 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,(R (R Z7250 u34 34) u98 98),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R Z7255 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z991,(R Z4618 u127 127),Z991,Z991⟩,⟨(R u93 Z1580 93),(R Z5531 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3653,(R (R Z7491 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1140,Z5117,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5698,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2719 113),Z6704,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4138,Z7613,(R Z507 u76 76)⟩,⟨Z1333,Z5258,Z1333,Z1333⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u64 Z2858 64),(R (R Z6891 u34 34) u98 98),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4368 u127 127),(R (R Z7751 u34 34) u98 98),(R u80 Z755 80)⟩,⟨Z1440,(R Z5389 u127 127),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3076 60),Z7088,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R (R Z7310 u34 34) u98 98),(R u1 Z38 1)⟩,⟨Z1007,Z4687,Z1007,Z1007⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5579,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6504 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3716,Z7513,Z300⟩,⟨Z1169,Z5144,Z1169,Z1169⟩,⟨(R (R Z1976 u98 98) u104 104),Z5723,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2769,(R (R Z6769 u34 34) u98 98),Z2769,Z2769⟩⟩,⟨⟨Z557,(R Z4186 u127 127),(R Z7655 u88 88),Z557⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2224,Z5988,Z2224,Z2224⟩,⟨(R u60 Z2958 60),Z6950,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4451,(R Z7804 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1483 29),(R Z5430 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6266,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3216 64),(R (R Z7132 u34 34) u98 98),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3540,(R Z7332 u88 88),(R u1 Z99 1)⟩,⟨(R Z1037 u88 88),(R Z4719 u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z1809 103),(R Z5616 u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R (R Z6552 u34 34) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z340,Z3774,Z7550,Z340⟩,⟨Z1203,Z5183,Z1203,Z1203⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5752 u127 127),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2785,Z6809,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z585 12),Z4238,(R (R (R Z7689 u34 34) u98 98) u104 104),(R u12 Z585 12)⟩,⟨Z1391,(R Z5326 u127 127),Z1391,Z1391⟩,⟨(R u60 Z2250 60),Z6048,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z2998 u124 124),(R (R Z6982 u34 34) u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z922,Z4518,Z922,Z922⟩,⟨(R u93 Z1499 93),(R Z5463 u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨(R u64 Z3279 64),Z7206,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R (R (R Z7354 u34 34) u98 98) u104 104),Z139⟩,⟨Z1106,Z5077,Z1106,Z1106⟩,⟨(R Z1842 u34 34),Z5658,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2664,(R Z6608 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z455,Z3868,Z7582,Z455⟩,⟨(R u29 Z1261 29),Z5217,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2157 u34 34),Z5809,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2841,(R (R Z6839 u34 34) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R Z692 u16 16),(R Z4310 u127 127),(R (R (R Z7733 u34 34) u98 98) u104 104),(R Z692 u16 16)⟩,⟨Z1411,Z5364,Z1411,Z1411⟩,⟨Z2279,Z6134,Z2279,Z2279⟩,⟨(R u60 Z3054 60),(R Z7014 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z960,Z4548,Z960,Z960⟩,⟨(R u93 Z1531 93),(R Z5498 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2468 80),(R (R Z6412 u34 34) u98 98),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3351,(R Z7233 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3454,(R Z7267 u104 104),(R u65 Z25 65)⟩,⟨Z995,Z4654,Z995,Z995⟩,⟨(R u93 Z1591 93),Z5540,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6472 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z265,Z3675,Z7496,Z265⟩,⟨(R Z1145 u88 88),Z5122,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1939,(R Z5704 u127 127),Z1939,Z1939⟩,⟨Z2742,Z6751,Z2742,Z2742⟩⟩,⟨⟨Z512,Z4149,(R Z7636 u88 88),Z512⟩,⟨Z1345,Z5263,Z1345,Z1345⟩,⟨Z2209,(R Z5865 u127 127),Z2209,Z2209⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6907 u34 34) u98 98),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4404,(R (R Z7756 u34 34) u98 98),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1460 u76 76),(R Z5402 u127 127),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7096,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,Z7315,(R u65 Z62 65)⟩,⟨Z1015,Z4694,Z1015,Z1015⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨(R Z2574 u98 98),Z6520,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3733,(R (R Z7522 u34 34) u98 98),(R (R Z322 u8 8) u39 39)⟩,⟨Z1186,Z5152,Z1186,Z1186⟩,⟨(R u103 Z2021 103),Z5734,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2773,Z6774,Z2773,Z2773⟩⟩,⟨⟨(R Z561 u76 76),Z4194,(R (R Z7662 u88 88) u104 104),(R Z561 u76 76)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨Z2235,(R Z5998 u104 104),Z2235,Z2235⟩,⟨Z2965,(R Z6959 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4466 u127 127),(R Z7809 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1487 93),Z5438,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),Z6276,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3267 64),Z7174,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,(R Z7336 u88 88),(R u1 Z103 1)⟩,⟨Z1042,(R Z4732 u127 127),Z1042,Z1042⟩,⟨Z1823,Z5632,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R (R Z6560 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3795,(R Z7567 u88 88),(R u103 Z345 103)⟩,⟨Z1210,(R Z5189 u127 127),Z1210,Z1210⟩,⟨(R u45 Z2084 45),Z5775,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2802,(R Z6818 u88 88),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z589 12),(R Z4252 u127 127),(R (R Z7695 u34 34) u98 98),(R u12 Z589 12)⟩,⟨Z1395,Z5341,Z1395,Z1395⟩,⟨(R u60 Z2254 60),Z6058,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3009 60),(R (R Z6992 u34 34) u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z927,Z4527,Z927,Z927⟩,⟨(R u29 Z1503 29),(R Z5472 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),Z6379,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7212,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3613,(R (R Z7360 u34 34) u98 98),(R Z164 u8 8)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨Z1864,Z5666,Z1864,Z1864⟩,⟨Z2673,Z6631,Z2673,Z2673⟩⟩,⟨⟨(R u12 Z471 12),Z3876,(R (R Z7588 u34 34) u98 98),(R u12 Z471 12)⟩,⟨(R u93 Z1292 93),Z5225,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2162 u34 34),Z5838,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2846,(R (R Z6843 u34 34) u98 98),Z2846,Z2846⟩⟩,⟨⟨Z696,Z4326,(R (R Z7737 u34 34) u98 98),Z696⟩,⟨Z1415,Z5369,Z1415,Z1415⟩,⟨(R (R Z2294 u76 76) u124 124),Z6156,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R (R Z7043 u34 34) u98 98),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z969,Z4556,Z969,Z969⟩,⟨(R u93 Z1536 93),Z5504,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2491 49),Z6422,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,(R Z7240 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3460,Z7276,(R u65 Z29 65)⟩,⟨Z999,Z4666,Z999,Z999⟩,⟨(R u64 Z1621 64),Z5554,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2523 49),(R Z6486 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3696,(R (R (R Z7502 u34 34) u88 88) u98 98),(R u72 Z276 72)⟩,⟨Z1151,Z5133,Z1151,Z1151⟩,⟨Z1948,Z5712,Z1948,Z1948⟩,⟨Z2753,(R Z6756 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u12 Z522 12),Z4162,(R Z7640 u88 88),(R u12 Z522 12)⟩,⟨Z1349,Z5271,Z1349,Z1349⟩,⟨Z2213,Z5958,Z2213,Z2213⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6918,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4420 u127 127),(R Z7769 u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5408,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u109 Z2322 109),(R Z6248 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),(R (R Z7118 u34 34) u98 98),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,Z7321,(R u65 Z67 65)⟩,⟨Z1023,Z4703,Z1023,Z1023⟩,⟨(R Z1788 u39 39),Z5599,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2578 49),(R (R Z6536 u34 34) u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z329 72),Z3739,(R (R Z7526 u34 34) u98 98),(R u72 Z329 72)⟩,⟨Z1193,(R Z5164 u127 127),Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),Z5739,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2777,(R (R Z6796 u34 34) u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u12 Z568 12),Z4210,(R Z7667 u88 88),(R u12 Z568 12)⟩,⟨Z1380,(R Z5312 u127 127),Z1380,Z1380⟩,⟨Z2239,Z6006,Z2239,Z2239⟩,⟨Z2989,(R Z6971 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z900,Z4492,Z7821,Z900⟩,⟨(R u93 Z1491 93),(R Z5453 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7180 u104 104),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R Z7341 u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5067,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R Z5642 u127 127),Z1827,Z1827⟩,⟨(R u113 Z2617 113),(R Z6572 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3821,(R Z7571 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1219,Z5197,Z1219,Z1219⟩,⟨(R u109 Z2110 109),(R Z5782 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,(R Z6823 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4276,(R Z7707 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1403,Z5347,Z1403,Z1403⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6078,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3045,(R (R Z6996 u34 34) u98 98),Z3045,Z3045⟩⟩,⟨⟨Z931,Z4534,Z931,Z931⟩,⟨(R u29 Z1507 29),Z5477,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6386,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3319,(R Z7219 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3617,Z7377,(R u72 Z180 72)⟩,⟨Z1119,Z5097,Z1119,Z1119⟩,⟨(R Z1869 u104 104),Z5675,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2678 u124 124),Z6645,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z491,Z3881,(R (R Z7592 u34 34) u98 98),Z491⟩,⟨Z1307,Z5236,Z1307,Z1307⟩,⟨Z2175,Z5845,Z2175,Z2175⟩,⟨Z2850,(R Z6848 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z724,Z4334,(R (R (R Z7742 u34 34) u98 98) u104 104),Z724⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5375,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2300 45),(R Z6187 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7058 u34 34) u98 98),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z980,(R Z4586 u127 127),Z980,Z980⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7245,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3465,Z7290,(R u65 Z34 65)⟩,⟨Z1003,(R Z4672 u127 127),Z1003,Z1003⟩,⟨(R u80 Z1644 80),(R Z5571 u127 127),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2531 49),Z6498,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3710,(R Z7507 u88 88),(R u72 Z287 72)⟩,⟨Z1158,Z5139,Z1158,Z1158⟩,⟨(R (R Z1972 u98 98) u104 104),Z5718,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2762,Z6765,Z2762,Z2762⟩⟩,⟨⟨Z551,Z4171,(R (R (R Z7645 u34 34) u88 88) u98 98),Z551⟩,⟨Z1354,Z5280,Z1354,Z1354⟩,⟨Z2219,Z5980,Z2219,Z2219⟩,⟨(R u113 Z2933 113),Z6925,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4434,Z7784,(R u80 Z819 80)⟩,⟨(R u29 Z1473 29),(R Z5414 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z6256 u34 34) u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3206 u128 128),(R (R Z7128 u34 34) u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,Z7326,(R u1 Z89 1)⟩,⟨Z1030,(R Z4708 u127 127),Z1030,Z1030⟩,⟨(R u103 Z1797 103),Z5604,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R (R Z6544 u34 34) u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3759,Z7533,(R u103 (R u72 Z333 72) 103)⟩,⟨(R Z1198 u88 88),Z5176,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨Z2781,Z6803,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z575 12),Z4227,(R Z7675 u88 88),(R u12 Z575 12)⟩,⟨Z1385,Z5318,Z1385,Z1385⟩,⟨Z2244,Z6022,Z2244,Z2244⟩,⟨(R Z2993 u124 124),(R Z6975 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z907,(R Z4510 u127 127),Z7843,Z907⟩,⟨(R u93 Z1495 93),Z5458,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2361 109),Z6358,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7202,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,Z7347,(R u65 Z127 65)⟩,⟨Z1091,(R Z5072 u127 127),Z1091,Z1091⟩,⟨Z1837,(R Z5649 u127 127),Z1837,Z1837⟩,⟨(R u60 Z2648 60),Z6590,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R (R Z7578 u34 34) u98 98),(R u1 Z408 1)⟩,⟨(R Z1227 u8 8),Z5204,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2122 109),Z5797,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2829 103),(R Z6831 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4298,Z7716,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z5353,Z1407,Z1407⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6106,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R Z3049 u124 124),Z7004,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z936,Z4539,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5492,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6404 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3327,(R (R (R Z7228 u34 34) u88 88) u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3644,Z7386,(R u1 Z195 1)⟩,⟨Z1128,Z5111,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5692 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2682 49),Z6668,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z503,Z3886,(R Z7606 u104 104),Z503⟩,⟨Z1327,Z5248,Z1327,Z1327⟩,⟨Z2185,(R Z5852 u127 127),Z2185,Z2185⟩,⟨(R u64 Z2854 64),(R Z6857 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4352,(R (R (R Z7746 u34 34) u98 98) u104 104),(R Z746 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5380,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2306 45),(R Z6202 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3067 60),(R Z7083 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z986,Z4599,Z986,Z986⟩,⟨(R u29 Z1566 29),Z5521,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z6454 u34 34) u88 88) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3390,(R (R Z7251 u34 34) u98 98),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34074 ok34074)
