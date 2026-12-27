import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 1153051262549065832) (lf 57349)) (node (lf 12819226767) (lf 6420241643651337650206) (lf 12819226767) (lf 12819226767)) (node (lf 122059348295822) (lf 101165472776204) (lf 122059348295822) (lf 122059348295822)) (node (lf 2089201) (lf 1153029266142167052) (lf 2089201) (lf 2089201))) (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (node (lf 12282388631) (lf 9297942731852075089960) (lf 12282388631) (lf 12282388631)) (node (lf 1777753) (lf 90170356006948) (lf 1777753) (lf 1777753)) (node (lf 69826975162423) (lf 972878684514615316) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100615985488019) (lf 963880277192015907) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309039) (lf 9298077843139431333934) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 108862053679174) (lf 1843423) (lf 1843423)) (node (lf 14020088513050138345532) (lf 891813892295540772) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12282355881) (lf 117659421818926) (lf 12282355881) (lf 12282355881)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 891787497708060680) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244303) (lf 1062957276547874884) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 11216124835161333678120) (lf 7379508364282998194206) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16309182611) (lf 1130493675953225742) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792259289136) (lf 6051198666989325418510) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 13758734477) (lf 15033172003) (lf 13758734477) (lf 13758734477)) (node (lf 1116998273120780468) (lf 8855355982071061905448) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 136903762043081) (lf 108862053597232) (lf 136903762043081) (lf 136903762043081)) (node (lf 1144050661371592886) (lf 9076861015148939018260) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 5972860937) (lf 1144031961552699459) (lf 5972860937) (lf 5972860937)) (node (lf 1441187619047702576) (lf 8265042163909842763828) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821471) (lf 127553751547984) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 8560181053094384680996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637749925) (lf 105565330604086) (lf 15637749925) (lf 15637749925)) (node (lf 57729796874249) (lf 9150666036628746534988) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 1153029265873731592) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 140753059119208) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 11074183301) (lf 11074183301)) (node (lf 11363716799950764785700) (lf 8265042151815214858270) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098999269854691524) (lf 85222083657748) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 112434676557187077582389300) (lf 882783596853985294) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1433743) (lf 918821190502998046) (lf 1433743) (lf 1433743)) (node (lf 1548467) (lf 8855256905078282829868) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 107764488822852) (lf 1810643) (lf 1810643)) (node (lf 141303956300009) (lf 1044936278686892054) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14966579351) (lf 138549069316126) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 7527136373262611120182) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 1062977065811017832) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 9076861023945032040484) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15772016811) (lf 139650862661696) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 698136016694919176) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792478797) (lf 9076842994153359736840) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 1153049061109858372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1171591) (lf 3473789) (lf 1171591) (lf 1171591)) (node (lf 9002857885867424759956) (lf 9371954882630858309662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1130511268676403222) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1153049057485979662) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013723795) (lf 1080971124496269356) (lf 12013723795) (lf 12013723795)) (node (lf 4362575925) (lf 9371864818334892130348) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 891820488761327684) (lf 8389402717) (lf 8389402717)) (node (lf 9445854497302812360888) (lf 1153049058022850582) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758931077) (lf 9371954895824997842998) (lf 13758931077) (lf 13758931077)) (node (lf 15906709733) (lf 7305577260705321746440) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 140750776483888) (lf 3326211) (lf 3326211))) (node (node (lf 130303739125901) (lf 136353804124246) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1044920334828765192) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 7305649320498383061004) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293509) (lf 1044953867785797712) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 7895981169550786134046) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192777) (lf 891797947766325260) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114685615) (lf 972854491232206860) (lf 17114685615) (lf 17114685615))) (node (node (lf 11476787339) (lf 13087703092) (lf 11476787339) (lf 11476787339)) (node (lf 16577388695) (lf 7527136365566029725736) (lf 16577388695) (lf 16577388695)) (node (lf 5973401673) (lf 1062939682415673380) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538391) (lf 882786896194338836) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 118208171532423) (lf 963882476215304259) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341871) (lf 9371954891426951331886) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1044943975603830854) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513900345131228) (lf 1062950678135930916) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100067236446342) (lf 138550143057966) (lf 100067236446342) (lf 100067236446342)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807751488355205487820872) (lf 140746615554056) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 1044943977549987910) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 882790748645785614) (lf 16443400389) (lf 16443400389)) (node (lf 17248952553) (lf 828744804337893390) (lf 17248952553) (lf 17248952553))) (node (node (lf 9961448981879698046982) (lf 16107724912) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516157) (lf 9371909852132142661672) (lf 516157) (lf 516157)) (node (lf 136904298930377) (lf 118757658394672) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440393817) (lf 7305649325995941199894) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 153937533648904) (lf 92369580261406) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028272) (lf 9371846808334429126708) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821465) (lf 134150821412944) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002305) (lf 972867685371740196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 101716168319113) (lf 123157516910646) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 9372062994310682837068) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117024664621449384) (lf 9002902895471056437256) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359023) (lf 891820483728162884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3309943) (lf 1105927) (lf 1105927)) (node (lf 99517816152213) (lf 7896125284738862252062) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269451923604) (lf 891797948303196180) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104933028083) (lf 101164599869454) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671480967) (lf 1080971123556745246) (lf 10671480967) (lf 10671480967)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 12349300816) (lf 1827027) (lf 1827027)) (node (lf 136905775456441) (lf 8560172038198548529174) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15101075615) (lf 98967321215016) (lf 15101075615) (lf 15101075615)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 133056612303042) (lf 140754334580840) (lf 133056612303042) (lf 133056612303042)) (node (lf 9482770506747171700960) (lf 127555697705008) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 26941055131685) (lf 131954818023496) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679563) (lf 85221278351368) (lf 1679563) (lf 1679563)) (node (lf 68726792429645) (lf 6051171644292049518604) (lf 68726792429645) (lf 68726792429645)) (node (lf 3350935) (lf 1044943972181082182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 9298275992726942973982) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1130531059885998102) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298276040563618513076) (lf 675621313334919188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3556941829) (lf 900827139535339566) (lf 3556941829) (lf 3556941829)) (node (lf 8389107765) (lf 9150666019036560490540) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 972885282054144068) (lf 16980386013) (lf 16980386013)) (node (lf 9445854496202495295672) (lf 1153056754604359702) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905692598437) (lf 112161729380396) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504451858498) (lf 7527172407557188288576) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443613413) (lf 828744803935240200) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 134148203872304) (lf 3482023) (lf 3482023))) (node (node (lf 130304812884109) (lf 136354475212896) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062970472097464516) (lf 1098963530357309448) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 9002749775282748817420) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227975) (lf 1099005860212703312) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 62126769446959) (lf 9371720695450234617886) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271053890756680) (lf 1044920335097200652) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 1107962482066587660) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 13087801408) (lf 1155085) (lf 1155085)) (node (lf 136901614297269) (lf 7896107275837910876200) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120967257) (lf 1107975678689460260) (lf 8120967257) (lf 8120967257)) (node (lf 136905775308983) (lf 8560181044298291658772) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 963857191810515078) (lf 1117004870861127756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17114341567) (lf 9298276001523035996206) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 1098987171132375110) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 7969876235535350530084) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12215238790) (lf 109963242962996) (lf 12215238790) (lf 12215238790)) (node (lf 48933703852101) (lf 9372026963314640552008) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807751488355205487591464) (lf 972878683709308936) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408159) (lf 129754720993360) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3359083) (lf 4630814725) (lf 4630814725)) (node (lf 16308953267) (lf 9150404802561591132190) (lf 16308953267) (lf 16308953267)) (node (lf 14832836757) (lf 137998239399950) (lf 14832836757) (lf 14832836757)) (node (lf 16577896691) (lf 7231862345302922264590) (lf 16577896691) (lf 16577896691))) (node (node (lf 1215997190170861574) (lf 16913031292) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1007677) (lf 7084333445201925619756) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 129752774836272) (lf 1007709) (lf 1007709)) (node (lf 1693419988264583272) (lf 1153011674626949142) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1269899) (lf 100066161770526) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 8265105214304626065460) (lf 141300197728441) (lf 141300197728441)) (node (lf 827459) (lf 17181925456) (lf 827459) (lf 827459)) (node (lf 141304358904033) (lf 1107975676206120996) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1044936279962452104) (lf 139650191573046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 9372026971011221946454) (lf 128106595147913) (lf 128106595147913)) (node (lf 13355992207901063725098) (lf 1044909887320621064) (lf 13355992207901063725098) (lf 13355992207901063725098)) (node (lf 3244337) (lf 972885277557784644) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1543626759) (lf 1543626759)) (node (lf 134702859493557) (lf 9371864810638310735902) (lf 134702859493557) (lf 134702859493557)) (node (lf 48934106488855) (lf 140747891441684) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 1153029266276384782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1171593) (lf 1144021518340046878) (lf 1171593) (lf 1171593)) (node (lf 1466539) (lf 8265042159511796252716) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 138004280049768) (lf 1728715) (lf 1728715)) (node (lf 136905641238745) (lf 1153030366324899862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 352291) (lf 112161460944936) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 9371846809433940754486) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 1130538762238869612) (lf 7047258181) (lf 7047258181)) (node (lf 9482770504547611443392) (lf 891820483057057840) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 59926672416781) (lf 117661435084876) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663115) (lf 882790748243132424) (lf 1663115) (lf 1663115)) (node (lf 132507057873101) (lf 6051198665889813790732) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473729) (lf 140750776565830) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11342520455) (lf 3506559) (lf 11342520455) (lf 11342520455)) (node (lf 11437512784544503578646) (lf 7084324435803647606824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976533143) (lf 90170355744804) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827109511271) (lf 7305649324896429572116) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 8264961095818015064110) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 90165322580004) (lf 2072827) (lf 2072827))) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052551) (lf 9371846814931498893376) (lf 14430052551) (lf 14430052551)) (node (lf 16443547813) (lf 1153003977105915912) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 140751984590896) (lf 3211529) (lf 3211529))) (node (node (lf 1062952877763674252) (lf 138554572243056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097415308) (lf 140747891343368) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298240007368016167084) (lf 76971183046668) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3375433) (lf 140753326932048) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 62126769446953) (lf 8264925058224903012382) (lf 62126769446953) (lf 62126769446953)) (node (lf 1990867) (lf 1107970729880502284) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 1153040261258608652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11610988683) (lf 13690830915) (lf 11610988683) (lf 11610988683)) (node (lf 106115288703145) (lf 9298059825442386935848) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384969) (lf 12349300784) (lf 14564384969) (lf 14564384969)) (node (lf 140204310192311) (lf 1098959680724140052) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551422750854) (lf 1144026468625399884) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 8855256909476329340980) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 140750776918086) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884496544902398014) (lf 9076680879959936892964) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727112224777) (lf 131953475846196) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9150548943038434689100) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835899593) (lf 7305793433487435923464) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178789) (lf 1044953873154637912) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 7527136360068471586846) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482309) (lf 1098963530759962638) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 8560027918612425900046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671480967) (lf 878297595452440606) (lf 10671480967) (lf 10671480967)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 778267) (lf 135250333057072) (lf 778267) (lf 778267)) (node (lf 141303956300021) (lf 140747555078166) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10551960982613777399830) (lf 117658348077086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 9371954894725486215220) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1130533263338471512) (lf 942115) (lf 942115)) (node (lf 141304224751841) (lf 9076770951952484466724) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906121) (lf 9298276037806919712880) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925323) (lf 8560262102494514708488) (lf 1925323) (lf 1925323)) (node (lf 3359031) (lf 140750642348100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 103915996881045) (lf 9298122870339612098590) (lf 103915996881045) (lf 103915996881045)) (node (lf 103366625961301253300994070) (lf 85222217875478) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028021) (lf 1098956382189256718) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 1080956277062172707) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 9371846803936382615596) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 138005085356148) (lf 1663131) (lf 1663131)) (node (lf 141303956185273) (lf 140747555340310) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29139809902597) (lf 136350717116456) (lf 29139809902597) (lf 29139809902597)) (node (lf 112713432342661) (lf 9298077847537477845046) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 140754334695542) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 140750642249776) (lf 3219847) (lf 3219847))) (node (node (lf 90673421238059478307651596) (lf 138552156323916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162573) (lf 85221278613512) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 1153003977374351372) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178821) (lf 9003056051943247773766) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110512261111941) (lf 11274838056) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819308727) (lf 8264916056523206393896) (lf 12819308727) (lf 12819308727)) (node (lf 9076798002144061571222) (lf 882795697320525860) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440148023) (lf 81369229557780) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5838725143) (lf 918841539252813888) (lf 5838725143) (lf 5838725143)) (node (lf 4362592311) (lf 9371810776238875213870) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1107993270875504708) (lf 8523604055) (lf 8523604055)) (node (lf 2072701) (lf 1098968476816900132) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682631073957) (lf 100067235512366) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 963880284776317062) (lf 8855401031261475225664) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765))) (node (node (lf 1360121175547961386) (lf 139654889193596) (lf 1360121175547961386) (lf 1360121175547961386)) (node (lf 1827015) (lf 738675560435449868) (lf 1827015) (lf 1827015)) (node (lf 9298240007367613317292) (lf 1062950676525318156) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3178833) (lf 1153049062452035672) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3408215) (lf 9076897092324469669996) (lf 90117)) (node (lf 1564847) (lf 6715389548831227346974) (lf 1564847) (lf 1564847)) (node (lf 53331750395977) (lf 138001058463756) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734767) (lf 891789697402585100) (lf 17114734767) (lf 17114734767))) (node (node (lf 9597722763) (lf 13087653934) (lf 9597722763) (lf 9597722763)) (node (lf 16577388723) (lf 7379508369780556333096) (lf 16577388723) (lf 16577388723)) (node (lf 66526963769431) (lf 137999715794980) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826975031351) (lf 1044936278552674324) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 963880277192015939) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 9371864819434403758126) (lf 4228309023) (lf 4228309023)) (node (lf 17114603743) (lf 138001997496390) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 101166076264484) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11745435783) (lf 123156980039726) (lf 11745435783) (lf 11745435783)) (node (lf 40136939708425) (lf 9150503904843137646664) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 74772159791112) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260687) (lf 140750643200068) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 2483101701) (lf 2483101701)) (node (lf 11216124835161333661736) (lf 8264952079822667284510) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14564352197) (lf 85221681004558) (lf 14564352197) (lf 14564352197)) (node (lf 13577312604388730732592) (lf 828743704826249230) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552835717) (lf 15033172035) (lf 112711552835717) (lf 112711552835717)) (node (lf 1116994424628740264) (lf 9150503887250951602216) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101272265) (lf 138001997414448) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280234678) (lf 738672805482364950) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 153933104447496) (lf 1144031966183538774) (lf 153933104447496) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 8855337974269622157364) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 141302345474265) (lf 138004279394384) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002361) (lf 8707755005684329529380) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12416524425) (lf 109963377180726) (lf 12416524425) (lf 12416524425)) (node (lf 57730333745161) (lf 9298239989218691383372) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 891787498379329544) (lf 132506789159081) (lf 132506789159081)) (node (lf 3375405) (lf 1108015263054217324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3162487) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764785684) (lf 9150485867354883948574) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 990910679371776148) (lf 138001058529300) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 13724936103172250681396) (lf 78070694674446) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 96217938911371) (lf 918841536971112478) (lf 96217938911371) (lf 96217938911371)) (node (lf 1548459) (lf 9150404810258172526636) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 138001864130628) (lf 1810635) (lf 1810635)) (node (lf 141303956299993) (lf 1062950677196406806) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 7896071254737473241142) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1130533264412213352) (lf 1990891) (lf 1990891)) (node (lf 141303956250849) (lf 1153051257985663012) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15771984011) (lf 112163608428616) (lf 15771984011) (lf 15771984011)) (node (lf 1044953874296258696) (lf 698139315229851656) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68727060930637) (lf 1153049057083326472) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 9076861041537218084932) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 9150666011339979096094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 891797948437413910) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664461493) (lf 9076861011850404134926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 1135014320024813612) (lf 14161207443) (lf 14161207443)) (node (lf 4362575917) (lf 8265105209906579554348) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1130512371275055172) (lf 8389369933) (lf 8389369933)) (node (lf 9445854497302812229816) (lf 9076861016248450646038) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88255274414894044026257412) (lf 100067101294636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15369543813) (lf 9150666024534118629430) (lf 15369543813) (lf 15369543813)) (node (lf 16443580645) (lf 666607517010395144) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 118753162035248) (lf 3350935) (lf 3350935))) (node (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1130531058946473992) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 738667310071709708) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 1062968266563715152) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 8264916051025648255006) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513262256791060552) (lf 85221547048972) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1925295) (lf 1044912086343876620) (lf 1925295) (lf 1925295))) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 8855301938875533361192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901719) (lf 1130533259848810532) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538359) (lf 8560172037099036901396) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 118209782210711) (lf 963882483530252364) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341855) (lf 9150666020136072118318) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 1130531063107223622) (lf 2089183) (lf 2089183)) (node (lf 9445872513900345131196) (lf 140749837729828) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12215238824) (lf 139649654702126) (lf 12215238824) (lf 12215238824)) (node (lf 57730333745223) (lf 9371954905720602493000) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820840) (lf 882806691161735176) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 140750777417798) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 1130511268139532302) (lf 14161584277) (lf 14161584277)) (node (lf 141303419347177) (lf 675618014800035854) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1215988393071165446) (lf 16643981379) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 499763) (lf 8855446054063609479208) (lf 499763) (lf 499763)) (node (lf 1117015867454570696) (lf 138003205521456) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440295513) (lf 738672807629848598) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 253979) (lf 94568603549726) (lf 253979) (lf 253979)) (node (lf 175926223011888) (lf 8265060178308352278580) (lf 175926223011888) (lf 175926223011888)) (node (lf 1153045214564942040) (lf 138005084799056) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304358969585) (lf 1044925280483409956) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 128105521160357) (lf 131953610063926) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 9372081008709192351820) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 9076689871766028861448) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3457327) (lf 7969885260326791331908) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3342711) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573477) (lf 8855355976573503766558) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854576788) (lf 85222083919892) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16712114419) (lf 140749837549582) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745353871) (lf 1116979577060089886) (lf 11745353871) (lf 11745353871)) (node (lf 1564843) (lf 8855301941074556616748) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 16845832272) (lf 1827019) (lf 1827019)) (node (lf 136905775325369) (lf 1153029266813255702) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1843393) (lf 100066832859176) (lf 1843393) (lf 1843393)) (node (lf 11953940561512800755778) (lf 8855337975369133785142) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876069) (lf 1099008061853302892) (lf 1876069) (lf 1876069)) (node (lf 9482770506747171700928) (lf 129754720993328) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 33538393350181) (lf 136352864600136) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772262603) (lf 137997836484616) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 639588118269378572) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375425) (lf 1062958370958999622) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 65424633258007) (lf 9372062969021915398174) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415255) (lf 1062934734277804054) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 738671705970737172) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 918841538044854318) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 1810637) (lf 1130522266879852612) (lf 1810637) (lf 1810637)) (node (lf 1024123) (lf 101166076002340) (lf 1024123) (lf 1024123))) (node (node (lf 99517145063557) (lf 117659287601196) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027664485213765386246) (lf 8265042170506912530496) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676933) (lf 7305586267904576503816) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 135247849717808) (lf 3547567) (lf 3547567))) (node (node (lf 846771849111306380) (lf 138553498501216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 1130537656016338952) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 9076536751577721241612) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260743) (lf 1108013059601662032) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 6715398556030482104350) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716473473078755400) (lf 1062934733606715404) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 140746884251660) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 42334217674757) (lf 13422362659) (lf 42334217674757) (lf 42334217674757)) (node (lf 106115288719529) (lf 8265042157312772997160) (lf 106115288719529) (lf 106115288719529)) (node (lf 8120901705) (lf 1130538757407031332) (lf 8120901705) (lf 8120901705)) (node (lf 140204310421719) (lf 1153030366190682132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 963870386419851410) (lf 1135019264605519939) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819292335) (lf 9372062977818008420398) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1107994370387132486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2089087) (lf 8560172045895129923620) (lf 2089087) (lf 2089087))) (node (node (lf 1384489) (lf 112162266251316) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 9298276015816687157320) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 1044936277747367944) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440927) (lf 134152767570000) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 16308920467) (lf 9297978755151535980574) (lf 16308920467) (lf 16308920467)) (node (lf 16443449541) (lf 1130531059349127182) (lf 16443449541) (lf 16443449541)) (node (lf 16443662547) (lf 7305649321597894688782) (lf 16443662547) (lf 16443662547))) (node (node (lf 10671480971) (lf 17046683715) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 9150368781461153497132) (lf 516147) (lf 516147)) (node (lf 761883) (lf 138004547862576) (lf 761883) (lf 761883)) (node (lf 1693419988264583256) (lf 101165136478230) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 8855446060660679245876) (lf 17248559293) (lf 17248559293)) (node (lf 827427) (lf 1044953871208480856) (lf 827427) (lf 827427)) (node (lf 141304358904001) (lf 140748494864420) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 9298240000213807661152) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941739) (lf 1098953083654373384) (lf 1941739) (lf 1941739)) (node (lf 3375413) (lf 1044942872669454404) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 101716973625493) (lf 8265105202209998159902) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 140754333892628) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443662517) (lf 1153030365788028942) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155209) (lf 878296496611885096) (lf 1155209) (lf 1155209)) (node (lf 1466523) (lf 8855337969871575646252) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 129754721378412) (lf 2056403) (lf 2056403)) (node (lf 136905641238713) (lf 972859988790345750) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 417827) (lf 117659019165736) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 7896125297933001785398) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 140753327317100) (lf 7047258149) (lf 7047258149)) (node (lf 9482761497348356702400) (lf 107757508788272) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 59926403915789) (lf 123158993305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 666609716033650700) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506497) (lf 8560262136579375169606) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490004103) (lf 3539327) (lf 13490004103) (lf 13490004103)) (node (lf 1396180759362289686) (lf 7379472340983537303592) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 135804116066455) (lf 137999715532836) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511255) (lf 738671708118220820) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080563219) (lf 963877534721294388) (lf 2080563219) (lf 2080563219)) (node (lf 12685058221) (lf 9150404811357684154414) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 1130533261996294212) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 972867685371478052) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 138550008840236) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 7896125303430559924288) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 738665108900970504) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 140753058463792) (lf 3227913) (lf 3227913))) (node (node (lf 8707709974640019669132) (lf 139654083887216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663175) (lf 140754333794312) (lf 1663175) (lf 1663175)) (node (lf 8855504637150434525356) (lf 972854491231944716) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539273) (lf 140753863868496) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 873778601320824964) (lf 3473761) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11215908654132681343016) (lf 8855220868584682405918) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728659) (lf 140754333827084) (lf 1728659) (lf 1728659)) (node (lf 1657386792527921232) (lf 1153049057351761932) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 13758472331) (lf 13691805772) (lf 13758472331) (lf 13758472331)) (node (lf 136902151184565) (lf 9371846801737359360040) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 16845832240) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371822294) (lf 140747421122580) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1543675913) (lf 1080981565829988419) (lf 1543675913) (lf 1543675913)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 140754334302278) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1720444884831944766) (lf 1153029267752779812) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 57727649128457) (lf 136351522422836) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 9298122895628379537484) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 882780299124572168) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195173) (lf 1062968271664152664) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 64324987412501) (lf 7896071241543333707806) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 1107970730014720014) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157))) (node (node (lf 1171591) (lf 878307491057238046) (lf 1171591) (lf 1171591)) (node (lf 417819) (lf 8264952087519248678956) (lf 417819) (lf 417819)) (node (lf 680011) (lf 138005219033136) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 891813891356016662) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960982613777399822) (lf 123155906297886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 9150666023434607001652) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1130538760896692312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224751809) (lf 8707908128071660404772) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11611234443) (lf 131954281152576) (lf 11611234443) (lf 11611234443)) (node (lf 1044953874296258756) (lf 9372063014101892137072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1925291) (lf 8707836055084459556872) (lf 1925291) (lf 1925291)) (node (lf 3408183) (lf 8560262135479863541828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 134702322458773) (lf 9371909846634584522782) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 137998776008726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 140747018469390) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 138005219573878) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303956054201) (lf 8560262110191096102934) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 55528894341157) (lf 138549740404776) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 9371864823832450269238) (lf 15369576645) (lf 15369576645)) (node (lf 7852564549) (lf 630578719991365640) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 108857020432432) (lf 3227907) (lf 3227907))) (node (node (lf 90673421238059478307602444) (lf 139651667968076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 137997836746760) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 738667307924226060) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 1153049061244076102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490266249) (lf 13087604776) (lf 13490266249) (lf 13490266249)) (node (lf 12416639127) (lf 8855211866882985787432) (lf 12416639127) (lf 12416639127)) (node (lf 9076770979996205891734) (lf 1130511269615927332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69826975260759) (lf 972858889278455828) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5838921751) (lf 1080971125838446656) (lf 5838921751) (lf 5838921751)) (node (lf 4362592303) (lf 9150485876150976970798) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050675347548) (lf 1107975676205858852) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026915284316102788) (lf 105564793733166) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1153011673687425032) (lf 7986798663) (lf 7986798663)) (node (lf 3244301) (lf 107764488208452) (lf 3244301) (lf 3244301))) (node (node (lf 11142112670088899674126) (lf 7379454321087469649950) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 14966907023) (lf 1130493675819008012) (lf 14966907023) (lf 14966907023)) (node (lf 17114734827) (lf 140749837533196) (lf 17114734827) (lf 17114734827)) (node (lf 3211601) (lf 9076861052532334362712) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 1153056760375722092) (lf 90119)) (node (lf 1433743) (lf 7379472335485979164702) (lf 1433743) (lf 1433743)) (node (lf 62127843418185) (lf 882790748511567884) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974447) (lf 8707754992490189996044) (lf 1974447) (lf 1974447))) (node (node (lf 11476770955) (lf 12080021539) (lf 11476770955) (lf 11476770955)) (node (lf 12819292311) (lf 9297969753449839362088) (lf 12819292311) (lf 12819292311)) (node (lf 6510288983) (lf 1044925283906158628) (lf 6510288983) (lf 6510288983)) (node (lf 113038991888536552793096246) (lf 1062950677062189076) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782145171) (lf 963880284506996808) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341879) (lf 8265105211006091182126) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 972886381565771846) (lf 1827031) (lf 1827031)) (node (lf 141304224719085) (lf 972878685588357156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282306695) (lf 131953073193006) (lf 12282306695) (lf 12282306695)) (node (lf 48933703852103) (lf 9298077857433082495048) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129453998121) (lf 972852292208689160) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326223) (lf 108863999836230) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 8855247890182446678046) (lf 1466419) (lf 1466419)) (node (lf 16443449555) (lf 137998239137806) (lf 16443449555) (lf 16443449555)) (node (lf 16175177961) (lf 666610815545278478) (lf 16175177961) (lf 16175177961))) (node (node (lf 918828891447050372) (lf 15033983072) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1116998273120780456) (lf 9298077839840896450600) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16711950553) (lf 10402529328) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 828752501456273430) (lf 2039929) (lf 2039929))) (node (node (lf 1261056275651919880) (lf 1135039060579942512) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028284) (lf 9150485879449511854132) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305049) (lf 129752774836304) (lf 15101305049) (lf 15101305049)) (node (lf 141304359002353) (lf 9076689887159191650340) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15637881001) (lf 112162400469046) (lf 15637881001) (lf 15637881001)) (node (lf 99135754527527676485877828) (lf 9372026965513663807564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 7969885227341442498568) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391789) (lf 140753327554668) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740197) (lf 9298059819944828796958) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269854691476) (lf 882790749048438804) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724918087124272316468) (lf 972855590743572494) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222795) (lf 963857187447791646) (lf 11745222795) (lf 11745222795)) (node (lf 1548443) (lf 9297978762848117375020) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 108864000450630) (lf 2056413) (lf 2056413)) (node (lf 141303956299961) (lf 140749837615126) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1581215) (lf 94569274638376) (lf 1581215) (lf 1581215)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1099005862830047336) (lf 1925315) (lf 1925315)) (node (lf 141303956250817) (lf 12348686384) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1053937981860438154) (lf 117661166649416) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1044953874296242312) (lf 738675560167014408) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 9076861008551869251592) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 1153051260133146692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 9002857884217955877012) (lf 9298239963929923944478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 137998776270870) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549813) (lf 675621311187435540) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 8855446056262632734764) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 107762542051396) (lf 1843421) (lf 1843421)) (node (lf 9187586568371679461560) (lf 1153051257046138902) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 99517413531813) (lf 105564659515436) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 9298239977124063477814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 8559955857719852957704) (lf 15638241477) (lf 15638241477)) (node (lf 3416479) (lf 127550328799280) (lf 3416479) (lf 3416479))) (node (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 1062934733338279944) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 7969732107153134878732) (lf 132507057627309) (lf 132507057627309)) (node (lf 3162439) (lf 1108004263508508752) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 8855211861385427648542) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513271052884082760) (lf 137998105182220) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2089135) (lf 1062926485121794060) (lf 2089135) (lf 2089135))) (node (node (lf 13624500363) (lf 13087719478) (lf 13624500363) (lf 13624500363)) (node (lf 106115288719541) (lf 9150449844055423057960) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 1098968479434702884) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204444672215) (lf 1153029266679037972) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782145159) (lf 1080976068271767619) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953575607) (lf 9298239972726016966702) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 1062958374113345606) (lf 1826975) (lf 1826975)) (node (lf 9445872513900345000124) (lf 7305793448880598712356) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11678318726) (lf 100067638165556) (lf 11678318726) (lf 11678318726)) (node (lf 48933166964745) (lf 9150666034429723279432) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807456308923179341512744) (lf 891813890416492552) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424537) (lf 118759604551760) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 8264961087021922041886) (lf 16308936883) (lf 16308936883)) (node (lf 14832836805) (lf 891797947900542990) (lf 14832836805) (lf 14832836805)) (node (lf 140753663525096) (lf 738668407435853838) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1215997189164187654) (lf 16644595832) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499755) (lf 9298167911833444024360) (lf 499755) (lf 499755)) (node (lf 778333) (lf 127553751547952) (lf 778333) (lf 778333)) (node (lf 66528306077785) (lf 7969732112650693017622) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 8855355988668131672116) (lf 17248559295) (lf 17248559295)) (node (lf 843877) (lf 138005219033168) (lf 843877) (lf 843877)) (node (lf 141304358969569) (lf 1062939679261327396) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128104447385737) (lf 136351656640566) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906183) (lf 9298167937122211463254) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020815994978472) (lf 1153030365385375752) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506479) (lf 8560181070686570725444) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 9150503881753393463326) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 882783597659455502) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9597722761) (lf 1116999920575774750) (lf 9597722761) (lf 9597722761)) (node (lf 1564827) (lf 7527172396562072010796) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 138003206307928) (lf 2056415) (lf 2056415)) (node (lf 141303956283625) (lf 891795194960723990) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15033958558) (lf 105564391079976) (lf 15033958558) (lf 15033958558)) (node (lf 11953832472922519257092) (lf 9150485880549023481910) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 1130537662727225452) (lf 7315726437) (lf 7315726437)) (node (lf 9482770506747171569856) (lf 134152767569968) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 26941055082509) (lf 138551887888456) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 101165472743432) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 7969633027961332547596) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3408193) (lf 1098987168514834502) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 1396149973036711958) (lf 9372080983420424912926) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 118211661586583) (lf 140747891458070) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827109511283) (lf 828752501322055700) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12147925125) (lf 1080971124630487086) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 9372080991117006307372) (lf 12953559221) (lf 12953559221)) (node (lf 2072797) (lf 1044942876092203076) (lf 2072797) (lf 2072797)) (node (lf 1040507) (lf 882795691481890852) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736542807803314182) (lf 8855337980866691924032) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676901) (lf 675614716265152520) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 17180524592) (lf 3383707) (lf 3383707))) (node (node (lf 1062952877763674276) (lf 139653010145376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1107970729612066824) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104127393965) (lf 101164465389580) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293511) (lf 140753058463824) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 62125695672361) (lf 7379481342685233922078) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 1130533258238197772) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 8560262104693537964044) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1207006482449645572) (lf 13422362691) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 136902151184567) (lf 8855337967672552390696) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987498056) (lf 140748495478820) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140204310421687) (lf 972858889278717972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 963870385950048390) (lf 1135019269370642508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819292319) (lf 9372080992216517935150) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1130538759688732742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141406) (lf 8707745998485074772004) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 26940786647049) (lf 117659824472116) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 9372062992111659581512) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803301) (lf 1062950676256882696) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 135252279214160) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177462849682) (lf 9371765731446508404766) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564237461) (lf 1062934733740933134) (lf 14564237461) (lf 14564237461)) (node (lf 16577880275) (lf 738668409583337486) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 17047249022) (lf 11745222795) (lf 11745222795)) (node (lf 516123) (lf 9371729710346070769708) (lf 516123) (lf 516123)) (node (lf 778315) (lf 134150821412912) (lf 778315) (lf 778315)) (node (lf 1693419988264484952) (lf 82468741185558) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10551816850382935736334) (lf 109961766567966) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248559289) (lf 9150593965840568942644) (lf 17248559289) (lf 17248559289)) (node (lf 843811) (lf 1130531064315183192) (lf 843811) (lf 843811)) (node (lf 141304358772929) (lf 8560262117887677497380) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3154485291) (lf 112163071557696) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 9372063005305799114848) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 1107960283043332104) (lf 15906726091) (lf 15906726091)) (node (lf 3391797) (lf 1098986069003206724) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 134702591025317) (lf 8855401012569777553438) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 738675561106538518) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104933028069) (lf 972855590743834638) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9530605704) (lf 900812289282998307) (lf 9530605704) (lf 9530605704)) (node (lf 2056371) (lf 9150485875051465343020) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 138004548485228) (lf 1728667) (lf 1728667)) (node (lf 136905641107641) (lf 1044917583902015510) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 123156577386536) (lf 1351717) (lf 1351717)) (node (lf 13758963909) (lf 8855355989767643299894) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 140754334613612) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 972885277557686320) (lf 3162371) (lf 3162371))) (node (node (lf 90673421238059478307651620) (lf 131955086458956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 891797947497889800) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 6051207673089068548108) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 8707836089169320017990) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520453) (lf 10603749406) (lf 11342520453) (lf 11342520453)) (node (lf 1396180759832092694) (lf 7527046293573482151976) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 9076798002144061571270) (lf 101166076878884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511223) (lf 8560027921910960783380) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5838659603) (lf 963877534855512118) (lf 5838659603) (lf 5838659603)) (node (lf 16980091061) (lf 9371765740242601426990) (lf 16980091061) (lf 16980091061)) (node (lf 8523620447) (lf 1098986071620747332) (lf 8523620447) (lf 8523620447)) (node (lf 2056435) (lf 1044925280483147812) (lf 2056435) (lf 2056435))) (node (node (lf 125906229436549) (lf 139649520484396) (lf 125906229436549) (lf 125906229436549)) (node (lf 118210990497927) (lf 9150503900445091135552) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 828752500516749320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293449) (lf 1108015258624950320) (lf 3293449) (lf 3293449))) (node (node (lf 1062952877763625100) (lf 138555109113976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 698139315498287116) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007368015970476) (lf 140746883989516) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391821) (lf 140753998102608) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 11216124826914795126824) (lf 9150368773764572102686) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16309215443) (lf 698140415144149006) (lf 16309215443) (lf 16309215443)) (node (lf 1657386792527921200) (lf 9076861010750892507148) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 11610988677) (lf 14362001475) (lf 11610988677) (lf 11610988677)) (node (lf 136901614280873) (lf 7896125290236420390952) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509769) (lf 107762541953072) (lf 123709622509769) (lf 123709622509769)) (node (lf 1144050661371822262) (lf 8560262109091584475156) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 5972877333) (lf 1117010363385823299) (lf 5972877333) (lf 5972877333)) (node (lf 17114325151) (lf 7379562419573154644020) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401323098192) (lf 118757658394704) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249067255) (lf 891802891542118436) (lf 17249067255) (lf 17249067255))) (node (node (lf 12416524453) (lf 138550545711156) (lf 12416524453) (lf 12416524453)) (node (lf 57730333810761) (lf 8855446073854818779212) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108474212521) (lf 7969876220142187741192) (lf 128108474212521) (lf 128108474212521)) (node (lf 3227941) (lf 140751985377368) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 8855301933377975222302) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443482261) (lf 698140415546802196) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867061) (lf 9002749776382260445198) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745353871) (lf 900806791725080606) (lf 11745353871) (lf 11745353871)) (node (lf 94905178124558540946620442) (lf 7527091331768779194412) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 17181138992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775554777) (lf 101165136740374) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671546511) (lf 131951999451166) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 9372026952319524274228) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 140751984877656) (lf 1925349) (lf 1925349)) (node (lf 141304224686305) (lf 9076843009546522525732) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15772000427) (lf 136352327729216) (lf 15772000427) (lf 15772000427)) (node (lf 972888033719779464) (lf 9372081028500401651824) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 8707836088069808390212) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 8855446048566051340318) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215052822) (lf 138001058545686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641205941) (lf 8707836058382994440206) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013707411) (lf 900814488306475052) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 8855355984270085161004) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 17181376667) (lf 1810525) (lf 1810525)) (node (lf 136904835801273) (lf 9076770944255903072278) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88255274414894044227608610) (lf 139649252048936) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490495621) (lf 8265105215404137693238) (lf 13490495621) (lf 13490495621)) (node (lf 7852564517) (lf 666607514862911496) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 1044943972181000240) (lf 3293443) (lf 3293443))) (node (node (lf 95119232770189) (lf 123159664394326) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947140) (lf 972862740790706184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823949) (lf 828752500785184780) (lf 132507057823949) (lf 132507057823949)) (node (lf 3227973) (lf 9076861042636729712710) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900812293645844612) (lf 11543273516) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16577405111) (lf 9297933724652820332584) (lf 16577405111) (lf 16577405111)) (node (lf 9076798002144061472918) (lf 891802896575283236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260727) (lf 891813891221798932) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47832447049751) (lf 1144021520621748288) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592287) (lf 9298059828740921819182) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 140750642962500) (lf 8523603999) (lf 8523603999)) (node (lf 14020088513050675347516) (lf 140748494602276) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026919682362613892) (lf 109962840309806) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120453701) (lf 9150666030031676768320) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 101164196954120) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 972885284000301124) (lf 3162383) (lf 3162383))) (node (node (lf 1433771) (lf 7527028273677414498334) (lf 1433771) (lf 1433771)) (node (lf 1630351) (lf 85221546786828) (lf 1630351) (lf 1630351)) (node (lf 1974507) (lf 882782498147827724) (lf 1974507) (lf 1974507)) (node (lf 3244369) (lf 1153051261475323992) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 7527046288075924013086) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192781) (lf 1130511268005314572) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089195) (lf 1153030365653811212) (lf 2089195) (lf 2089195))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 16577454263) (lf 9297978760649094119464) (lf 16577454263) (lf 16577454263)) (node (lf 66526426882121) (lf 1130531060825522212) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204444672243) (lf 140749837598740) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100615985488007) (lf 1080973874818842696) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228243487) (lf 9150593962542034059310) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130522267014070342) (lf 17114587351) (lf 17114587351)) (node (lf 141304224653501) (lf 1044936279626416164) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282355847) (lf 136351119769646) (lf 12282355847) (lf 12282355847)) (node (lf 57729796874311) (lf 9150548940839411433544) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1044909887320358920) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277079) (lf 972886383511928902) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 9371756724247253647390) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 101165472792590) (lf 14564352149) (lf 14564352149)) (node (lf 17248952557) (lf 6051207674188580175886) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 16107044931) (lf 1171471) (lf 1171471)) (node (lf 1116998273120764072) (lf 9371864816135868874792) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16711885001) (lf 16844980272) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 7231862349700968775702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 153937533648916) (lf 1144046259834699888) (lf 153937533648916) (lf 153937533648916)) (node (lf 1441187619047702576) (lf 9298059832039456702516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17248821469) (lf 138004547862608) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002337) (lf 1153030367264423972) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15637749897) (lf 117659958689846) (lf 15637749897) (lf 15637749897)) (node (lf 119310502125765) (lf 9298276018015710412876) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117024664621449416) (lf 8560181037701221892104) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457325) (lf 140753864425588) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7231862348606289805445) (lf 3277175) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 9371846796239801221150) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070428668052) (lf 1130511268542185492) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13724936103172250566708) (lf 140747018207246) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 96217938911367) (lf 1080950779504255006) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056381) (lf 9371765739143089799212) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 138001998348358) (lf 1810587) (lf 1810587)) (node (lf 136905775456473) (lf 882787995705966614) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1843359) (lf 95668786282536) (lf 1843359) (lf 1843359)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (node (lf 141303956119745) (lf 118759604551728) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 1130493675550572552) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 1153051256106614792) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 972886377069412422) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 9372026940224896368670) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 1044920335768289302) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 828744804740546580) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 878307492130979886) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 9298167914032467279916) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 138001863278660) (lf 15101305037) (lf 15101305037)) (node (lf 9445854497302006923448) (lf 1153055655092715542) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 95119098552453) (lf 109962706092076) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 9372080996614564446262) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 675614714117668872) (lf 15638241445) (lf 15638241445)) (node (lf 3449251) (lf 129749620490288) (lf 3449251) (lf 3449251))) (node (node (lf 130303739076749) (lf 131956428636256) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 8560027917512914272268) (lf 139104127590605) (lf 139104127590605)) (node (lf 3211591) (lf 140751984590928) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 62125695688745) (lf 9297933719155262193694) (lf 62125695688745) (lf 62125695688745)) (node (lf 1513271053890756684) (lf 972862741059141644) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139654084772014) (lf 1098955282677628940) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107974313) (lf 7527172394363048755240) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510288969) (lf 1130537657895387172) (lf 6510288969) (lf 6510288969)) (node (lf 140204444672183) (lf 891794095449096212) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 819742003734659206) (lf 1080976073842098252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953575599) (lf 9372026949020989390894) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 1130533262130511942) (lf 17114587295) (lf 17114587295)) (node (lf 9445872513899808129212) (lf 882795692287361060) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12215189638) (lf 105565196386356) (lf 12215189638) (lf 12215189638)) (node (lf 57729259986953) (lf 9298239987019668127816) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 101164197216264) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359007) (lf 127555697705040) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 8855256897381701435422) (lf 12282388627) (lf 12282388627)) (node (lf 16443482329) (lf 85221681266702) (lf 16443482329) (lf 16443482329)) (node (lf 7986913395) (lf 828752500919402510) (lf 7986913395) (lf 7986913395))) (node (node (lf 1215997190170861578) (lf 16912449603) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 499739) (lf 9150666016837537234984) (lf 499739) (lf 499739)) (node (lf 761939) (lf 138004279394352) (lf 761939) (lf 761939)) (node (lf 13872496543863466164312) (lf 8560027923010472411158) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269907) (lf 98966650126366) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 9150503893848021368884) (lf 12953559225) (lf 12953559225)) (node (lf 942181) (lf 17181139024) (lf 942181) (lf 942181)) (node (lf 141304358969537) (lf 1098968476817162276) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 128105521160329) (lf 138550679928886) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125705) (lf 9150666042126304673878) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117024664621220008) (lf 972852292208951304) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3211569) (lf 1153030369411907652) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 103916265447573) (lf 9298077834343338311710) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 1062934734143586324) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 7969876223440722624526) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171597) (lf 1144001175226966046) (lf 1171597) (lf 1171597)) (node (lf 2056383) (lf 7896107278036934131756) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 127555698122856) (lf 1826971) (lf 1826971)) (node (lf 141303956283577) (lf 8560181045397803286550) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 303139) (lf 109962437656616) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9298059833138968330294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1108015261108060268) (lf 7852597349) (lf 7852597349)) (node (lf 9482770506746634698944) (lf 17181376560) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 59926672416805) (lf 139651399532616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925323) (lf 138001058430984) (lf 1925323) (lf 1925323)) (node (lf 139104396091627) (lf 1152999579327774732) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 1107994367903793222) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205152082650513412) (lf 3473791) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1396180759832092722) (lf 6641602578033813061672) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 135804116164759) (lf 140754333909014) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440377431) (lf 7231862348601457147924) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 98966046916740) (lf 1135014320159031342) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 16980353229) (lf 1130531062973005892) (lf 16980353229) (lf 16980353229)) (node (lf 1007723) (lf 891802890870849572) (lf 1007723) (lf 1007723))) (node (node (lf 125905424130181) (lf 131952938975276) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 9150485886046581620800) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 8559964864919107715080) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 1062968266563715120) (lf 3178761) (lf 3178761))) (node (node (lf 1062944631225090188) (lf 136355548954736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167116) (lf 891789696731316236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342663) (lf 1108015258624950352) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 7527055295275178770462) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761491) (lf 1098963530625744908) (lf 1761491) (lf 1761491)) (node (lf 62129722499121) (lf 8707836057283482812428) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887797121270128132100) (lf 13423370312) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136901614297257) (lf 9150485872852442087464) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272279) (lf 140754334023716) (lf 15101272279) (lf 15101272279)) (node (lf 135805995245751) (lf 1044916484390387732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 963870386419851398) (lf 1144026463994478659) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325175) (lf 8264961099116549947444) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 140750777180230) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1720444884832141374) (lf 9002893903664964468772) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 57727649128485) (lf 123157382692916) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 8855401037858544992332) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789388457) (lf 140749837500424) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522847) (lf 17181376592) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 7379562407478526738462) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 1130533258372415502) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 7969732108252646506510) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171595) (lf 878296495940796446) (lf 1171595) (lf 1171595)) (node (lf 1007679) (lf 7379508371979579588652) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 138005084799024) (lf 1007711) (lf 1007711)) (node (lf 1693419988130267224) (lf 972859988790083606) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10551960965571011592206) (lf 112160789856286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 9298167918430513791028) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942187) (lf 1062968269717995608) (lf 942187) (lf 942187)) (node (lf 141304224751857) (lf 8707836070477622345764) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 7181033515) (lf 117660629778496) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 9372081019704308629600) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 140746615816200) (lf 15906726059) (lf 15906726059)) (node (lf 3424565) (lf 1107993268392165444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 134702591025301) (lf 9150548917749667250206) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 1130493676490096662) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 1044913185855504398) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 918841537642201128) (lf 1204243) (lf 1204243)) (node (lf 1400987) (lf 9298059827641410191404) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 134152767889524) (lf 2056395) (lf 2056395)) (node (lf 141303956185305) (lf 1107967979624726550) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29140078370853) (lf 131952670539816) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 9150503894947532996662) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 140754334679156) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1044942872669356080) (lf 3195139) (lf 3195139))) (node (node (lf 90673421184014633310388236) (lf 136353133035596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 1130512367248523272) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 675616915288408076) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 1153040265150922822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490004101) (lf 13087522846) (lf 13490004101) (lf 13490004101)) (node (lf 12416639155) (lf 7895981175048344272936) (lf 12416639155) (lf 12416639155)) (node (lf 8191327264458147414166) (lf 138001058660388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440279127) (lf 101165002260500) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 16980091053) (lf 8855301942174068244526) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 1130537660042870852) (lf 6510338079) (lf 6510338079)) (node (lf 2056427) (lf 1062939679261065252) (lf 2056427) (lf 2056427))) (node (node (lf 810742502202318980) (lf 98967723868206) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14430036103) (lf 8265105220901695832128) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 738665111048454152) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 140753326932016) (lf 3326217) (lf 3326217))) (node (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 1663119) (lf 698140415009931276) (lf 1663119) (lf 1663119)) (node (lf 9298226494919463764140) (lf 101164465651724) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490125) (lf 8707908156658962727000) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 11216124835161333678124) (lf 9371729702649489375262) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 738675560569667598) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527724592) (lf 1153051256375050252) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 13758472325) (lf 14362894422) (lf 13758472325) (lf 13758472325)) (node (lf 136902151184553) (lf 8265060171711282511912) (lf 136902151184553) (lf 136902151184553)) (node (lf 136904298930391) (lf 138001863180336) (lf 136904298930391) (lf 136904298930391)) (node (lf 1117028513516011702) (lf 1153049057888632852) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 5972877321) (lf 1117010368419266646) (lf 5972877321) (lf 5972877321)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 138003205521488) (lf 15101321433) (lf 15101321433)) (node (lf 17249067231) (lf 7969885242734605287460) (lf 17249067231) (lf 17249067231))) (node (node (lf 11342749833) (lf 139650057355316) (lf 11342749833) (lf 11342749833)) (node (lf 48933703852041) (lf 9298167931624653324364) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905372803273) (lf 8560172030501967134728) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 1062977067757174888) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 13221601413) (lf 13221601413)) (node (lf 11363464594523139899412) (lf 7527172388865490616350) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16443285653) (lf 738675560972320788) (lf 16443285653) (lf 16443285653)) (node (lf 13724936103172250681444) (lf 9076536752677232869390) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1302671) (lf 900827138461597726) (lf 1302671) (lf 1302671)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 17181925424) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 972878684648833046) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12819095703) (lf 136350046027806) (lf 12819095703) (lf 12819095703)) (node (lf 680003) (lf 7379562420672666271798) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 140754334449752) (lf 1990885) (lf 1990885)) (node (lf 141304224686273) (lf 1153049058962374692) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11745452171) (lf 138551351017536) (lf 11745452171) (lf 11745452171)) (node (lf 1044945627757707400) (lf 698134917183275016) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 9003056017858387312648) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506487) (lf 1153040265016705092) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 9298167906335885885470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 882790749182656534) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114357) (lf 1153040261392826382) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161191059) (lf 918841537910636588) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9150503889449974857772) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 17181925560) (lf 6510321741) (lf 6510321741)) (node (lf 9445854497302812360920) (lf 1153040261929697302) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88255274378863047984037892) (lf 95669054717996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369609413) (lf 9298167919530025418806) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 828743704423596040) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 1062958370958917680) (lf 3318163) (lf 3318163))) (node (node (lf 130303739125925) (lf 131955757547606) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1130522262853320712) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 7231862344203410636812) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 1153051260267364422) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 13087637548) (lf 1138699) (lf 1138699)) (node (lf 135802102669463) (lf 8264925063722461151272) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1130512369127571492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 101165002522644) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 84023517546408279781031942) (lf 918844288233209928) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523358271) (lf 8265060175009817395246) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 140754334285892) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675216444) (lf 882806693040783396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026919682631049348) (lf 112161863598126) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166964805) (lf 9372026958916594040896) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 882780298319101960) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211535) (lf 1044942878038360132) (lf 3211535) (lf 3211535))) (node (node (lf 11745452175) (lf 9297915704756752678942) (lf 11745452175) (lf 11745452175)) (node (lf 1826959) (lf 137998104920076) (lf 1826959) (lf 1826959)) (node (lf 16175161519) (lf 7969876222341210996748) (lf 16175161519) (lf 16175161519)) (node (lf 3342673) (lf 9076861061328427384936) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p37048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c6298852d0eee1f243f7836f089a11448bc436b9e56459c1b55195875216aa8b3d19922cd1d7e3af87e0908721544215167a32a459a8cfc3a9233b15942d65195a32a064c1d69174a33718140c65199a2fe3c0a8cacf1d03263c0c027833b2116063c755827d1e6244e43f388570fb646548cbc11f1e51465619d916d023645c47395193802a02928c8c3fd1c69463e1d485a6a31b09f40c7518b8dba3c0a8c4c5611e0606942d491878c563cca8bcc69f05123aaa1b5cf2b22f20daa8c2c3392301460e23884daa30300941a85179a2f2459a8bfc6d91e6545f60e082dca1bb43743ed517b804a45228bcc3ad22f23c0c36e81a5152d45e63528f0322ef06948bac18d22e718142d7436b9e563c748b38f2b22da0dac798857b21ad45c621a83511e1d0dae027916d00de1ddc3e487ef0d8e0dac13e8f0286d70cec799871d0d4211341b5516f8e3a1a828b6c025004239cc8b5c4351e1d45a63148f32a2cf3ca4781908b023e3aaa8b2c33b0af6113c1b75163882e11fa8b0c5290955455e8ab84aaa2bf0484739515da0961f9a89fc857227d456e36d8f32a2b3132c1f450fba1f61f628abc5291e65455638e90f122a7150c307434f804a0d3a8a8c46508c2136a8a7d14b0b1d45361b6914ba18a209a8a4c3390ab60d428a3c7770f921fbc1b6447d86760daa23dc47b099211f28a2c41708f1450e31891418ade152289fc7db06a144f61bd83a70b1e1544787513b8046007c6f151398af611541b751378076005404290eb05b944d64098774a267016403e513180ba0de2897c5630da216b2896c5630da616b2895c0510102001a894c03700ba01f23c0c8450f01449e2a3912588d20de2891c00b0012043a890c0090221447e31886bf0d3d1e1e41a8786a23b1a34347811284cf05ac076826384ce0b04131511b82561bb427a830b0e32403409c51198a0a0dc423a511780d2063a08bc4c5097e0c5c3904113822e00440895115807a05da889c3c9080117e606d80ee8beb17e429e85f4907b21843d3c83d0f4d44462bc858ea21f06d40fd510d8ae605fa885c42b09b544262d9860ea20f18c433451058ade19a2881c31506320642880c0db022143fe29e860ea1f343e47c7501983f61bb480c50fd8f9220ba87dc8550fca0db20afc14f0052074c0af50f99f1a1ab47c950f78de61bc43a647c790e60af43eb87c6a1eb09c4879c86d0f7b21443de50f18e3a1a72877c69d0d360a2423b50ed883218e2875c24701dd43a60dd801aa1cf1c7430750d7809e435a1b6c33b06d920fe41a883ea1cb08a416e50e38a021002870c1a321bf016c0c6479b80de1e6c86ec8570ee1436e41587b1908a1ec286cd0c50ff1435e19d836d21ab01bc3f290d390aa1dba868c3a1070e2f5a867c5490dea18d426d50cd8766169a42dc14f208e058a427c2fb06451d9642d8765102e145a3b3c767109d432e17286fca1930ce41a750c786760da2862c8550fc9430e26384d907d543060a7815e8dfb1bac37e46fb8dd61bea85fc6eb05d21bf285cc6f5217142f619c855107260d3a85dd0510f3942e631984daa16f15441cb858ea16b199438650b389d60d541f550b18de6141c34c8720a15f04ac18180f7027142b62cf862ca0fb0bec83e50ab8cc2193c2a450a98dda19cc38a50a785d6172c38050a58a320c9c851c81d103e1f4a387c6f30622140c39a872105e213a438785b32131428637884ed0cae1c4241cc4e30b8620e284fc45b213b20143c9509b89de1c3a84cc6f10e1a1c3c84bc6310ad2152284ac0370ae209540d4817c8eb3001c3ac8756a1271bcc3438721099218e2848c5190e36423e43388148f1b21443c6508d8ace06842d5508b84f606940c750898aa6057a843c4290872136a842c5630b51420e11882dca10313ac1f6507f8cbe1b9283ec2e5064d3e567c68f8f0d563e5283dc015022141e61a08045003541de20b84da908313ac26d475f8ebe210283ad06f105141ce2b9804506c941c640987e0a0df215c3cd47a181ba0b723b1c7630f41023e098808ea0db410c1a8480d906a2032835c7050ea541a6273905d87920faa3c7d05d0f1d419e83082dc8edb1e3c3b688150a3141962b685f2a0c73ae419a8eb2a0c30384087505f81b6043a82ec8691029416e0b381eaa0b313ac2215057a092146282ac4170891414e3ee9051908a1dea419c8451065413e27482f5209b1bc4387504b90ae1f6a400c86910011e9642e87a4a093404c40b4807903e201a402c7671009411e3f088130f3d4116177903690171f6c42b880aa0871f6c42b8828a08318f417486fea07f160c0ab8ef4a07b16cc2f8503b8ac6169a41dc30b14551da63b4883aa073219c42c5037837207c281ac6f105ee17b438850338b061882818c2f9203540be80f8324a05b059417981ea8f6b21743da502b868a0d1c26d50298b8a0762813c2292045409617289cca04706e417982dca0431bac31e83230dfa407e80987cca03b1db4400845aa037089c13847d586560ca23b5c76b0fa9406638d886f0f5720f43d547a990d21ea280bc0db0035405620b84449073187c38088392027217442d50118f96403e434878ea01b21c43cac81f0f29219e4348866a0170bcc0f65009864e0cae43388690f950ca619582a90651147609584f705fa04e228dc51d095a146a803c2f90651) (ReplayFast.packedGroup 6 0x112e13d844aa2c30a240c7515f8a0a11e28adc1f70159455e342852f0b1144f60fb8113026602c289dc27d0d960a9289bc27d0315447e07980aaa2171b6c8b04351867215441a8446586761192835c43b221535de19c8551227d1f9619c855123011f6e2a78f2f0aa210cc787407f80fe3bc23bec71d0d350d3e0328289032104fe2bc836c80ff3c0c6bb834f0fb611343f28f1d0686091c1d1819b19063204034811f1d5611cc13d8f31032215dc35581f7024239cc06d905f026604fc09e8e35009601fc037801d2276006c89b824f0bf101fe12387770ede1f2442a882f0efa42dc0548f0f00fe010c00d47e5848e0e8c0cd833b0af2013c1b787ed0fca204c42a882d0ede1f848b38f2e8fc3153c35691108fb735dc1a78f0322be047c755806522ed1196228836e869f3ca41a7915b1e050d3e2328f291aee091c1a7839b1e1e1f6c23491c68fb73ca41a7837b22ad0d3e2328f291aee1f84739834f08d247121a7cd771e5241ac23287e11ce63c0c8e98021048e066c08d8eab22ae1f6c798806f0ee20d3c3bb47db80ce46bc13f832f0546045488f80e104c90d3e42b87c90fb620bc1a747e188ca3ca48358d77048e066c78187e108ce11a47988eab0aee01348ea8a9722e244f28eac2470d4e3cbc7998257066a0a9a3f0cf291e0611943f08d76a2ef036c13d8114869f091c0cd83a722ee3c3c1e983390aa20d3a8b8d171074e3c3a8e9c04d1d56466613d9116a29b021c26d44659e5235dc123819b1e3a0e3c2328f030d961b547988f2f229a153c3539110a29b013c123838f0af24532232d06b1e061194755916b80ca454613d818e88cb3c746bb804f08ca046c739849922d511967818f1d1aee091c2be91991d5611948a883bea33335dc123857d023639cc8bf9156a1a716d426d506b848e15f40d8915b048e15f40d88d77033641ac755806504f646641a1846903220de408981f701960dec1d381331c6a3c3c0258025016201bc869877ca333091c2be81b120d63aac6bb8f1d08ca0efc24c915188ca013c13d80651906320408a8113002a002c06d80e1026639cc8ea876f027e04f442a8e350efa06440fb81fd01520b74040832f1bc60a848118355014911960278247071e15e419d827b00ca474c226836f0fca21543b791d51ce6036c232804f1906320421891512056466400e913b010e006a8eac04f048e0e3c0cd802100dd474e25591cd828e044a835c2470afa06c46bb819b009a046c73991cd00d2474c1bd83a71e1e15443f0849d08ce3cc42bb9171227a163435386110c2a3ccc7978f2d066a41aa8b8c025048e066c3bac82d10261dd403747e180d2474c1d38f0f004a091c0cd91d51e62091c2bb83a71e1e0ce41bd843722e23cbc3f086a7102620b489e51d584fa1a843068190a3a70d0c6418c8108620de422fc50508be0fcc26d506d8672009483651cd9aee046c739804d048e15f48b5917f886a0efa8b5d15722d6091c78e857906760e3c8bf516b804a45aa8ccc2470af20cec1c7915722ff11348cc836ea2ef091c1d38f0f0aa20dec2bb913d0b1a1a9c30886151e663cbc79685690b661c142f750fd8eee43f42c65175a1fa1dda892c0672249109e21384da87f70fec26d51698686019c23983789e5701a48ba42479e063cac8bf916900d23cac781824706f645da8c5c4eb0889424627a9090a2d347348e991691e3a091c795838d23163ca28e9c05b1aed473678e824706f63cac8b48f030dba47328e8c3c909b5473e01c81a700f945a678e91691e054736794838d06fe35dc78781af007201f28e5c0ad239321543be51699e5647240d7824706f63cac8b485aea39335dc795824706f60e0c7878565034a16b28e3c4351ce6471608d8eaaa38700d403e51c1827a04428ddc50b2055468e060818c8f8321a43e082bc87e313ac1f8436b86f601f2123c36b00d20dac02d8f2b048e0daa8cbc5010a5545b6318869a848f35dc0328eab232e01947558f03034a3c74024916d0dba046c7398247067609f479891992271091e6418c8105460a940c58247049e0c3c0fe82dca3331f9c42b87db22e146462b085b30c4a17ca8b8d1a322e11dee296836c88970474755436b86d635dc79591bb23320ec478181af233e16b4787854b0ac20ce4796807d003a00cc6f183db06a21f74422877b08960744778444b812e02048c84447888e130422551bf810246fa8ddcf1d06d635dc7958f032376422c75551bb835e034c6f180d11c6a020402a833b031e063413e81f71e6246ec89c51bfa37645928dec36d237702b48dcc7810fd146de26884cb08e946d62d485ff8bfe15228d9c0d11c6946761db919ca3530d0401f91a8a34710d421b91a31e1d46c612782a6a35f09fc15251ad8aca16a2892c343075a44928d5c529077946a61f3836487cb0f941f084daa31f15948c751a78a0a136a8d2c51f0955461e19c83508a63215c3ed914886d73cac1b591990a62064c2a585a90b5a3c0c8458eab234a3c3c2ab91871e5946961d991968a63466429851a38ab63cba8d0c6870a914626027916485070a0c14382dc8a63462429851798a5a435a2aac5290ea514c679685571e1e14c48cf81a51e0514c678e804f1e5a155c78785551e5e10cc79491670eee1f243f791651e6218c4298516780de047c090801d1e063aac73982570bf1)) (q (ReplayFast.packedGroup 6 0x37547578ea91d4e15e4029802b21f63cca8d9c45108a63c92434c7fd0fb9164e8a188688b23164c2968590a36337542288de4a353217420651898ad645c28a1c05d06f144ae2878142a1530f340474f1b98fa31fc26d489383ea0164854800b003a00e401988931e360444099912b2286462446c8e2ea313014c640818d03ee02c43bf878120961fa41b6852d0af63c646f5916187ae43228a7c77f0f02412c3f4877b8ef643228a1d12b2152002c02c811102663c6c1bc8033007200740fa8e331bc23c3404083d7031a07dc1a687d9239202ba78dc05911260de4854803903ea21a481481f51e4e0df478d513f8da21122898ce3306fa38c2449c1f5215200e40199131003a224c71c8dc91c620f5c79990a78fba1ff420686191c59224e89580592152002c08a81110266429c0fa8039006644c401a8c8104f606340fb8f0100a6224c05885790f021fa41b6513995262a3c2038a94a26301641bc8f28a25701d48545127a086422a876ceff07ae3772794cf291e420e4c78650eba116154401790cd905242d68259186a153016403e81a700b207d403e80d3032642a41bc81a31c5e3c1c7758f010c3215e40298e3b06da1a943f487fd0822144424884ab1e0942c630c8e3aa153016403e81f52112429e02c8378a1371ff4208508b8aa21632844c1a31e0e0e1c78050739c720e1c71950418d4e162a81ac5790c320db486c8410a05314a436b84aa9e670f5c85e4f318dd218c43734f29870e0df47894893867638e479e8de71cea014c2bd8081004e0db43f487ef0f0202ac099811101ae224c3b04e3b8af21644413882b218a1ff41b6840d00a60f4c6e483d707b238c471d8f1d8ad60d92787c6190c2e3cea781c59b0d8e1b4431c85489de31324268840090a3214478f83871e6921a64348f1f06fa3c42434c391070a3c32423c4bf108d217677786191e412156280911290a30e741c28f20908f130c200433187560cc241cc6eb1071211617590288fc30e2c3f048358682450a418c33b227120be06e90ea904b053c84448238dd6429a40fc6f12169207627c90a8902715948664135825604d209dc12b02751c0e375870282bb053c0ae4163829e058a0b0c14f02c10d2e19c834a869b0ce41a6435386720d4a09cc12b027104de095813686df0cec1b747178dda1c5a38cc6ed0e311c56376871490231bac82046ff8dd61bfa380c6eb0e011c6e376871a8faf0e5c41747978fae1e5a3fbc81f10391f2640f87f68ec31f243b047858f921e123bbc7c90eed1d76409875c8fdb204c3f647b790a21eda3e1c85d0f851d6e42e875a8feb21743fa45b190d216c225ec86909791ee643487b8901f20d442347fd908a1ff23aac8550ea916c641885b08a77209429d47c5904614ea25ec80f09791f0e40884bc857b1f1415e475b8f860af2003c75b000d1d563aa80068ebb1d7400347618ec2001a755c5430be139ce03391269c6b0e348c44de38dea43b20afc55902bd320e378909a81cb04bc07246398dea18e2390c6f30e411c36378870c8e171bc438547098de21c221bcc34306f1050e09681428e231bc4388436586820d92640c06522c12366032908a90af0c5c858484b80d206423edc34120e50946277903483eb01fc0fa8f1d04a2014c8d943698af20cec8a783688eaf105c23a41f580fe07d41238f028aab47243ec40b38166006a29cc7510cae1d3a123c1a3233107d61238f0283df07bc16181f4866300e41a1856f06ca10e421491d0848f01fc02d8eab048e46bc0d18f310aee0cc47948c8104a21f6c1a19117075e063413491c300fa0de40fb80c11de239cc00e80390066113471a855501b23c3c6f18081067202b43bf878510ae1f243ab884b225614e434285870c0a2362640c07f0346016c7558051234638d2198c07f1d560cc402891b2866301fc0d1805b1d56094408e8e7323860dec1d58f0f00fe3c0c0d187db1e523aac6418c81023a39cc01a913102663ccc19a8f2d049e0cc407786cf029a037c2938440a26301fc128805d1e06068c0698de301a238d4040802b048e154419c818d03ee02a489f877e83d307a416e4f2f810202b2417c02f06a11f6e03f8251048e44c47988f030fb61a943538f331e5e01740d1818d0c1a14a419a82a70cca1d323edc07f048e09448988f310aee0ebc02e81a3031a01f40fb80330182378c71a8081015a1e143e4882f0fb544c61d7834308ce44c28a8c5b30bdd112e02c81a322a10946781844b0d4a091c03f8c83190246bc0d18f310d4e3ccc7978335054e094479650278ad646a2424c313204d112e1238f1d00fe016c225837b07023c3c01c807d03463c0a070c0e10229112e03f82471e3a15e42258e731e0646bc8e28f310fda204c42491b11e52113c8e3807f235e3cc40d1805b1e661b3c797862f0d0a09a40c751c780fe068c6418c8123023cca8d8c07f0346320c6408f330db646061988f2d8346016c87081fd04064602198c3312361112e03f805b048e3c742bc8f03034647143f68813105a1f6c794844b031d1f6e12387db0b123bc42aacf330db6184403f81a300b6091c6418c810c2a3cb487081fd0406063c13b82dd06621c1c2aa51c580fe46bc79881a300b63c7419d913922a23aaa3edc7db048d46be02d81a3231946060c7917784ee0b728b8c3c907d9459e01c83b52265) (q (ReplayFast.packedGroup 6 0x3aa40288b968a6715840d3805b01a60ec46f083b71e1a31fc63e818d031e0c4c1bd81f505020b7401583d7069a1f7479390510e0e025c0e385f0812b3c442288ea6804f02a41bd809500a61e0c8d780d3004e3cf46f3857b01020db43f487811e25009e0fa809500a602a41bd857906da1fa43c087e720961e0c02d81a301a60d9c89e8c57076a471401390e103ee3cbc0568003230d009e06985330a9e154478b8437004d315e0fa805306f615e41b687e90f02034c8d78eaf1dfe315c6f54f13815a07dc8704deb9bca1aac6f54eff80a615e41b690c5104e1fac40787e90f0246bc0d1805b0b1214bc870818f03ee09a405680811bd646c434240ab81ee02aa757c6191bb6315e870808122b521760f085b701091e0e0fa80a906f6016c04a8783076a2174789805318ad3ab618683369d4b00ac1eb877a9ceb145c3e188168ef710343fd87f9209643143bd4c5780f6034c0c68de703ee1556040802b0aa92e5e040855587ae155242ec0530af20db43f487fd10ba103406990ec90bb18647754783812a014c02d80a906f61e0c79a807b01a6379c040818d031e07dc05687810fd211f48b284511e7a0a247574783812a02a4029805b06f615e41b687e90f0201ec069818d03ee02b40408ddc816308a412e409581520dec0fa809509020ebc752920301a6378479983d70fba1ff48d4409583ea02540588f211e3e21740698de1010202a41bd91af1e4a1aac2bb81a300b643840c781f704d209ec7548051236602b43c191c9101e209c8ab40b1815201dc0fa80950346016c0699199031a07dc756805b235e068c0c6860d222e09dc13c9199016202a41d5834303ea034c1bd91ed1dfe0fcc1fc860503fa023c00d812f172e315c06f90b098af07d479d8e74972f07d42628bfb1926315c63d905d07ae114c5cb50b185ba136c19784e502993cee87d90b10fba1ff420683d7229d3bfe30c8f131bce00ac77f4ead9d4a480c6f28ead01023ccc02891cb0fb13bfe30886191e1e321c6428de70b6607f479f82dd07ae3bfa780c2311bc50256780909b222e016c0c6831301520eac1a1837b03ea01dc0698095190e32147898ef51bce00ac1eb91f31e760fcc0fe860b0c1a1814047801b045e0b7479f8eff86661c1c3a7851120d2102c2f787fb0a96412c864409581520dec0fa80950c323bfc87691f51bb93cbe7538ddf00a23cba04aceed1bb60204799802b07ae02520e0c1c10a9102c68819206815f02c400280aea41b114c342513d84f644f40c4520b84f6044a904c4cf09b21002903c50d028548162dd8085810a0712901d2031e420ee478f5203875e0ec479a52018d5647fe77591af1df547f679983d723c947c624891f0a3f703bc8fcc65f088147de0698ddaa3eb10344348f32a3e7155c040802b03a2414e04b9053219147c62428baea3df3bc422051ed9dda376c1eb808100563bd479980958fba414404a51eb826647a6288814c9cdf158431285a8804f412c029833b1cde377c06c8081004e1d628f3c3d521794796434840c9d4b47941d78ea4a3cb3c7c1d58f10a3c713ac8efc3c907d1477618b82dc804f3ccc0138e6ea3af13a438451cf84ae1b3c1535173908e465a8b7c54d0c2616228a7cdd5023a3742858c7d72161442e12b84409ceb39d475750fb9d4e047473750b19e66374284dc07b015140a627284429e0b139426d4ea5876a3c32738c6c522dd1df631886b90ef938f627383e89c7716cc41a489389d641722c9c3c9216502a60fa88930b26016c1bc80a91c4e38cc02a8e6d00fa007401c8033006a38c46e483d71ce238e471d912f1c5e38f48d7855b1c7e0d4c8ae88309ce3015487d4e6d834638ba054c1f51126164c02d83790152069c03e801d007200cc0c681f7120200d471d8e6d0dba45ca736c05103ee07d477f8ddd21da02042aac0ad0aaa0d3271dc1a71c7644b42234e3b9cda047478249019d523a9c6ea805301020f5c46ad14f015902a602d83790b26224c0fa8ea500a238ec03e801d007200cc01a80a911aa2404738910b1e7e15e430c836d0fd243143fe88270822144425586a50daa16242a785511e2d39c673890291e6a39d608e8e74a05315e41b68d770fcd39c6737811d1e2124067838ddd21f63bfa46acef51dda43ec6ed40a980a23c847868de11ce20ce479983d7010203643ec87dd23921d54828890111aa025c07c80a9040e3bba71dc1f51126164c752805100b60de40c981a31e023bac03a80d31c763c1c2bc861921620db435290289c773c1c78285790c320db471d87e90922426a898c0eb01c93cce0158f329d4b016c1bc8ea500fa00e401991c49d4b068c75250898c221032821d043069541ce206858d07a6477a814c4ab0fd2144484d49fb952203e44fd4f158a1a1e1618a81428b2707d42c9805b06f244c48e790728b27164c44981f500b60de484481a700fa063401c803303ee475c028902923ba1b7425585af0b5a144430885611e4e0df46ef8f1501020f643c2508980b60de40fa8f290072422403e4007800e02b23c2c7850159478601c88518aca0d922c9c1f50b2600e402d837900fa069c4284785881e1e143ff51df8a960d928eecf0106fa3bfa8edc6290b4d476635d916ca3af3aa41be8ea6800f1e0400351d5a2ba0dba8e9c443238f13441f550fb80563ccc2bc90faa38b) (ReplayFast.packedGroup 6 0x436c1b48dc50336429c0379135105a374478950a786d2469c6e2509b86d237141c785791cc6012c8a391a89b930da46e28e63009618446e48193213645947ee913d214d45968b28d511a9e01a48d891b39ff60e9c1bc83f3085a389a8d8d16521b6064c30883691b8a46a489a882d1e2716443569003087e3c4a8d4c19306d2371403791a78046429e8538f40a2cf154c718516583260da46e28fc307364586012915b8aa2455e037914fa16a1dc26e4ce631eea372484dcfff0c5240126e4c3691b8a066c308804b1aa2353c7d1909b0316445c0c7820303fa3f740088009227a3d046e482dd048a08d429f817ca1373e8c1b48dc503361844302909a9e431ec410e4dc986d23714025913d1e8237247908e1ca27b15e41c7913ca13709dc13c83691b8a012c0c6800f001201a47ee838f0af2426c7a0913d8046154c870509b9aa2353c89e8f211c3a372484d4f218af20da46e2838f1e4144f60bb817b049a14f40e282dca24f16ec0e250fd803e012c03750fb833a4662876c469074e0de2870d0fd00dd436e1b48dc507423fba858ce6d06d201bc6e250a7833a3e8a84dc1dd05b941ce21f8ffb0fc2400a789c1211d413c360228c569dff15747184c578342315a1fdc3f507f53a9e1b48dc51d4e3f747898ea11dfe3f0c21a8f0d1ff53bfe1b48eff1b89414e1b48dc5003a008c0108f411d423cf60d585671e77094c0be4f398ac61b342d34f2f8abe4322796c38306d93c962af91609e43007c86b4ea984520a2a736ce6d1d523ffc1b48dc51eea06547d18f4111b2010478fce3f1dc53c66825834c9e2f1b741d685ac9e270da46e2811b02423b8c8928ffa9e1b0e7c7f74eff872a3fba757c3691b8a046c7d182531d413aa61b48dc503363dd2736c3691b8a39b47a081951ee93a9e1b48dc507123fba736cfa303260da46e28f7503363ffc2b388d902fa3b8c1298e3f82363a826e4c24d1b910da60698e3f06d11de630c83870b190da67f783690ef2375601c83b51bd51de670e8dd51dc63f0c19c802b07ae39b40688e630102014402d8dd51dc638747ba91c300fa3a8401b80d91e82053c0e687550ef2025a736c3691eea0dec1d783b91fba3ffc02a86190ef5375670e83691eea38fc8b38fc31baa0dec1dc8fef1ffe0f5c799861923c9375670e83691c7e459c7e18f75226600dc7a081ef1baa07347f783d707e229d271fc1a31f4538c601481cd218129de1dc8037035a44ca480c57102f90dae114831305150da67d18a771ff60da47a0836b04a6091c4804555843a436c2c8436b94ee38fc1d58fc306d23d04718803702ee3fbc1b5805d1aa2353c7d18247222e06348d18ee304ee09e40fb81b91cc6014416e81e30aaa387271fca7700ba38c41b48f411c7300dc03e4e3785e640da719c0a107e10dae7188a7700ba0da47a0803706d538c61b48f4103523e8a53bc3691e82067c53b83691e8238be01b8deb80b601f26f3c56702f529de53b807b00e60da47a080371aa2353c62b83ba94ef01ec1b48f41006e35446a7857302fa05ec1798f2d1f4511c683788290b190da60688fef1eea29dc7718dd51cc6379c0aa8ffb1bd6034c70e81ef039a11c47ee83851c5e0edc1b44e2f9eea375402c803900fa069c1b4c48509223ffc2a9836888e33fec02c80391aa2353c1d5807d091e12142488acf15aa11c412381a706621b926f5cdeb00a638c26f5cdeb1c6638bc7ff4e339ff63dd41ce90351c633f741238fa29c5f478427583c901a60fb2713c417234d29de0698a769bd73dd41bd83ab076e3f7481a8ffe94ef379c0aa8f751c3a07bc0e68a771fde37ac02e80391f4638860d1807c9bd703c47fd8fdd08f611441c28ace94ef3dd470e81cd02aa07bc0788de71ff60eac1db807b1fba11ec7ff8451032e29da6f4c4eb22e1379e7e180310abe3fec7ba80d101a6398c7f78e1d072207341eb808120a5377e3f1876302c137560cb8fff11b23e8a6e8c6191fdd37260f1817698fb11441c2836e920324047714c578ace30860c7818d02fa21240bd4c1f8ae605f2480c11d1d411e1e16581f08e0f15cc0bd4533806e05da232c031230d109e2bc838706da1fa486287fd104e41ca127c205032103fe8938f3281530c5414540958862109a013c05508c9000e00180a906f6025471985331c4e015473680271c6e114438391af1c7e20c43f58787101a308460f805b1e5a063c134811d1c4200d4127832f054e03bc352849501ae144407f88d582660532383c0031c5d009e00180a9076a38c41dc8e3903ea0dec01345338006426c02d818f04f638ba04ac00301520dec0fa83b1075638e4718802781a637241eb90a71e65000e01381a700b6034c0c681f701520edc1d883b906f607d429980530e0e02540018de501020f5c01588d48007016c0d3818d03ee034c04a8053120246c46ea8bf917f611f43f387e920961e04056811d000637448a48de91bba1b4c12b8f2d065e0a9a480c053010200ac05689010f0211443f4847c812b014c04a8f2f237211f23c1c49108211c1e299805303ea009c0d3805b01a606340fb80a9076e0ee41bd88d919021c1c6f28f39010215ec8de47078e0e377402985548e0f014c6ef91bf1e3114ce01380a9076e0ec478681a700b6034c6f0802b03ea0f5c040818d03ee0dec0fe8eef23e63c8c31285b30a66)))) (q (q (ReplayFast.packedGroup 6 0x10c1ec84331896048468e52af985e4ab61fe8d00a557131c26a8448a553010c22250dda19243740375299a552068494c52a99c3a4a9e03580d4a5470b4c26a918d25454a9616984d517f230446008567231a1524951d2810c714a86950804500722f12950cbd1006e31e294fcc5f19824a7613d912298ab31d462a929b84f6043a94cc1a518e94a3e27b9264a50f0f6c1a95283a50e4a0c6095287839a07446445285858a0b5c0f884d9098e4a146588bfd250e0fb463881d3251e0f64652528797fa32c416282d703e2136409784c7026241e494a801b07de32740c9834307b6155c0158ca1253223fc864807b0fc62f243bb9286a5330e041c18cad035a2f22942c2c505ae07c494252978686100294ac12f026205ec949c54100354a4617e8324a51f04bc09888df00354a2e94583d907aa3012945cc0b07b63392298c5310ee14a1626c812f098e04c400d8341068615041f79285182633c4686802b251632240bd8193033e06845f28d4107364a362bc90d6a5170d0467881cd11be0f5c6925287809e01ba942c4c709b20d041f7928725094a260cb847110494a1e26384d906820fbc0e788df250e30141ea8c0aa50f0d0494352858a820d0c1a0928503a2237c943c3db07b23392942cc0518122fe42ab817b0326067c0d08bbf182200941cd86150af243342c65283839e2fe240fc4ed05ea207a6e8c0691ba14a0612a81788ba317442ee8548a4ff15ac2b48440a4fb13848178700a4f70be4136832524f31ef43e752778dee49d62dc84daa4e703b432f8446a4e3040c084801aa4df0d041a283e8a4db176c2e785488cc719443318548a4d713d4853908f0a2d429e18290a6a4d31e3c28d526789a2132c23c52658276076e3c7851683af076c15681d6a4c7219c9255261882e14141b88499223211dc33580f12235497e7d98db107063f220ecc2e30412076292ec68d0a0e1c82411c4df238a208a0ecc1b503b1496e2f083e8a4b319d459f52358c7a0bac2e286fd10be21843db87a72469495e19587188e8313a43a0525589c22042929c41f01c949461bb9112a49f0bc4826524d836a07e2925c30b09fa1c6a924c22704d9491e2c186b6a48b0f4404752438ada05ea3a0c741209949062718700a47f095c334503f842a40fa0e4c1c9047d48f613d806520bd459635991650e3148ee155826ca47315b40bc52378d1e1c8291ac21502ae075415c8240a467089c120523182f215c42b68710a45f16f491750a789ea429a917c1b504160762916c4e3104548ae2d081b0a4531ce4913c6590e1948961e880b7011d174e2ef85d30a91480e27c9202a4470bfc38c5221900e116a429c7f710a5487e0b2822b04b9472e17b91caa437027490d521d82ca097290dc099003548661148260a42f13f485852158646484e80f87008f931f241ee50f384e243cc38c52118f7a1e4a8e5c4e92395483e433871aa3971cf48e552038ce61c628fac1eb0ada05f28f9c16504bd47b620b84769fff14fc7ff51cb8bc641328e2c8630fee144a8dfc309061628528dcd013102146ce16881eca363105c22051a9859607b28d3c5cb13e1465635991658ece21b28b0c42509b5451e3418718a1b703ec13850b1860a429e33a8718a137089c3e04807900e21c23e4c7c910c541ce2b88178a0a70d241ee501783d640160de85eea007111422080431e393ffe2a185ee9ff701040bb4fef81e219ac1454fdd8ace05e27e1c177001206327d1c55f1c613c7e2b38ee3806e05ea750c3b1228539b62b291949c7f158c78f4dc580be405a06ec0dd1dc606947d143698f3638c206ec0dd06d23714736804f1c7d39b606e8e3f1ffe15e41b48dc5071e3f740128fc300423a841b68fff0fda20b4736843520e53f761b48dc51ffe0e3c2bc914721613dd6030824e9e83037c0774f3d80461e6c8b34f1f8c521b342d44ee39c3a0372753c5030e4138fe1fe8fdc9c3b01848d14dc98f960c9a06ec3691b8a03747ff8fa311b23b8c71f80dd1ffe3e8c46c8f7506d237147318f41032a372470e8fc29cc7010479e4e1d9dc60da46e28435023e3fea6e4cdc901ba3ffc7d18e1d2006157482983691b8a398c0258ea722ad11962af84649d5f00f406a4e1d8ac6069436985a89ba315cc0228c2081bb374470e83691b8a3c7c6e880dd1c3b01940c7827b1f45037686d8dd106d237147318f7500963b8c06e8eaf1c3a007401180251e82307c7e14e1d86d23714731804b1eea37246e890db1dc60374757819b00de1dc4837909b1e8240148b388251c3a071c8538fc306d237140cd80ef002a3fbc052861906aa2a52853d0db06d23714731804b1eea066c037877121363d0482580dd2006153c232509ba1b60da46e28e6300963dd40cd806f0ee2412c6e88ee301ba3abc801854f008205f42b991871f853abe801854f06d237140cd8237214e1dc4837909b02c23aba84dc36921363712853c3691b8a01bc84dc0231d5f3abc7a040dd81ba095c7d140dd9cc63dd46e88d511e82401406e80eea00b0da46e2819b0076010c70e8fc322ce0e6c3cf913521f93546020857104b605f206ecdd11aa2353c00880dd031a063c10181fd05160b7412b832f054e1b3c8024dd1a1b60da46e28e6300963dd40cd8dd122c23f0a789c551229d374684d8fdd00d20da46e28e631eea012c6a88d4f2366) (ReplayFast.packedGroup 6 0x63430292ac8c8306646388c9921f64a0a03ccc4b195a06a403c864117920e846524641807232741c98ca4823304bc0968469022101e60d48bfd09b2131c08c8039193a32941f583d712a201e44e14119989632b40d492a9003a32a45e481190c8201ba954c5510aa632740228c708c831dc4837904b003a461c64e80450c8231c2951d18719394a2e0b881ea823304bc096804f009a328462c8469023209ec64c523d835200746258cad02f204b42a5856b0ada15a464e92a325162f24023839b230e1f8c3bb8c9900de013491e528b898e135494552a398e2131c26a819917924a2e01a8448835306a46544cb58326066464c8f3b18e106a609781310352006a320c161086a10cc620823d196906a66528c4b195a2ff40bc84d905ae0b142638341068615042a28c9d07d63ccc1c983d70fbe23fc41f83bf250a18442f985ef197a07ac37c8705196a19040d48c988c830d0464e85510a82235c0be8583046e244432086c30c5e32e2942cf330fba1ff41eb83930819312e26c812f098e04c4625801b068232941f58bfd068232741eb889aa36b1b449544f198cae1c32625d1b51e32312c0c981790ac2131c26a92850b5232f436684409e333c645e48c4b032646d464e8bfd02f232941ca92a3075a328402785611d4a184494585a8a54705e462581930ac24a8a78cd1b51896064c78c8ca9077200d426384d5225f44bc2244f19806a131c26a84810885312e78c8ca918962f2495a812d023e326491ed23d18b14ad60908c4098973c648da84c709aa312a958c7630a754abe2b084d9098e1894956c5b307d617ca78cd1b5193a00740bc8bfd1e060dec1d683b9194232945e4804f07ae01bc78c8770a36b05e42b091b507664a1494585a69e0700342b082d309aa18942d985a71e0616aa955c38921ad4aa636b870ca54716ac942c62b19792ae61d986dd0b5905e69428add02f232748da804500862ff46588c7103a6310416282d703e2136426382d307da32941ec8433196a099411e8ab8a5171b5c65e5283823631628dac043188200e49418bc882f32b745fe8cb1250a0b1416b81f109b2131c1a483db07de46d40e98c71006e01045e48c4102f24a0e0908ca882f301041a484c709aa4a0c94581790ae21122945c19d19314a0e01b8bc900820b14169816b02ea4a2c1cd8383195a328478b928304c14a2e4e18041188200dc5e4812f025a046c62c8c9922460444146849d02994a0e1bd8399225e32a28dac4c709b20d241f78add17fa32c41ed82c505ae07c44b4485b90b643226a5c4cf08012b7656e92851a962f9401b82c505ae07c49458cf118264a0c69284c709b20fbc1eb89689a972b7416282d703e24a149458cf11826007400692ab191201046a58d41236a4a8c1fe8d0ca5470e6c940c19b251946d656e82c505ae07c4942928b19e2003400e8c13255632240208d4b1a820e6c0cd8c3521fa1dc48258f331a49352e67892ab191246d49548d4aa36b159c0c9817919a6063495191b5031d352e67892ab1912159c62792ad0ee2412c8a48d4b03424a0466952ad8242046c0378d3718d6013c8928d0ca55706547d1879f20e24aa47928d24a5530e54692528b8072010c5f28c4f023631ac096912304f6334a56ed28525162b7426a84c7254b00e4625c03508852b76945928518962b7495252a18102025a56ecbdd03a20b1416b81f109b2131c1f68bd90c2e0f6456e80d525424aa41a492ad07894aa61ae8bd0a5432b341fe838517a94a2e16282d703e24a1462592a503a2007426c84c725160fb45ec861707b22b7406a92a925422f449558acd07fa2f541c38be1255b18a45f852ab8ab20ecc1d38be117aa065c2bc877920ea057a954c1d107b2185c2ab92a906f64382954cacd07fa0df45ea528ba54a1364263803907de00e40e8928b12d14a9600e8bbf007200dc01a8c0525062fe49528c1125564aa41dc912f035e3002954c4c709aa110a368c5630da2169a952c197104a1e7c83891e7181543868f290c89897312c8708c0900d64a1a870cc4b250a007469492a521c20e2460550e1803a013c0378771209641bc9548bf90ab24382954c01d025e04c483c8c050aae4a2c86452a598224a1400682c505ae07c40c9819517f24a94600818d031e159c0bc8543236b0a448da50e1a50643045fc4d29809e18542a6819b071e15e48704c4b80d634a462583d925333404943c3fd01a9312e69484d9098e0fb4625806b250a0b1416b81f101aa4ab40e8806b25322b3494383fd077d4a661d083fd1a114a1e1ae8acc9a53136426383ed189607440359285058a0b5c0f883671a524a1c1c48acd06ba0efa943c04f06ce01ac09781311a4218540cd913d071e07d45669079077d34a602783d9251634840228615033644f40fa4c4b83a24a1400e82c505ae07c4169929902aa15640ca92b1250e013c1b4838307123394694804304ca312c11e8960a50f4ac4035801d255203541fe92870c52345a954c1950ab238c43cf91350f3a41440e8836921fa001404b83d9255d4a1e0ca85591c621e7c838801d25524a1c36b8d16a50f204c9438ce0a553131c26a8d0507324aa467052b1832a1564718879d20a2074400e92b1012e00141b4837b0ac601ac06a83fd25661b448ed8d2f0712345a959d2b31a020e7c68252b387120e3468e52b1a516)) (q (ReplayFast.packedGroup 6 0x6545fc8c0120f242346888c050c221dea752c04f025e04c47528bf920f234446028f1380de1dc4825917921913a9602781790ac20b5c1628155004607ac037877120963cbc60285b30c4a464478985f0977f01e40028bf721da05e416b82c5177e07ac624c5610b6618947929190977f01e40028bf721da2efc6244c759c3a30a2613ce1d08012efe63a8079000a2fdc87681790342309c731804f026204bc83c856111b242343088ea5177e3112846d08d0b521b741de4c27803e43f43ee90512542387461350fd826204bc83c834d19813c962f890c31e270d0409782c5098e0b4c26a81310a92006c1ac8f130b4d312666288d91cc6318c08d8c4898eb01e40e6800517ee43b40bc812f026243f41a090791e4a31d287ec079038e00145fb90ed255e05e2876cc1117c2348468490fd0712136409784c7026243b4642907907d60efc4e150ed809e0e2400f90eca1fb013c1c4801f025e04c41eb8ced20f23214876c1951c6b45e41b44bf7800a43f45f08bf7026204bc1a1801b0086313408d8c6721da04846994bf780f2001487e8d2117c23044098812f0686006c00e8ced17ee32140208c4d1c6a046c6334e35826204bc1a1801b003a30446908bf7190a43ec6674bf7872a38d45fb50fd826204bc1a1801b02f20b5c16282d309aa15842d986250a9239b40d081eb0be617c48618359231e0de434490d58c9218e2736c561068616cc2a4862509b2131c16984d5222e39b4737868b07d618e432485ee9e4b069479250bb834216a279ec1eb0be93c962b082d309aa16cc73785490da61b2431c4f138c9218e4360870c9c6b411c7924d13a53a319a688c01f004a301266bc19518e932e685d809699230b1426391b4981f008c00f8bf897ef06547d147e5809e435471a4005800a1f945ec8387250e2f523f2c00507420e3c94c457f8afe0e6c1d08ce48aff2f641c98bd0800b01e42bf819b000a2fdc6078c0b0c321f925fbc0790afe066c0978131003e324483c928717ee18646808ce5009e456a648c0790afe3244943819b0afa136426784c709aa3c6c79e804b009a30b46318e1d049e09ec0d84ca999c22e0463c4bf7803e066c2be84d9025e131c098907907d60efc5fb8c5fa51a33825fbc01f17ee34042bc804f19512fde1eb89c2977f046c62f47e5977e32e45fc855300462fdc3b89135209620b466b858d180a15dc1d387e508ce0de266bcbf90046154c8c34bf780de01345fb4cb983362efc1a1812f0262006c0208bf502362fde08c8bf6977f04bc0988c09177e15e40279079180a0094654c7752115324600f9280977f2fe46048b81809e44f22bfc17917e2189c2bf8bd1177e15f403c84d9098e2f641f5861907ae2e0494383be98ab020402991bc987b065c8b3457f977e01e40bc82d7025e0b14098907903d62f140e685b30afe1e0e3138bf08aff15ac1a0812f026217cc5ec861915a60d6400d400580f205e416b812f058a04c42bf8005177e2f442b5907903d62f140cb916720de20a42d987830d5a2fa45f88705182f189c2f84783826204bc83c8bc5032e32a42c8400580f2066c3c18005180a305c2c8861919c9305e00f819b105220b4837913522ce01bc63c811f009e330462f90fb19c1001603c819b02f20b5c09782c5026241e40f5800517f2154c0118c17105241bc0b08237023e04845fb8bf51873010c2fc4c178b22186460540058ad60014098812f20f204bc096811f18a9001600f819b039a459c79e879d20de00148288829012e16441e986110faf16cc2f9478380f2066c2408179025e04c435286ad0d561e0c83c87e50fae305c66b8c8d1e7a012c61c827d049d1f960cd8c1919223cf4027804b1a260ff461d47d7887e1f943eb8cdc8fcb10fc3188131025e41e42b582c505a61c14334825d0faf04bc096811f024230f413f810e8f07131c26a8cc119ea33f43c18cf88aff120403c817906921f5c35286ad0d561f940cd857e8fcb131c26a8bcd17d22fc45f687838ad218c4382923f088515fe03c87d70d561ab435284811e261f943ec904b218a20a42bf908b0c3232e43c1848b18951e0e87e8d108aff01e43eb8f130fca1f743fe86ab0d4a0d2424084c709aa15e42bf84410f0643f626784d51a26345c38e863121dd1e0e3c18cb89e2700947894c4b809e0dba3ebc7d7033643f43b89135209620b46258590a1fb1f5c0cd85510fca412c41485910c82444430c8cc91972302468990fd04fa3dd46164cb9981643f41fe8c2e8faf15445df8bcd005632e40c98197178a442c3eb9149178635445f4510ba31a2fb42bb904b105232a42c44cb9997215dc5f6827d231a06440ce81f7178a07348b385550f3e41c46254cb980561544866858e995318645ec4c4b8aa218648c28bd897fb16cc2a4407980f232620d4c34106860f0203cc12f025a4a6c03c812f026231640d48bfd0682006a5fec48117fa04bc26384d5221603ba0d4c07918b206a401a8bfd823a31020d4c1a918b119062bb86ab0b1d06a608f8bc880f3312c6568bfd025a06a403c8641194215e46548bc9007232741c08c99194a46bc799929d19721f6462c90c500aa11541b74ca9833231c464c8041188204b494e92828c8301e40d48c4b195a32a45e481990c8231c40208c40995301e40c9923d035205e426c82d7058a131c01c803703d6) (q (ReplayFast.packedGroup 6 0x1ac5e6877b18d630b400e80250046008462f8619187e0f9c6548c450ada079c0bf8253198130fe09880a503ce31e461f9027086a0f0a62fcc890ef501fe05281e700fd30b66168c951a0130b66318bcd18be1dc4037804f0096033c6164c5f979a1dec26c84cf098e1354098904b20de323462f90bd07a602940e381e7104a325478d4c8d80d62f343bd84d9099e131c26a813107ce409c05283c30866071c0f388251e36323402785790a9e01bc8ba877898bf2f3462f4c638ef616cc04e809f007a00ec01f8bcd025a32843b8806f009e0134631929d198932865e6877b20de35dc6228ca918f218442a981610be608f42b48cf498d72f343bd81311942013c635806f0ee2412c8378cad194a029401f92a9254532961e983e7194a42f464e4cad979a1dec0e381e7104a31c2635c13118d532565e6928c991331d409880a503ce07d263ac3e719c931ae00e80250046327463883e703ce0292620c00500c23102626cc59189a426262cc4cf059a0b4c26a86390e0a1c82626c5b30e3a189c3074c499c763512620d20900d6001403180d49813415c3804bcd8ef631045e68c09032605e45e48be117e2065c5e24c41979a064c624916b1882066c0ca8c67190a15b45f88005001205f4129811b189931065e6819318b232b40cc8c710ada2fc40028009196a046c6204c49999e066c64c4bcd83262f3446b8bf1807a31225e6cc09032631ac5e68c5517e131ae0c98c6b18e2335c64a8c558ac23152635c5610326065464c8cbd18ab1b6471a4c4f886e1c32624c56d03ce05ea61ac12f02624a4a60cc12f0262151400d4c099812304e069800498131364267847180ae11c2602c37b230d2f961bd914e8ef734945f2877b01a6304a5f2cbe5180a334c3bd8c13183200fc1a08c091a1a302e097813100d2006a604cc091912008c6588195181630d4025806f0ede431486b847d0af611346a78d5304fa39c260ccc09191233c42af8031098e13641f48c0b186a1dec6098c4917ca0e540258c1922ad312616b82c5026200cc0f680a4983330246448195196130462af80310f371e6c8604c05872a0e7c6028cf11a6e31ac21a8c18981313642678c1100c2302260cc11b189d30463bd8c13007a136409784cf0262006c1a1840118171dec0678c128ef70244605877b1869302e05384d90122133c0028c0980d210020c4c06504f60622602c38907420e7c6868d41224a34da600c4fd027521a643490c897f3010494a4bf5a0220c925e0c069031929ee3e6832091af136426780050ef611c406a48d3870e40d23bdc0bb000911c602e8400843f13f490b900d215d05e600280ff01762f0207fc0a701a901e6018855f08e23e8a002c00502f203fc03c8d21034e2fe203cc0051a9603fc0bc84c709aa087c03c856d006e05f4664909504a6112203cc0ff00f2087c0028d4b02f216cc26c84c707d60b5c16284d503d6302c0fa819711a600d43bd85f30ad2112210fc00501fe068c66440ff800a352c03c812f02622fd410f8193034e067c83c80ff19da321468483d7005607342af90c106fa11c682390c881ff136426784c709aa186446b84711e6603fc3f185790ec630f478d447199c231e42bc8c3d0aa611c210fc0051a96300453d821f11af0e1c1c98ce0843f29ec600818d03ee2fd40028d4b043e338463a857918a9087e098812f180a006c2a08a7b00f2300430c818d03ee063c70e8bf509b2131c0028d4b07d605e416284cf059a135409683d71e66243c46b87dd0c4e065c3d887fd082614440a6831f066e087c8c6916b051a071c23f817f0005301603c8c010c3205e40028d4b17f22fd416b82c5006e07ac6024a7b80f2300430c8179000a352c5fc818d17ea0b5c09782c502620d0c00d803703d629ec602d1fd006e3124752807714e529ee30c83930c0a31247528a7a980305e426c84c7000a352c1f58bf91c3a01e45fa82d7025e0b140988ced07ae48241a1801b006e07ac64281cd12d12fe670e84d9099e2fe25fac17909b2133c6048e1d17ea30445fcce6d08012fd603c8c091c3a001426c812f099e04c45fa803717f12fd66a58c050726186426c812f099e04c45fa8bf9a52e006a5facbf9032e352c602803517ea30048c68c190aee43aa604c0051a96301403c8193034e067c6088bf900ea00c42a88393025e04c400d8343181215e48668778a0f30d0c03a801a9e4b30f4790cf210f393a96676819718f1302e60581cd03e931266248c049c6b18ac2d44d4b825e04c41a0803900353446391870c9893073463c4c0f89b20d9c6a54bf789b2133c5dfc0d10801234e097813111a6006a3bdc6271a5d00163bd8bd917ee34040278c0f00f2302c00290ed09b2133c2008bbf1c3a3a940c98e3503e92efe5fb877b1a022f6403c800521da05e416b812f058a04c41bd92b307062efc672907903d51dee0bc8079000a2fdc87684d905ae0b14267877b07a610048c88ea503d5303e0978131181e41e4688477b80f200145fb90ed09b2133c3bd8c49178a1004752c1a11c39324606080d498930b1416b815503d601e40bc800517ee31248764bbf8ac22efa3bdc17900f200145fb90ed0ac20b5c09782c502621dec1bd8389072a4acc670907903d62efe2d986250be232442d3477b80f205e40028bf721da15840978131177e30240278ea50326) (ReplayFast.packedGroup 6 0x4a7e07b8270a53b13f4857529b9de211da93ec229236a212437a927ca5330be4192514f8a1e0c748a752978456036c12e529585ca1bfa949c4b90e314a36171896ca507178c39b8c3ea50319d438b527d90921bdc2a452578a0a333a6a9c2f31aa60972920c16503dd43f630490fc981717940f74a7b8bf6302a0ecc1d905c61e9453d523f86e20ef291ed02b213147f60aa825ea3e71c141314c838bc2320a8f0cea510e547568068138a38332b47f78138a37b1bdc0de82dca36b0bcc0b9865d04bd46ce3479146a34717140da81d4819318ec68440b3819202ca8d0c38f1f1d462615c826e818f04bc11590228187031c061518580ca06328bdc63b0d653cbe2758f2ea2f30bf481a8c6aa2eb0bf45fa8c6aa2cf0d541f8515ba02204ea8abc2f305a209240f5514f9eea06440328142a29303ec09351478a161c825aec2d10586097a061c0c3003528b65ae80f9145944f61168638a257097c130804102f52b6e2e28adaa21b138c4e9510b8456006a87ed023045a1522876c4eb06aa38ee71d8440a1af1e3409450cd89d60fa20e0c1c105b942f6857893aa13f0bec84f50b5a42209ca84fc2f915e1425e11682dca1230d041a183baa11b354c132507985ba06f42a44f1b85e63c6a836c0650321415e5fa90aea06b4044190502f802a045231ac6350a91408615c81f89f4703c41384f2f86aa0fa2796c08903893c7e0b881ee9e3707b4122c24505b93c5e07881229e2b1a542a44f1388321102781c2f9205d3a963b583249ce30c5416e4e6d81fa13ec09c4e3b89a20fa271ac5c32481377e0b681b09aef08a46844d5385a207ca6a7c68b0a91351e2fe8548815308a40544d4582ca06c26a0c2f302e634de0dc81ec86d306541b44275870209d2692c2e524f91f961c687e48ef315e43bc4d1386121c6a644c3c919112f462a78bd0979315745e44d0d809e3cb255cc5651571342617991f298fb015463e4b8183322e0267cc06923451bbe02f91c08b631bbc2d84cad89fa32b2654c305195133d62808c78987f0bd461f4cf180623cba676c39922f5339602c910099c30b948104c9d8a1a32721f1c56d07c51c1e02287068e830bc43a04cd7835a3c7a669c3b723c1333e0348378998b01148864cc18616403c43384fd195a04e433580f108f132f626f84070a3132d63ed902703d532c69318858995b0c2c38c4ca989f2451a652c4f905fe19cc92b83289943140c18b8720993b0c640658142992b3d8c08f8eb4991b13d428b4c89a3120faa642c10b1e2931e6273852a98eb427c09c42cb85960afc0f64c6b89f603e409c4c67890a146a631c6ed212120ee182883a989b145c624d08f0e313116287831d0e4131068518518987f19643854c2d85a20b040b281ec98530bcc8d9825e983b17b46414c138c0e1522607c76d0275302e18e850f23421c825fbc31d22550f8e01e81e702fd0f7e1ef83e309b52fb62b48bfc84eb15e4012855120da444424591d5230d09ce13a82b304e51196825846497d33a8428283b123c213ac20b91d097ab13ac1e48e2686a304bc098835097a315dc353858e979308f40b0457f86aa0f120bcc03121690466033811880ff05e403f857f17922f541a18c1d18152f26607807f0afe30fa5e2cbc51a0a34041c88ce0978b2f14674838519c92f161bf837d1a392f0e2af8c2c8f07157c0188c4082f305e42bfcbf700ba304a0bcc07f02f22fdc1a18bcd0afe302c04f812f00d2486c3bd837b074e2f441d68be10aa2007401d8bc3007a2f146208be90ad216cc3c185f28aff01fc3bd8bf717da01fc0bc877b204e15fc03f8bf70ef62f245f6cbe11e06317a5e4c07f0ef605e45ec902717a22f245fb8343179a1864605855100123114414858d0aee0de42338bec97ef2fdc03f8c2902f131168258551003a461a616c031185931068a4823d1bbd30fe0678178987700c42af90c080ff01fc6148c40985f004c2a44c2da192411c8604c2989b2133c611c0cf080101fe1a1807f181520c6067800480ff1dec03f84cf09b200240028c23040a20c42004c23801a158416284c70b6618942a4860f189a17bc05185f090631dec03f8831183b13542638009000a00fc01d844290630eb478143e7834a3c5a03fc06b0ef6310403f837b204e15fc03f8c410ef60dec8138ced072a34821a8c03d003501fe03f8c41025a20c41a18c0b06a2333c0268d1286a301fc620835119da20c41a18c0b007a32142af83e690630d446768025179a1dec0988d09009e20c464281e7007a02941e98f1290630d44676855f009e0f9e0128bcd22ad0d465e6877b025e04c41a0803f07ce02940e381e7190a008c605801b1a120124032806f18ce1dc43b7906f218a4304418855d1892351a03fcc4100d61dec0988351183a0074012802318ea01fa60ecc41185a308c1a18c0b007e00ec60e4c23979a30b42a88351229e01bc1fe804b185d0d466168c41187e318c61183fd06a130760968c4502364a7a1a8c619007e00f401d8343179a1dec1a88c79188a30a42a9804b00de1dc489a906f105a05842c6823d0aee33d46358cf886a318645e68351025a1f8c8258777105201bc845804b009a15dc60e8c3b0512448a635c5b3212d308e6208c3f18c600fc5e68c9d2552033c611804b22ad318e6168c5f8686302a61fcc2d068600746054c2d9882))))) (q (q (q (ReplayFast.packedGroup 6 0x1eee4f58983127619ac18389a913d24a7c3dd87bf20261e5440884ad2179282e3358311053e497488e937b145a0bbc7598a1904162afc5298a0aa7d718344f3829326ee0bbc9f553cb891603e49808c6aa073344c81c8e34a24f27b49f88145053e0a4c89393faa5770c149e589e8a24f24ec95d912719594fee14989a8a7e34fc49fbc14527ee27b29fcd32125394fde49d924b09fa21c43ca90af13514fd620b8cc0a7e34ddc177818127e14fce81c8700a7e3279c9f5cf4f12da082c4c14af1837245da577c5610ad21b8250ccaef14322bc49f58b0494a7089c1388ae2945b294c51653c986064f2281ec56120794fbe2b88668846b0a4c14c8234a7db184c7b6535585f24d5231ad02b0c6a136a32ac5e90caa1c2a9f5c22704e30c0c13853e9825624ea9f3d00919514f9680f884e9cdf39bc2d485630e154f8e0329060a7c30bdc78c53378a124512572caab02ae2b9288ad073247244546628ffb266d4f7e7d292391e154f7683992390e15048e18284fd01ee048c09c538f861a4e3a9c8c2f1061a4e429edc2f11e314f0e2e293c2a7b30a847a7424385c2090a670c5c519c14f5e2828cc0a527042c64e518990ce1bb49499188a7ab0b8419353d385ca1c029c4c867271212e485853d1883a136a9e7c689083a11d29e6c6890ba54f2e94e867527931e4c3de929e96c30c0c1858b60a78f06d4173875aa78b138c40853c38c7a1bf294fc227253d1c0e1748702a78315b495a53bf879e17ca97bc30b25ed4ef68098e34a777404c37e82398f4a1d6c11c81d48dc71a4424d86e2973b2b6c5cf8ae70b8e2eca56dcb9d0b862b6a5cecb9d15c9307617b8c1ca7734a6493c827284df089c17c929924f209ba9dbc2f70c921c329dac2f705b94ece07184daa763165c2a453af8ada17ba9d6c5d70bd23c5296cc12d209a175c96c53ab825a2f529d4c5bd03dd426e180909aa293122c8a453a7807603ba9bdc3110e5e4dea31bc637083e08d29d2d3490e154cc61859330a64b0bfc99253a3884218e293dc22724f54e8617785e30e7e4e7e276904c8aff1694253857ea73b0b849c3539b8bf211e29c4c22727114e661b883c2a72f195c128539585d238d29c9c5e50c594e4639d938f852a0cda78cc4ed1e314e3639d937aa7171d149bd50f581f643d29c4c6ed0cea46229b0d3610f954e1e17f8324a70b1f2c4339202a7070be417f8b60a70303e4093537f8c621a729bec5bd249d4dee14f8336a6f319543845377861a0a4c19b537589de17848b8537385820a2a9b8c6570e114abe39192aea47b13b491e536f89da42629b6c3170d1e4dae3978720a3670c5c8d953698f7209b28a3c3170d1e1cbc8a341ff8e564aba044c1ff011143d6182868321ea32a2190c2fd06414d7e2b6935ea6cf08bc16e403d83da00f49b2c56702f94d8e118864b1bc54d868078c00a6bf00dc0be535d8b524d6e2b18446a6b3159c0f7535786be15d29aad03124f20c829a9c4170cd611e2736c3031cd94d4642c8810a423011460f427181fa13ec138921102714d3e2b18668a69b0c3c19b534b8cb615229a4c1f103da00f44804647832e06546c94643807a00ec12e452f8c8e14bc321534785c607529a2c6090a914d0e0838bf6a6830bd497d8710a67f0984020825ea67b13f41858138a6770bd4332933989da1c42600c30b180141661b080ed20b14cde27583ef09a2112299ac03907e14cce8e087caa6630c94808929c973b172c5ce532f86e24a6e282929a94a703ec07b8a52a65b126420b932b86aa4162994c5690be14c9e0ba8262a64b478438d5245837e4912991c3cf1c4d37b67a58eeb03a637b2990d21104d94c7e0cc8d7ca63b097497f817aa2fb1bdc8be531b89f21c6a305c60b0a914c6620b8499262f13ac1aa8440a62b15842d45313820e040400d5311993a01940c7530f830e006a135c30509fa32b41358138a12f1bd484b530d807600f4131512793d226a433a89ec9a230bd432c8d10a0ef13ac83b446588ca20a2044c089224d436e33c90daa617105c22484450932409a984c80708ad4c1e20f84daa60b0cac981c2e3064d4c063c9878d024d4a8e18a92a2a3fb18ec8fe51c189fa0c2c8078867238148de18b9236a5ff09742b88260a5fb019c08a52e3879217f49714e71845239c215ec79505794bee12f856d2255048e3c9878d02454be627785e10e214bde90188710f2a31aa97ac73f103d4bce18487a903f14bc617f8326a3130c043dc91890f814bbe24d9014a5db14240a152eb8b02188a974c65d0c9a351a973c3110e660cda972c5a10c594b8e2a485d10ade0fa2970c4d3098a110a96fc50f205531d627d8c74a5bb181c33152db86e211da125c2d1049607b296cc6f1188a143c91e51a9a3520cda78dc6f105e63c6c0f684c704aa1c4296bc0f119394b56394881ea5a7160c7a452d18a161c843038f14a1af435c3c952cf8c76097a966c41d0d12193489e51d5861613f48ea924a9af7370c0cb8d7aa5970e046d152c98166481a963c06103194b162c08620a58713ec1858ca901fa4752960c30924054afe12482dca2a7454c34e52bd8cd61c6295dc8710f2a4a7295cc17318514ade02d818e8b1f0dec2c752b58362016c0c852b381ce099287ec31b21f94abe3478c44a55b13e468952a98632408a6a0c5df1a814a8e348810b0515) (ReplayFast.packedGroup 6 0x38eaa2fc4d12199516e05081ee9557052ca2f8a9528b62aaaa2fd45f0b863e92a2fca8f28b62a7aa2ec6bb0ac21b042cd85990d921b1c0a5945715322ab4a2dc48f1f39516627391590a5546c627591b0a8af0bc438554558922146aa29c0f70606456a80ac4e5092e4052869d27f0bde1bdc869544f844e43d29b0d361065150b610b9302a8570bfc7528518a8530b94a0ecc8d1d4b3a9441053db845a182a909c2e5042e17149099302a7471964a11536f8c3e1da440d530d8bc24912974d2e90649320e178873f19054ba67a387d2a5731cec9ed52458e6e29828bfc5e70cc21c42886c30b24053d7617083249eaf1ca442b47c78dda06d43e38d129ea313cc24185169bbf0c246264c2f9eae0e6c1c78f5084eb013c13a48d380a6234a32ac2f70ca93026270910c979300b45e440c5818a4912119c233274523c616b807f0b7a0b140f8477d804607d22fec30b18c5096e2708c088113022412d8291053a18140c5425b8c4e096c28886012839096e19a8089811218a46a286050a22096c2fe80bb26dd17f604486291a8a466a12dc0890c521814288874511e202846ef80bb065a18a46a286050c4e2f048c2818b108e3bc475485fd25360f0c3be825b185117f62fe8f5d185e05cc3338c289ebb004c32986971eba45fc2554ddf9a8a0632478cd451c3a03520d4c2f91a4905ae2b192b88113189c99d862925d2377c0b58089017e14440a68f7504520ffc1fe80bb017e029c2fe86050c52189c30082ed0e8a0c34067800505ba425c26984c50a9245c41a093dd077e06a42408b8721de11d20d4c1a911e2447446841a9a8660c2c18488b882d7181406a92e90c5206c40b58ddf0c021444a15874d029a4c34a1484a7035150ae30292050c4e0bb4196942d014a513c1a18c5f2855513e423911324de133ca15542d802e04c4a15536fa85a0532974d44f0a224dbc3028bc125d150ce27a94330a2d5146234943aa5d31444300944f0e9a0354974930d829a1434889930d0801513e3028bc11c3a181406a9205065a0bb4a279113099a133c16e82290315513e30280d5288a0632a26c2ff05f60be457a544b868617429b8cd9d072636e2246c48d26e14c361e880a4a5d30034974930ca8930afc1455447a45a2592a22c00f0012029252dc4f509ee13cc52d5443899a1002a20c2fd18d550fe0329100a87b141423b543b80ce0de2a1cc78f0a3150de01f8364a857425c6a354138922123c5ca4f5d85e630a4130817328553d5e7ab83831eb9361ea088d9d282636e26c0cd871afe0e046c0476d8eda1122a1ac4d109861112a11c2f50e213126624851883530f0c0d4860525d217f42a49423109550ce9078814a86313d4911542f85920afc12f542d8316063418a8107240d50ae1168d46a853212c6428ccea84f146ca12d0a30651508e34586e4a8430bfc6315417a82e326aa0fc4e1139908ae005822b01d64c72a0ed33b0e9944c620d9130a83701b4094537d845a4df2a0cc39b1f6139c60968e70a11b178c99d40a3814642341f85417979e066c6685411a8223eec1c18fd2a82b36bc769811b1d29504e1c08da4a8230e3c1cd8faaa5e30b94978540f8ada17da62dcbcb023e316aa06c5bd00fd1236246893e9c1b073c0e68e0ca81712445c154098ac6159c12f4c4189ea310276ec6791db9501e186830f10954236022908ca80b19d44d3424b85e6092aa01c4df24d5500617a86630e21313627a8c4ca7ff13bc1f453fd869e11d29fdc30722b51db63ed8262826f13dc3b68136a7ef190c05253f1813e006a898c22b22613b8e2b68ee283b713dc0ed8136a7d700e41b2425b8fb6096a9efc66704bd4f7627084df13b14df63298de2970f1244242848f170d4dee383825b8886096c22051618aca1102217c42f22c141e61799078a6e312444e5536f817e05329b4cfc71fc20e3c6d7534b85ca0c92975c2e305ca25ca3c7c78f0271456e27b81db0271093617e915a848b093412251dd8de608a48ee52658922123c54b508d85e600fc021908ca49b0b441618264a47b0eec2b585f6a217442c16e5127a02648b26f9cdf303a63bca411c4f710454476183928e9d6f13dc17e92649cf73adc6c2811b1cf53d1e3fb851a992b32546c14d7d9e8e35f40908e76a05f003c81750bd860e4da2804c64b26953ace1e480a121012f3620292ea95e3136c20c860a94c313b49b84a0ba012344a3ddc2ff05fa2982358c9970f76282c306818b1416142c91b885713ce1eec3068607028a0c44390866b0de62bc4177895512762f344f4858313d618f4358884d201e260c4ee8e6f860e31aa578c9e70f76282c285923712aa39bc1788af09cdf1eec505850b0c0e279c91b83110e4225543798af1179b2f3491e4af193d227ac91a896c957f081c9264a0b94164fda516c06508ed282e4cb830d0f76279c50586f105e24e4419b8abf12aa27a45e6858315e228b44c14bcd898e4df45e64abf94160bc44f387bb27ba25b44aa8a5382ae085477e4a2d841e39bc7b94a0b93ce1eec51682ef141528b64f3830d028a1eec9c7833713da24ec4aa89eb13d2160c31e92f713ba1414931827d04f6213435b84812289286627690ab0e19282e4f5895512da055c91a8a0b052a27a2505c5c527bd1eee4cb8145224e142c18887210c0e18344f393eb14161eec17888a526dd)) (q (ReplayFast.packedGroup 6 0x38e4908913f1f3938e616384c505aa134c32f84450dba0982675c4d7098a17941f64c6198c2015c13a922917c5318613a8057166743445ed838f1a05015e5998057099a09d426b840096670dec0b78e388a5b14b45998d0706fa347a599c39106fe340a296cce319ce0e14675427586f609d4599816f225109d613a81a118c214b46774c6184ea0e8463050cf8d4a1a9c66193a719ed31862968ce6966709d45e9852d8ae643f213ac27507260e6c1bd816f22522f6a13ac16f0342471c5f1837b225106862b390fc82df067c0d0816f19ba09d429691c717c514b61cd945c84eb2f4c67783a119cd05be0b7819d199505be599819d0342064c29690cf04ea43f466e854b02de05b48758c610c261634414904b2352330a630ccef18d200941ea804d21b9311e309858d1052412c8d48c4702363182875c1930bf233446618c430c2643aa13ac275033a331a8d4c02523cd433e0ce90cf0ada3352867c275033a43f4663452d8342067413a8b3319ba067c29690cf0dee1bd466a856d0a920d0c1df89070c4e346a867c2750dee135c16d84cd098a46a430c8577194632ec65983430ada433a8d4c27503421bd46858d43068643862b68bfc8a5b14b430b8613195d14b6661852d004a0f548704b33833a067c5e74275833a067c5e781a104ea0674668427599ba0e3c2bc804f033a064c64d8cc30aa209d4a358b3321161de435286112352337aa35c0250ee9519e37a86f30d3550a637a86f30d9650a29d3c6f50de24e9aa32cbdb073a2f7aa2ec39317b550a6233869aa7df33dc3568cea84ab1bd437882550daa4fba9d3c25527dd4dae19a90f6a453342c1c48d22a38f0e5469151b18ce635628d4cfa71a3d461e8448d1aa1fb1bdc37a83430a91428e1a190cea11333fc1c18bf29f4f1bc437985290e913e767ce8bdf1a0e0e0c6754f9d9f3a2f4c1c68ce29f3b0dfc1cc8bd69c97392c67583931a3d392e1cb839d19cd38ee1ce8cca99b71aac66d4dfb9bf60e1c1c98ce29bf7340c1c08ce690d3131426988689bcb1aac6664cdd8dee1bd41a085730a9121a62b8844088270f542ab886908252ede0e790c0975b073c6f24b978ade40525b4c74505364d325afc4070b86096a599c55107024442573c6290b552b6e27591c70891216e8519298855b0bfc270942883f70bec1088327055a07ea420c2eb0b8a096a419c6f321f91d7e17a84e924511b1e188936a8d770f2442045cd80b2470a1b4c3691fa23ebc1c88fd686d30da42e68fbe86d30d9c1c2875e86970da41a586c90d821b1c7ce837b0d76365c1c68f8b22d22b6a35dccdd19be2fa47c583851f2d0da636086c906960da46cb83b7007214de0d38dea86d31b1c36086c91f3a2b6c1a586c90d820da47c583a922d10da6027834b0d921aec3608fa70a6e32042d285a103423d3c785855d00460da46fd803f204e3e5c1b28fa50c2e073c0508ad286971b043648f830d8e3e7435d8fa70696365c67687e30eee0094419885b009e01347c58ec522d21694640485b80de064c42d4adb823e3b12567c041088d216e08f8ace86971b043648f4f10661b2435d86c11f4e3e0c2ad85371f2e034c6fd83d706961f743f187fd0ec6216c56d8f8b076242242d54adb8056320402d818d1c3a3b140fb8e4b00aa2e5a567cc811d89216e0c981ad1c623c2a419c6c90d823e0c3638acf1f391f7e7c2837f1ef51d7e7dc837f1fa117361be8fe682471b0436386c91f3a048c2b286c90d82517229bcadb024514be11e8e7e82b300c40b141238246166c2b085990d8205645308a9882b31b0436485671e161b0435d86c90ace1594091852f02b2055c09185650ac2152c36486bb0d821a947d38f831f4a461c3ee87df106620fc31f85370b9a0f547cb452f8a961a947d38f831e1600c4297875f230d048e36086c90ace15842b28ae702463e0c7d28f0b0b8617145e1412395ce1b0436386bb0d9216642b385610aca048c42d8b3304323d3a599cb1d1f4e3e9478585c3047a2da474384c309d611041f780df274d216e11b854b1f063e9478585c30b8a00c442d4ae78b32165456d89c895cb47849114adb8d821b1c36485651f3a3e0c567c3911f2d2aae5728b328247166c2b285610b2a159c2cc86c90d761b1c3608aab159e515c8d48123171e2b5c10a91b1164e297e0ab8eea824751940918e3b029646a4a2b8adb2362297c2048fe694bf2b9c59b8b9f02ae10140fa4123a8ae052c0a2806d091e12245d68a5f0d221a342238b5f176e039c0915465a8ae052c5d99467091e38ee0368d90959f519456785650ac216542b385990d921aec36386c12352515c71d946b02962e72a35cf9d091e2722a33c447006a01f40088035236203ba261c4d109861102a30c4ff23d951662728441285f13242954f9b9d0a3e6c0908d94a3630bb4a178336989336547a581951e112b6e06983f0959f1b0436485611f4a1b043638adb0d7616642b385610aca2b3ca304ad189ea3122567c5c528b65164a338ad1090a46c4567546989d61102a33c48f091246c45714adba8c215842ca85670b321b243609465029617142e18adb2352123c5664adba3522b6aa32c5610d921b047d25463999e1a4488b54618d921b1c3608f9ca3530bbc8d4545d9b2e0e647c14aab8d821b1c35d86c90b3216542b085650b3651745558e3b89d6) (q (ReplayFast.packedGroup 6 0x4e7e2f1939ea5bf04b496f5443863a4972a1cc15710fd46e68dc8816a823138426f8914a81f0c1c4725373862e0a543479373271d4ebe14d833699b70a3466d53a789be226a9c2c05718414b7e37992de8e170bdc2f1870a9bcb13bc6f24f4d8c7a3d329b5c7290d614b2e39f85e3249d496e2f18d36a453407c948521d85c245d28c3c2ff230d3ab61468eaca3cf0b948ba516f85da197c8b751e585da45ba8e3c2f504c146a62768448a30f0b849c29386985b30b4684516f84520a341304e1f913622c42a28541001a0d0400b80a50bee21fc91685cb10c63f1470f87f707ae146a89fc2e5253144ee17d8324a2530c24a19452d8a5a128c44b510785fe3132847ccff06fa34c27afc72f066d223644688b51952227a6f7d08f0a2537961a2834124b505f60d6817c9a7714041b48343068a0d0420080d1077a225a470c8e10a820d0c1a085a70b5201ec1de490f89d2140c393852a91c30d0c1a083bb06d2225a46fc8df121e172c47048df8b86171446f4bef89fe11da3efcf5f1dde074c6f743699bca2fbc1bd834306820da469d913b070a441c89487dea27734ec1b48de517de0dec1a18341220e3de4894c541225134ee6f28bef06f6004c006837f072234ec03e5129835e1b642d64bb78ab22eda1b4c34306820da2883c3430682441c7d6839d1f51441e1c583851f6543ee27490cf89fe14aa6f2c3411bca43ec5f790cf035e3df41be8f8c9bcb0d0c1a08fab21f62fbc7e383931bc943ee5f7837b0026003403e50eb81a607ba86ec1cd1c2d433e8678fb107023f82867c38706fa3eea83ed411071a0e8c1cc8fac9ff7141c26d4f9d86fe0e2c6cf4cdb85da4b9a5f7cbef19b53cee28586c699b70d0c1a08cdb1b3a36941be8dae99b70d0c1a08cdb07120e547d54cdb86860d047d883831f8d318627b83032871216e172885b0a352f162a6887e8a5b3cec1a18345068e14b466d85290a3e14941be8d171a36136a296c343068214b45e28c608a5b0d0c1a0852c98c30d0c1a08c6106d13cee1a1834506820d1c79d83690a4e14842968bc509b53cee1a085290a3e149467f8cfd205534ee5f7834306823ea41cb8fc9035e3e125f7cbef06860d0469d4de59fa606bc7c34dd187364b2a6c0c0d31bfd34ee6838d99070a366a683c39106fe368a5f7c39917dd054e11482f3243905460a881530eb52da61768b6899bb084483e4cdb8a52147c2928d2f1a6240aa651c5291f7130be1a183450a1a30ba630c5210a4e40aa48fc491090a247a623c6f30a0640aa617c0bf08012fc63798bd4920b12144824bef86860d041cf838d1f512a9e0698aa59c1207d40e68f6284f309e48bb4aa380b6470a434c04b074201ba3cdc04f00461e6a3bcc5530b191a166178d808a9b0bac2e284e10e01095635c85690e0a441a03cc3d700f1094e2a981970ef10886022805718be37420d0cde519b634ea0b7c52918c1015e66e8f9d21fa152c34281a10a9a095402b816f19de32bc01283d52192185c8f2416f9f3a43f42b8854b02de2f040fb91170d0a06842a6806b04aa2fc402b86f10de6184c12983d52352412c4148221196e21a4a0b827d197615dc353858890d32a3c5e883c5197650a464d4221a352412c41487dd0f620f540128613033608845538aa50b22104c3b9c4910559094e66182550a9a327c0cd86850c263e7487e854b02de2f040fb911700ae43ec13e8cfb219e15dc2aa8c47038e094a342c6850dea1bdc7ce83430a9215c46a6854d19e600940d08d4304aa015c0b78bc11c3a07dc4348cb3186e1864025806f0ee21dcc89a904b0f6220b4676822117a234e418f80dd22763352342c6851f3921a64348f9d0d0a32ca434cf9d03420d0c2a68bf10dea066c6a18f3b0ba643722a6c25517e2341c2a685670342338c4348aa31a1e0f5437b86f50a92243c3148d1a9547341c0d08bf11e7618ac68d48699a0e15340d08ca304aa2fc430886171e76343a2a6cf9d0a9a21a43428be68a9b1534434c03702de2a8443490fc954301741d7807c8a9b16f41a1825517e2015c0b786f70dea2f8c5e9854d0c260f542a4857117d630c4550904322dd2a865f1857717de01a48c69417151e2a8455183c50d8618b2618c6a70d5a2fbc5ef9429179d210e3568cd884a7094c7fd42559a0e340c12a8d270d0b15b487e42559996341c68181a11a46095469590d119ce154402b816f222e01a487d826904fa3194696862f0aee38746538c310c2a01442c48827105a210c89a8685089a114c1bc8d1f075e2f6c012819b00dd09560b78d5104a9437637b86f1281d434635386ad1a5a332ca148d1ea12303042004f9d82de309e26b84cd184d3cee37b86f1275d38e626b94429857033c6154255a5c209546654d07899a135c0b78367184d33ae2cf909098c31b6c9b5469d8dea1bcc13e869c84eb010479d417b9a921a9c6ab405786f6015c0bd87db04ea31841c4838319cd31865ed837d17a509d602b837b02f61f6c13a8bd719c60e546814bf182de135c26283eb17e20fa20bdce3918c205bc020856702f6028402b82751a0e3e74630816f06f633ac2d786d7230d341e71c805704ea10d48688bd71a060e7c6834e3998c2159c1bd816f1c7216b2868d0d117b60e145ef50d187120e3468f4ceb82de135c2628ceb0e0e0faa71ccc6100ae09d40b784c509a6) (ReplayFast.packedGroup 6 0x8a442480c7026223c4321930e91730b44161825c916f01143838e37183d22d60cb81cd1e4922c679481f483af055c0eb48ad801a026c9f848a99b1a364c1c38d8e914b0034870489f801a0d44002489b801644821ecc89b07b238241ea8dfe87b30f641ed8fb091373f8c70b83d71f79225e4b685c713cd22461098328911b19cc91148898ed64a42441c8150a351af618686bc90ff13d4689487b8612318a43bc31111d1208e07b8c608f8f37bc853477b8e7630fa35ec28d1d5118861858c6a8a8b0a7c9154541866a3d22296c335036114763a2859f0dcd0da618487c6868b0bc49c6434383a607347b342778eca1c020fdc05703ea073c653401985b209da009c38707423662006c00d114a14b469d400d8026003400c93a706861474631830b061205140fd401380324e9c1a1851d09ea004c28c4343985e147400c8345068623fc4618369061612049d39432868700341a286050a3a13d41a184df080622fc8df924b286621c42408795027604e405380f1253624121a2c51d003200343028345118622e426f830928661204675849111990d1628e84f5003200341a1834524960c2c43887950276029c20085050a8250cc26f947c8a831204675891e8a4b10dc12e45239f723f441c18db68a3b003430088b487ff509428b4013801a2054433801287df0bb47564347860a318a1a0cda10a8a36b200cc34506824334617800d0bca16f46f28601003107ee30288b8803322d4458887f10ee13841758017a7e6492a009c71b05fe0c2430288e6801b30bc006801710ed003600c83ff114a0034470848106860d14285860d080230bc9d380a71136101c009401780320ffc45286f311c212041a1850b0c1a444c0538883060e4a3c26e902b281a49ba009c8c9223a23b2006c0130a8207ec00c88e1001a0d141a08017068e14741f78e3d01491476274851d058a41321a3c5230a820d1c0fd88e10902229443f851b10421dac40b90130c421af41a2834111224ffc29246bd912222a443b88e30d370bf4a164523802607ec00c88e10902051c45292df09d6148a310cbc51151148e96f84ed1c3d004e2a0834703f60064470871f0026148c45288f309da1d4a292c8a90a4a1a6a009c6f30902004c006801725be40ac3bd926f014a188456e8727114a146c410876b0d7a23ec46d85c711f11af644d86bd1192171c45b46bd85fa4c0c43f469b842e032a2a0c01903f615042de86f3237515161c08dc28a8315142a0947b0be5149645485c711350fbe37985030a4a15142a085f1068a0d0481583ef0c421dea1a3c01903f61bcc47085450a820d141a0869b068e1cd439485f1028a1af4815877b07d2188235ec8a5090213ac43f88771136208c458462191be249447185c712290d1e34d80190de62384310834709da5034927462183f615142a085f111c2120431084e509d6387c45246218c42052c452462183f62384240834506824334310469b8a160062310c5450a8217cc9278e1e83f730bc00c860d00320ffc45288f3115223842a08343068a142c20081fb0b4e0344a36889683f72294479850b03f6120428d850b068a0d0c200862101a223ba310c81b0ed2205480780a711e615041a0857d0b52186c2de8e3310ee0c4427b813b060e0c0c47588e5052623a20fdc3450686100405388a50902146c40a881b201e1da40fd80d111de15f4310940f09ee04ec17e947283f7029c2a085a728f207ec47b4547841e40ca28ec4e9188d0ffe00c88e10a060d141a184010026033c2928005188d0dae050906881974dbc28d40198032151430780cb0a820d0c1a2834106d60304423840107d60fa428080a10be24ae40a6436b81960d0c1a280c10802141445688b510ee4bdc44f40198a8a183c1a1834500321404848427780ae07b200cc019114a50442a2860f019623842408877116a08d61859432803315144838501114a0ffc28284f1099e12fc30780cb11c2120411a814d061e0bc439d8335274e145c40a88670a8e1a6c37884ab111a032c00c801302221504006818105160dac2d482d1184223bc00180d303d62224a1c887a846b12042a28541046a22ec78c82f70be64e9c38486bd0a3908d637885450a8200640098547061e0bc492785f303720b7419b8277046a063a45dc5470d36147426f89191186244497b890a8a3b0d0c28b8815201e219c45d8927123214742038fd0917750cc92588ba8a3b249c47e891911a2248c28e840708aa3fd28d4c2f5244d241e2a2860f068a0d0c8484347868a0d041a38095085e46a245dc2ff117523a61788729066d07ee410876b102a1ea448381fb11d123864708d3b114a1514479860f06860d041a380c1108e47ec22140cb86860d1428680cb080151f6635890aa8f713bc2f851fb803200341a0834723f523be1a18341077d23ae47585c311dd23ce61788f2a8f30344a36547785ca38d2a3ac2e1253151ce18388e6a81f232445c8211117523ce47991e891eb1384a2948f390ee18348a388f30606503a479c4f70a161b1c335872f06224974a398793201e1ef44028815275e23cc24280f908b612bc28b48f391ea4a7c47953af85da4ebaa39d0af18d623d29ded3bd0f9951c639191b2a8db0d0c1a0946d24be0e04a37c38f1b3551b61a183411f5237447e4546b863e0532a2ec48501f2456a8ddc07f2375)))) (q (q (ReplayFast.packedGroup 6 0x3437b86f50a9215bc5f58c310aaa06442ab8bc08aab015c5e381970c3207dc302855515d20e7436d8bde8aaf1334269829704fa09ec14990f70a5211e2111c619099a134c1d08ad300d2333c10ec605032205bc13e827b08f1012e943824f00ae321c6918d4317c6185c2ac8195004643043ce879f0f6244d4111821d063e012c0678c32809707dc02b8c8700460654025806f073e01a46678bc1032234d424b829721ed0ab602b82ad0d46322a156c1cf039a3052127c04d0dee1bd4378856b0be2512c2fb404d80ae0b6416381eb204e0062024c46500ae0ab46438d2319de155c0e3858d17c60e540ca8c110092012c0268c3318d209ec127458d85b20b1c02b80d303d5155e23282ad19de348c091858d08ca0ab4091855702de015c643819517c6064c55192e08aaf11941568cef00ae321c2af80310aae048c37b86f5098a1bc4269816f0d9617dc1e98cf10fc61d8c0b0823708821b3c33446cb898a134c93f42ad8aae048c02b82ad03ea065c673805703ea1bdc37886270d962f6c1cd86d5038e17d499483d31a5633c4825882917a21b7669686c50db91b561cd862700ae07d401886f70de22f0c41283d30f3e41bc2f79071105215a46958ced17a2347c36d86dc8d9719b435fc05705b2135c16384c50de20fac79e466d899a134c01980cd1c72333c0d191af048e2a8423c45758c4e17d2156c1230aae0ab409183930c32189c4e44411852e0642156c05718f60ab40e68c070822034c5e9441180ae31ec0cb86191702338c87e856900ae31ec01183a102de4fbc2c8882d226a21a461542ad801a015c63d81970c321bd437886f30aea19b45e983a100462e044128ce30f3a41bc87e87b10ffa20a42e98569044616445c78b91082233dc35682ac8cdb0b6416380570aea07ac006803305aa134c0d18aa300b644cc072921a8aeb015c63d81970c3215d45e986bf034629ca2bac3a10c4e2b4a2abc4650246015c16c84d7058e131437886f303da0fa42ab8c7b19de33cc0a78559039e065c1f385750d9e1b2c56b8ad9159a23745398ad50b82068c5e9869d004633ec41285770cda4ac2365ccef0d7f05bc725455788ca015c2ab857507cf00341f345578246119435f84c509ae0fa402b82d9058e07b436786cb0aae15dc36a86dd07aa2b340e787758d3a324a36ec69d1a591b561c98dfb1c9650a469646cb8246015c16c82c703da11946438d23039e0f54566858d872205bc69a4557898a135c1f4805705b20b1c0f68557072637ec1cd81f517b6065c02e858d07b630340198e208b1b07ec0d18a748aaf18542ab80570d9607d41ea8acd03a22fec2c6819b01a62f1a2c6d0430b191b2e30a85570062073c94446bf80ae349c6458d430c32157c0cb83930d961b3c35f85770d3a0372365c00d00ae1bdc37a85750a911afe845817982f220a2351c1d117f5119609181a50db205ee31485ae824705ec6a48cdf08ca048c45f8193098a134c896844888cb00340bd88d11a910f9e37b86f50a91048e091817b1a920f9c68d8cdf08ca31bc4648d3f0d4606bc5f990890236230a351ccdf07ce346c0bd8d490246232469f8ab9211d11960bd8d4911b2337a091c17b1a920f9c68d8cdf0de6048c2268465034a519c54d91b1152d119636486dd1ab2113c69f4123801a11940bd8d4907ce337c02b8c970dee1bd426684d3034a44b42a48d570aca33fc3c18c5311b22a8c23f81230d3911960bd8d4919be0694548417b87ce346c2328d3f071615e466f8057192e1bd426686f309a605ec877827d235e1afc3518bf31aae11340cc8c4b22961f82232ccdf02f61b2c34e417b8daa2fcc6ac846507ce346c65f800d071e15e402b8c970aa615f437a877522221de40bd861517da35523bac38f00ae325c02780230ee91b562328cdf089635641f38d1b099a134c637847f08aa0f9c68d8cdf0346016c548807d070200e467f446580ae1b5464b43e780ae325c1f384651a921b560cb8cbe88cb0f9c45f819319be1314269912d089213142698ab908890f9e66f84651a7e0f9c36a8d49224a10d455c8c6f18a606bc08d8bf28dab0f9c2328d3f11b6356466f8057192e15f42a98577119a314c36a906f105234c4219817b0b16186465f46d580ae325c01686f50de205845e482371aae1b5488248cd87ce119421a8d3e87cf23345f988df00ae325c67f84651a7e32fc4708d49224a31bc0268c11039e35542328d3f19be15841f348e1919a2fcc6988cbf11be015c64b8cff0062119469f88db1ab215dc30c908b105a333c89a846900de013463748cd91be33fc6988cbf00ae325c03c88cc91bf33fc46f8d49072634c246fccff11be2fcc1ca8d3091bf119469f8cdf098a134c02e81af238644ba232c00d11b6356446f84651a921bdc37a85490902131426985630881119602b8c9719fe15dc355839708ca42da46fc48111b6133426988df08f2333a46fc8db11c2237c4718bf300ae325c6ac8d490aa61904414906f0046058411b81211872314a471c24719bd237e47088df1a91238600688d18dee1bd446848df873a34c246dccdf11b646bc5f948dba2d231bc66f9429023e34fa292c0570dea0b1c37882d50a4a4d3a468c5650a9123360698c1a91930e1469848c3886a314a45fccbf0326015c64b819515462fca45dc417092e1102321c00d0626) (q (ReplayFast.packedGroup 6 0x1ec60dc879da06e22940f5478f888a30e42204783882e44623bcc4e9232d1dd698081388ee30bd438647578a0613a40f2c15f0e41077e0ef81e505b91c3e7789118812f074404b4083810600ec00646e58e0e3b8c1f846dd85ee4edc32a904d0dab175c09f415fa09a16cc0af46cf8d1e3282365cf19248a0b0415f9093059d0c86172821906411afe27f87568a2b13dc3c78514801b00346e246a7801a4f6a351c00d20f11a7600694008ce30034885466d801a2862331c00d15e1190600690088c1700349d645ff801a4c4a2e9c00d27991746006860a8b9b00349a24591801a4b722c6c00d25c5162e0068d468ab300346094557801a4b222aac00d25a102ce00680b2818700340614549801a20ca0e0c00d038114c60068a7a8a4b003493e44d7801a3c521a8c00d06a113160068bfc88e300345f64465801a174a213c00d0bfd0fa60068d4e85b3003493842cf801a49b213bc00d0ba109be006866283f7003490d41a1801a43a20bec00d215505e6006870e82bf003484c413f801a152200dc00d0035048e01c805d07560de45ea836480f315dc2a79040809b00dc0be402789c213d413b4001827e15f40008057009a06c40af8123004e01e426b84cd031a0184200404d8246000401380790099057e0af80270246000403c8c2682bf00040c08027024601e47ba8e3880f3333c24d82d5199e119c16794510516212c3028fa6804f04fc00086f700f2009c0d0883504dd009e013819300f204fc2be800102be05e437294630326309a0bcc00d0dee1bd48a0415f83f6272a013c0790002009c87e856f03f604fc137805705aa0b1c12f857d02be1b9459282230086134c66784cd2735057e09f800100f2009c87e856f04de05e40fd916921fa15ac0b782d9105241bc62e811f19aa2f3c0af83e885b3164466a86151935009e000816f001a1bd437b80792282003403c86f70dea009c2b58548804f000466a805705aa0b1c000825f027e154c16c817900f207ec2138cc7044615e48888043104e431401385f918b9109e02b82d5058e000412f813f05b207ec2be8b250dca19ac2138019156d109e37981fb16521bc45938123039e171459187430e8a2c8458e84f505fe4c1491141798002333203cc1fb027e000403c816f19860b646638179032e326a16cc6f5099a1bcc26986a521de06820bcc55302f2444203cc00100ae31dc0fd813f0002330c64d819705b2326c0cb8ccb00f20fa60698c0285b3326c2be805703622f0466586190c0a2a52156c2e51e064a52137c8431999094e439876b253107ee000813f1c7633320b7c05718ed04fe09f80010246015c37b82d909ae1bd416384c50de205bc129824f04de1b5c7d3862b03da104464d82ad179e07ec111843507d2332c2138465072a330a232c6f1152e2a64539863d039e3532213c05718f6322c1ca83d5151d07ee02b82d9058e07b45418a6f03f60e541c48427039e31ec8cf8c7e884f33cc8cf8d0e882300349d842ad979e015c0ca8c7684df1bc437a81230002094c12784c509a645841f34253801a1bdc37a82c705aa50242a4424f8d9a4d3a111c05718ee336411e8c42843b015c1568c7317fe074c659416f801a04fc00081230dee1bd426284d302de08740d385490b9a1594221421d81a6015c26b82c7098a0b5426986d71f4e1494315825f07da334c22480350bf105be091800101a6135c26284d302de1b5c7d385250c560fb4669844900b6069c8e1416f82461334269816f0d82519c23b81a71e55072e0d392b682df034426684d308f23a8471c413f80023342011c19500461f92024d46507420e8c68f4001800211940918caf02de003409f86f50dee15242a58cab009238747ba81a304f6316a024cca71956135c2668c250396012420041cb873a015c639819303462f2c0118869226a20b42c886410d4a1a7465d413f801a015c6398ca70dea1bdc2a484d7099a1bcc30886130c1e32cc1028bed0ad610046128cb7193e1afc1c980310cda01245e581930a6221a2025d1270f9901260348ccf099a134c8cc918d0821000600084d7099a11c4024804b0001013626b84cd177d012e01c8e208003012402684650246015c02581cb043a00040fa8f0f190e322c5e38c7f0336013c694801d084d000637982231666065c56c824f1052209c83790c5104a0004011813f17ad093e0cb824f1a4e340c30a85790ef1093e0cb861904a616443bc86a50ce21a7468a42239a46350c5f18d0b0ab206541c4879a843b013437b86f10439072e02686f70de2072c10ec56b182d072e02b81fb043a072c6458d431a1e18645c041cb843a0ab401f8057039e185c6438c7f0336013c213404b809211940918057049e012c10e81cb190e073c6a1421d80ae2f1c0e78be68397048c2328049049e012c0fd8619250e015c0cd82231916072c10e80cf07422a5402b8c8b0046154c09186f70de630dc3078869066a05bc0c08771226a2db469c8b4b20de20b4320826f02c108766678069099a134c10e441182de11e2111c1fb0742066c30c81cf03f6015c378806921fa15bc64782230d4a1a9c3ba42238b2220ac3fe840d0b962e3c54c8b930c0a10420fdc1fb1a4d012e12780570096088c0fa8d2717b6065c2a980230c2a2094837882921fa15bc69590d10b1615dc36e4223809601341118ccf00d2) (ReplayFast.packedGroup 6 0x3e422c4cd585da4392668c1271fde1aca666c1690b2e06c2663c653027d030e061814299871244a134cbf84320ca265dccbb1f820e0c7ed4cbb87360e3c7d74c33893e30ca65cc229238d32de0b292b499670bbc9c54caf867a0cfc3e14457895e12b433984569957175409f4ca78b3e0f12650c06306f1327e2748710868738341a14bbf89da2efa614cbd519a519360b2900b02d630a40de864d027d325e2f2904483cb0c4417884ef03c9324e4689132991f01049b24c698f96219c17f88fa8d53170c634462f8c5e1aa49064c8b833e38ba2dac5690b6a04fa0b0c19702c1321e08e81211acd31fe184901898f71daca164a7585c229d254cc081153131de17c921298e712643874c6989c6209a62ec4e5094614aa62dc2f323b9315e270882698a7105c24b847898970c645694c4782d234da621c707159d30ee83583631869237627288dc987313bc3884c378b6618b2619c743219d30c6142828105b91d5606c80510ea9001e0288081000d30be1179252809b01342b38ea1076216ac2d692cd0b1509d62b98274976f2edc0e78f2098572f546674c2789da195c39b92450bb6173c38682c11bc604fa612c4190d75308e2b185610e1130860f181dd05052346005800902291ebe09781fb11e11c662429432843748441f8416f80321bdc37a813f0ac20b1c3d8816f01a6505a0b7c313058e1bd43d8801908e223440c0816f043513362ff8c9c843713344a482231806050c494416f858e0c4c37a87b100321bdc09f85eb0ad611c42de86f311a2061c6108c1f030205bc4a4822318060a2c335895d05fa13f438c886b20262544550895a82df071c0fb8c9b1986086c3d7906f187605ba610c2c1045e08c40fd87b0983f0c4c0dc81870de20bdc60f81fb025e4d9a60fc2f70de20c4c0dc88f121061ec2468c2f311a11b2e39186570d95306e740811b1b210d0e1a18df083b308240ec4a9589962a520efc05703bd223627a888c982f04b49544c158e5e4dca609c3931ba12f4e1058bd29823015c7864c0d80ae315a472c4e511c9302e312903c8d0b13b434246bf892e1afa419c5091065301e177934c9177139445d4c03807617e2551c1a315452ffe277917e82b3157c0ac46cf8e5a1b3a026c567009900661638018978f015c5e34bfd80ae31ca11cc2e704712fee189917697eb0c048c44bf3856640820ecc2fb03b12fb617393c297d70b849aa4be785c249ea5edc21719c12f5e2b093c097a70bac8d14525852214920b5c56102d5091602b824497a30c0c94f4bcf85ee4b622aac3170aa914c6395853097972f545e2d209026204bc1bb88ad00360d848614bc38a0e20ac3904bbf8a0e2e06178831103c92db611886389697105c24c87fc83cb1ca40f24b338e463c62593d2630f952c96188872f24b92bc620d844295bb3a9428b47578e4e1d5a56bc0a118152b4e37893b4956f0c6c16e4aa189c64f4a54dc67523112a660148cb9218129d617e8a748fab08443ea4243844e090a54bc2f724b52a5626883f308e92a4e20b92da8e1f0dc43874a9190421dac80347d589fa1f546894a8f89ca465a541c72d24b929ee17d921294eb40d47364a738b7a3aca537c4e5092e140c398852a9433105c3489118924f19ac88c4925863e2352491c2e525211e0e3468782923f0b949148810923341247a8491589ee42ba488d3f50f95242e248926a920f02fc64248db892e236a482c4f7092223fe270851691fb105c24d915e91f713d438d48f9836a4bca47bc355098642ca479d0d7267923be0a0911291db0bac5af425b85d61714204825a91d7055c1038efc91d3123ca2948e788460f92472c4a3232d238e248945291c33c247a581cd1bf1237628088dc91bf12948cb48dd8e8614aa444d24b111221ca46dc4e5219d22c627284a50a551a9e39c87788d0b195c977447788ea11dc33580f121e51976432876b1eb9191e3a8904c849b0934194435180be019c4234249825e04c400d415d85da057412482d3099e1364478825d06a201a4611454b9d7a39fc08d8d8e849309240ae830f05da0cdc2a5864703ce47ca323d33b0a970c3c32e90230372152c80581730d4d152e12480a102ba09240f382630ad2454418781b905da425c6a08426878317b43a4424985da06e40f5830f1c6e15b484b85d082bb06e432e82ed061e05748ab88f105b9057618781b902ba402c176865d04920b740b28643019e445c904415d861e06e417685bd0b6601fc84b815d0ad604fa0aec65d0b7a01fc42481e7061e0bb419b88db0ac205742a592b7222e0f042a0894f20fa361c6838f9d1b31152e46d85610c8d057618782ed11b617ac2b0854b0cba16f403f8849066e189c0f381c7046e07dc0ae864781a635120aec52909020c7c95b9117077e1504323821b0f5e41bc0ae88b1227207d2323c685152a2a3c5498407019515063238541263e3baa323c6471e0e066c6ba48db861e19742de807f0d4e408a32ec2ed061e0cdc0a583e705aa015c12f86f10de61974302874891a308a432186f500ae0064238825e919b14141b8911291932fd409c48c3a70e33043e548bfa53603c48ea48a58412213a421c4850a2d20ce20f810308f120ae349813e8e0708e4381482785ca4852412c4ef22fe1bc4096850d0d76106441284c508521c42412c3c9098a43323fec3712879))) (q (ReplayFast.packedGroup 6 0x176c2e787f18d1204fa3e1c1bf0bfd1a1607386848f0b105c9eb473585fe344c63d88728cbb1bc44614477883a44f219fc35f0ab10ce62e18211104d0ad628582b484a30ce412888a2867b0dcc77841438a120b640a142bb8cba4f4a041c417119a0f249958083216509461288481091e124424288951156227420b82bb19de22ca15dc4f50dda0944242889d082e1244455848f112a120419f833d0a0a0dc488c91ed0cd61a44078888b060a1c6c435886d0f7a406c443865f19da137c3e182bb08ed155e38e815e897b0c742ab4357a79e0eec1ab858a86771a6419d44878a0e105c18e82d902860ff423f433b87e611fa15ac7210c021d4a157d22d04124f92128c33911460abc27088af0de2137c44c825111862272158c0c117950abe19c88a3056213d4376833f067a0abc15a8145111d0abe19c88a3056213d415742b5856a21d2158c251113a0ce4451833f06760cf445985070e6a21d409584f70562223c1888487097a22bc39487211cea34642338d3c897b22cc128889d0a0e0ac444784870672228c39a887509ee12f2243c339114613742708b81115d0ac6459878511661cd443a82fd0672228c27b87f10a362054410900f0ed604ec053873510ea0ce445182fd09ee1bcc128889d0c1a220410883270562121c26f8bcb11311fc6459873510ea094444e85070672228c20384091132225446680a71d6e137424c8ce68e6b094444e85070672228c39a8601114e101c2048899112a02fc67191128e6b1cd43c2c601114d1cd60a2888f0672228c28d88210ed629d419444bd8dd6121e19f833d056b04ac73a425184a203e407d80f10f090abe19f833d0a2e0ad440a82b1055e12f215bc4e11232204215ac33f067a2b7415a82b71ce90946465873506760cfc2798459100a2064404876b089a1fc444788ff115e240c459848705fe323445584df0cae2264128930d10fa50b4453490389e60cec19f8459100a20643f8888f11fe22bc276887510121dac194890314ea229a481c7250c062f3c440820910f91e5e2768b808e6b0cec19f84f308b220243cb812b19b204e499e82b70e6a137c27088b3111e226445781e58a160792467c50b1701232e19c88a291830a4465c478590ea222c28680bf0f090ce619c814b111d21e61e5813e900719ac1d247f1828a21d239ac33f0676200a243c8b31a16227222bc727103d0ce639a88950672343a1d2c4ff18a50ce617e83a50672140443c8457121a2304272852b0e621cf448b8913090e341c484445790f20e9439a88cb0fe2115c48d84970002233a3f8c8cb1206236c3f849038e621cf445988af24c633ea465c493074921e619c8899074a160417e84930fe2232ca168cbf1eba248c43e8879110e22bc05085ed2481232e1e484e70e6a00041d287cf0ece1ad43358e271796232c35f48cf89ce0f2419d84931c4e2f2c68288cb80c620c2460c4810672125c46043a5874a22aa462c66504a10e9625284e5100e0e9445948c199b224221d2c339074a226245ec73911b50e9668783a50e6a231c3f843a5828e0ce439a84e5074a230445e8489118a231e00088c397aa2f2c05d8830874b0e9419c87350002230c17293311132222c34886bf17aa2f2c1bb8830918712041d284ff0a561ce445743a58e6a2274244889486730ce41d288a68fe70d9445d43a58c020e923e4c2e111850e963f987c909ca0e9439e91968fe70ce44534487890e33aa3e4c147116622bc3e484fd10e91f2627188750dda33fa1d2c497074a1f24490848119b2051c46747f199b222723e4c6010672120424b891b08af051c66c88c6874b12041d284a5092e051c4658d0b11890e96252849708ad0ce639a8d0f0fe61f2424084a5092e0ce419d8cd9120624742028581074a498c3f847c99a1e0f4c3e44cd989f6336484e94408fe722cc3f98a758422183444047f39a1e1cd444a840507a61f2417e87f30d5222ba3f9c5030e6a22542408339067613a439387f3074a16044558d11246e127c443888b14ea22723f9c2fd0fe21fcc807876b18d6227442b900711152a3e39c8f188f931f2444c88af151e1cd444a84050e4e1ce445988ab0b02140419c833b08ae124c20b83a519821fc23e4cce105ca1cd419c833d112a226471a85c3080a1f22687c14710e91cd60a3873510e92fae07d8bea9a170bfc6754cf18556436a675c33f067613e43399309240532be11492a2900732bc4018458917f18ec38085bd21d91cd639a84a3121e22fc4594a938bda3aca45fc4a30e6a13a48cb87350e722a4a22bc89d0dda115c45547358e6a23923a3c8bf014e04ec3ca887124951cd64578ceb0e8e0c7c39a8a93952622aa22bc33b0916115c6784a938946475497b80f1113a13fc5494ceb99d6223c45982e5094614848ba889d1a0f105c6608cfa8aff01ec2bf4cff82560cfc19e84bd19f71f2c4914cf785ca232617e88c899e7017400d4cf182560cfc19e84fb09161f0c4018cd899d7128c67884fb113a105c6754cf18e261cd428184a305fa0b948ba88c9113a03c407b91450d32222a677c68d223133b698b889899d71c7488c4ce786720cec459889d19c61bcc20b8d051f5611d426d835b079e20aa671c3711139338627188988e6b223c39a88b2917f0dc445f48078a061cb4295445788ae201c8864cdf862e1d5a66cc33f0676) (q (ReplayFast.packedGroup 6 0x258c26f87c699df02fc64290cf210633bc2f1908913ee275c26f9420a1130bec6618491216e083428d82e1102a2084433876b2142429c84450a1990a26344a5924102ca0b2c04e8099028533be85089f719de275a850ccc30922428410884df13e649ac4d5508392f6433c4da84df210543465fb80f1254e04a2867c0bf17ee321483650c38602492285bc49125d142c685889f1227e26aa858c21119ba401c4d750ab931244fc4bc50a5841a0ca2844c2fb1eba27dc4cf8cc3041a25749208165013a02641659088a143330c10889d4a13b261c4c2895f2133085c661509392f251d44bb5091a88e26fa847c9bf137a49544c7508b863a027404c9089819e050a841c87b138141c683889c0a0fb31140538bf708d63f9a30fc5c70c3d20264049244a0f3429c19588a585c62292157c2e5055d41ce1b88ee28c3f082c30f5071934226f4834c4910f8f13d43e3505399862b7a824d0210be5410e57585c315d91b1682f90610d89410628286dea07b414c224503b814e03c409b503590ae062a0ccc1991df940ce0c58505178244dc13d847ea0572f048c28feea0431bdc9914e3986e2482471c4d4f827e1b546a74cb58fb632d40f64e3986e214147818ef11c713cfe0cd81951e7d1bd60dc86f504f13fee2fd8ffaa03313ac1af8442a02f18547f84afb891e124457d5009834207aa802c5b30c4a183a74dce9b1db2046c6db4ffb86222f0a7fac27d22c514568b1847501e2120428a4af3a15e2bca7f7c5070e3a11fa7d3d0af16a13e760b3818e9ecf017c83043c18bca0f02122c24503d53d2637884ed1c4d3cf63798ffa9a87481c081814307a2350a795c56126b13ca625f91589e4b0dc4904833b1e0d3c861b883c3235a48fa118c2310d2e162a118c23105153c3678689869e2b3c7421f87109e1f289c92a8a6a9e1b262440889769a5b1a6469685589d6f107475b433b8a0a3c0c2008ef1067638e2783c5051de2455423f42318462162a781c371108d30be0828c2e8c6f07bc0f8816502d20b440d0863701c93b8e2828401236e0f3c8734eb78d2e2db2756cbd70b6617bc394860e9d5711ec20e90f0945b141c36fc191109628b22e9c62d186e174c32086de9ceb15a473a46f58dea176400c4e878bb23cba68ccd191d893a060dc82ef23ea41123d0c12f0f4139d680b81ee9c9705945ae902c9c7b1414250859f06e218b49e784649c7711a4069854a9c7349dc307488f81e2223a71bc1f10ada07aa580c4e109be2c0231bc41d0c6e46f409f4e33820a06846184e2f8c6e11d423c837720c138861d183971b35282e14e8a0a9c3f105c24d91f89c2f311434985589c1b211c30385910d3a11dc36a4dff8bd215226fdc0eb265534ee3338d3a9bf3105c23a8067228937be2488ba89bcb4b3436a933a997713bc34e45399b920bdc20b8dc51e3214e465d4de389c226fa3f8c49b266e126c3f84dd18e56510a625c1b91895372639194429b8b178c922435789420d5a6c8c70b0c92162a6c3c35d077535de17289f886af14141b8859f06ad35d601c8f1c9acf463c81d84469ab30bdc27686071aaf05f43888f010da914e63a7853909da1e3a6aac12f260d353e0de81f0956f1bcc0dc8ab691330dc491f8899078535360f881ef00820682607c4f7181d3526778847e8677141c19d4caf821a041400d45eb852232ba2ecc5eb0bb204fa362c6b90d8a09826a3c057257d351692f8c1328de3ea26a1c10905b206840474d41823e3e3269ec167008d030e18c80c29a734844480844099774cdc69c90a0868332ec1a047f1882e19043f88d3b86be51a269cc5e90bae1fc20f9c1bd03e534c620e86389a5b107488c4d2b83d607bc2b090049a4f19ac4904d1ba382205268cc11b1d0d34561aa8d1189460ef2687d00f05c23722685c17d2869341e1e7817c8b1b0f2485c858c9a0b0b844ca4cff89be274236ac5e90da933ee14b86591aed33be26f887a99db137c8524c258a7e3aaa422c9df0a9a25aa19fc6f30a1e309419f483d907a2112675c4e10a3241249164ce793c250144f24ce38d42378a659c5a10dc11916322883f0f89325e37a90828eab1bd4612425184a21d52003c251000d1d8612887608a77094429d47c584a21f123aec2510eb91d6612887588d77108c35d4b6985de232a01ecb69061e0bbc2f281b9192e32cc01e862c99c300041fd4cd98952465a653c355094e329a65cd0130dd64f4c86584b30471045606388490229314e62989e0996f0ba45af48bf917e1bfa63dd2631029314e4088994988713848dc89048c47160c3114b81a87e1af253ac2f70ead282e2d08cb692434f2485746878e461954343491d88124b12343c7210d0e156248dc2ff0422282a3b2c765102124666348cdc922f084417d90a492270a6c0ae490d84220ca2135c30b0dda04ac807886704d61f02484c17720e6310a129c2e504a642c2481cc6925e123763c8886b195a4cf433580f10d79232e3a2938e9167129446e483985ca084441c48af89d622b41b091d2915703c475448a788364bf2451c3fd17ed227634c86bc913315942ac48958a0e105c27686f10e12413433082bf058a49d45e1488f8d221af2445c65f2631221e178866c910313b40be870890fb1904370859526c604fa43ac68f246e132443a81170bf60b3c9bc813e90eb08c486a4809984e) (ReplayFast.packedGroup 6 0x4dc95c82b4826f0ad417881370e7e298c24084ed082e057c88c4a63856a137c575813714c62b3c27a8517102a498ca19830912592b3e4c584df0e7e0bc4567894294c7051415a413795d60ad40a281371776101c7438a631c712eee27a814509be146440a8c571775298e0538a6306120c2c50d4a6389ea1c6c43884910f2a30045314e87880e13d40a284df0a2e20544338c571a26286a6acc4df177721ec4964137856a051457582f109be04dc6ac84071776299c5878491159d356669784ed2042221a581c4991fcd2b3e1b88307159e4a3c0538846826f0ad40a28aeb09be04dc2038bbb14ce2c3c2488b02826f0ad40a28aeb06e2141426f898b1ab2120477191ed014e03c409b89429ab3137c4a18b03860e2c62575cbbf0569289639486d522f6515a235c48f28150ad65128e871a9235642358aeb16060ad482993dd064a1f4c3fb89c313b6123c6464e87856a35642358aeb1c2f27644ed877313ad2bae3008a24856b0ad44048aea9c1b40ac81a4de580863c526eac3c91d0d351e0048f9c81071264041403d8e8a00f2326c29d0c99308602b8c208a830cd42a0446b87a611aa67dc7331ff5228e23488a284b309646a3433f825a0cfa66ac2f3243d1a1e285868682c3154c0b04b83861a335259ec28127c521d639288749537068c6ea404d835a0132362c3011535190e1798642856b11ac15a8a17167a2bac2508e39017e105c32b8b4b09da44643c7805f0d220bd43628b82967b2bac2888dc902992bae2888aeb02992c0617b85e30e212bae23589d71ab211ac51280bf0c022c0c642897f13b6269483c90a712d221cc846876b1eba264a512c2b508d633ec50bc9c3081227522abc2fb05fa285a235c55708d60ad46ac8a2510121804575840309ea40949924aeb8806273a512c557056a1e0e20384031391155e23582b51ab2128470687831602155c26f84071c72029c5128aeb09ee04ec3c8900f0f2a404c3e588711eba1c6c5878bbd114a429489f883895d7299c53284f50e360b948f04a259c72029c2ab8a2509ee04ec80787950f9621c47ae871b167a2c3c4528de515d528962ab8a1b14ce13d438d88730ed63d744528a251bca2832706c4a11a9233bc34680bf0e1d33be05f8e388aaf0bec17f82fd143d11ae23591e8811b02340e2446b88d60ad42018cef0aad361e1718adc8aaf180405f8c851396137c24889cf24d6268a235c2b5080e100c28885570ea6272405f8c851c1a385c62283710a0a02fc2008bf707a211ac16c8d8700ee16747904557856a101c20189c90aae02fc6428e0da2a631ca2abc2b5080e356405f8c851a16155c4f74d0b85f226aa2abc49106e202fc781855717ee03c4303850508020c943e7878d024e039c24c8d0a8aaf0b7c17182e10aae25bc7068998a11303c45a54f4789c23d1a841c4e105ca2b7283ec08f0035414e17289d89e8f0b94792c49115b92c0e17d82ff16053a96435924a9ab326d415a8cfb080626ca3c1c4a10f0535262508b0099f71444677814c98af0c2c62b4cef89320dc405f8ef1190a4102676c407137533462828d48959f4a3c8ad80a701e22b3a62bc3710a0a403c433813b0272029c0788ef1257a11fa620c49128652e0e8848c3e964703c4053833a9633456c94780f1014e3c92580c50506e2167c9e783bb06b6162a567c50506e23bc40af847e959b170c9e94ac185c24c9248bc4df12fd216e1718968907327e44ae89751362267c94a8165053a08a417992ce896f25744ba8cfb136112d645c863b01ce334219dc37124120cea1eec6991ab10ad68f49083017e321415a83dd160212d48558c41131512d605f89890c0232144bf82e521564ef44c242b5a1060ad425b84b509c250844ba82af13b512d625a84b7856a02fc642908307ba4f74975860110b612dca218839122e1f4c3fb851b0902123c83989c8922f229489f8ac090730bec66e921310721f4c3fb851b0902123c8398acc896f0bec85b913b0f9a404c25b89ee90b74bac17d90b70c0202fc4fa9443064a1f4c3fb851b0902123c83989cc896f08442a68e3520a50ad684182fb017e32141ee93dd056a12dc17290b7284214e44fb44b7856a12d61ee93dd210650844fc4363813a245c0f742b587ba420c17d80bf190a0c748458d43159e0b9485b82b50c021a34303841709360d8c3209119122e12d410893a918ad12d625a8f5d19da272225acb231632123c42d42b5817e2fdc18e8511056a11ac30087531c2e12d424784b7171a20e45c14acf817e0c748458d43190a2b3c300868d082e126c88c90b1139a33b63e9848f1e8d2b3e05f8bf7063a144415a846b0c021d4c70b84b5091e124425b8b9286c7126c966927306c6156248bc7db159d14e620b849b208112de1b18077247d12d683e8e5e87bb420c86783dd096a02fc642944d131613d44bf84df096e257c28c82e31d4912de05f8c851b8a261465e88210ed6379484944b587ba433c05f8c851316261c248897f280625e21eed0cf210602fc6428ced0a7220241ee84f510f6137c4b4873513a90f7617d897513b626c44f982e3036a229426f85c7122e1f2c3e684b5096e12e43fa87c107ba089c1a4899f09da387a29ccced0a22379424d853899db02fc642908305f6433c677908913ee25c44eb84f505c60824676508999861244104897512d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x403c99e80f1056a04dc0928169091a1af4338c4f7130a262465b8976891b123429cc1451259123659284df09ee146440a8817201e404c2468b15245a42bc55a8b6915e9123626f84f70a3220548078745091a145694e8978891b0c3414a938f058247020b4c2b5024a2c9426f8169091a120426f84f7060e146440a900f027203c428a8505228a1a4427b848f1f4d145627b8519143a2052246c87b028a123c5234331828a250a0b4c1250a720ad40928169028a2c940e24169824a1a4426f93fb01e223f2092c2b502d2123426f812502d213dc28c88150c02287a0b4c2b50a2a05a40a2843d12590a8e8098b8c82d314540b482b5024a04dc1988aeb05460bb40a289430a0e0c449738721053244da151c33115d6146c40b90130ce233ec1518145144f2504916892a85470bbc2ef92e705461e6e2cb862c8ce3146c40b901309be0514513433189be0cc4338818b05323e5a338c6010a36205c809879a8a2b146c40b901302d20ad409b84df07de3c340a283ef10ae146c40b901309be19c442b8417061a09a428d881708f214541778a63066d05a609284df056a1ccc0b4941309ea146440a8a1f091b05142464a1fa8262876240878482d305a415a81250e662b1458d8a1d028a287a50ec4df028a284c3e38a1c944f29ac5138a6c96370ad4092816915d62b1457dc1450e66250a513c811144d2b560a28940958b2b1421e4ad1902e404c7864ac58e660cc426f8ac3a8a626c23cdd45313ee2d9c4088b1a8663137c118c307286505a615a81250e66137c0a2816909022beca09841709ea0c2456885190cd62054246900f267a3304078925708f505a619882b5028a04943998169046119c64a091291e1d05a60b4851b102e0ad40928733026e19c423c89f713f2404c92a899e8ce3063402d808882d30cc415a812502d20514399823195d6250a0b4c2b5026e049419884df27f603c428d8293102e0c3439984790a2a08c466681690bbe43aa28ad01313f248b44ba447998f6146a198c2b5028a049439982b5066a262c496851b102e404c40a82b5061a04dc26f91c104523c32092c1250662062a092c2b509be049442b8bbb0a36205c8098331028a04dc1f781c5171a4fec078850508f22f047fa447981e20fbc0c680110012016c07784679a32365a198c12509be0cc42408bbb082e215c5164331856a11e4283812506221c84198851b102e404c09b81450a2a0cdc14c8b8d1fce3db42338f151fa2064c0ce81a5034607d47f68db70aa60e3c3cd45158a36205c80982ed05de19c45c64479856a04940a281c50662137c21e830727f6303c07880a71096454c668443d89be10bea298978885b019408743318a36205c8098815056a04dc186885726ee0a4c1f782c105de2e342fa8145038a47047a78fa51e2a410a0e2cd591285049609b85110e92049424081c50316105c2838699178211d20e2c2b5028a049420b84810a2204dc3a485070002137c38e847901e20714248848f148631845a641c58a221d2428384810e3a105c23c8b3d056a14443a4871d0a0e12046fc841708ea11e408282930666071419880751916069c0698c5f1c6607d47ca85f50686123c56a433186660ff406a8c0303f648146b38c31113e14b20e2c3f3038a0cc403a8c8b18be097412f843d1c4d0cc61fe8f9d01aa04c49fb4125824a105c09b85111c1a1d22169c66701da4c9a092c2b5028a0ad420b851b102e404c28881370e92141c00084df024a2e34198871d05a6145479082ef082e3fbc283842f07ee02ec06880cf106241b426d80951c6610b469e442f882e3fbc283840107a210bc836463785d224ba217c10d020a07ec133801a85a70ad419a8511026e1d2415a851b102e404c0928b8d00020cc4a2883fd06ee0fcc38e83110a0e0ccc16980d300ea001404a842f1d5a18dc338cf2109be146c40d876928a626ac30f8ac512ce186c561442f851630bc168907c85a7000442580d505160b4c04a8e3a8663105c28384df1a3a0ccc38e8df908f211d407883fd27f63c848208e33013a099e03a80d4838b05940fd92411cea392a092c2b50a2204dc3a4831105320bb420b851b10321e34283800106621c743038ffb1fde03c4133806b00e2034403a81252412100407383d1003619c466a81c484cf0a64176850720da2cf4032810520560fdc05b8831003610bc133502b880203541e881fb27ed3fee1bb94510d7a0642198c2b505320bb420b851b10321e3428881370e92141c0008d1d0e3a37e423c847507fa0cc40b29297021e07ec06a80751c650cc61fe80f10532141c2fa8f9d00d6034c09283d901ce1f6c19882629f3b0bb406a884b240a30c2790c51b10361da449e861f12553c56809922d041627c2743c5c30b8e283a562c5c30b8e2b125c6c4df1e19221e82685cf110d2bae26f9128826f0ad409b85b58e7e0bc4276904d0e1a173c2ed864f027d04de15a92b9026e2bac26f85b51776100c203849117192eeea09887b15f516d609b87830b6a0ad40a28bbb1ab1315e12f85bd00fe077a5ddc4df046916d657585b513e51456183851494c740cc14989b08b6b2bac09b8a6309da0ad41788bbb1a5e41343868f490c9e16d25ddcaeb026e298c2768bbb13ee16044e7461b8b02186a5ddd0ff23b63484567d0210c1d298e20184071721057e9fe943c826f) (ReplayFast.packedGroup 6 0x1be421e87490112137c28a84910a3a205440b901308f648b4250892a88f7404c92a847b128624bc93583ef1261147626f85170a3613d4338451589be27dc4f7893f080e17f2250c905102a205c809922d24c625d223dd2631586267c235c28d02b910f630280888663498c9a842b586022afa09dc5c7234d04de2e58bbc821b1284086408d89da3d24810808c821b1a440864089811225fc044843d026e137415a89db119e4f7209bc13701120ad40a28936826f0ad409b8b25087a02244ed4137856a022409d843d06620c1c27b81450a0a04dc2408def092211ac379831106e2105c3cb8b4b08ea2e9c078866b0d321a4c09c912316ae1e444909013165e153456f847b016e02ec7b3800d0f5e1a8c1ad8667088d11ee2828371082e11d43498f030ab20d6c3338440826f514c09b843d056a1414044847b16b61e5c5ac447b856a022421e89db1eae276209bc4f70a2e205c9fd808908f62694809925501e210f404482b513b61a6409b447b8112275a198c4f7174a2c945d084910a2e514c9fd881716aa03c48098f570d320cc45d1443d856a05140448937027602244ea887f10e21fdc21e82a30a3510f620481da86631af492a8b2c827702244bf86010112276c15a83310276100e95c93dc82770cc415a8145011204ec8948d49091e28fa09dc2b5066204ec0449129091e4ae49308b8486630ad40448331080613749ee82f1110d100e39f93dc8663051449b912924c211aa09dc2b5011204ec3a284e10df205141989129091e28fc2e988fc8663138489482a3891e076e93089c28277051449b84e11d4a404c18489d70922087c92a8c4d22b619ac07889a5026f1af44c9410d852a1472044c089021a101c09b82b503b604ec586922d028a21644318a1b24c61fdc5878905164a2c2a09dc1370112076c08684070806137c15a82a3028a04ec5de8b8f14ca2c943c18bb882770514203840309be48b442c8863201e1fdc3448b25172204ec53342a383b602240868407080604dc15a8309028a0cc450c41db854610f415182b50112071c0868403026e05140ed874511fa2bf48df833083b7071c26f85391d4a0c2c8098c4103b50a8e15a8089038e043420181370546180423d874511fa273a23dc60108f6051426f922d10b2218c80787f71402250c09dc4f7060e04ec09c8517014e03c428a4a01948e24145ca42a3856a02240e3810d080604dc18482a30e8a0cc44e688fd86e212842cf90ad186e48f2151c1450612137c151833189ea48b49078858811304342038089130a0224198843d8c02262a198c2b501120434201814506621d1421e8a011c7a285221ec2b501120cc40a2830b08790cc629c84df061631044c34089821a101c15a808906622c944f98089021a23f415a4a19971e498453248fd828a101c49e840708061f1e93089c88663022408682b506621a223c1c491060e2c64a29885716c91a260a284070ce224f41838783080e1a2424889ee8d13101c26f8b1928a6215c4d54671880e27ca198c10d06620ad2044c10d026e0ad40448671164a100c3448d4915b11a263a28b25080638f44e74671856a051418482b5026e0434044843d856a043421e86711256174e24085050e8a2da42e985950b164b34344864b1c5e34c2338c4030ce235244b346718e8a2da471e89a3091b03dc8ea443d89be50ca044c40309be022421e847b8c0227e221ec145054744a4151926109222e4a044c331028a0224248843c811310f430089430c02100c26f84f70a2e205c8099255139e2b0c4cf83ef0112016c03d818c887b18044fb433195d60514248893f080649844e542a3892229a20edcb11245a2aca0e2c9710f8e258a092c3d101290436092810d0a720ad2092c2b5024a2c94086814509be071428c84f51285071640a886710fe250a092c10d056a04940a28491127d04960868125056a071420b849922321c747f341c5828a07120b4c9410c6e38d449e410d824a04340b484df09ee146440a900f03b6128450c410d82d2137c27b8519102a403c1518125021a123424084df06621a6442b837120e640ec23d433189be13dc28c8815201e23f46008b23267904360b484df09ee146440a900f021a13dc0edd0af12f104360b484df09ee146440b90130546049409b82b50662141c42b8371087a03c4086810503b6029c904840107a2006c03b80d5066607ec90291dd171910f634c86bd17190cc6288874907de19c20b4c16902490a8e0928137056a0cc4151853886630ad409b81250546137c21e8b2510f60cc221ec2b5026e049415184df087a21ec0a28a1d0902287c20b8a2c943b0c340a28a1f0a0e1ccc50e4a1f892229aa21ec2b5026e0494151843d15f62c0a50ec6990e4110f627a851b102a219c68942a389be13dc28c881510ce05a41518b252496262a151c2a302d210f430088fd89222c4a21ec2a302d2137c27b8519102a403c21e848d89ee1244579443d902a219c656866b201e4cf407886bd15a10a8e24681690546262c399885708790a8e0b4843d09be13dc28c881510ce32b4335900f267a03c40b488170d7a0a8a28ac481265d123625087451fcd05a626f84f70a3220548078307211204e2092c125056a05a429c4125856a04940b48b25131605a424684df09ee146440a900f0a29123626f84f70a3220544338cad0cd6)) (q (ReplayFast.packedGroup 6 0x13d417082ff15ba121444389e08b83032c0448a1b09be121464688210ed64e744ce84df090a3234410876b273a205c80991070cfe19ec33982e5004e1bfc2e085c9110a191250ec2e10426055c9a382b9047d286e68284f52649285617f941c9183196446048238d0648823bdc6bd11360194880931c8ba71dec32c92fa8b9b12149c041d7842a075a065c5cd0196174c4e04637852219648da933f07d217fc75445d389be02240a28a5b13ca121428b881b0ed227cc4a1840728ba149456182a913162d7c4fc9391183e27dc4ba85c7104514561078f448197173426f808909ea174c4db84850a2e20544338ca91342137c24289bb080e21ec4bd863712ca171c4dd81810a2a032a31bc40709be21ec4bd84f5183e26fc63182a916bd174e27a84df028a28542428517102a219c50e84df09ea121428b88172026286449e840710f624b431b892b19d625042e99391127d18de2358c1f0c6e250250ac14509ea277c49c8c7b1979045603281148c6f18dc71a4a1389be269c07b8c61080e277a506cca914264b0451848e3817601cc06a45cd8c0a173240ec81510ce20722e6c4df011217344718145138226dc4bd88fd890a44a2471c4df14b6286c50a88e3090a23f428b881510ce283450eca19195224c250dc9c1136e286449948e394b6137c50a84850a2e205440b88672026238c26f8ca914322504498922d16d224aa50cc30b28b928563a284df127227944c091290902123c4e2859f186e475432080f70dd20a544d3490ba48a309c2ed85cf07d123f617888ca8b9b137c044890b092223f40a289c10b9a26da47ec90b11fa124452d8517102a219c50a92f7258224b250aca5b0a2e2054433924b1271242e4858a00941b2b0c4a14a01930e2784292893e8b9b17344bd4913828a2702485c145137923f64f288e3931614944a147a1927e122c2e6c6731bbd1496183945c88f7149416d85cc88f3102428d443d89c2484a195c2ff05fa29420edc8570c061d4a0d4c2fd20ad02261958089035210f40ed847b063202f464292ed01e2040c08489d508f2216c4b488e30f9a404c3d0854d13b637244ec47a18352022421e847b017a32140ed831925da03c4081810908f227544b482170656240c32b89d888f326940dc81fb031e40b45f38992868f1e8407741db8352076c4da432b811206a40ed847b08f20cac306834691c74a640e28abc868f06a44ed432b817a32141a3832a88f302240d488e308f1071619281c50651238e9ee847b011202f464281a903b61c4c70b8b7512162d02195c9b513ae26944b482e3214e0cac9c3451985c64e1a23dc1db23d10a8e39d91a883b705140d481db05462c944ed42a3835224dc0d481db080613d493188150546145a0edc1db0352022423cc60d13b5076e0d48479126e10f40d489d5081206a40ed4479926e275c2488478868f0c6405e92ed0212040c64281b903f6350c17b905b2621071610b8d0a835306a43068088835311ec0448319017a3214976843d038a0d1c47e81a9080e342c32b840712de04ec69289f08353022423d843d068e23f40e28319017a4bb464285190352195e3788509025a105c24d84ed0cae136c3c78441274615ac9df41a989be06a44d889f318ee27e20d4d043158e06a45764519863202f497680f1190a137c27a82ff0a32205441087b90ed6238c4d5942d12c523b69768103021207ec6428912868f10f423d814519da11ec0a289c1011211ec0a280bd190a137c1a341c5887a11ec04480bd028a32144768a01038a101c4f984df12de0b8c44389ee9403022423d88fd863202f464292ed021223f40c7491385ee07ac6a38d4291fb4bb4081810903f6035403a8d4291db137c8388407168e2df44858b7e91c70bfc13682ab270d214e03d80d4868f0d1c4d041c589be071417188e310a627da471c2e309be13d4a1541c592ea25c424881c4910f13d417f8f2490a742dc17c89b0908313b40be84990f1e45123c1c29926991a4e50685cb14c91a2617f942c8ce30c4c872447b88f647a2321c2e312c1173614886428a930b944a044c78636141c3048bc30e421a4c0dc82f7098e1b5462393a48a3b101ca2a451592ca253410a89ba898f0bdc0dc8515098e01fc2de900b0e2205cc32885cc8a2b06e46ff900b02e61522250c21514bd11ee28e847b087a19c459284a10a2919c695c89408a2b4ae44fc41ab85e24d3418781b90e162a5c2f18515269206ac316451d88f6022421e851d127a24fc4a085d30c1a250a2e9c491080e137c27a90690a2624c440d8769183e24ac2e38623030224a228ec43d08f6022426f85d30a3a1e0c338868909222efc561478389ee1e0c7ab897513e627dc2e38407197a206c3b488238c461f1e0c0895c8c470854311478392e627d44f8813b0922101c06582150bfb06044ad451d89ee137c04485fd0ce21a242488ac30a2e214c28e468989be27bc4d68407104519c64d788e313e917f660f860d13f1174e21e84a08a733c6c2de85e900fe425c262451d861e141c39487210cd61a4c51245158bc63c6a23dc43d08f602245928515128624f427a840716be210431b89131255145659284f70a2a147493189f311da25d228ec81510b232f4916896e8a2b13dc5928913094227cc65b899e894313dc26f9263102a32f428b848f0f8d11ee044860d0a22) (q (ReplayFast.packedGroup 6 0x47a2070ced9066a3af2064c0c9015202240b480e1096a26dc26f84f3090a145c40d8769085e0bd413486011376101c22d89a109762ccc4de44bb81f6137c27984850a2e20543dc867904e5116e2e392af137a188c4a6861f082b06044bd4269885e0bd426f84f3090a145c40c878d102e1fd440a880116661994276881f267626f439285bd1596101c13489a101f6452433c80e708b612ec20a903c84d3207c3928acb2676199417a86f3045239c42db85f30ada097c25e828f037e29c41348ab0885f137c21744b5a3d203860a280a902d2032407092d5015212d42fe460b8e5e4eba2fec4df090a13cc28b88172026289c306863681c305a406480a925aa02a4044860101c1173607385cc82d3032405484df011205a40a289b709e6121428b86011376101c30689651376206c3b4861f12f505a62888169029910be27984850a2e205c809909082d30324054864309be02240548601085e13cc0b4945d0a4a0aa43068546885f190c070c93913be13dc65e8817202621144f140c98192038421780a923d20c7409686f3011217f408ac0bd022a2fda2fec0a9229e47a2137c7250e1617ec137442f828a02a430680a906220bcc21783370532062a217c42f096a1f0c49880fb0112044c19a8ebd080e24f225ac601015110be0a280a901121804509893881c303240548089085e137c4db84b509e612140dc831b0a2e205c80989a128a624cc09680bd0c062fdc305806501c22b4a25ac4b5136d155639193e0896b137c8a78554885f17f406484df011202a425a86010f8e1ca40a28113085e24f4203893101f63b623e3c089015212d430087c3028a05a626f848509e6145c40b901302d11f0e26f842f890a149421746438a161e5a25ac6011426051449c40c981521bcc28884b5045203242358c170299032606484b50112190c4db47219ce214740dd84bc8a2b08a41478514897b08a433284bd04c9190e05482f30de6190c738851d037608a425e82650ca6199c2ac464389be155228ec1650a3912f607680eb0bfe12f228ec6f305e639c40dd81710bfe38745fb451584de3422064c4b50a3a137c24284f30a2e205c809828d045202a443b8cdb028a18dc496893d1282101c2e185150df60324494463789be13cca2e85250552151e4c48b5f1309147625a828d0152022428c8cdb028a18dc2a384f70a3918de26f808913022784248863727f624e231bc08913c21244054831701e23aa4335898110321d9c11484df1402277c35984070a2a18ec6848952896b12d42fec60d015112de2fd887c896b02a404484b5096e137c27984850a2e205c80984b50a1e05142fe92af246e1cac305c98f13764e544df45fd896a121426f84f30a2e205c8098145211e17f4330864f0ab117f617b84ed0e2217a42eb860b1e0204fa25bc145136d12d626f84b50aaa146425b4555926614944bd44b7896e155420386011279155626f84f3090a145c40b893f05de404c496855502d224f439493771252083c7b6455585de1ccc2aa939f1281155615b892e896f137c50084df09e6121428b88190a4a1d9c40b9013062e12dc5c644b5896a151c27884f7147618049b6851d94aa147452b454789be145c65e85470a3218045bc451985de14622a3c60123e112d640b881920261d9c4db82ef096a1466397938e896b0c5c4f08491096a12de394850b0aaa1c8429f866b144912d64f184df18a509a640d87690a8d032e2428adc815302a406584df011209a425a89e5136225d4279848505f2361a25ac089019602a426f826913ca13cc242851710421dac4ba88a5131622443e3426989be09a44f284f3090a145c40a88210f721dac4d882f901f648ec94c426989be146411489e509e6121428b8815201e510413484b50de2250c60b898a896b137c27984850a2e2054807944104d2205c80982291286262c4fc8c1705ca1c042de801884d3145c410876b10321d9c3c6822905e609a40e390a50bfa1bc44a1895d096e0c547388165051e342425a89f68bfb145c410876b214a0bec40b9013046e071c4fc88391e8e27da2e0c229062a04b456981bb05e646f431b451993ca146426f84f3090a145c4c588210ed606044ae8cbf0c0a27ca28cc4df05f6279427984850a2e20843b58f5d133d02a606588850c86170426f8485191a20843b591070d0602a428c89628153137c2428c8d10421dac17f85fd01522294a169303130a19fe109818112ad02a611484df090a441c3358a1910f619fc37882f5110e1964148933f1256257c05487c31ce121ee26f88fc8bfb137c2428c8d10421dac40b901305fe441c3398a1b114a4c0c91682130bfa21ec4ac8181130d17f62fe8988943719fc43d888789be1214883867312e119fe24292eb0cfd221632180cb011231a4442464589ea1912442c51912d521ee39b881e8c87170406580890c8621ec84684df13be101ca10464381960224321887b890a137c33dc2ff2865190e17f84f50c86191690787ca8c870bfc19285c985ca278a2e0c0cb011217042e486450c8619ea33fc4df142919ee26f8485220e1a0c64688210ed626344cc840710f632fc4bb81811291190e26f8485220e19cc4cd8dc509be121464688210ed60bfc32183248c8b26542e4c2ff09ea137c170939d15ba1f4c24287f7197a277c9ce87cb10ce50c43358c2709be) (ReplayFast.packedGroup 6 0x8b426247c78c0627b23e1c0bb00351d9617f93e68e7f260c4f3870ba51a246c27e893a801b010c00645bf85ee13b46ab45b18422260a23bc6070b2215644158476837706ec91243c784c61c146a941b7878e16fc0db85b08d0f13ec07e867904e20aac46441d99372225c4b681d91305186e202861a8d071394222467b83f607ba324c4970f09190e32882ce83571cfc0d54637845209922a3c49d247d12de3788d07210d092e125934887ff0bdc2f485630e2109be7d98fe1073236c20ffcf591bea0f5c7b641158d1e0a5425b40a984d2137417a81df166607fc2a384f30c6e17cc26e826903be02a404489d7136a0be41ff811512d2216c10b82091e4a27543018916822b09bc08a89d5042225fa1ffc67901f61214279900707fe1f2c257901c8c6f47a42f9c4dd0c9209a226ec54727ba137405481ff13b20324410876b015244fc4da44dd89ba09a40ef85158622182a26ec0a9011213744e881ff27ba0324410876b102a1ee44eb8515136907fe05481ff134913760a293dd011202a40ff84dd16a62e6424894530be509a60ff81df0152022413486370c861c8c0a28c450cd627444c989a5136a03eca3a92792061190e13481df0c6e143c0ff80a9011219ec4e88993134a089c4da82f928ea1f2c32189d68c6f18dc13446598cb212bca2946438f72436a134d3dd0c8607fc0548547019220843b58145136a09a489f89a48c8707fc054808927ba274426ec485126e514c4d241ff83fe077c32192af0a1e02a4044867b13a2275c4da84f3090a1a0c4ea868707fe330c19484dd095e285c3e587cf10021e3405f860717ee03c4093845901ce0d9c2008ef107a205f42ff835d08911a1e10c821112a206044bf46838e4a17ec62284d70bb6220233dc79703bd190e0ff85110c860534324d2d503bd190e0ff863783be02a404489d1126e264c90e89b50c6e137446746378a4a18344bf45fd8c02077a0ffc1df0de602a404493dd0bfa27440648815102e208480790130ed627644da9441126e04b431b81ff13aa153466e8969109225fa0ffc0a903be02242fe89d1136a4f740648815201e510449b89d909e607fc4eb8f4705f6180c4bf4637a7ba032440a900f288224dc410876b132618dc7ae89d705f607fc4bf89d5197e06044a843ff89220ffa2fec14527ba022405481df13a2032440b90130bfa0a3432189d9126e1534292896908d625fa321c2ed27ba275449b8733269a14944bf45fda7ba022405481df13a2032440b9013126e14944bf85fd03be02a44ec86370a9a275c28c89688bfb180c4ea45f3828a29220efc0a913b6077c054808913a22694201c48509ea0c143418649095e31320efc5470bfa100c2f986f1080e02a433d812d062a077c27a80a90c8626d233dc48509ea19ec46080e7126e03e418587748cf724dc4da921d132517f620185f3080e02a42888751103e26d44eb91871325077e17a82291ce20a4499d86650b6e097c0ef90648b9f13b433293408807051405485470b9e100c2fe45f3a7ba022405489d1090a17cc33d89b48be705142f94659860619e463a4649995203ec411462389221d92203c0a90112188c20384ad19fe4f744ed82ff0c86207c846873710b6275c8f0888c8c872b044c944078c4602a4044864313a2276c24280c905fe441c41086730d061dac4eb89a51eba1cdc4c99283080d190e82989d113b613cc24282ff15b9188e0548623028a26d231bc9d9056e264a311c5470152188c2e784031369188e2a380a913b617f64eb92f7126d17ce2a380a927ba173e0648815201e24dc31089da8a8f022405489d089bf0bbc9c744b581f603e451441178bf64b2c2f1870b022e12d426b445b8b420a5c3168c370bb60fa4370864908e1101e17a8659187e0a4411485db0b9e4bec1f48cb282d303ec33c901a819313cc42140a9819202a426f808902d2116c2a387230d9618348d985f305c6101c27984850a2e20843b588a5253225e2203c2e3134e277c4c09299080e1f443b4861e8be725ac4b7895f12c613cc24282111522145a2a3c169019202a426f80890a8e17cc27984850a2e20843b588a50c0218344c28407213917ce4f0860113be101c84c454789be25ac4b88f5110421dac194860112de101c108860d21391476108896e82d30324054808908b6155426f8547090a13cc28b88210ed620643c688150f7217cc2038cbf02d204b418e860d0bfa147484980bf17ee03c40838101025207ec95345fd997e0bec1088f5d1986401c4d6899b097a25622f9c54709be12142798517102a403ca208601127a04b418e860d130a1214279851710421dac40a87b905f642947ae85f3055627bc4cc895721b612f44d545f385f63d748528f2525322abc59d84bd16c5151e18f85110a8e1a1c18e814c8a8f18342a38981080e084466189e08a8f18044ef451d930e251c25e851512f112f617b84bc8a2b0be46789298822b0c7409686f3022912f611491bd0a2912d62b1862c88b7032405480890c02116c4f184b5097718344c444b589be13cc242851710421dac48689f088b702a4064860109be116c27984850a2e20843b582e50c1a12d42a3442f8cbe10ba22dc0a901120324300860d08b6260425ac2fb2695116e26f87cd20262b344ef442f825a316c148851d16b909a6410876b135e51d44ce4169863e)))) (q (q (ReplayFast.packedGroup 6 0x18fa0b4c169011a06862768b010cc21b142c5416982b6235449d816902b6279c4c182110ea24f620b4c50d09da427c4c182e113ce084442787d10ed21f2c096808d05ee2f3c0b4841720421c740be88410e2216f44f4881b13a505a63dc89e9135205a44ee415b82b6235404685e305ee24ec18a80bf0c3e041c08081fb03de07c406a80370341056e4dc83dd038a279c4c1871304220ca43e58867255a056c51189071661056e170815b12750f760e289b913ce1f544c141c593720714276808d127627b45e786070e3a16fa0e2c08d038a0f744f641c5838a16c44f346c589da193c58046b3842207e2337c63b2671197605085ed22e11646641814c859f02fc06a408d92da02342c88737059e0bd478c4591859e023497a89b9059e207c2c889e90cba0b8c17f83250f96219c94089a88b23053432e808d0e4a16444c180bd190a27a417f82e3064a1f2c433920313b91976046872513d9176e27685da8bc313b438486610c9e109a2dac5051aaa22b2167c08d0b6a0b3a2e9c9ed08b74aec49d42cf92da265c4dc814d059e023422d88090d9626a411389dd21ea27b222dc9a908b602f42e945db8bc207522e9c3190c06089c17c89e90f8e174c8c386750f9627743dc8fa325d9116e11382e705f227a44c188a50f961ee486d89dd08b61b144f6445b8e4a17ec622845b0bb620aa2e9d39d13d9072617387b503921d6a22dc72511290b3e04685b5011a18144dc896d08b60b3c2e9808d10ea265c32e93d5114a19ba32ec7cd0f4a174c046895502ae49142de9347036a260a2e9c213041229fa22dc5d313da180404642cf8302023422d82cf0ba626e230fc0bf240d174e4f482ff251a053419287cb10ce480c2e9890715c5174e0a689830e26164610489070e7d116e39b845a859f02344f687250bf60534622869509ae0b3c3cd408d811a279a20ec505083912861468229281216a211cc63b047216f461c409389de191a046c08d028a024a1a2c48b0fe902364b6893b01264ae404684a113d2087c4d4408d81260234114828d068a11de0c085ce868b024c046861f0942174c1868229051a0d14378859108ee082c46186b28b23188497b900d0b2111de27786f109fa260c4ee83c9036a141423b8c7e8ba7024c04684a1061a08a414683450cba27a21a2c2f1068a174a32ec28d04520c3497b91c1106e260c10584fd1306274c4ee81b50b8e2f348ea8c7f1646271a250c61f13d90236049808d132e1ac40c082f109da48c419a84a112a90236049808d06d31cec358408d811a187c4f6865d0eed0236049861f13da1ddc4cb86b1061a0bc419a84ed011a2bfc1058c99159d023617384fd02561bc42e3807f011a0b74112836913051dde18586b3041606d4925869d90de1eac0fc40b7816e02ec456869d00351ace58292f7160d11de05384768c3f187c96a8093812626e230fc09326d626e2049c9e712da024ca3586b30c3e1ddc4e9441d8792136c20e85d08eef13bc378876586320ac429d461f8d661d9430f4647a212191a30fc61f0f96085c4f688f913051d963b284ef0d6651ac3788777017e07623bbc31d0a751d9604989d28d6751ac04989d309de1acc062c0bd190a143464e81070202444c4568379018a41741ac84cc8e7f27b44ee8ca513d11acea35809313a613bc3598723862a02fc9038107020222b488491708d6751ac04986b313a51c2e17a88248d6713bc19fc315017e481c0838101115a0cfa34ec36107d5191e17a93a30c8d19be17f8b088caf0f2423b453b8a1a14ea30fd383285916465da92ad160d14ee09683c9017e481c26d88a71de10cfe19f905c88ef3554200c505222644241bb81d487db141c27786f1079207646aa80bb115a322423b41d98a0e13bc37883c9222635543038377115a0fb464485591056107462c8f3c83ab22b48b840f38bce32ea049c9e712da024c1e982e3042e0754079938303b227b44d483230eca1f2c4ee88f91306195c64e41d985c627b449d9331135103ce07981d503b202f464282e313da277427c932483b30b8c0adc98313da246c27c815a81e7075404987bb01e608a414889ed12761cfca168313266503ce3dd82170b8e0b8c49d942d114227b44cb87cd09fa1cfc38587a50f6a23240c0936101e6255450e81d701d2001a0eac0930e4651c4a358dc9188a19ac391881f042e265c4ee8beb1351071617e899710462772049c9e712da024c1718217038a27a49c183230f96219c4d4928113d907164f483d3124a024c49d82170b8e0b8c0e289a90f961f443e782f90f721da43c68bcd138e26a418e80bf240e03c40ea899703b2277481788d10916029486841d9817e181c18e92070a1e0dc4781840108ee1a741e885610ad60b6403b83be83ab089c80d90db0cd631cc4ee409392da279c4f48217012624944f6893b194a056e48389dc8127279c4b6892513d2085c2e382e3062e1bc419487cd0f9e1e943c6809305ea08a449d80bf240e39c448380f1036627740ea848b02aa164495981268127265c30683170126241c49d40938b8e085c18f83290fa21da43e787670f1a1f343d287cb0f520b8c450898303b2277449d82fb036a06dc049848b017e481c0ea80f102b6055c0948127047a1acc35b85770cde14ec30f910f0eee21a2411cd0f18d5206e5e689c68feb19cc8ca92c0898b) (q (ReplayFast.packedGroup 6 0x124432c4351a4d2245219fc09323d1028e4af82171309024e04980a3028a25ea151c4ef0545028e0a280a30126263a18fc3c91e5d028e051831d8a7602a2116c5b1115a08b217ac0ed016105b60b693de84d3120c26340a3812605140ef85110146270418489bf09c209a462089bc84d313840ef89c104d221fc43887f705ea03244db42f5938213d417a8513091e222c4d942f59376102467789b284d30b3c0ef40a389de0bd4096850d087a191a041cbd50002020c5a540938146024c4bb40a3812609a429d833f0146024c0ef82fb063a0c7c35285110ea230744cf899912c213d439a433f8c02024c0ef82fb025a0c744cf84f50a1a10f416f9324863b0c741ab40a3812609a429d81df01260cfc4cd899f01462654201898d261a0d4219fc2fb067e0d5e4ce899f132a138438c433f85f60c7605f88cd133a267c4c884e10167123ca1940a389de1bc428480bf0792444c6aa83770bb61002049c093014602a41ab831d01660cfa18ec3570d4a0c7c288831c86af14e41ab833e817302e49a143578b7e14e2116c45b188a189c11686531e010c7617a8554814702a40498987014626042798485063a18044c2870b1312032c47f8979102e10bc809854d12bd0c760518981090a13cc4c5840312f20d4417f84b921062622051c5eb259a25e417c8357063a37246e88989130a138490982ad12be18ec05143578bd6142418f812d13160d5c4c2851109d6222c70f849b082e25f400083df091e102499d874f1fcd0d5e27a897905f212e44c490ab09c20b9484187cd0902123c80988bf12f90d4618a80bf0a1a442488987230c3e0d44080943b0c1e22b42dd83f1244a0d642ff42cf825a143415ac3c90eaa162c13b835f2199028e2ec80a28127024c15a40b385ea143c18e86f3025a4cec5ff9077059e121c2ea83cd01da228c41580b2812702a43858092859f13bc2e0409381260b3c18f85110d4a1d4c1ab8857067d0d5e04982cf063e14443528753188a143c09683570eaa1a7a1abc093059e0c7c28886a50ea63114287831d017e444c30f88cd22d10b3e300809383be0b3c0498407059e0bd42c642cf83be0b3c1ab91091d650b3e352831f0a221d341f68407014217941f892410c5a467416743ed880e0fb410489750ee625ca1f6d2eb0aba0bec19387cb0fa6219c3fb88fb13f2279427080c8856b0ad4054833f07da13722e0c6652676105c1ef90548147028405f80a31a85137629d84dc8a3b082428e453b8b7e0cfe18e86f309d60cfc29d45bf825a2fc22d8c1012261121e28786f3025a41dc1e683cb082e34ec41584871bf220cc07688ae856b16c415a4093863e144404945b18b620c7c2888093015116c617a80a90b1b13bc97c812d0a1a163221ec4ef0b1a4be2059c14305b211fc20f80b2856b0ad426e8369825a14341b442b581520ad41abc35712e625d448c896e86af0bec45287cb10ce23ec4fc843d13e50ad617d82b512e625c44ba84e12866123c242896706ae25aa15ac2fb114a1f2c3e988670f521fdc47d89f913ee138406489e50bd64b344d8858b056a16544ae829d02da4ad22aec0bf119a00045e545558cca207c97c87508a7326243b9898a899f13844ce44c78ce6313225ec68b26c512e639b84ef2351032e27982f905ca1384065421b8142179410d8ad6891b071c7bb923914a5116e34a82770459072611386ed253a07243c843dd9f863baa1b4ceb30eaa176219dc2e90dd64eea138c2e90dd6404c381424386aa42cc1e583f1265223da116c3f121020d7c43c41c599721f3208bc11702b7056c710826e82b70e441ce839f1b3d05466d893690716368a08bd3711b5d031e0218364818701dc039801a811b0234549808d05ee1bc408b8151025a056c0dc83191896425c3d880c7013a07ec0c180650daa030c12584bf2845056e0a8814502b506ae73d8c871cca047c6ae415b811a045c0a881ab02b617040c541ab822e06ac40f41b7813a3c7a0d5c08d022e42340d58751229e05420d5c75102a2023408b82f70de21c820adc08d022e06ac14e815a8357045c40f808d022e4234046811702a206ac8a78750835704b418a84bc82a3045c04682f7029a05440dc815d061e14e20a8c08d029a054408b818b0532056e99d86651a1208b436a4151811a045c114814d051a0c3417b866518ae4cea08bc08d02a2045c0d5814506d20544046811705ee056c0db8b17166a288c10f8b390e52131c598867904e208943cb84cf156d06de0ad81b70ba626a20dbc60d022d056e0468c1f022f02340a881170e7619546c88368822f02340a893a1022e05440ad81b7162e2ce40a2848d144506de08b8151038a05140db41c582b627b20dbc45b1351056e9b58150822f02340a893a102a2051408b815a82d30024077415b811a0bdc4f489d313ce260c49d89ed25ee13f44ee8d1323aa21b4437887101e21d9c3b487951802029c19d89c70926160430d86b70b7a19ba08bc08d02a21ca408b86b082a305440b48b1f011a06e40ad8b450c1a2dec0a6944f017a0c644768b7682d3265c0a8815b1352053496b8be682b7307c04641519372265c04681691b8a05a40ad808d0aaa27b437686a505c2427c4f389831eba246c3e587cd097213e443387b502a21c5c4d489d313ba19f434081b70d0a089c17086f9048608fc2ae87c5107e) (ReplayFast.packedGroup 6 0x6fc2d780f303ee070408984ab1dbe3dc47fc81d51b7a034406986e5000638647f38619116907567b8819b13f60e847f341c1846e06140df8001056106fe0338237030a02d4288814d01e60c3c17683370632044c898881f0b2622b4067835509d60dcc0ea40f386260bb41468336816b14440a08067046e06140a680f3016a06fc19a818104520c3c176809b045611a434a8187115a001400d82d3038106fe2888237030a019c0a680f304520cd423b8748816b08a419a830f05da026c130889d0c12090c657409b837e02d41e6809b011d03ce0338237030a14440a682ed01e618343a486a117fe4df42e8440789ee514c4d789ab080e268a130c1410e924cec33285bd00fe129c2e7933f04c20b7407581bf0306006a253d33b17fe1312234c22905da1dea079c237030a18342888141046e06143a484ef01e610740608bc4881b22b400240f38a7a03ca18cd31904ae4cb212dc2290ce2015c12f417581da05d49264067815208dc0c2806709d604b42868755067e17442698001094e34ea0ccc3891fa5040e0818f3f1af5040e7b981991b1102f605e831925da04240818143115a096a1e5c0371d5d0d8676984551f8d0d669be813e86af167409f4243a67e0b4c66341418de61bc43a44067828a019a057c0eb00350226176878280cf08dc0c2860501520d5c0448237030a0d841ac80af013e026c0a08c9d099a019c1bc92fd01c6036c9954141817a0f2a057c5110ea60f4c05e8133025a07dc1218e5f1c3234fc7f383cb193a0504033833f015e0de4260877f23920dec82587f9081a11a47fe83f10c260ea47fc44699a7e0f7c6058fbf1e663fe21e5c8ef1939090e1218b8686b308dc0c2835906c30c6409681b905e6028484b87b086b30d5c044851109560d542758237030a0d6464e80670b2622b407580e30892477c2d9932886b30d5c044851109560d542758237030a02f40ead11309963ca41f580d30b660efc2b085f0811308dc0c280bd063204b4284808925da042408188ad04b6050c1188237030a0224456835904b611a413381d486b306e4179928a83ab22b41ac800120ee13ac0ea80ed06c20f2c994905486b30d6406183f1262a0efa1abc0a90de208dc0c284ef067f03143b2425b837e42a2118c41720b103f607e8edc816f13ac1e480b6830b08c4242833f0552024c0c283570a2a096c8b74515890a03e41838525095e31d433584e1015206141518f3b135e100c4fc4357867e024c1548231030a0d5c8a380a905461214226916f1702143c3358ddf12850d5e19f8093055208c41ab89310806250a22eca33080629b21abc5150309067e379850b23a1061624282ed030a1494270819f04520a3412d92ff24321994329855913f24bdc4fa419f830a1494270819f103e1ca41838c6b0f2a21c443f89b106ae27da0cfc9af06ae27d20c2c19f015206146418cdb0a1e1e844a1419f8152061464186010a1e032440a8867141a250a0c2c0a90a2211742dd8185118a067a0c2c5bb08ba02a42888185033f1d241f74185851a08a427582ed267619945ff93410baa097c18682ed030a067c09f889f212e217479680d48b7711740548485089a144408986a10b8217342df87490b7613848948a3501f619e477445bf889a044c05488c50b7d1736518840314d51706517840314cd16fe2df8403126116fe51a8a110416170222ec44d0b7e1384064845d04520bb440b828d25aa404c25c85cd1702479497f86530ab1173605486950bb23aca22ec93f09c2032440c87670f1a205c809881510021ee424284f30b9a24c418080fb0cf2436c8a4812908ba1ad415580211a521c022e6c44d022624c42e0c0fb20c516fe96a89408b7711340898a3301f6418c105820f141e27fc050829902ca40b47258ebf086e22e22d8c5a50361144e3e58cbe84b7039c18384f301f21dd2118c2a9067e155412d8093080224e430084dd05da279411889e105361d144658113134e03dc7624231892208c212dc2a901260cfc2aa825b0a2624e405480a109ba16c44f29129091e16ea2d8c4dd060e14544f0849122b6514c07889a70d7a1c741f74513952602a212dc09305520cfc2aa8939015213dc2d889df12d6278c289825b012216ee2c989c48b630c1c27789df12d606d410588cf13ca1a7443f458d93f225d412d89ce897312e449e4487890e02222aac2db011114e637988c28a2706d4105883d0a99143e270894089bb13844f144c793ca1cd44b544b9925615344a044879116231a16dc08305b6230a0ecc5050de213bc0ec865682c71e640b144838a0a494222dd2b9131110f630b8016880f13842a684092389100664185fc855325dc04982a9067e17cc1518515125a101c24289810be6123c20044079312138427b8517080e205414d830d045247044c5442f86223d7a200c88b12f90aa6049833f0552261c2f98c830c0224b4200898913160c34114828d1a362412203c92d131223d44bc42a981260cfc4c38511125a0aa4203874907de1002203c5f309de19743788491267616f42ea8401061a08a414685cf00fe2e0c796885d10a626144c5897d23821024441440192f2087c4c542a98be624b424886f308021384a2989790552230c4c042a9920a20643c6881720261384a2e82a90dfe18ec2e691e488034b544c443ed881216047f0435781f2))) (q (ReplayFast.packedGroup 6 0x1642074c0e9015216ec0ec823b85b6278a0ecc4f7030a1bc405488c301522a4c1e480fb13be2654263896b10fe26dc10582e710d621bc95c87a50ed2278448e89c50baa42ca074c0a901f627e407481150ab22792074c0fb13f206144cf84f7015227cc07489f7272e4ae44ba89c10416487412685cd13c903a607d89f313f206144cf80a907a613144ba80e913ca020c0ec812f016d03a6248830709ee04ac2928e6f01f24f2c25884af0f221e4c8078c7501d24f1c3c688050ece205433b823b0252116492392ab0a350c762008940856f138427a862283cb1b5469b40fb863a03ea0eac9b7275624ca07dd1e90c1a03ec0f280a881f717cc0c280fb01260aa4267892f0a4a14e44ca40fb81f607540a28b250e5e24e427b850b23661b1c69389a683ab05140ea80fb0be614e44f08c431271075607d89e30a7217ca07dc14503aa1384064860103aa138427982b70e5e121440b90130a9a03ec496895f28a6137c4bc40fb902e404c40a87b90e5e180429284b909be24c407d90c289e72614292893c856f0adc0eac5f31312051424284f312820c1c29280f918d612bc3c9850b03aa201405b845906ce444a2ecc7551ba9175618f8091245d0ade27082b70b81109e24d829f0b421ba4798865b084d132609684eb2042105c24d87f10c821e3a25fc4bf099248446478442857b04ac15e45d387ee136a2e7c0d10005173605381d88b6b40648c585958c96109a2acc4ef0de24dd41e481bb0b6914f619f814c8a630b04a24435186a225d228ac0a90a76090e04982e10a2a045427980a904863d743e987f718ce10248849325063e273a28ac31d022a024c27989f3028a2b044dd4477814217b417b903685473d0422041158c02045423b8067133e045415184e100ce28644974477822a0a8c03380a908ee4c344ce447780ce0b4e497899f25ee266a151c2a3022b156416982e909c208dc24280a909e60adc28b8815102e403c80987010b7a14c42ca87330c06170408a92e50a7a120c28a90af08ee24aa2e0c93f0a4a261a2cad1e90a63051416982e909c212142798517102e404c37f863b0e0216f42ac823701521704395853125ca165424193568b830b4c270848509e6145c410876b056e15644de8f5d05f6180c4c3455985a60ba4270848509e6145c40b90130dfe18ec38085bd10321e3440a900f056e15642b485c10e8a42b431692e50b2a17344a189cf12ba03e4a0d45cd890a13cc28b881510ce100c50c8715225224c4335892d1e02109a2e0c93f0c4227da2b4c5690b7f1214279851710421dac50c939d126516360618ca68a2b25e44b188eb12950b4e30082d3015214542c6840113f205144a085bb81f2475228ac2d309e60b8428a932513f1163698689be8ad3270490e894285a70b4c20089f513f24bdc56a42d385a626fc4fa918713f10b4e054855915260b4c1738569138245d44a145698ad24bdc90e89bc8ad324cc8c3893e8ab30b3c05442d385a6259229ec5e525ca086a28ec6db1df9145698680a889ab165431644d389da11146f28440899b3d7480f9254898b276c54989f8894f02643e141bf85ca13840df942089430bec35942d185da1282125c2d10495121e019933482b712040ad4483843644520eac4eb03a9101e17e840682eb199c0ba41bb8176120a0c2c2370309026604c81ba86870d0c0fa4477925e24b4475892888d311a46f981d1175911a679b90dd1edd11762b4866888b7065c0ca8db0887b17145d541bf89c206fa203c30b060e2be215ec227057a39b21a8c99f02ae257218cc4c909aa198a169c971230e25d2151c6050125098676b8fe508a23f3a122c45b12f5090e17d82ff131508c611589ae81471474051422b93c632a44fc41d5825e106c0cf41c1a0862b820dfc43d1205057621183de81130bcc050808911e22ada044c2f3037202840f88e370989019e2888237030a019c04480a9029a0bcc0dc830f02ba0284478824482070b6c26e4089811208dc3028184811302a40338511029a06fc11b818500ce02240e0810303aa24f44f889f309c228644ef41d5837e08dc0c28089038227cc0338089020606fc49e830b13e213840ea848f111627220ead45322b6223c4d541bf846e061404481bf03830c3c30541bf820606fc0e081d512ea25cc2708a1912d507560e0810303aa27e4270854d10c61fdc06489e483ab07040df80890536040c0338237030a07540c088dd08d2404c335854d223603e44f141d583aa32c42a641d583aa137420189ae83ab0c2ca2e89e2838306fc0ea8237030a022414d82ed03820224081865f263225cc270896311d2259a0eac089037e040c0ea84f70cbe4c642c641d5811208dc0c2829b05da07540e0c2290381075604481030cbe4c6424d81d50a9a1e1442c41d583aa507c4d7848f08120d420eac407091e27320dfc10300ce06fc495850f03aa25020dfc1bf0452022414d82ed046e06140e0c1810382197c89541c18d2208a414d82ed2812126c83f41bf80ce040c28781bf038207545048a03080628420eac54d10c61fdc06489388383117452c41bf890e0222081c0a901120a8c03391e881e7404434d4089811202a205ac41b1bf5022605a8067046e061428884eb029a02240df85af01e612045c392650462105c9bd8deb020503ce11b8185016a1444033814d0112) (q (ReplayFast.packedGroup 6 0x28a263c73d0ef1131611f81d9246a090a25cc4e723bd12ce7618e850236365221ecd691d7e048473341c180d6148c1c483951f5d04de0e081370b8e10f209bc137174912c64b485c513b112567438a070b8a293a16ac693149504ee4b7813b13a9097616a805704b9124600b8752891f0fb413781df055e09a2242c5650ad618b219cc3ed048a077c0ec8c090671104e1fd80d4811b0e542094017802e0232209c0170825120e00b8aaa88f3005c3584477802e4fa222cc01716c1109e00b8b9c881f005c9c1440b802e234a204c0170815100e00b8bb28803005c5cf43ed802e27aa1f1c01709290d4600b89a8868b005c5a4433f802e277218ec01714810c6e00b893a8613005c5114305802e2972173c01716d50b4e00b8aba857f005c59542b7802e2cda159c01716710ac600b8a788553005c556426f802e25b2134c0171371099e00b89ec849b005c4e34245802e274a121c017132d08fe00b89e88477005c4aa4239802e2a7a11ac017081d077e00b898283b3005c4f341d7802e2e2a0eac0171711072600b8b20837f200c656418589fa1d1a0adc4fd05fa03dc99890af05564c82099c94328822792093c08f0185045e2b09150822b13a439c852a82071cb4472402789d2009a07dc31b1d4d03a62b390ba81970afc3c340c991c2073c0e88ddc818b30ac3ed40bd8ec21ffa059c233003502a617e8bda80cf045c0ad806704de0e547dd40678742506201ec50109b5009e39c86dc802f019c00b8605004e2664059898f007a0514497403d804e00f426780fb133e02a450c82db132902ce013803d133a133c07d899f0152005c17f81bf1206484c497821912c2030428689490142444c133885301aa016c05e8378807b009c00b803d0c0a266201ec027007a263c0a28027007a263c0598555132902ce01380fb133e100c1699391131900f60138017015211dc4b080fb133e0bfc322942c804f02a406280270902005c07d80c90166121424780cb0206273c4e284f5082e03a44d9803d0e8a05144b385b5084e24d40738483129e04ac18581571dfa3c2c0e482951345040e01380c50152032c00b80b3013612041aa858d083651a432d859481d30ba499240cb891e121405980c90152120406582db1389032e17484e1015215fc45f88610f4e0b6c05489df12a60c7c2c985bd012202840eb896a816702cc05440c98152121411d40c5818a4ae405480270167121405940c5815213bc37880170a2214f2059c49105b62782013c0c50166009c06480e901960c140a2850f286503a601380b3018a032427a80a901d20c1420182db13c6420c4db40e989ea26bc4d082ff2105032e0a28930819303242018555015213bc00b86f1067e24e2064c0a909de1bc400b833f1261031605980fb1286244c06280fb13f2009c4d880b3128602a406582f9099a279426489f6818b02cc05484ef0de2005c07d81328167009c05480b3018a08d427089af080608ea062c0b3004e47ac95c84f701f603242aa80c48193513c97b89ac818b269c67389208167009c07d89b1044e245418180f72641009e0648127016603140a280e9052a13d405480171282143c17480270a2e16f440b90130dfe18ec08184b9022a1d1437189388207028482240e9828a24fc15b8940818b049c06484f5015216ec93188150206145a059c1270192005c05991eb2526143c07440b3818a049c06484dd016626da062c0a909d6049c0648017030a031407d850f0ad1061690e8de31431049e0c280a9024e0bc45ff8c83002e4ae423b8181222a075416d89de83ab005c0c080a905b625ac4f081d512a5061609381450152032400b81272572320c2dd893f127a06142048935190624f495c893f08ee24ac1788bff063e164c1f18181125207562d4903e830b207428d4127815213bc00b80c523d103a60598932819302a407d80e913f2076417484e101f602a408a80c913e6205c80987010a9a16f4759897481d303ec05480170de2061407d80e913824ae44fb80a919060bc45ff801708ee25d4173844d028a250c07c81d501ce049c9e5878b056606043da8351047d075607d89f313ee02a427786f1002e14441e4831903aa273c25585a707d9075627783551e5e11242d9817c81d303ec00b80a90de203a40c2c2b113c903a607d8017015213bc90e80e882670cfc4a140e9818a250a059c2e11429024e19a8efc802f005c0a280fb03be024c00b812d0106260407d824312f5024e04980fb03be0b3c00b4093802e051400b80fb03be02cc18480930266442447d860f10e221cc37b87f70ed64e744dd81d5063e121423c89b28167005c0a280fb03be005c09680b301062792059c0fb0a2a270200bc017125a005c07480b301520b6c27088fd127103a600b8185125e1444a3580a9002e0b6c4a08a9301660c2437680e9096624e4499892b063a0bc495c81b5127a24fc43f820b068a08e443540e98166005c07492b9002e24e4059830904d21702074c5bf147502ce00b80fb1285005e00b80b3048a13840744245802e02cc15480a905b6260490e92f7048a261a074c0a905b60c2ca2e89808167005c07d898a802f0934074818509c2286405482db132a0ba418380a909c2286400b80b31389005e18f85bd002d093607484e10a4a02a407d81d985b62792074c0a901d2045411d80a90a22) (ReplayFast.packedGroup 6 0x96c425425d8c0a076212dc27b0c0a076419c81128493236422583c3049209ec26481128493236413d837b02a2068c64942399e9e3e5c30c8fa0843b180413342058e5e11e20cdc4d50b15066639e90fa830f13f4464416f835e16ba0a8c1510a26066428a8da48137052c04d40b185de46f204dc605016206e40c387af05de08e429c809b018208740b782828163060411d80b10302081414a809b069609247a78fa10336065c6cb85331e150926058809b0302081414a834b030e1a4436183331212150406880d3000600142418249193607f41414249842a09ba102c2390162005c1024239830214e404d80b10d1e08e412d8c070c06092212dc27d0135092611d84c504dd08e638e809a82ef05dc169409b8296005c04d83ec844713a400b421d81620a5437c82058e9211e204dc14b0c0a026c14a823f0162090c149823b098a0514137831b05de061c3d7820504ce0cc437a8c08840b06e417781870f5e026c3798bfa819303246f6409b813602c4302814b08f105de15b85c51331026e0c38333013500f627383c90079026e0a5801703fa02c404d800b02ee08142ba8181047608741118605084d088e7a58f9f032e066c78480371b29087611d8575048618a47ee84271e12055c13742058136002c4568005040a0c4c64b80d5006a121c01c847115b505de18981b90f5e07ec64b879c813702c410e822f01de006c04d8281030205dc0fd8e8082ef052c00b8177048615d4111823904dd088e2ba84b3044618a42134239891e08ea111c54109660aa415885cb04710876124814b002e051418980b10516060410281fd01e217e416e8c970de6015c0b7825b0446093c10e80d30a8208ea12dc30923aa0aca10ec471043902c6189846b05da08a414683ef029602c40c0818703fa096c6a88e3f04761504069800522fa325c333813e843b0874137425b8302061c114825f17f2096a058c2ed051a02c412e8187113e07f45c1448f81a6032452f440f8fe60d8e45d804320290d062728e2685b30b645b741c18382148c6d0837d1b590b6692c8b7083ab07540eb86750689042600b83ed02120ce40ec82ad859e0912084c10904860f4c0a28269017e0b2c6428601081e138c172850904ce0d4411382ad1eba0aec025863b0c7a1f2c2de826f047e181404c849b1a92077c1b18bf505b24d4a165c33903b104260848339028718040ec41098672076405f848f190a18142a6855502ca282c00b81450e9a02fc3028099190a142442581911de2211c004810900e21b7c0a1916301aa0b2c9bf930b086a40141a0824c8aab02fc3028c850315153605f8605190a062c03d85a309324e62247c33903b2123c30281de891f05140fb80170aba123c122404b85c6012c192453d8c76138c156453b8bce32aa1b4c3691ef63df41ce8f7e86d30da47c683931f310da61cb83911f1d0ce60a28269067209bc29e853906d20bec90985390a76302229ec3690a720b9429e84ad1236099a29ec53914f60da62a681de838b0bec0da81c511490ce61b480170c2214f42a681df05f60ce20a9c28f02a5153630682670a7214f42a6836905fe0914a3b86a910ca08643b5823b227e06041a8454d84de14f4306853904ce0bfc34492130f9612b4907453d828a09a229cc01707d914962de945a878f0f1c40f450f926e51044e843c7878e0a94332850e8a373b846e1811b1d3d145e75e8d411b1d145628983871b71144e0a88199073a0e146d3419987420e7c0cc45119f2e3e841d08d9686430b94190415182a24da41d1838d1f91143e179863689ef099411482a489eb0e248d04403913644ca009c4031a8a304c00944f389fa40e2277c0f9136d0bd6179817105e913ae2b78c9e86434ef419044039a8a100c1ca837d1b4d100e6cf83891f590c162239085078907ce17b85d703e506fe4dd89ef13be1a9427581bf002e0c148f38402837f13ac0df89ab13de1a1c49e41bf89d627bc49e82fd2882403c3ca87cb10e2480c4f981bf124627c20dfc3170eae29d416f81bf22f219fc05144eb828e0762270c67309bf0bfc57244dd8f96105c24b8cc0899f13a43b844cd9eee4fb47b944c9828e0932137c1bf1256051c1374291893a06120dfc26f037e052c4b241bf852213740df429192e20a444ba821f12c613244b787d512be06044a28b27197d13264b8829112ea4bdc4b5826f092e1332148c97104de13244b5829112de1cc426744c985fa09bca2091750f260aac16f92eb0f7a436c66f8962852309bc37984df0e4e25cc49187cd202651dc4618968837f09bc264896b037e25d439684de837f0a440df89608993132490e89750522258226fc8db04dd06fe27e82e105fa09bc90e8f5d119225ac3e580f110ce06fa148c4dd12de13f4137875f25d6246c0d4895f12c60c4c0c08291045225148e08512899f133c26644dd899a09bc3a184ce899b13344b2826f09ca13744b88c3312d603e4a2087930f7a137c3af8c2712162584335903112c5137e975917489bb13344b282fd04de13749759175064a25ac3e584ff082e3304537897489bb13344b2826f0e7a207c4b0890f11b625d48c3896a899f09bc266896505fa236c252896b12e251043ca8871240618044ba44cd829609ba264c26f0a061cb491b8963060613eca20900f0f96248c4b9875f12c224849ea866b01f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2242d781b883af005c12580890b5e33e40eb40ed81da0f1a125c35d09460c120f3c183002e02cc04e814b239601dc01a8039011216bc0dc83c7054d06e61b485291f2e3e0c1c98fa08307005c28081488197101404440b3802e1404140890f044614ac0c181e701aa06e403d80990166472c17b80cb0e2217a413c8440819723c417b86f10e0a07bc065824b0ae2240432886a2850306e425180168373005c28091cb04460bdc14081b90a561b4438642799de209e402e842100350a0600b85010502088c29580890306079c06a80b301320a0c220870503de42541b44283883633cc7784281802e088c17b8529209a175c33642798ba244220f3c0170a02052406884a7030623c405982230de2079c009841b07f507060e0808883cf060c795801701a2129c47880b32396088c17b86f11a9e169c21083fb1a21078651e80f916f106e600b873904460ffc8ed418383c2005c11182f703064134059809901a614a40dc81e706e62bc400d41e1802e088c17b8183209a327c059850101321bc406981b903ce0dcc3d7801b01be341c26d41b9802e1ce4111808904f20ffc0f5418381a606e400b8739030617a4059809904f2079c1b9801b01be078213cc08923b607aa0dcc183002e140411182f70371060e2eb82f70cda1bc411180172396140405985e90e4e1c140c141eb8a52019a0f3c0d32355060e2de807f089213440c141e1802e14042de807f0de2088c26d87050a52130a0dccc4f0a55060e331910881b722ec38288da81670a0c3788017152617a411191cb05ee0a04251890f11ca1c140f581830166036c03281fa83071114a1a8319221102ce17b801715260a0414185e90a0206e42518a8f0b7a01fc8e586f120d602cc2d483f302a102ce17b801715260a041418b4b03d607840f381b911ca1c14251890f151e16f403f85d70de202cc0d8882f04f2338c36a40b381320d5c802818103061a8405941eb83720a0c00b85010b7a01fc11186f101aa129c20d85d283730a0c17b801715260a04472870509460264111807300f6030c069841b088a03ac9af81eb03720632141c0170a020bdc5498281193e0a8414180bb106212da150c64f0ade04fc25b837318310a0e90484b685033c74275836484db334423f841f094d099604d91851829020e04182be84b7177412d827684bb363475d811b1cf9096e1f393d083a31f7c0e88de1039e38120e8c1cd03a23c8a0ebc8a909ea075c7c2424d8fb6004a036c06d011105461e18151011109261ef8f1c8427051c19c825c80270efc0098088841313e4339848b22c90796196833305b9075e1d083891f1105e6211945e82931ce4458412d898250ba085c6f90a721cdc27488de81f738a475d8ec108163af2044c4c9126a02244e6824d021603ec4e7410b899224d404489cd049a042c4e5875f13220c2c12489b3164e3d72085c24d03ca042c4e2817925ee273a085c24d029605e44e7810b126a04b412689b3065219243e5412d849a075c0bc89cf043e268c0a489c90422086409641498112273412691cb04de084c104812d929e06044be410b849a02244e6812d021613a43788497082e199499d8bd52005042e0bc89cf049a05244d982ff13223d743e5886704b6268c08588030e2d096e0bc89cf049a05244d982ff1eba1f2c3dc82e10cea4e2481892d712f905e612681e50112273412680fb82f226cc39382fd04b626447ae921d0f9627143dc88571346089c07b8bd10cd642f407d897c84b702244e68457049909260a5824c8113093404481d7829626ca044c08903ad072627c84e0811309340a3893509fe02244e786f9204a13749484089849a02244d181d710ae051c39889351392248c3e6901328ee07220ebc24d138a479c0f2408983ae093404489c90e62132449a91e711b627120ebc24d139e075c0f2c1471269075e37c90252661022637c9025099224d40449331139d0226264893501121f2c8078e6d138a075c0e4c2db138502260eb89c3099224d4a3a8cdd03922644044897c83af0be435482110c1a25f20e4c69b12cd0126225824911b24e64024415b8c324002025c2ff0095012613d80650322112c12488d902b60544033925708da07240849123021e317c00a804903ae324405281fd029a0cbc65a41d787ca3242024c0491a4634d41cf8be28393112c46c815b02a20924236806704f601940a3912320be317c0c780010079063e5cb8364830f0fcc1a0415b84f601940c7825b049203c40e4814701e209ec124825b00ca063c1408191039211b4239819d2246418482f8c5f02b62d440c3829d053e2ca45f38b70830f075c272902126fa4054221856f027d056e0e481871346056c0ebc2a1066a236a0adc29902b628dc521867527720b7c17282e304ca2914502865103c9056e99e87930f7a09cc0ad82d8830f20ec45e829d053e061c5158b3f169e075627e8cf6830f061c13687bf0f2a4cf449a41878556089c510818716390726084831d03ae0d141548459267a07543c9829d0f7a49240e4428184f6019412d824901e21324140866b126a273c14189a285530c740eb8345050713f485a90ae850303c408780e308ea13c427f831d03ae0d1422c90af0f261ef4139826d03aa089c0e4829b02b60b9a12dc24904f618342838065229e1b7c071810e849309ec8e6824904f6) (ReplayFast.packedGroup 6 0x3a8c010811f1de509fe77580210091024e0108eeb01260124751409384fe024c18c83ab1dde0edc77a857906f607d4010837f1de509fe1738eeb01260c641db8ef500423bcc35686ab1df23bec21f827f1cd6047475142e781260c641d58eef076e3bd42bc837b00423bcc17387eb101a0c240498eeb0d4a3bf419a807b05490dfe1bf8c7c8633024c0108ef306320e0c1d892011de90e0e77783830af647fa1c1ceef01a63bb40fa8ddb07ae00ac049838305cd0dfe3f5880d06110b9e1bd82e701250c668fb8eed06f607d404980211de600ac1eb831906110df6029838105bd0dee22685ce8633202c18c409380423bcc0498eef053e07d2049c1f500423bcc5fe8c71010a092c7768be91de902360968bee80430dfc010809307fa3bba010c37d00423bb41bd80931dde0ebc6b98025011a3bd42a881f51c5a2f944344385a09630121bec0931dde064c5e091170136084c0a64093804202341b380130126000c70e807b06f5024e24c837a80433bac28e837b076a35cc1d38eef03ea023421a8e6b0042046c751838501260df21c2cd731dea15e40c992aa86fb09ec152437b811a3bd41bd8d7304b207d21bdceeb011a3bd40fa82cb15363bb2046c08d1ae60dec24b85ce86f70dec0468d7307720df477783851dda0a040fa4385811a35cc1dc84ab17fa31c4614408d811a07d21c1c7e720960c621c0d0d906390236046837f8a523bf2046c08d1dfa1b5c77e80170ea60cd4775408d86fa3bbc15483b31dda184404686251ded0df61bf837d06f60eb40b78eea86fb07d48928ea3075a0df21bfc6291df90df66b982cd02363bb421a8e6a86f71b5c77e43738aae1834195436f9b7e3fa41548fd886db068c0d2815086d312740cc41c58b8a085c0e2435982a210cc009435785d609ba1a7c4d706b10d36065820d1fc10d1e2b291da868b00e40c743339c0638242288dd683a30d0c234829f03a10cbe17981f080df0dec037432d86f6162218ec37b08110c661bd834c86270dec864430986f60f8a182c37b06dd0bde1bd836c85cf0dec86342df86f611f2044c39901110b762c2808885b30e6c04442d5872e0222169c49301110b361ca808885970e4c04442bf873e022215ec48901110ace1c7808885630e3404442ab87160222154c38901110a861c38088853f0e14044428787060222142c38101110a0e1bf808885030df404442798746022212cc3a10111092e1ce80888443161c044420d8b020222101c303057907f628585d883b7015c0ed41eb8c020812046c0250119031614f80c482470f9c09140b389da02ca08bc625022d078e267801683bb051c19c41c38446508a0cec75f002d05a611b848c81bf064c1ee40c787ce18d2062c07b0b6102c619f81471271021e2b280c6802300440b4405780ae2a0c166849f0d1a1bcc54a8340810b0e4404440578212015a034c0d11131015e592814c808b125416a401b83be08341344015808a15cc02b806918be08840628123033a0e9c058801510960354042801b03ba30840f181fb186208bc076828b280e440c0a68501079e41aa00dc0df010a015c0228c5f016215cc09180d5002a212c662801b1706070c052401b802a33142b9804501be0214058805718be0314110819d18be048c06a884b00d207f420b8c850402006c04381eb1e0a0532100c105226107f662f8123074e0f3c0fe906b0a0214340a641fd80d2150c06a80ed0b1605fc8c9811082ff051c16540df80ae011462f80c5016215cc09180d5074e08840ce8069115a037c1fc83e4810b015c0228c5f018a02c42b9812301aa005442583a7044204fc0ce81fd198a4df4042834f050e05fc07641fd8832015c0ee8c2103c62db4618843f01d907ce75b86972172499c1e68cae81bf037c07180ec83d714040a6417f808a15cc02b817e802b015c2b9804518be02c409180d5002a015c2b9804518be0314110819d040607f41d3812301da05fe12c817f03c60d1a00ac057008a317c110818107f200540f583e508da229a0f5c057008a317c2b980b10246035200ac0570ae6011462f82210162060410181fd024601a402b821301aa418408782dd002a078c05240b180ae011462f80b103e6015c0228c5f018a0e9c110819d0ae6048c0768057008a317c05881eb18be01a400d86ef0116105c8c140b1818208840ce80570ae6011462f8123018a0e9c21d84e508721304076884b008a317c2b9813d167a08041a7814d0c72479409f80b102fd08061008285109507ce21583fa83d7038c1fd41e787fa004a0ebcf1d002506e627485291846147c25185a70c4a1c24440842524ed01d603a80710035060e00a80ee82e3002c008807c829307ec80440ed887a306c08e811f1abd02ce3278f12808f5054023811d024235b2033c147002d011e74a8e69023e358a021c067078a0222020c0b3013a01040b381f303de01d400b850104460bdc076804702921c34021852908820f1420c83568293088c00b8705086e14aa076c0b3013a01040b381ef002e1404111835d00861c14219852a808702cc020816705ee027400b81ef1526088c386852909a6106436a40418166005c280814b2396010c0b88037008201140a482a7049602242d781eb0a21010e0598017013a052c8e581ef0bd2060c0f380d501da0a9c0eb80430372128c2d483c48373)) (q (ReplayFast.packedGroup 6 0xd4405381df04260c6c062823f043e037e3068266818b029c0ef8213063601941a880c5048603dc18793af0e5e0e42062c0a703be084c18d860d04ce13f40328351044e029c0ef821306360c0c07b9321215d029e0328351018a090c11380a704de06d4180801707da0d5c37580df047e051423b831b278e426c4358859242e2fb40a1826681bf0314121801707da029c1ab826f0dd601941a880df028a0c6a06fc227036a0c040958203278e0cfc3c88057253a099a062c065028a0c6c062823f01be4ebc3a2872f03b2099c1c491d481bf0c4413382c9018a08fc14d814506360bb4053826f036a005c1f6835700ca0d44961826b067e216406f92cd245a0764122874504ee066a062c1450636029c13781b5002e0fb41ab806506a203141888267258609ac19f8859245a0b6c12240c58d4a051418d82ed03ee029c137801707da01940628337070e0e3c0ec81410b8a082c1bf807f1e96418c11d85f517ae17c408981bb0b6e419a062c14503ee029c1378065053208ec1c382070312418a053c14500ca0d44062823f0636087c13380a70c1a077a053c065070e0c6c1a880c5047e005c1f680a70486089c174863d217a1ecc42c923310221bf40aa85251811029e07d8299014d03ee0fb80650315029e062831b00ca0e3c0fb823f06a2087c133831105de0cdc1bf823b014e03ec3c940a786a207dc1bf823b02ca0c6c18183871cda04d419f80a710960e0c78340fb847e0d4418d821f04ce1ef40b2838706a208fc4258191070609cc004866b0cf21c7c136833e818b0bbc032814506360e1c062829b23aa10bc13340c580ca05141c3831b06a2090c11380c503be0c040f593f904cd031606282670c060812062c06506a2084c18d8303070e090c11393f881433dec1428f8480cb005c032809b03bd01960a283ed018a076418d830d00ca08ec10780a104de0d5c07d824305da0fbc114828d020a037c39791c104cd03ee050826f00ca08ec0a283ed018a08dc07d8295098902860a283ed018a0764032823b041e0c6c05082450b8601fc07f824305d24e54279886104ce1da4132823f0b06187207fc2ef028a0fb406281d900ca08ec107831b061a042a050c2ef028a0fb406281d900ca08ec107831b061a028447880ff0486042e114828d237a041428c91b504ce0fa445591d4820b0a3411d814507da03140ec823f05a24b4a07fc0650476051418d830707da03140ec80ff04ca08fc31e8105248e21348078c6b0719041611f80a111e207f416940ff828a0c6c133924b10e21e54310838c80cb05141f680c503b20c6c07f824305d2019413391d509e603e41c6824480cb0fb407f824305d20c34149810b04de0bbc9bb8145018a076418d84770e5e08fc31e810d00ca21649ca90bf14e60912032c30707da1bac80787c118d6089419f869905b60264145810500ca32bc03a81fb02ce34ac0d8410d81fe042c13782ef26ee1cbc121823f07da18f437982e9028a0c6c18380c503b206cc15c810d00fe1bf40f2885910be08bc80787b718d6090419f815505b602640f6811700ea14b2086c5bd0b8607c4050824481ff0c34149810b04de0bbc9bb814507da031418d82291a1205940ab80ff03664774a06900a81ff042c13782ef26ee0c340a2831b07da031414982291a12055c397823f0c760c1c0ec80ff021a19ac34c833f01f239bc24587910f2631d48098767095e1abc30a86fa821b0a4c0b2815305de0c347548b81020a019417a814881ff042c13782ef26ee0c340a2831b07da031414982291a12055c0a98307013204343d6871d0f2a3aa45c080f1020a019409a807503f603fa0abc2670e92475435c88aa821b051418d830703f1042e149814506360c1c1f680c503b21bac23b82eb041606d407d824305da08a406f87a917e61f0207dc1b503b2082c1f685c5038e0c6c1838477046e0cec7a5886b184a492c13381eb047e11747a640df8b8a1e8c42c8bd323fa1bf2062c0c5047e037c1c5826e81bf037c30080fa81bf0c6c062823f066a1ccc13392f7067e0e4c078810b04860b6c06f410b85de0cd43998267018a08fc97b833f052608a435e869702da162a07dc31b04ce13f4062823f0136077c183830d01f60fbc114828d25ee470419f8859021a042c60483c11d650436146822905de18ec75b825f02e6162a085c09901361bec2de81b7195e1af433592c717824594240929a81f7090c10d80df98120cc2062c30d0e8a4ebc1218b6904de042c1f682950c02099c0a2809b08ee0c6c0ef830b036a037c11d85a1021a4b9461b833f0b7a0e542fb862101f230242b68aef0f2203142a28289199e09c406880fa81bf055c10380de872b177425e858a821b168446582c7058a0b043a28b6902160c3408686910a0a4b941458aef0dce1b8461b84711ce611842fb911307be03440f34393866a1ccc1c8d1d504cd0e3e11f8351043e08721c5c38b048a051418d821d25ee0e3616d833e8717005c1f68145063618041338cb124590e2619c838786a203dc18d4383a52e10b21bfc19303150dee09793b282b7185c0ad43618a0202841b588f10d75008610a815700410cd6177937684c309841b08453089e3b3218cc485286d0b9e314917284ff37f470582d51c11078e32181e28127024c15f80851afd024e6c180891ea500860498d7304fe) (q (ReplayFast.packedGroup 6 0x6a0ccc19900350a36207801a8517438c00d42878682006a01ec03d003509e6458801a84ef0a4400d4273917a006a138c36b0035040e081801a822b045400d4027804e006a136c547003509ae651801a84d3201c00d4267874a006a132c8550035097e62e801a84b722cc00d424591b6006a121c8e500350906367801a847f1afc00d423ba32e006a117c8bb003508b6487801a844f405400d4225a8b2006a10fcc790035087667a801a84371d0400d420789fe006a102c4a30035080e24e801a83fb140400d41f98e62006a0f8c503003507ae39c801a83cb1cb400d41df8a56006a0eec5270035076e290801a83b3139c00d415b899a056c80b8fec83a7147c00d40cd8036139c82e80cd10a9071600d850100ba352c35d41bb8036139469c41b785420acc6da4147828e006a0dac379038106ce294801a83373b1c76682851da906467458ec9023a3eea0c5c49700350626a30801a830f129400d417fa08e30120bdccd9003505de00d852902a105ce68a801a82db1b5c36c80ec82d316bc00b85a682cf46142984165890a4faa0abc84b02a1054e1e4850504b505361bc800910a1052e1c082f6828713a439e852a82730afc14f80851b31043608681391a4209e45ec4139857e092c5f0410d82862f72079c8510546111a04ec2fd01e604e2049c17b002e476a044c4e5094610d421184330ed9008648480208107061c1bc4017802e06940498f96802f005c2948089002f06942cb8083012615942b08563002e3cac0b5809d01a6111c2fc8516802f3e4400b91e3084d020e2cb859b0922024c0d285631f2604340a6814b0e52159c04981f50b2e07640d285610ac616742cd815304c614bc0bb82b705de07b42e184ab05ae020a0a9c5650ac2165c21891df084e034c795410d812606942b2859d1992363c08691251d7a046c73f8001199e10c422f414d812606942b08f908297165c2cd814d0a52158c2b0814a829b15842b185970b3602240a5c7490ea20bc499c4089834a024c2b285630b3a3dec7c680890506055c7c240899ef63e340448d8e821b3dec7c282871b1d03ee018835281bf037c7d88d9b05623ea206fc0df01120a1c7e340df9b460a0c6d740a988c6469204ac3f30129024e2b285610ac6165c2ce809301f6275405481d9010a0f54140814d01be055c0ec40a9821a024c2cb859d01f627542b285630b3605940a9814b01a602a20a5c0d30295054e2b385650ac20f6479581d105a62ba20a5c1d90296054a0b2c59d0aca024c2cb81d9021a069c29480fe821b024c2cb81d90aca158c086815791763a82086c59d0b36165c2b185650126055c0ec81650a520694086416583b20afc0008ce907e60d0466741579b42054e0ec85291b3a0af416988bb175d05367ea85291fbd052e15482bf01fe14a47d540fb8ac215942cb80930972076206fc085059a371c2948dba812715942b091e30b36167406589d70b3a032c12280650b3a158404980df04de032c16980fb042e26d207dcf770a523dba06fc0930b3a15942b080de81270194049859d019615942b18617028e26d41728373064622ec3e5900f0a1d01960a580648127167406580fb0126005c20040938296024a07dc5650ac2478a049c01b0b3a032c2b385650ac2158c2cd84b903ba03ec04989bf16ea01048eb82d3159214a40a98468812712e428081570082475c64f8727017209bc294815305860cac193809303a2489423487cb00ea3a84169841f0299055e527905322ea22ec5cd40fb8ac2159425c859d0196159c2b1859b0c2e03ec10b826f01bf3cac06981a501bd03ee4df8b750082475c1698ac90a5211a407d80d31b75054e29480d3012503de51d80f7168505365d48cc11499051627b82a68287347412c8d328283404c916826e8277074c13741359aca0a846b0412b826a04ac16682cb1b2504d67bd8d8f05b23e3a095cd8b04b23dfa086cd971f060b347cb410b99121072084c0cb041a0d342948fec820b04146dd410789520ef2082c2a91fa9040639c8a6081ff03fc14082a91b4103fe6d682cd1f5d037e06f8f9081f70b3415f8fbc81bf36541668f80818b04ec13785c7096102fe1d38435031e0de205cc2e304dd02a60548fbf1fce0b346de40a981523ee415f8da0815302140448db6814f139400d40999c8639040428e448127024c7aa8f63059a361200dc06504d2005c1f682e500360d4494c80c50f960ce4084886703b20cfc654821c803701940a680a704de026400b83ed00ca09a41098315017e05fc0ef861f05f6041c08085ff03f60f2c06a8ad703de01d460485bd0476006c41340a780ca09a4053826705fe031410981df114a1f2c433810926360cfa053c01707da029c1a8806504d202a40ef81db04260cfc8f3831a815301940a680a90486005c1f680a706a20194134833901720764157822d048902a606f80a90285037e032801707da09a413380a903b2012c12282cf018902a606f823f00ca09a400b833907da02a418d40df80ca09a410b8611014e0d4400b833907da0c6c2e280df00ae1d3c0e281df030205a411d40df80ca09a490e833e814f14e405380c580ca0532053c06504d2084c0ef80a703b20abc15640a78b8a0194134821705f250b441387cb095a1ea405381df036a1282053c06504d20be4a1687cb10ce1c6c06f406580ca) (ReplayFast.packedGroup 6 0x1b409480cb05ba2dcc51c80f91b860b4c7704129840a01b40328147031612045bc8a3d03c204a4479878916fe403c3068e6f15ed04e60c382050b5e06cc032881f054e057c0f5813882bf06cc0328205030e062c0af85af047206fa0afc205086a06cc0a3818b0592002444d80390a960de40af414382da050c0c38065036608e40c581be82db0d7c0c382050b59057e21a8187031608140a381b3090a0b2444d803904ba0a8415485ad1b25050e0d981d30c5a16f403f82b4827304e414082cb1f1104e67bf82a11ef104d602e845f06f1048e0d9862c821718649424105807e21440bc83e481e703648f140bf80ba00e405f40d9884600f2064c1351ac502be0db8dab04b23f3a04cc1771ec9024e15982a11ac500ce7ed82591b59002e77f8fe8800f00cc00580d1000e450c13240078016034c00380330fb635d40f7914303a209ba043cf6f05563f8a041c0330016001c6698ea105b500ce20b8007001600e402d807d00660604109808720be352c041943c810f001c005805b0066352c15881d901a6000408540338016001c01c805b00fa068c6a58c8b040e105c069815f024615ac0f7801f819209ba005c0070016035401f81fd0002007c6678bcb06ee063c1b283f31875007e0a8826510a1002e1fe801f019e051c00381510aca02ec04c800506ca002c0578290801705442b28365010e002c44d82e7057e0a7c6b0811d1ad5007e0498007006605442b2801f17ba033c04c828d015f029c11f90211069024e003803302a215940a380af06ca021c44d80a7047605b404940af8066033c04cc00702a215946f4821d068e189404c40338066333a031c41b007900ce00f8bdf17ba00ca00fc0cf003e018c0028ca1014e105c670403387ea0a1a00fc00702a2159401982a91ec602bc00f80d90b5502be68e819503ea0184608401f80660aa40678151015e007c06cc1a51f19007e003801f116e4b1a00fc2a91ec638247f18611003e07d45db81f7258d02be3158fe6806705447e38033020a02bc3158fd6815f001c0a885650b5606947c340998b66014409f81f103ca08b410f8ffe80a332448024033819e16f40038de90fb60a0a003c033000e03cc02880d301a2373404c8e4f1caa0f5c44989d50c2e397c0578e5c806b3a3c08e8ecc800f001c019c0f300660364125808501e600d409c81a726b616aa09cc19108963dfa01ac035154614dc7bf40d980a204e40a180d915460b3a0a1c143023a0b3c1238ec705aa3b5206cce8905aa3a5a028c0f30067010c17c80de800f03cc16c8007199e0bd466780f3045e322c6678d1d1a3e00cc769846d007a034c0fa8f631fc2065c7d8855f04fe2a9454c83d9015e0bba019c1f51ec63f840cb8fb10abe00c40a7805101a62a9c13f90c101021e643cf875d2392447a003c2d905c60b2c17d830119163cd40188f9919163cd40a7805d1546068c1238e9d00fa437c76d803303ee03640038e14860303cc16c82fb045e3a82175c55f039a0baa17dc0f300860be61178cce85c70b640798ccf05c60bd6117804285c7333c7aa80f305ea3eec30c82f91096034c44989d507b202bc171885721fd0be67aa8fbb0c32322c78881f7116a360217ac0f3045d0b6606f8143027303cc0d385370b5600d49ad40f385b2034c079813885b30be417a81d905f60b6209cc2f50272037a17dc2fb040e087c31591de82a7054c8f142fb81a6333c06f42f985f20bd2079c2f505b203ca17cc0f301bd0bd60a1804300ba034c00280838002020a178c1fd014e077a177cff91f7e0b2c7f342ed927e07544fa42d78c520912079c0f302d7029c314823a81e7029c0b4822f06f23a8465081fd001e002406a81df014a02bc79c86d901e605ac3268ae6845f091479c822e83db0b1416b8c3503da5112174cecb05023b62164c48506c909560358e9b04b2146a0f5c245199d04ae153812a82ef3d6c1428f52821b3f3c7f582851f6d02be05781770ac218ac17140af821a35d402e82ed05d216f403f81db03ba06cc000841705924a9405782552735043617481eb03ba06cc000810c85db0ba40f581dd036600048a1810d821a010c8138429082502be26d92a505460f4405742e983d606cc174856b00860174117837885d70f5c54c42e9851a333a173c6ef008d0b8e8a880410fad07ae315816903d6045a0bbc1b3028635d40bb40938366024c06f81510fb62144171803f0505024e0d980d30126050c3ed80391e3a0a0e234828285c718ac0b4428383de09ba0a1c28302850b6e068826485b307641f883eb0c56132c0ef42d3828e100a09cc0d10535037e06f813901be0b4c6ce82811b490b4e06f82a9059a3eaa168ceab28790aae30c86171fed0a0e141824b05550a0e141829f010a3eb2141c2831f650b3e7bd8f8f05aa3e32141c2831f910aae0a182ab05aa3ea2164c417054506260918188802b00540d8414382863ec47d582a11f75050e0a18fc7050a3f820a1c28105963f4a00dc143003502fe05f801a8213042400d42bda09e006a15cd1d70035020e041801a8113022400d41018202006a083c10700350ade353801a85630d1400d408d811a006a157c36900350ab61b0801a854740a400d429b85ce006a14cc4c70035036e06d801a837306e400d42958d06006a149d173003504b6096801a85230d8c00d418f831e)))) (q (q (ReplayFast.packedGroup 6 0x17442883190846002400285d301a900ee00f816b226200ec0b58089040a18a4667805c8077003c00b83e703a601c40d680d301a201d400281251172098c04786530b72104200fc01b022e18a40b58205001e449400b814711360d940e08a7701a6034400181ef003e00ec09d8e12807704ec70082811c0d007e7f88fdf05023f1200dc023044601048c8801f0c52019c09582b9209a0b0416182c5008a01842f0817d037217ec2dc8083003604b48b685a3097e059c089803b01da0394093406185ae007a022c0412322088c00f8629209a0b14095821b00460a9c2d181b9000d007e00f8023008246440d2821b210a070c153401f8082011466b801e808b008c022806102d216a42b2826c80c303040118169008a080c0a3822d00821bc406e80d507ee0184418828681bb080c067802701da03740c08e3881bb51148919193021d030602091912675011602091912676008c0748044803f01048c880d3003d01160118169040a011406083b700f64d72060c147008203b444d80c102e20352060c2230de20fdc067805f0dde001420d80a383fa136a022c041232200ee00f80278076060c05240238046009c8c881008047009c05181870106167c01181470089008e013919101460d2c0c380830b4a051c01186cd03ba24a406083b7076203448f740c18db2051c0c380830b4a03040838c491bce0ff41e540c18e0e3124494402381ba061c04185a51eee3ff47d286d3044a0edc1d487071b8e3f7c0118f428147061c05182430105028e0c380830b4a040c2cf802723221b0436c818700ca028c060870f01de270427791d481df02e4444813722ea3d2c5d882191551028e20380ef0172222405189f313b61aa44fc40ef937e0d5c4da89bb138213cc4bd4027804e045c0c380830b4a029c0c780ef076e01dc8fc81bb21d503be0c38083004e045c0c78191020e0d742cc85a502f61b04366829501de4df4075813f0b7206f40bf81fb017702ec14540ef852a029c077812f046604fc0ed927682f7061c04180a702f506460538187010616941d484411c7e05ea0c7c1870106009c08b85990b4a134420d8419027e06f4093817f019e0cf40fd417f81aa07bc19783fd2422041a093c0d301a2049a0bcc205204d05c6052944520f505b673b8e7d1cfe3a0c2058e2282c707e40f8825e82bf138c4ed415b8612202c60241598abe05fc0ac414585ca27d20a1c36f02860acc1508db2828736a412c8fcc82731ff49cc8629025904ae0f182bc822b061c08a4129840a077a086c4190c620a5205bcfd11fb60b2c7d74033806602da084cda104b23f02050d1e304e2302a036c06d014103fe76c82cb1dc102860d980a0816f02dc6b5403380663b3c12c8ecc81970ba476840c98316010a05bcd6f054235b2049c0c901263a441548e968127032404982591d1d01b60d9806d05020b2c7ed40a184d604347f6405b83660702019c2a905663b5200ec05b006600741548dc280b73fb47e882b31b6d00761508032801f003c02d81431572003c1028001055a08140c58187001e06cc02d814300ca007400084350866074c3838145058a057404cc15b037d0076007805b028610d4219801d036601940e981870c5a4e4c46b870702ba0b1c0a2406d84d6018e7d782a11f81016e0078893003b007400780cf03a6444a01bc0b7025e018a007c0cb001e00248cd400f801e08146f5400f819606cc03281d3030e0814053800f0866108c21a87db02be0c640a280d5058a0b1c2e9400f801e06cc10280ff003b081400cc18b199d003e03281b30196007401b82050316061c0e9810900b601b4650912506f203542d6800f014a15842b3801903da01f604a8e9a80db06cc00e803700bb08140e0405b8316081400481b4806f007406581b3028e062c102843502520b2200ec0cb036608140b2820501a605c402d807d006e007433d806c803b061c032805d040a062c16980d101a6016c8e1807d003a00dc2e780990ac216b204cc14f1eca3b5472b8e0b1f663e3c74b8081039a157c1538251046e058a036c34304dd017606581b300ca061c10280a70afa18b42de807f025635d402e82a7199604d4050405d8afa032c0d9862d040a062c0958d7500da026403e805d04d604361428fd0813308dc2be862d0c22002400e803706f2173c04c816120de028441491af021a4df403c84711fe504ae0d980cb0afa18b40a3806503a6061c0c58205021210d478e812991363a6a084c62d0b7a01fc61b80a70026079c09583f306f203540078009014a177c23290a326f901b62be818b040a01b40848d8308b607d4667824c821315f408482050442032c0d9862d0b7a01fc0a38187031635d4094893f01f22782094c205014e319409a819a8213032c0d9862d028e04e2065c1b3028e01940c3818b040a12040658109025205b416e820d151905b61028187019606cc2d78fec8273062c10282d328a2226c0eb41298b5e07845be8a8b00da08846d882d31da9042603281bf0b5e051c03281290b5e3db4084821912b104a611c82a7103e3db410c816c8197061c10285af0366062c09c8129019605e416e82191ee505e60c5818702ef01940df40cb80ca051c0b680cb037d05b68298a9d22ea27f2094c187040a16bc032848102522a345448109151504a60328187040a16bc0d981470316) (q (ReplayFast.packedGroup 6 0xc84a825703ea3a3c0cb8553005a163c83a8160801f46bc7c240059f8e000c1db8fa9001e3a3c0178f8500ee01cc03d80011eb634048d7818d039630348b5809b18aa07d41308fcb039e0012007c00300023e1436c807b1a0634048c0400981a6380a003c55b1809000e003800f000e06cc0048003000e06cc01e4003a24a000a004c0070366000400481c0801f06cc0004009801e002400381b300020072007c019000d002600381b30012001c0c580110aca074c00083e7084600dc06a83e52226001c08c80028013001c0c38168800b157c0ac815b046e1a9415340018002001c0a380d100120134096829307560a8a000c00500ce003c0298001077200147f68579076a3ee4697807700e601ec06980631c2500160698005001e00041da8203077201cc0a380d10222004c06b805300723f0470d802b07ae0204038805906390016068800f004a015400083b5077201dc039807b01a6001402d8fed1f72396c709857900c7018c1ed8ff100da1fbc17b406d9fda3db43b18c3d03ea15b49c24063810200ac2a88f6d06261f743f190510ec64a8404b8c3d038e3fc492181f480b7015400980391f82386c01583d701020df4038831d01ea016629a80bc807315e420581ff00e1004e7308e471b9e042c728400f80020ebc1da83b91fa23d847d78fdb0216034c7034001800607ac009800106920a0405b8a771e4e003c068819301a6016a000c013000607ac000803900c607ac02c8d4b00e9004e03680131f7101b60f5806c8073069c00740139a5e00040c380791fa20914009803902de3e5a036cfd100060a147f688d91f2d019e0688e5a809b091467240098486000e0f58007030e0134004824500da019c0688193035a034c001805b002605a202dcfaf1fa23d8472982eb1c0d01361228009000201e40268007030e004c032816900b501e600381c5017d01360008d17009a01d61228039800e00e4211806503a6016c124862c809b01d40d78f8a801300242be803d83d60072004c0091b86001c0c38169007a07ac6d6403d848a004a004c007001200f421a8e9a807b001c0c381c1015234bc000807c8013001c012804d001207040c380a9059a33f4000811b012a3a32004c2a9000e000401284350aca002403c8d17030e00f40b484190b1501e615484350012046c21a800118a2061c054816903b21894082917080132144004824502360de4749404d859a001c084843504a9009676c804d004a3b2c6368c6f00f20214768829f01b23b7a042c08500f200947658c6d18de2fa46b882bf1dbe061c409862501e5021603c81d918da31bc77082590542092c6b88ed1026a3b7a03cc205043901c6029814a804b009402681d900f20d246368085059a032c76f8d71030e450c0a98168804b01340ec83d300f20d246368c6f012635c40128071075a3b440fe91e3079200f42b085b3027e031c3198ee91dce15ec2ad8d0d22ba0c4a049c04d00f20ee410e4079848603fa038cedf04860212026c2f1048601346b88259059a0aa47708ecb1da209140a6404d848601e405f8ecb01fe01c40268eb10126034c6ec40938abe0f5c11a87fb209603ea03cced101960a846698ee080e33ae40fe86110c2e3b9408b8223022a04a40b44015830e001c03d85a5008600540a8405b830e00040368423001e074c0d9801d007201c46a58249013100ce27789328027001c05a836700b6004c0e980c900662f1c03c82a117b202ec0fa4079978e2f8405d8d78806703241b3805b016a001c009843501260d640a1800f02aa08f40d88079054202bc147827d04f637040198455132902be0098007018218b47ba817901a901e61b3805b016a096c0038013086a024c007819306b2050c5e4906f105205540d880c90c2236c403c80af1b6e09f40fc86a081930d9c02d80b5000e004c21a8093001e074c15482b31a46348405d81b1023600cc0a3920a8177001c3ed815d0245016e0038367017602d402d40bb8c4a0044003800f002e0f9c0e983671bd2239c1f080bb00c102d606880070192074c1b39113016903261b380cd002201b60368006818306cc00340b583660592058c943039202c2047c29900ca023c499409f81d60bcc4718d4c811f039404780e905fe001c06081c9064a29643e5841710ce249c17f8716811f03a404780e505fe0b9419287cf0f1a1f3480981c9000e24e412280dd013e034c05a80c906ea18a40a840b5882e03ac05a8201052a24dc29e8930819322b40fd8141126d027e20b80a7000e037c06a863b00d601cc2228441000a039c1ad8f170311023e07280e9125e18f417282ff000e082449c8245064a1f348098811278a432c06f84ad126e16f4069825326320d5404f80c91e5e24c412784d9011d03a600381631285039612d893e81bb0344157820301ca037409c40e584b6051c49f8203028e030406782ff064a1f3480980a7082e037c31d863d05224c64222892f126e03ac253814081bf030486586ff0b7a138c8b3893681bb04f44a040c1817206842a4408f83b2081c0f9408983663e5a041c4b501ed01d61db8067801e001a030c12f081901760f881e504f10116102822c80770ef406f401f835601246be4011802205ac0d2800e8023007c0b582050c5200ec02283791d420044233404582d6003c00b83e703a6081431480a7034e) (ReplayFast.packedGroup 6 0xb4200ec001003a000a011c0030c1a0dc410188571a5a3b8c29f806880432a1453e8a8708f62a0200fc045000500563a582448003004c0a38003040a023c011893d126e00040208549128238d4432876b197e44fc66e8929126206044964001828e004c49b8003040a023c49e8023014e02e413785c7042e01fc0008015127e0ca43e6901328ee2504116933b0162036c2b59048802b00041378147002624dc0018205011e24f401180a704d206744a1894105fe138c9094001828e000400a893e8003000c010807b0046004c0a38205011e24f41378217017224dc19487cd202651dc4a0822d0162105c3fe837100010056001802100f6051c102808f127a008c1378217002600542d28297003e055c0138c908043051c497826f00060814047893d004224a2011c14700ca24ca00ec30b04ed006619482110975004e00c8013000608141aa80b30a750066001801901a6164a00cc00306aa0814050804280270c7c0014011853a0052006c003030a27ca005c85d03d1002627d80f901390016000800500be0992002c00104ca001c0a3811101c60004030815103b2033c0cf805122e10006024800302a2002c2d280090076035401f8147000a08fc0b88041053615940009151287e35f40bb86171f35002e004803b02a20a6c2b285a900460542004c03b00be051c003811101c604bc0a88565014e0f9c1fb80a2800f08fc002c00503ba0bc2002c007000a11bc103805f02a200ec2b283e71062136c045800d0aca0434810813e800b017c0a8803b0aca0f9c0a381112202029c071810d088a04fc8ec81f1079e0012003c00702a200ec2b2814701aa0a6c01f80a700120a24089400981aa0f9c103824508de1b0400480a502624532004c06500821c743a5400782e6000a002c111014e0dea000c0090002363c009836d0026000401d8009000a356c00580cf0aca07f4889829b004616a2002c0910002035400292c700260004004836d1b1d00166488001800a0024009800b003a01940a380110006000403d807300ee0edc0688c0d031a07d40fb8e3f005600a40038fb51cb2157c02980810031001e014814f0006001c7218e4d039a056411b8e490db20a9a003c00300a60204056877f0f02412c3ac87e9000e035c16f844d08a20444763402b8016000c000807b01a238fc03b8009002201cc60681f501a60edc00280131bfa372c01880531c1e001c3ec90c505ee0b7c2bd83331902384200ec0031b5e0edc7d880d31c1200ac0688e550102014c03b807300f60044606818d03ea07dc2af8019815a0e143bf400b80260014001815100f601cc06880d300163f8472a8e090af20062005c01302a2034c0688005001600747c78005005a004c001815101a2034c005801d00e601ec2bc800300323922016c0050026054406880d3001637dc00ec01d0092375a00ec01d00923b5200ec00300e601ec00e80491c5500762bc80030033014c04082f70fd21e0405681f70319002e009815101a60344001807b07760194002805508a2047416f87e90fda1e04416800b03ea006484a82751d3239e474b8e251ba61f84356854f0af20204196820f01590066002801300ca054406880d3001607d4001805508a20b7c3f6882d0fd21e0408e807b1e8a05b47c78e491bee35442bc808121f23e4c05687e10a9e083c196400b8006015422882df0fce41bc0058f451f1e30f46fb400b823a000c02a845105be1f9c837801900f600048e7800a803339e474b8c3d1ba5002e001805508a20b7c00591af003200746f881971c150076001805508a20b7c3f5880f0fd21e040168e571fd602042bd801c805b000c02a845105be1fac40787e90f021f9c8378579187a390c7b58081003b02ac317400b8fda20b43f3906f003a002c7b287e11ed1002e61e800a803b382c3f08e0e80333fa40cb8f68802700240d980011b6d00460018131025e030c5ec4009802606cc0098011001201ac00281510db2007400c80e106da0a9200ec0490021004e008800900d6001400781510026012400cc06b1d6a3b4c0238e6303ea1df40ca87e504fa3b5a009c06b001e05440088009000a004c75a8ed3011a011c73181f50efa029c0ca87e503be3b5c0f886c90d41004e0a38245022500460358011001e00ea008c00900d6000c75e8cc919960044053820506ba05cc1ad81511f1a168c0908e7f0bf210fc215801303b641ac00c90d31f2230b4062401980824efc0e140138486000a008c003002201ac10281510c523e5a008c06b000600440c3815102e6008a008c06b000608141ad85a902a10026078806b0012022428b4009801203c40358c9503663db2004c003040a00240ca81f501e201ac008400981e201ac004877d001e00460a88e63008d00260018005009e01bc3b790c5001201ac08f800f1fca0544364827d034a0194152400f840a000a004c4550af60c12002c003000a368c0048ecd023e08147e34009800608140248f84800b00040d98f85000a3f2400183bb1f8e01ec7ad8009032e0042004c0051f9200247e6854f1f8e003c7e786ab0aee000c1dd807b1eb6163c414906f01a6380c718801183ea012413a8034801300147e48fc7001e3f3c355857700060eec03d8f5b002248440fa81970aa6163c414906f187a0022008cf85046e00147e48fc7001e3f3c35585771eb6))) (q (ReplayFast.packedGroup 5 0x2c001800502c60004007815f123e267a007c003000a058c4fc4007801e0024001800502c6000400389230031001e0078417040e00140018009002608140b180010f961f34660901313f2276c55084e30b7a4a5431d822701d6027c06981fb06ea001c8f6400f800a000c0048163000200342e4888913c900360058009000600140b1800122ea4bdc6bb400b80060814004800504b6058c0008147001627dc4f080f905320bb2005c003040a000400482fd000a096c0b182070332105c0a283250f9633044fb40098006001412d8163000201944e089bd25ee00744db400580ca00240008147000600144e0830b04ee00cc8ea40058012008c002800d0026019400489b50016263c007822d137e4e5442c900f000226dc737860d12f5002e00182050012019401189bd002226dc24581470066000400589a1022603f438e8024801700440048065004626f400989b7091626d4006801f137e170c03f81f10de6000c18b8229002a0bcc8118c5b237a25ec053801721a617bc2b6800b083605d44718148802f00240068065010e3dbc107834f002e253200ac01300ca00244da800d137e170c13785f51ede0854105841512990046004802300090026006800100260bf400a800900ae006c01089db02be0c842e182bb12ba00444cf4021803a002200dc015001209cc02b8019803a27e2004c015001a0004013801900125104137900f00821f2c00d82e1133a004465f895a803700340008019001209bc02084fb004e005400d8241035226ba00dc001003251043ca8871201e1f2c006800904de010427d8027002a27e41158231243a32fc48d80210302262200cc027002a061c15b89e2802b0054013801a802b019400c801b0df2005200dc00d00320004032801b0d3609bc020874b13ea27e497b824513c5006e00c87cb0fa21da4014802b003600744fb402b8006080c103800100ca1d2c4fc812d1981006e00c802b0082006a015c013003a276a00dc00d04de085c43380190b8e000c101800d0002004c00d924b0c3a160c9cc807b12b900a600087cb201e219c00c8147249604ca00cc00d0002001400f802913c6510480787cb003100a60028027801a004c0a380270f961f34807901328ee143a013c923000100360328027037e0034002c60d000900360018065004e06fc10189bb00020bf40064027800201944dd82fd030e00a44cc805d13e6009c10389111eb9009e03289bb005226641708026805300a403289bb030e000417e8057001900a603289bb033a27c41728027800245d44ef402380ca051c02b824103ca020c0898024800b000c101837100460bc477180d1000a) (q (ReplayFast.packedGroup 2 0x4c91689da8017000400480070172004c94887cb201e003413784fd09be4cf433580f104ce002c02589d0801700344f14007800e0034007800b00060814004800113c6267410384170f91002e00084fd0012004c005814705ca248c0ea84df0f961f34078866b201e404c133850f278a2652007c0090026) (ReplayFast.packedGroup 1 0x1400182050532001c137800901720004001800502c64a443e6800b13f2404c001800502c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37048 : (runProg 6 (evenMask 217) (s37048,get4 s37048 0) p37048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h119
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u119 (R u113 (R u83 Z2614 83) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s37048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R Z7836 u64 64),(R u1 Z3 1)⟩,⟨(R u83 Z1191 83),Z5208,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6058 u28 28),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u119 (R u103 Z2821 103) 119),(R Z7000 u64 64),(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4135 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u83 Z1400 83),Z5338,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2242,(R Z6370 u104 104),Z2242,Z2242⟩,⟨Z3017,(R Z7241 u28 28),Z3017,Z3017⟩⟩,⟨⟨Z550,Z4565,Z550,Z550⟩,⟨(R u29 Z1564 29),Z5557,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6570 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3182 u64 64),(R Z7513 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z5109 u14 14) u78 78),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1821,Z5757,Z1821,Z1821⟩,⟨Z2645,(R Z6820 u88 88),Z2645,Z2645⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1226 u8 8),Z5237,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2128 109),Z6116,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2865 u55 55) u64 64),Z7039,(R (R Z2865 u55 55) u64 64),(R (R Z2865 u55 55) u64 64)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4169 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1462 u76 76),Z5386,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2276,(R Z6458 u88 88),Z2276,Z2276⟩,⟨(R Z3050 u115 115),Z7285,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u12 Z580 12),Z4691,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5612,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u80 Z2471 80),(R Z6606 u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3260,Z7533,Z3260,Z3260⟩⟩,⟨⟨(R u83 Z1019 83),(R (R Z5127 u14 14) u78 78),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1837,Z5811,Z1837,Z1837⟩,⟨Z2672,(R Z6847 u64 64),Z2672,Z2672⟩,⟨Z3496,(R (R Z7722 u28 28) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1329 u28 28),Z5272,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2183 106),(R Z6186 u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2968,(R Z7108 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4219,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1485 93),Z5450,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R Z6494 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3083,(R Z7347 u28 28),Z3083,Z3083⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5071 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5654,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6654,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,Z7559,Z3306,Z3306⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5147 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,Z5958,Z1868,Z1868⟩,⟨Z2742,Z6872,Z2742,Z2742⟩,⟨Z3589,(R Z7758 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3877,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1356,Z5306,Z1356,Z1356⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨(R u106 Z2989 106),(R Z7162 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1501 29),Z5480,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6534,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3100,(R Z7387 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z907,(R (R Z5089 u14 14) u78 78),Z907,Z907⟩,⟨(R u106 Z1756 106),Z5701,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2549 113),Z6755,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,(R (R Z7659 u64 64) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1131,(R (R Z5180 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1957,Z6006,Z1957,Z1957⟩,⟨Z2774,Z6950,Z2774,Z2774⟩,⟨Z3639,(R Z7797 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5216,Z1203,Z1203⟩,⟨Z2047,Z6066,Z2047,Z2047⟩,⟨(R u119 Z2828 119),(R Z7009 u104 104),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4140 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u83 Z1406 83),Z5364,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u12 Z2251 12),Z6382,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3028,(R Z7249 u104 104),Z3028,Z3028⟩⟩,⟨⟨Z556,Z4599,Z556,Z556⟩,⟨(R u29 Z1568 29),Z5580,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6578,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3205,(R Z7517 u28 28),Z3205,Z3205⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5113 u14 14) u78 78),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1825,Z5780,Z1825,Z1825⟩,⟨Z2649,(R (R Z6828 u64 64) u88 88),Z2649,Z2649⟩,⟨Z3432,(R Z7699 u28 28),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),Z6130,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u119 Z2871 119),(R Z7057 u28 28),(R u119 Z2871 119),(R u119 Z2871 119)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4176 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1468 29),Z5407,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2285,(R Z6466 u88 88),Z2285,Z2285⟩,⟨Z3055,Z7311,Z3055,Z3055⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5057 u14 14) u78 78),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5616,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2480 80),(R Z6618 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3294,(R Z7539 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z1029,(R (R Z5133 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1847,Z5815,Z1847,Z1847⟩,⟨(R Z2676 u115 115),Z6853,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3536,(R Z7733 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3856,Z88,Z88⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨(R u106 Z2187 106),Z6198,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2973,(R (R Z7120 u28 28) u104 104),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z344 103),Z4240,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z6502 u28 28) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3087,Z7356,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5075 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),(R Z6672 u64 64),(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3311,(R (R Z7637 u28 28) u88 88),Z3311,Z3311⟩⟩,⟨⟨Z1096,(R (R Z5153 u14 14) u78 78),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5982 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2751,Z6887,Z2751,Z2751⟩,⟨Z3613,(R Z7770 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3881,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨Z1360,Z5310,Z1360,Z1360⟩,⟨Z2224,Z6272,Z2224,Z2224⟩,⟨Z2994,(R Z7180 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z473 12),Z4384,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1507 29),Z5503,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6542,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3104,(R Z7397 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z922,(R (R Z5093 u14 14) u78 78),Z922,Z922⟩,⟨(R Z1786 u39 39),Z5708,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2553 113),(R Z6768 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3335,(R (R Z7664 u88 88) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1141,(R (R Z5184 u14 14) u78 78),Z1141,Z1141⟩,⟨(R Z1971 u104 104),Z6018,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2778,Z6956,Z2778,Z2778⟩,⟨Z3645,(R Z7805 u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,Z5221,Z1210,Z1210⟩,⟨(R (R Z2055 u8 8) u39 39),Z6078,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,(R Z7014 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z247,(R (R Z4148 u14 14) u78 78),Z247,Z247⟩,⟨Z1443,Z5376,Z1443,Z1443⟩,⟨(R u12 Z2261 12),Z6394,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3035,Z7259,Z3035,Z3035⟩⟩,⟨⟨(R Z560 u76 76),Z4612,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1583 93),Z5584,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,Z6590,Z2435,Z2435⟩,⟨Z3209,Z7524,Z3209,Z3209⟩⟩,⟨⟨(R (R u83 (R Z988 u81 81) 83) u115 115),(R (R Z5117 u14 14) u78 78),(R (R u83 (R Z988 u81 81) 83) u115 115),(R (R u83 (R Z988 u81 81) 83) u115 115)⟩,⟨Z1829,Z5785,Z1829,Z1829⟩,⟨Z2653,(R Z6832 u28 28),Z2653,Z2653⟩,⟨Z3462,(R (R Z7707 u28 28) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3801,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5255,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2175 106),(R Z6140 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2921 113),Z7085,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4184 u14 14) u78 78),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),Z5420,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R Z6474 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7319 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5061 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,Z5638,Z1645,Z1645⟩,⟨(R u49 Z2493 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3298,(R Z7544 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z1041 u88 88),(R (R Z5137 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,Z5859,Z1854,Z1854⟩,⟨(R Z2705 u55 55),(R Z6857 u104 104),(R Z2705 u55 55),(R Z2705 u55 55)⟩,⟨Z3547,(R Z7741 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1346,Z5284,Z1346,Z1346⟩,⟨Z2198,(R Z6230 u64 64),Z2198,Z2198⟩,⟨Z2979,(R Z7136 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4252,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1493 93),Z5468,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),(R Z6512 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3092,(R Z7369 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5079 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u42 42),Z5671,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2525 49),Z6684,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3315,(R Z7643 u88 88),Z3315,Z3315⟩⟩,⟨⟨Z1111,(R (R Z5159 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5990,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2763,Z6903,Z2763,Z2763⟩,⟨Z3617,(R (R Z7775 u64 64) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3885,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1383 u28 28),Z5316,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2233,(R Z6354 u88 88),Z2233,Z2233⟩,⟨Z3004,Z7206,Z3004,Z3004⟩⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨(R u93 Z1530 93),Z5527,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7504 u88 88) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z926,(R (R Z5099 u14 14) u78 78),Z926,Z926⟩,⟨(R u103 Z1796 103),Z5716,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2557 113),(R Z6778 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3352,(R (R Z7672 u64 64) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5188 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6026 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2782,(R (R Z6974 u88 88) u104 104),Z2782,Z2782⟩,⟨Z3652,(R (R Z7811 u64 64) u104 104),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1219,Z5230,Z1219,Z1219⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6094,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2859,(R Z7021 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4155 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1450,Z5380,Z1450,Z1450⟩,⟨(R u106 Z2270 106),(R (R Z6450 u28 28) u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3044,(R Z7269 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z564,Z4620,Z564,Z564⟩,⟨(R u93 Z1593 93),Z5594,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6599 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3234 u64 64),Z7529,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1005,(R (R Z5123 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1833,Z5804,Z1833,Z1833⟩,⟨Z2668,Z6839,Z2668,Z2668⟩,⟨Z3488,(R Z7712 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u106 Z2179 106),Z6158,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2942,Z7089,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z331 72),Z4200,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),(R Z6486 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3079,(R (R Z7342 u64 64) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5067 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5646,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2503 49),Z6636,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3302,Z7550,Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1864,Z5869,Z1864,Z1864⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6863,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3572,(R (R Z7747 u64 64) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,Z5301,Z1350,Z1350⟩,⟨Z2211,(R Z6246 u88 88),Z2211,Z2211⟩,⟨Z2985,(R Z7149 u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u1 Z408 1),Z4297,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5472,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),(R Z6524 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3096,(R (R Z7376 u64 64) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z897,(R (R Z5085 u14 14) u78 78),Z897,Z897⟩,⟨Z1751,Z5678,Z1751,Z1751⟩,⟨(R u49 Z2529 49),(R Z6712 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3320,(R (R Z7651 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1119,(R (R Z5163 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1940,(R Z5998 u104 104),Z1940,Z1940⟩,⟨Z2770,(R Z6931 u64 64),Z2770,Z2770⟩,⟨Z3632,Z7784,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4127 u14 14) u78 78),Z183,Z183⟩,⟨(R u83 Z1391 83),Z5322,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2238,Z6362,Z2238,Z2238⟩,⟨Z3009,(R (R Z7230 u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z519 12),Z4520,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1554 29),Z5541,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6562,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3158,(R Z7509 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5103 u14 14) u78 78),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1815 u115 115),Z5739,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R (R Z1170 u19 19) u55 55),(R (R Z5192 u14 14) u78 78),(R (R Z1170 u19 19) u55 55),(R (R Z1170 u19 19) u55 55)⟩,⟨(R u119 (R u103 Z2020 103) 119),Z6046,(R u119 (R u103 Z2020 103) 119),(R u119 (R u103 Z2020 103) 119)⟩,⟨Z2786,(R Z6987 u28 28),Z2786,Z2786⟩,⟨Z3689,(R Z7822 u64 64),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,Z7846,(R u1 Z4 1)⟩,⟨(R u119 (R u83 Z1192 83) 119),Z5210,(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,⟨Z2041,(R Z6060 u28 28),Z2041,Z2041⟩,⟨(R u119 Z2822 119),(R Z7001 u104 104),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4136 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1401 83),Z5342,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2248,(R Z6372 u104 104),Z2248,Z2248⟩,⟨Z3018,(R Z7242 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z551,Z4567,Z551,Z551⟩,⟨(R u29 Z1565 29),Z5558,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2411 109),(R Z6572 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,(R (R Z7514 u28 28) u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z5110 u14 14) u78 78),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1822,Z5758,Z1822,Z1822⟩,⟨Z2646,(R (R Z6821 u88 88) u104 104),Z2646,Z2646⟩,⟨Z3386,(R (R Z7696 u28 28) u64 64),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1227 u8 8),Z5242,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u106 Z2164 106),(R Z6122 u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2866 u64 64),(R Z7042 u28 28),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z292,(R (R Z4171 u14 14) u78 78),Z292,Z292⟩,⟨(R Z1463 u76 76),Z5387,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u106 Z2279 106),(R Z6460 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3051 u115 115),(R Z7308 u88 88),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4692,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5613,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2473,(R Z6608 u104 104),Z2473,Z2473⟩,⟨Z3291,Z7534,Z3291,Z3291⟩⟩,⟨⟨(R u83 Z1023 83),(R (R Z5128 u14 14) u78 78),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1838,Z5812,Z1838,Z1838⟩,⟨Z2673,(R Z6848 u104 104),Z2673,Z2673⟩,⟨Z3527,(R Z7725 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3850,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1330 u28 28),Z5274,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2184 106),(R Z6192 u28 28),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2969 u42 42),(R (R Z7110 u88 88) u104 104),(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨Z340,Z4220,Z340,Z340⟩,⟨(R u93 Z1486 93),Z5451,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R Z6496 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3084,(R Z7348 u28 28),Z3084,Z3084⟩⟩,⟨⟨Z776,(R (R Z5072 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5657,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6656,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3307,(R Z7560 u64 64),Z3307,Z3307⟩⟩,⟨⟨(R u93 Z1088 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1869 u104 104),Z5962,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2748,(R Z6873 u64 64),Z2748,Z2748⟩,⟨Z3591,Z7761,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z5307,Z1357,Z1357⟩,⟨Z2220,Z6258,Z2220,Z2220⟩,⟨Z2990,Z7165,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),Z4364,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1502 29),Z5494,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z6536,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3101,Z7390,Z3101,Z3101⟩⟩,⟨⟨Z908,(R (R Z5090 u14 14) u78 78),Z908,Z908⟩,⟨(R u106 Z1758 106),Z5702,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2550 113),(R Z6756 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3328,(R (R Z7660 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z1138,(R (R Z5181 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2775,(R Z6951 u104 104),Z2775,Z2775⟩,⟨Z3641,(R Z7798 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1205,Z5217,Z1205,Z1205⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6070 u104 104),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u119 (R u103 Z2829 103) 119),(R Z7010 u104 104),(R u119 (R u103 Z2829 103) 119),(R u119 (R u103 Z2829 103) 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4143 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1409,Z5369,Z1409,Z1409⟩,⟨(R u12 Z2252 12),Z6384,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3029,Z7251,Z3029,Z3029⟩⟩,⟨⟨Z557,Z4600,Z557,Z557⟩,⟨(R u29 Z1569 29),Z5581,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6580,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3206,(R (R Z7521 u28 28) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R Z5114 u14 14) u78 78),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1826,Z5782,Z1826,Z1826⟩,⟨Z2650,(R Z6829 u28 28),Z2650,Z2650⟩,⟨Z3433,(R (R Z7704 u28 28) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),Z6132,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2877,(R Z7060 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4179 u14 14) u78 78),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z5408,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2293 u76 76),(R Z6468 u88 88),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3060,(R Z7312 u104 104),Z3060,Z3060⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5058 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5620,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2482 u104 104),(R Z6620 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3295,(R Z7540 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z1030,(R (R Z5134 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1848,Z5816,Z1848,Z1848⟩,⟨(R Z2677 u115 115),Z6854,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3540,Z7734,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3857,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1342,Z5281,Z1342,Z1342⟩,⟨(R u106 Z2188 106),(R Z6202 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2975 106),(R (R Z7127 u28 28) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u103 Z346 103),Z4243,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1490 93),Z5460,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6504 u28 28) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3088,(R Z7361 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5076 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1733 u42 42),Z5668,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2522,Z6678,Z2522,Z2522⟩,⟨Z3312,(R (R Z7638 u28 28) u88 88),Z3312,Z3312⟩⟩,⟨⟨Z1106,(R (R Z5154 u14 14) u78 78),Z1106,Z1106⟩,⟨(R u109 Z1905 109),(R Z5984 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6893 u104 104),Z2754,Z2754⟩,⟨Z3614,(R Z7771 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1376,Z5311,Z1376,Z1376⟩,⟨Z2225,Z6274,Z2225,Z2225⟩,⟨Z2999,(R Z7203 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u106 Z495 106),Z4388,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1509 29),Z5505,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6544,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7501 u28 28) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z923,(R (R Z5096 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1787 u39 39),Z5712,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2554 113),Z6770,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3339,(R (R Z7665 u88 88) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z6020,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2779,Z6957,Z2779,Z2779⟩,⟨Z3647,(R Z7806 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,Z5223,Z1212,Z1212⟩,⟨(R Z2056 u8 8),Z6082,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2852,(R (R Z7015 u64 64) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z266,(R (R Z4149 u14 14) u78 78),Z266,Z266⟩,⟨Z1444,Z5377,Z1444,Z1444⟩,⟨(R u12 Z2262 12),Z6396,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3037,(R Z7264 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R Z561 u76 76),Z4615,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1590 93),Z5585,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),Z6594,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3211,Z7525,Z3211,Z3211⟩⟩,⟨⟨Z989,(R (R Z5118 u14 14) u78 78),Z989,Z989⟩,⟨Z1830,Z5786,Z1830,Z1830⟩,⟨Z2654,(R Z6833 u28 28),Z2654,Z2654⟩,⟨Z3463,(R (R Z7709 u28 28) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1299 93),Z5256,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2176 106),Z6148,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2927 113),Z7086,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4187 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1473 29),Z5428,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),(R Z6476 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7332 u28 28) u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z724,(R (R Z5062 u14 14) u78 78),Z724,Z724⟩,⟨(R u80 Z1648 80),Z5643,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2494 49),Z6630,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3299,(R (R Z7545 u64 64) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z1042,(R (R Z5138 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1858,Z5864,Z1858,Z1858⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z6860 u104 104),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3563,(R Z7742 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1347,Z5298,Z1347,Z1347⟩,⟨Z2199,(R Z6232 u64 64),Z2199,Z2199⟩,⟨(R u106 Z2982 106),(R Z7144 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4256,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1494 93),Z5469,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),(R Z6514 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3093,(R Z7370 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5082 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1737 u42 42),Z5674,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2526 49),(R Z6686 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3316,(R (R Z7644 u88 88) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z1114,(R (R Z5160 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1924,Z5992,Z1924,Z1924⟩,⟨Z2764,(R Z6909 u104 104),Z2764,Z2764⟩,⟨Z3618,Z7776,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3886,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5317,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨Z2235,(R Z6356 u88 88),Z2235,Z2235⟩,⟨Z3005,(R Z7207 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u12 Z513 12),Z4448,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1531 93),Z5529,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z6552,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7505 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,(R (R Z5100 u14 14) u78 78),Z927,Z927⟩,⟨(R u103 Z1798 103),Z5719,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z6794 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3353,(R (R Z7677 u64 64) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z1146,(R (R Z5189 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u119 (R u103 Z2015 103) 119),(R Z6028 u64 64),(R u119 (R u103 Z2015 103) 119),(R u119 (R u103 Z2015 103) 119)⟩,⟨Z2783,(R Z6975 u88 88),Z2783,Z2783⟩,⟨Z3660,(R (R Z7816 u64 64) u104 104),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3761,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1222 u8 8),Z5231,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6100 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R Z2861 u55 55) u64 64),(R Z7026 u64 64),(R (R Z2861 u55 55) u64 64),(R (R Z2861 u55 55) u64 64)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4156 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1452,Z5381,Z1452,Z1452⟩,⟨(R u106 Z2271 106),(R (R Z6452 u28 28) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3046 u115 115),(R (R Z7271 u64 64) u104 104),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u12 Z567 12),Z4679,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1594 93),Z5597,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6600 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7530 u64 64),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩⟩,⟨⟨Z1008,(R (R Z5124 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1834,Z5805,Z1834,Z1834⟩,⟨Z2669,(R Z6840 u104 104),Z2669,Z2669⟩,⟨Z3489,(R Z7713 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1317,Z5262,Z1317,Z1317⟩,⟨(R u106 Z2180 106),Z6162,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,Z7090,Z2946,Z2946⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4212,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 Z1478 29),Z5438,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),(R Z6488 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,(R Z7344 u28 28),Z3080,Z3080⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5068 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5647,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3303,Z7552,Z3303,Z3303⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1865 u104 104),Z5870,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6864,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3574,Z7748,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3874,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1353,Z5302,Z1353,Z1353⟩,⟨Z2212,(R Z6248 u88 88),Z2212,Z2212⟩,⟨(R u106 Z2986 106),(R (R Z7151 u64 64) u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5476,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R Z6528 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3097,Z7377,Z3097,Z3097⟩⟩,⟨⟨Z901,(R (R Z5086 u14 14) u78 78),Z901,Z901⟩,⟨(R u106 Z1752 106),Z5679,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2530 49),(R Z6723 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3321,(R (R Z7652 u88 88) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z1121,(R (R Z5164 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1943,(R Z6000 u104 104),Z1943,Z1943⟩,⟨Z2771,(R Z6947 u88 88),Z2771,Z2771⟩,⟨Z3633,(R Z7786 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4128 u14 14) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u83 Z1394 83),Z5323,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2239,Z6364,Z2239,Z2239⟩,⟨Z3011,(R Z7231 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u12 Z522 12),Z4540,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1555 29),Z5548,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3179 u64 64),(R Z7510 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5104 u14 14) u78 78),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6805 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3375,(R (R Z7689 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z1172 u55 55),Z5198,(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u103 Z2021 103),Z6048,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u119 Z2815 119),(R (R Z6991 u28 28) u64 64),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3690,Z7825,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R Z7848 u64 64),(R u1 Z8 1)⟩,⟨(R u119 (R u83 Z1193 83) 119),Z5212,(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,⟨Z2042,Z6062,Z2042,Z2042⟩,⟨(R u119 (R u103 Z2823 103) 119),Z7004,(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4137 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u83 Z1403 83),Z5350,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u12 Z2249 12),Z6378,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3023,(R Z7243 u28 28),Z3023,Z3023⟩⟩,⟨⟨Z554,Z4568,Z554,Z554⟩,⟨(R u29 Z1566 29),Z5572,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6574,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3195,(R Z7515 u28 28),Z3195,Z3195⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z5111 u14 14) u78 78),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1823,Z5759,Z1823,Z1823⟩,⟨Z2647,(R Z6822 u88 88),Z2647,Z2647⟩,⟨Z3390,(R (R Z7697 u28 28) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5243,Z1254,Z1254⟩,⟨(R u106 Z2165 106),(R Z6124 u88 88),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u119 Z2867 119),(R Z7045 u104 104),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4172 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1464 u76 76),Z5388,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u106 Z2280 106),(R (R Z6462 u88 88) u104 104),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3052,(R Z7309 u28 28),Z3052,Z3052⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4716,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5614,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u80 Z2474 80),(R Z6610 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3292,Z7537,Z3292,Z3292⟩⟩,⟨⟨(R u83 Z1024 83),(R (R Z5129 u14 14) u78 78),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1839,Z5813,Z1839,Z1839⟩,⟨Z2674,Z6849,Z2674,Z2674⟩,⟨Z3528,(R (R Z7726 u28 28) u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1335,Z5275,Z1335,Z1335⟩,⟨(R u106 Z2185 106),Z6194,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2970 u42 42),(R Z7111 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u103 Z342 103),Z4231,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R Z6498 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3085,(R (R Z7352 u28 28) u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5073 u14 14) u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6662,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3308,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3308,Z3308⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z5151 u14 14) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1870 u104 104),Z5974,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,Z6876,Z2749,Z2749⟩,⟨Z3595,(R Z7762 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3879,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1358,Z5308,Z1358,Z1358⟩,⟨Z2222,(R Z6264 u104 104),Z2222,Z2222⟩,⟨(R u106 Z2991 106),(R Z7176 u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z455,Z4376,Z455,Z455⟩,⟨(R u29 Z1504 29),Z5499,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6538 u104 104),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3102,(R Z7391 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z920,(R (R Z5091 u14 14) u78 78),Z920,Z920⟩,⟨Z1761,Z5703,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6758,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3331,(R (R Z7661 u88 88) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z1139,(R (R Z5182 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨Z2776,Z6952,Z2776,Z2776⟩,⟨Z3642,(R Z7801 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1206,Z5218,Z1206,Z1206⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6072 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u119 (R u103 Z2833 103) 119),(R Z7011 u104 104),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4144 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1440,Z5370,Z1440,Z1440⟩,⟨Z2259,Z6390,Z2259,Z2259⟩,⟨Z3031,(R Z7256 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z558,Z4607,Z558,Z558⟩,⟨(R u93 Z1580 93),Z5582,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6582,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3207,Z7522,Z3207,Z3207⟩⟩,⟨⟨(R (R u83 (R Z985 u81 81) 83) u115 115),(R (R Z5115 u14 14) u78 78),(R (R u83 (R Z985 u81 81) 83) u115 115),(R (R u83 (R Z985 u81 81) 83) u115 115)⟩,⟨Z1827,Z5783,Z1827,Z1827⟩,⟨Z2651,(R Z6830 u28 28),Z2651,Z2651⟩,⟨Z3434,(R (R Z7705 u28 28) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),Z5253,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2173 106),Z6134,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7083 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4180 u14 14) u78 78),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),Z5410,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z6470 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3066,Z7313,Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5059 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1642 80),Z5621,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2490 49),(R Z6624 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3296,(R Z7541 u104 104),Z3296,Z3296⟩⟩,⟨⟨Z1031,(R (R Z5135 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1852,Z5855,Z1852,Z1852⟩,⟨(R Z2678 u115 115),(R Z6855 u64 64),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3542,Z7735,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,Z5282,Z1344,Z1344⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨Z2976,(R Z7129 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z380 72),Z4244,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1491 93),Z5464,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R Z6508 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3089,(R Z7362 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5077 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1734 u42 42),Z5669,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2523 49),Z6680,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3313,(R (R Z7640 u28 28) u88 88),Z3313,Z3313⟩⟩,⟨⟨Z1107,(R (R Z5155 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u109 Z1906 109),(R Z5986 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z6894,Z2759,Z2759⟩,⟨Z3615,(R Z7773 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3883,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5312,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨Z2230,(R Z6290 u64 64),Z2230,Z2230⟩,⟨Z3000,(R Z7204 u28 28),Z3000,Z3000⟩⟩,⟨⟨(R u106 Z505 106),Z4408,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1527 93),Z5508,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6546,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7502 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,(R (R Z5097 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1788 u39 39),Z5713,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2555 113),(R Z6771 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3341,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5186 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1974 u104 104),Z6022,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2780,(R (R Z6971 u28 28) u88 88),Z2780,Z2780⟩,⟨Z3649,(R (R Z7807 u64 64) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1214,Z5225,Z1214,Z1214⟩,⟨Z2083,Z6084,Z2083,Z2083⟩,⟨Z2853,Z7016,Z2853,Z2853⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4151 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1446,Z5378,Z1446,Z1446⟩,⟨(R Z2263 u42 42),(R Z6398 u64 64),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3038,(R Z7265 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z562 u76 76),Z4616,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1591 93),Z5586,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),Z6596,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7526,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩,⟨⟨Z1001,(R (R Z5121 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1831,Z5787,Z1831,Z1831⟩,⟨Z2665,(R Z6834 u28 28),Z2665,Z2665⟩,⟨Z3465,(R (R Z7710 u28 28) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1304 u81 81),Z5257,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2177 106),Z6150,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2933 113),(R Z7087 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4188 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1475 29),Z5430,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R Z6482 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7335 u88 88) u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5063 u14 14) u78 78),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1651 80),Z5644,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2498 49),Z6632,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3300,Z7546,Z3300,Z3300⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,Z5867,Z1859,Z1859⟩,⟨(R u113 Z2713 113),(R Z6861 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3564,(R Z7745 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1348,Z5299,Z1348,Z1348⟩,⟨Z2209,Z6238,Z2209,Z2209⟩,⟨Z2983,(R Z7145 u104 104),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4273,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1495 93),Z5470,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),(R Z6516 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3094,(R Z7371 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z883,(R (R Z5083 u14 14) u78 78),Z883,Z883⟩,⟨(R u106 Z1749 106),Z5676,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2527 49),(R Z6688 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R Z7645 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z1117,(R (R Z5161 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1936,Z5994,Z1936,Z1936⟩,⟨Z2768,Z6918,Z2768,Z2768⟩,⟨Z3619,Z7777,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4123 u14 14) u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1385 u19 19) u28 28),Z5318,(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨Z2236,(R Z6358 u28 28),Z2236,Z2236⟩,⟨Z3006,Z7209,Z3006,Z3006⟩⟩,⟨⟨(R u12 Z516 12),Z4492,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1533 93),Z5531,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2385 45),Z6558,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z929,(R (R Z5101 u14 14) u78 78),Z929,Z929⟩,⟨Z1800,Z5722,Z1800,Z1800⟩,⟨Z2574,(R Z6795 u28 28),Z2574,Z2574⟩,⟨Z3357,(R Z7680 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5190 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),Z6034,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2784,(R (R Z6981 u64 64) u88 88),Z2784,Z2784⟩,⟨Z3672,(R (R Z7817 u64 64) u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨(R Z1224 u8 8),Z5232,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2121 109),Z6106,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2862 u55 55) u64 64),Z7029,(R (R Z2862 u55 55) u64 64),(R (R Z2862 u55 55) u64 64)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4167 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1454,Z5384,Z1454,Z1454⟩,⟨Z2273,(R Z6454 u88 88),Z2273,Z2273⟩,⟨(R Z3047 u115 115),Z7272,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u12 Z569 12),Z4683,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1595 93),Z5598,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6602 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u119 Z3242 119),(R Z7531 u104 104),(R u119 Z3242 119),(R u119 Z3242 119)⟩⟩,⟨⟨(R u83 Z1017 83),(R (R Z5125 u14 14) u78 78),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1835,Z5807,Z1835,Z1835⟩,⟨Z2670,Z6841,Z2670,Z2670⟩,⟨Z3491,(R (R Z7717 u28 28) u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,Z5264,Z1327,Z1327⟩,⟨(R u106 Z2181 106),Z6170,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2959,Z7092,Z2959,Z2959⟩⟩,⟨⟨(R u72 Z334 72),Z4215,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1483 29),Z5445,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3081,(R (R Z7345 u28 28) u104 104),Z3081,Z3081⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5069 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5649,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6651 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3304,Z7555,Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1866 u104 104),Z5871,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩,⟨Z3575,Z7749,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z5303,Z1354,Z1354⟩,⟨Z2214,(R Z6252 u28 28),Z2214,Z2214⟩,⟨Z2987,Z7153,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z440 65),Z4331,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5477,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R (R Z6530 u28 28) u64 64),Z2329,Z2329⟩,⟨Z3098,Z7381,Z3098,Z3098⟩⟩,⟨⟨Z905,(R (R Z5087 u14 14) u78 78),Z905,Z905⟩,⟨(R u106 Z1753 106),Z5693,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2531 49),(R Z6752 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R Z7654 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1127,(R (R Z5178 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1945,Z6002,Z1945,Z1945⟩,⟨Z2772,(R Z6948 u28 28),Z2772,Z2772⟩,⟨Z3635,Z7789,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4131 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u83 Z1395 83),Z5325,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2240,Z6366,Z2240,Z2240⟩,⟨Z3012,(R Z7239 u28 28),Z3012,Z3012⟩⟩,⟨⟨Z531,Z4552,Z531,Z531⟩,⟨(R u29 Z1556 29),Z5549,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R Z6566 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3180 u64 64),(R (R Z7511 u64 64) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5105 u14 14) u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1819,Z5747,Z1819,Z1819⟩,⟨Z2628,(R (R Z6818 u28 28) u88 88),Z2628,Z2628⟩,⟨Z3382,(R Z7690 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u119 (R u83 Z1187 83) 119),Z5199,(R u119 (R u83 Z1187 83) 119),(R u119 (R u83 Z1187 83) 119)⟩,⟨(R u119 (R u103 Z2022 103) 119),(R Z6054 u88 88),(R u119 (R u103 Z2022 103) 119),(R u119 (R u103 Z2022 103) 119)⟩,⟨(R u119 (R u103 Z2816 103) 119),(R Z6993 u104 104),(R u119 (R u103 Z2816 103) 119),(R u119 (R u103 Z2816 103) 119)⟩,⟨Z3691,(R Z7826 u64 64),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,Z5213,Z1202,Z1202⟩,⟨Z2044,Z6064,Z2044,Z2044⟩,⟨(R u119 (R u103 Z2827 103) 119),(R Z7008 u64 64),(R u119 (R u103 Z2827 103) 119),(R u119 (R u103 Z2827 103) 119)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4139 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u83 Z1404 83),Z5361,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2250,Z6380,Z2250,Z2250⟩,⟨Z3026,(R (R Z7247 u28 28) u64 64),Z3026,Z3026⟩⟩,⟨⟨Z555,Z4576,Z555,Z555⟩,⟨(R u29 Z1567 29),Z5578,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6576,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3199,(R Z7516 u28 28),Z3199,Z3199⟩⟩,⟨⟨(R u83 Z979 83),(R (R Z5112 u14 14) u78 78),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1824,Z5776,Z1824,Z1824⟩,⟨Z2648,(R Z6823 u88 88),Z2648,Z2648⟩,⟨Z3427,(R Z7698 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5246,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2166 106),(R Z6126 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u119 Z2868 119),Z7054,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z300,(R (R Z4175 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1465 u76 76),Z5389,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u106 Z2282 106),(R (R Z6464 u88 88) u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3054,Z7310,Z3054,Z3054⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4720,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5615,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u80 Z2477 80),(R Z6612 u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3293,(R Z7538 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u83 Z1025 83),(R (R Z5132 u14 14) u78 78),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1846,Z5814,Z1846,Z1846⟩,⟨(R Z2675 u115 115),Z6850,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3531,(R (R Z7731 u28 28) u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z87,Z3855,Z87,Z87⟩,⟨Z1336,Z5276,Z1336,Z1336⟩,⟨(R u106 Z2186 106),Z6196,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2972 u42 42),(R (R Z7117 u64 64) u88 88),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z343,Z4239,Z343,Z343⟩,⟨(R u93 Z1488 93),Z5453,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R Z6500 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3086,(R Z7354 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5074 u14 14) u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3309,(R (R Z7636 u28 28) u88 88),Z3309,Z3309⟩⟩,⟨⟨Z1095,(R (R Z5152 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u45 Z1879 45),Z5976,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,(R Z6877 u64 64),Z2750,Z2750⟩,⟨Z3596,(R Z7769 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,Z5309,Z1359,Z1359⟩,⟨Z2223,Z6270,Z2223,Z2223⟩,⟨(R u106 Z2992 106),(R Z7177 u28 28),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z459,Z4380,Z459,Z459⟩,⟨(R u29 Z1505 29),Z5501,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R Z6540 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3103,(R Z7396 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z921,(R (R Z5092 u14 14) u78 78),Z921,Z921⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6767 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3333,(R (R Z7662 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z1140,(R (R Z5183 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2777,Z6953,Z2777,Z2777⟩,⟨Z3644,(R (R Z7802 u64 64) u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1208,Z5220,Z1208,Z1208⟩,⟨(R (R Z2054 u8 8) u39 39),Z6074,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7013 u104 104),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z244,(R (R Z4147 u14 14) u78 78),Z244,Z244⟩,⟨Z1441,Z5373,Z1441,Z1441⟩,⟨(R u12 Z2260 12),Z6392,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3032,(R Z7257 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R Z559 u76 76),Z4608,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1581 93),Z5583,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z6584,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3208,(R Z7523 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R (R u83 (R Z986 u81 81) 83) u115 115),(R (R Z5116 u14 14) u78 78),(R (R u83 (R Z986 u81 81) 83) u115 115),(R (R u83 (R Z986 u81 81) 83) u115 115)⟩,⟨Z1828,Z5784,Z1828,Z1828⟩,⟨Z2652,(R (R Z6831 u28 28) u104 104),Z2652,Z2652⟩,⟨Z3460,(R (R Z7706 u28 28) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),Z5254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2174 106),(R Z6138 u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u49 Z2895 49),(R Z7084 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4183 u14 14) u78 78),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1471 29),Z5412,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R Z6472 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3073 u64 64),Z7314,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5060 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),Z5622,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2492 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3297,(R Z7543 u104 104),Z3297,Z3297⟩⟩,⟨⟨Z1035,(R (R Z5136 u14 14) u78 78),Z1035,Z1035⟩,⟨Z1853,Z5857,Z1853,Z1853⟩,⟨(R Z2679 u115 115),(R Z6856 u104 104),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3546,(R Z7740 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1345,Z5283,Z1345,Z1345⟩,⟨Z2197,Z6214,Z2197,Z2197⟩,⟨(R u106 Z2978 106),Z7130,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4251,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1492 93),Z5467,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),(R Z6510 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3091,Z7364,Z3091,Z3091⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5078 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5670,Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6682,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3314,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3314,Z3314⟩⟩,⟨⟨Z1108,(R (R Z5156 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5988 u28 28),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2762,(R Z6900 u64 64),Z2762,Z2762⟩,⟨Z3616,(R Z7774 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3884,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5314,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨Z2231,(R Z6292 u64 64),Z2231,Z2231⟩,⟨Z3002,Z7205,Z3002,Z3002⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4416,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2363 109),Z6548,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7503 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z925,(R (R Z5098 u14 14) u78 78),Z925,Z925⟩,⟨Z1789,Z5714,Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6773,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3351,(R Z7668 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5187 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨Z2781,(R Z6973 u88 88),Z2781,Z2781⟩,⟨Z3651,(R Z7810 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1216,Z5226,Z1216,Z1216⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6090,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2856,Z7017,Z2856,Z2856⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4152 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1448,Z5379,Z1448,Z1448⟩,⟨(R u106 Z2269 106),(R Z6400 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3041,(R Z7266 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z563 u76 76),Z4619,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1592 93),Z5593,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6598 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7528,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨Z1002,(R (R Z5122 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1832,Z5803,Z1832,Z1832⟩,⟨Z2667,(R (R Z6838 u28 28) u64 64),Z2667,Z2667⟩,⟨Z3467,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨(R u106 Z2178 106),Z6152,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2939 113),Z7088,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4196,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1476 29),Z5433,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),(R Z6484 u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7336 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5064 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1654 u88 88),Z5645,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2499 49),Z6634,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3301,Z7547,Z3301,Z3301⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5142 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,Z5868,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3566,(R Z7746 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,Z5300,Z1349,Z1349⟩,⟨Z2210,Z6240,Z2210,Z2210⟩,⟨(R u106 Z2984 106),(R Z7146 u104 104),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z406,Z4280,Z406,Z406⟩,⟨(R u93 Z1496 93),Z5471,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R Z6522 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3095,(R Z7375 u104 104),Z3095,Z3095⟩⟩,⟨⟨Z894,(R (R Z5084 u14 14) u78 78),Z894,Z894⟩,⟨Z1750,Z5677,Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R Z6708 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3319,(R Z7646 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z1118,(R (R Z5162 u14 14) u78 78),Z1118,Z1118⟩,⟨Z1937,Z5996,Z1937,Z1937⟩,⟨Z2769,(R Z6924 u104 104),Z2769,Z2769⟩,⟨Z3620,(R Z7781 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4124 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u83 Z1388 83),Z5321,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2237,(R Z6360 u28 28),Z2237,Z2237⟩,⟨Z3007,(R (R Z7227 u28 28) u88 88),Z3007,Z3007⟩⟩,⟨⟨(R u12 Z518 12),Z4516,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1535 93),Z5538,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),Z6560,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7507 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5102 u14 14) u78 78),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u103 Z1809 103),Z5738,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),(R Z6798 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3359,(R (R Z7681 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z1148,(R (R Z5191 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u119 (R u103 Z2019 103) 119),Z6038,(R u119 (R u103 Z2019 103) 119),(R u119 (R u103 Z2019 103) 119)⟩,⟨Z2785,(R (R Z6984 u28 28) u104 104),Z2785,Z2785⟩,⟨Z3677,Z7818,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1225 u8 8),Z5234,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2122 109),Z6114,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2864 u55 55) u64 64),(R Z7030 u64 64),(R (R Z2864 u55 55) u64 64),(R (R Z2864 u55 55) u64 64)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4168 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1457,Z5385,Z1457,Z1457⟩,⟨Z2274,(R Z6456 u88 88),Z2274,Z2274⟩,⟨(R Z3049 u115 115),(R Z7282 u64 64),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u12 Z574 12),Z4684,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1606,Z5603,Z1606,Z1606⟩,⟨(R u80 Z2468 80),(R Z6604 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u119 Z3245 119),Z7532,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨(R u83 Z1018 83),(R (R Z5126 u14 14) u78 78),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1836,Z5809,Z1836,Z1836⟩,⟨Z2671,Z6842,Z2671,Z2671⟩,⟨Z3495,(R Z7718 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1328 u28 28),Z5268,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2182 106),Z6178,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2967 u42 42),Z7093,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4216,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,(R Z7346 u28 28),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z5070 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5653,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6652 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3305,(R Z7556 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1867 u104 104),Z5954,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2737,Z6871,Z2737,Z2737⟩,⟨Z3578,(R Z7753 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z5305,Z1355,Z1355⟩,⟨Z2217,Z6254,Z2217,Z2217⟩,⟨(R u106 Z2988 106),(R Z7157 u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4336,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z5478,Z1500,Z1500⟩,⟨(R u45 Z2331 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3099,(R Z7382 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z906,(R (R Z5088 u14 14) u78 78),Z906,Z906⟩,⟨(R u106 Z1755 106),Z5700,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2532 49),(R Z6753 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,(R Z7655 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z1128,(R (R Z5179 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1956,Z6004,Z1956,Z1956⟩,⟨Z2773,Z6949,Z2773,Z2773⟩,⟨Z3637,(R Z7790 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4132 u14 14) u78 78),Z194,Z194⟩,⟨Z1396,Z5335,Z1396,Z1396⟩,⟨Z2241,Z6368,Z2241,Z2241⟩,⟨Z3016,(R (R Z7240 u28 28) u104 104),Z3016,Z3016⟩⟩,⟨⟨Z538,Z4556,Z538,Z538⟩,⟨(R u29 Z1557 29),Z5554,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),(R Z6568 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3181 u64 64),(R Z7512 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z5106 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1820,Z5749,Z1820,Z1820⟩,⟨Z2633,(R Z6819 u88 88),Z2633,Z2633⟩,⟨Z3384,(R Z7691 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u119 Z1190 119),Z5206,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 (R u103 Z2023 103) 119),(R Z6056 u88 88),(R u119 (R u103 Z2023 103) 119),(R u119 (R u103 Z2023 103) 119)⟩,⟨(R u119 Z2817 119),Z6994,(R u119 Z2817 119),(R u119 Z2817 119)⟩,⟨Z3696,Z7835,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37048 ok37048)
